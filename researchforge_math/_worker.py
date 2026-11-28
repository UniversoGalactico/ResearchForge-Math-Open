#!/usr/bin/env python3
"""Private subprocess entry point. Local trusted source only, not an OS sandbox."""
from __future__ import annotations
import json, math, sys
from pathlib import Path


def limits(seconds,memory,output):
    try:import resource
    except ImportError:return []
    caps=[]
    for name,v in {'RLIMIT_AS':memory*1024*1024,'RLIMIT_CPU':math.ceil(seconds)+1,'RLIMIT_FSIZE':output,'RLIMIT_NOFILE':64,'RLIMIT_CORE':0}.items():
        # Darwin arm64 reserves large virtual mappings for the runtime.
        # RLIMIT_AS can make even a small trusted interpreter unusable.
        # Do not advertise a hard memory cap on macOS; retain all other limits.
        if name=='RLIMIT_AS' and sys.platform=='darwin':continue
        if not hasattr(resource,name):continue
        key=getattr(resource,name);soft,hard=resource.getrlimit(key)
        if hard!=resource.RLIM_INFINITY:v=min(v,hard)
        # Never increase a previously stricter soft limit either.
        if soft!=resource.RLIM_INFINITY:v=min(v,soft)
        resource.setrlimit(key,(v,v));caps.append(name)
    return caps


def main():
    root,jobpath,seconds,memory,output=sys.argv[1:]
    try:
        seconds=float(seconds);caps=limits(seconds,int(memory),int(output))
        # -I -S prevents user-site and PYTHONPATH injection. This wrapper and
        # the copied engine are trusted code, not arbitrary user programs.
        sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
        sys.path.insert(0,root)
        from researchforge_math.wire import load, bounded_encode
        from researchforge_math.adapter import execute
        job=Path(jobpath);j=load(job)
        if type(j) is not dict or set(j)!={'mode','kind','cap','has_bank','has_report'} or type(j['has_bank']) is not bool or type(j['has_report']) is not bool:
            raise ValueError('worker job metadata')
        q=load(job.parent/'request.json')
        bank=load(job.parent/'bank.json',report=True) if j['has_bank'] else None
        report=load(job.parent/'report.json',report=True) if j['has_report'] else None
        r=execute(j['mode'],q,bank,j['kind'],j['cap'],max(.05,seconds*.9),report)
        b=bounded_encode({'resource_caps':caps,'result':r},report=True,internal=True)
        if len(b)>int(output):raise ValueError('output budget')
        sys.stdout.buffer.write(b);return 0
    except MemoryError:
        sys.stdout.write('{"resource_caps":[],"result":{"status":"UNKNOWN_RESOURCE_BUDGET"}}');return 0
    except (ValueError,TypeError,KeyError,IndexError,OverflowError,ArithmeticError,OSError,RecursionError,AssertionError) as e:
        # Never leak a local path, input value, or traceback by default.
        sys.stdout.write(json.dumps({'resource_caps':[],'result':{'status':'INVALID_OR_BUDGET','error_type':type(e).__name__}}));return 0
if __name__=='__main__':raise SystemExit(main())
