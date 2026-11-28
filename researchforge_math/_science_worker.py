"""Resource-bounded scientific reference subprocess; trusted local code only."""
import sys,json
from pathlib import Path

def main():
    p,seconds,memory,cap=sys.argv[1:];p=Path(p)
    sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
    from researchforge_math._worker import limits
    caps=limits(float(seconds),int(memory),int(cap))
    try:
        from researchforge_math import wire,science
        j=wire.load(p/'job.json');q=wire.load(p/'request.json');r=wire.load(p/'report.json',report=True);b=wire.load(p/'bank.json',report=True)
        z=science.local_audit(j['mode'],q,r,b,j['kind'],j['work']);z['resource_caps']=caps
        raw=wire.bounded_encode(z,report=True,internal=True)
        if len(raw)>int(cap):raise ValueError('output cap')
        sys.stdout.buffer.write(raw)
    except MemoryError:sys.stdout.write(json.dumps({'issues':[],'skipped':['memory budget'],'reference':{'status':'UNKNOWN_REFERENCE_RESOURCE','method':'worker'},'resource_caps':caps}))
    except (ValueError,TypeError,KeyError,IndexError,ArithmeticError,RecursionError,OSError) as e:sys.stdout.write(json.dumps({'issues':[],'skipped':['worker error'],'reference':{'status':'REFERENCE_ERROR','method':type(e).__name__},'resource_caps':caps}))
    return 0
if __name__=='__main__':raise SystemExit(main())
