"""One command-line interface for the ResearchForge candidate."""
from __future__ import annotations
import argparse, json, sys, platform, re
from pathlib import Path
from . import __version__
from .api import run, verify, SCHEMA
from .registry import MODES, BANK_KINDS
from .integrity import check, HERE
from .wire import load, decode, regular_bytes, MAX_INPUT, bounded_encode, exclusive_write

EXAMPLES=HERE/'examples'


def output(value,path=None):
    b=bounded_encode(value,report=True)+b'\n'
    if path is None:sys.stdout.buffer.write(b)
    else:exclusive_write(path,b)


def report_exit(r):
    if r['status'].startswith(('INVALID',)):return 2
    if r['status'].startswith(('UNKNOWN','INCOMPLETE','PARTIAL','UNSUPPORTED')):return 3
    if r['mode']=='pipeline' and r['result'].get('skipped'):return 3
    return 0


def ensure_new(p):
    if p is not None and (p.exists() or p.is_symlink()):raise ValueError('output already exists; choose a new path')


def examples():return sorted(p.stem for p in EXAMPLES.glob('*.json') if p.is_file())


def opts(p,*,mode=True):
    p.add_argument('--bank',type=Path,help='verified bank report (raw or wrapped)')
    if mode:
        p.add_argument('--kind',choices=BANK_KINDS,default='divisibility',help='bank semantics for consuming operation')
        p.add_argument('--cap',type=int,help='operation-specific effort/retention limit')
    p.add_argument('--seconds',type=float,default=30,help='wall-clock execution budget (0.05–120 seconds)')
    p.add_argument('--memory-mib',type=int,default=768,help='POSIX address-space ceiling where supported')
    p.add_argument('--output',type=Path,help='new output file; never overwritten')


def bundled_example(name):
    return decode(regular_bytes(EXAMPLES/(name+'.json'),MAX_INPUT,require_single_link=False))

def demo(out):
    q=bundled_example('demo')
    result=run('pipeline',q,seconds=30)
    replay=verify(q,result,seconds=30)
    if replay['verified'] is not True:raise ValueError('demo certificate did not replay')
    if out:
        output(result,out)
    print('ResearchForge Math — local exact demo')
    print('1. Does m | xy imply m | x or m | y for every integer m >= 2?')
    first,second=result['result']['queries']
    print('   '+first['status'])
    witness=first['witness'];m=witness['modulus'];xy=[1,1]
    for factor in witness['factors']:
        for i in range(2):xy[i]*=factor['prime']**factor['valuations'][i]
    x,y=xy
    if not (m>=2 and x*y%m==0 and x%m!=0 and y%m!=0):raise ValueError('demo witness failed direct arithmetic check')
    print(f'   Smallest modulus counterexample: m={m}, x={x}, y={y}')
    print(f'   xy={x*y}, divisible by {m}; neither factor is divisible by {m}.')
    print('2. Does m | x imply m | xy?')
    print('   '+second['status'])
    print('Certificate replay: '+str(replay['verified']).lower())
    print('Scope: literal integer divisibility, not an arbitrary open problem.')
    return 0


def unpack_raw(r):
    from .api import REPORT_KEYS
    from .wire import digest
    if type(r) is not dict or set(r)!=REPORT_KEYS or r['schema']!=SCHEMA or r['result_sha256']!=digest(r['result']):
        raise ValueError('report envelope mismatch')
    return r['result']


def compose(base, fields, certificates):
    """Assemble a composite request from explicit file arguments, never implicit paths.

    A certificate field extracts a native report from an envelope (consistency
    only). Mathematical replay is performed by the consuming operation.
    """
    q=load(base) if base is not None else {}
    if type(q) is not dict:raise ValueError('compose base must be an object')
    if len(fields)+len(certificates)>32:raise ValueError('compose field budget')
    for group, is_certificate in ((fields,False),(certificates,True)):
        for arg in group:
            k,sep,name=arg.partition('=')
            if not sep or not name or not re.fullmatch('[A-Za-z][A-Za-z0-9_]{0,63}',k) or k in q:
                raise ValueError('invalid or duplicate field assignment')
            obj=load(Path(name),report=is_certificate)
            if is_certificate:
                if type(obj) is not dict:raise ValueError('certificate object required')
                if obj.get('schema')==SCHEMA:obj=unpack_raw(obj)
            q[k]=obj
    return q


def main(argv=None):
    argv=list(sys.argv[1:] if argv is None else argv)
    if argv and argv[0]=='science-lean':
        from .scientific_lean import main as scientific_lean
        return scientific_lean(argv[1:])
    if argv and argv[0]=='science':
        from .science import main as scientific
        return scientific(argv[1:])
    if argv and argv[0]=='guide':
        from .guide import main as guided
        return guided(argv[1:])
    if argv and argv[0]=='table':
        from .tableguide import main as table
        return table(argv[1:])
    if argv and argv[0]=='lab':
        from .lab import main as lab
        return lab(argv[1:])
    if argv and argv[0]=='checkup':
        from .checkup import main as checkup
        return checkup(argv[1:])
    if argv and argv[0]=='studio':
        from .studio import main as studio
        return studio(argv[1:])
    p=argparse.ArgumentParser(prog='researchforge-math',description='ResearchForge Math — local exact conjecture discovery and certificate replay')
    p.add_argument('--version',action='version',version=__version__)
    s=p.add_subparsers(dest='command',required=True)
    s.add_parser('science-lean',help='independent Lean source export (not kernel verification)')
    s.add_parser('science',help='independent bounded scientific audit of a report')
    s.add_parser('guide',help='guided divisibility explorer (Spanish/English)')
    s.add_parser('studio',help='optional offline graphical workspace')
    s.add_parser('table',help='finite-record CSV exploration (Spanish/English)')
    s.add_parser('lab',help='guided examples for all original operations')
    s.add_parser('checkup',help='first-time user diagnostics (Spanish/English)')
    r=s.add_parser('run',help='generate a mathematical report');r.add_argument('mode',choices=sorted(MODES));r.add_argument('request',type=Path);opts(r)
    v=s.add_parser('verify',help='replay an existing report');v.add_argument('request',type=Path);v.add_argument('report',type=Path);opts(v,mode=False)
    d=s.add_parser('demo',help='run and verify a tiny example without files or internet');d.add_argument('--output',type=Path)
    m=s.add_parser('modes',help='list supported operations');m.add_argument('--json',action='store_true')
    t=s.add_parser('describe',help='describe one mode');t.add_argument('mode',choices=sorted(MODES))
    e=s.add_parser('example',help='print or save a bundled input example');e.add_argument('name',nargs='?',choices=examples());e.add_argument('--output',type=Path)
    s.add_parser('doctor',help='check local engine inventory and environment')
    c=s.add_parser('compose',help='assemble a composite request from explicitly named local files')
    c.add_argument('--base',type=Path,help='optional request object with scalar options')
    c.add_argument('--field',action='append',default=[],metavar='NAME=FILE',help='add a strict JSON field')
    c.add_argument('--certificate',action='append',default=[],metavar='NAME=REPORT',help='add a native report from a raw or wrapped file; does not certify it')
    c.add_argument('--output',type=Path,required=True,help='new request filename')
    raw=s.add_parser('raw',help='extract raw legacy report from a package envelope (not verification)');raw.add_argument('report',type=Path);raw.add_argument('--output',type=Path)
    lean=s.add_parser('lean-source',help='extract generated Lean source after source-generation replay; does not run Lean');lean.add_argument('request',type=Path);lean.add_argument('report',type=Path);opts(lean,mode=False)
    a=p.parse_args(argv)
    try:
        ensure_new(getattr(a,'output',None))
        if a.command=='demo':return demo(a.output)
        if a.command=='modes':
            rows={k:vars(v) for k,v in sorted(MODES.items())}
            if a.json:output(rows)
            else:
                for k,v in rows.items():print(f"{k:24} {v['engine']:5} {v['description']}")
            return 0
        if a.command=='describe':output({'mode':a.mode,**vars(MODES[a.mode])});return 0
        if a.command=='example':
            if a.name is None:
                if a.output:raise ValueError('example name required with output')
                print('\n'.join(examples()));return 0
            output(bundled_example(a.name),a.output);return 0
        if a.command=='doctor':
            output({'version':__version__,'python':platform.python_version(),'platform':platform.system(),
                    'python_supported':sys.version_info>=(3,11),'engine':check(),'network_required':False,
                    'release_approval':'NOT_DETERMINED_BY_LOCAL_DIAGNOSTIC','formal_runtime':'not bundled'});return 0
        if a.command=='compose':
            from .wire import bounded_encode
            # Validate exact request semantics before writing; no partial file.
            q=compose(a.base,a.field,a.certificate)
            exclusive_write(a.output,bounded_encode(q)+b'\n');return 0
        if a.command=='raw':
            output(unpack_raw(load(a.report,report=True)),a.output);return 0
        q=load(a.request);b=load(a.bank,report=True) if a.bank else None
        if a.command=='run':
            result=run(a.mode,q,bank=b,kind=a.kind,cap=a.cap,seconds=a.seconds,memory_mib=a.memory_mib)
            output(result,a.output)
            if a.output:print(f"{result['status']} — {result['scope']}")
            return report_exit(result)
        report=load(a.report,report=True)
        verdict=verify(q,report,bank=b,seconds=a.seconds,memory_mib=a.memory_mib)
        if a.command=='verify':output(verdict,a.output);return 0 if verdict['verified'] is True else 2
        if verdict['verified'] is not True or report['verification_method']!='export':raise ValueError('expected replayed Lean export report')
        source=report['result']['source'].encode('utf-8')
        if a.output:exclusive_write(a.output,source)
        else:sys.stdout.buffer.write(source)
        return 0
    except (ValueError,TypeError,KeyError,IndexError,OSError,OverflowError,RecursionError,UnicodeError) as e:
        # CLI diagnostics explain local validation failures without printing raw requests.
        print(json.dumps({'status':'INVALID_OR_BLOCKED','error_type':type(e).__name__,'message':str(e)[:200]},ensure_ascii=False),file=sys.stderr);return 2
