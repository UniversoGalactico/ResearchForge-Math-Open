"""Regenerate the four additional literal Lean sources and optionally check all eight.
Use only the bundled, exact reviewed sources and an explicitly supplied trusted Lean binary.
No Lean download or execution of user-provided Lean files.
"""
import argparse,collections,hashlib,json,os,re,subprocess,sys,tempfile
from pathlib import Path
HERE=Path(__file__).resolve().parent;ROOT=HERE.parents[1]
sys.path.insert(0,str(ROOT));sys.path.insert(0,str(ROOT/'researchforge_math/_engine'))
from researchforge_math import scientific_lean as F
from tools_m281 import crt,valuation as V
from tools_m277 import cuts
ALLOWED={'propext','Classical.choice','Quot.sound'}
def sha(b):return hashlib.sha256(b).hexdigest()
def require(c,msg):
    if not c:raise ValueError(msg)
def expected_names(source):
    ns=[];names=[]
    for line in source.splitlines():
        if line.startswith('namespace '):ns.append(line.split()[1])
        elif line.startswith('end ') and ns and line.split()[1]==ns[-1]:ns.pop()
        elif line.startswith('#print axioms '):
            n=line.split()[2];names.append('.'.join([*ns,n]) if '.' not in n else n)
    return set(names)
def audit_log(stdout,expect,code):
    got={}
    for line in stdout.splitlines():
        m=re.match(r"'([^']+)' (depends on axioms: \[([^]]*)\]|does not depend on any axioms)",line)
        if m:
            require(m[1] not in got,'duplicate axiom declaration report')
            got[m[1]]={x.strip() for x in (m[3] or '').split(',') if x.strip()}
    ok=code==0 and set(got)==expect and all(x<=ALLOWED for x in got.values()) and 'error:' not in stdout and "declaration uses 'sorry'" not in stdout
    return ok,got

def generate(exp):
    raw=(HERE/'formal/requests.json').read_bytes();require(sha(raw)==exp['requests_sha256'],'formal request fixture hash');rows=json.loads(raw);require(len(rows)==exp['requests'],'formal request count');bodies=collections.defaultdict(list)
    for row in rows:
        require(set(row)=={'kind','request','result'},'formal request entry');k,q,r=(row[x] for x in ('kind','request','result'))
        if k=='CRT':require(crt.verify(q['guards'],q['target'],q['truth'],r) is True,'CRT certificate');s=F.crt_source(q,r)
        elif k=='Valuation':require(V.verify(q,r) is True,'valuation certificate');s=F.valuation_source(q,r)
        elif k=='Sharp':require(V.opt_verify(q,r) is True,'sharp certificate');s=F.valuation_source(q,r,True)
        elif k=='Cuts':require(cuts.verify(q,r) is True,'integer cut certificate');s=F.cut_source({'sequent':q,'result':r,'arithmetic_verified':True},len(bodies[k]))
        else:raise ValueError('unknown literal formal request')
        bodies[k].append(s)
    require({k:len(v) for k,v in bodies.items()}=={'CRT':100,'Valuation':80,'Sharp':40,'Cuts':101},'formal group sizes')
    sources={}
    for k,ss in bodies.items():
        lines=[F.HEADER.replace('namespace RFScientific','namespace RFScientificBase')+'\nend RFScientificBase\n']
        for j,s in enumerate(ss):lines.append(f'namespace RF{k}{j}\nopen RFScientificBase\n{s}\nend RF{k}{j}\n')
        b='\n'.join(lines).encode('utf-8');require(b==(HERE/'formal'/(k+'.lean')).read_bytes(),'regenerated Lean source mismatch: '+k);sources[k+'.lean']=b
    return sources

def run(out,lean=None):
    out=out.resolve();out.mkdir(parents=True,exist_ok=False);exp=json.loads((HERE/'expected_formal.json').read_text());new=generate(exp);files=[]
    for row in exp['files']:
        f=ROOT/'researchforge_math/_engine/formal/m281'/row['file'] if row['historical'] else HERE/'formal'/row['file'];b=f.read_bytes()
        require(sha(b)==row['sha256'],'formal source hash mismatch: '+row['file']);require(len(expected_names(b.decode()))==row['expected'],'axiom print count mismatch');files.append((row,b));(out/row['file']).write_bytes(b)
    result={'source_regenerated':len(new),'source_hashes_verified':len(files),'native_certificate_records_replayed':exp['requests'],'kernel_checked':False,'formal_scope':'literal statements only','files':[], 'negative_controls':{}}
    if lean is not None:
        lean=lean.resolve();require(lean.is_file(),'supply a trusted local Lean executable')
        env={**os.environ,'PYTHONUTF8':'1'};env.pop('LEAN_PATH',None);env.pop('LEAN_SRC_PATH',None)
        version=subprocess.run([str(lean),'--version'],capture_output=True,text=True,timeout=20,check=True,env=env).stdout.strip();require(re.search(r'\bversion 4\.36\.0(?:\b|,)',version) is not None,'expected Lean 4.36.0 for the recorded comparison')
        result['toolchain']={'version':version,'binary_sha256':sha(lean.read_bytes()),'entire_runtime_authenticity_verified':False}
        for row,b in files:
            f=out/row['file'];require(f.read_bytes()==b,'copied source changed');p=subprocess.run([str(lean),str(f)],cwd=out,capture_output=True,text=True,timeout=150,env=env);text=p.stdout+p.stderr;ok,got=audit_log(text,expected_names(b.decode()),p.returncode);(out/(f.stem+'.log')).write_text(text,encoding='utf-8');result['files'].append({'file':f.name,'historical':row['historical'],'accepted':len(got) if ok else 0,'expected':row['expected'],'pass':ok});require(ok,'kernel or axiom check failed: '+f.name)
        with tempfile.TemporaryDirectory(prefix='rf negative control ') as d:
            for name,s in [('false_theorem','import Init\ntheorem bad : (1:Int) = 2 := by decide\n#print axioms bad\n'),('sorry','import Init\ntheorem bad : False := by sorry\n#print axioms bad\n')]:
                f=Path(d)/'Control.lean';f.write_text(s,encoding='utf-8');p=subprocess.run([str(lean),str(f)],cwd=d,capture_output=True,text=True,timeout=20,env=env);ok,_=audit_log(p.stdout+p.stderr,{'bad'},p.returncode);result['negative_controls'][name+'_rejected']=not ok;require(not ok,'negative control accepted')
        result['historical_declarations']=sum(x['accepted'] for x in result['files'] if x['historical']);result['new_declarations']=sum(x['accepted'] for x in result['files'] if not x['historical']);require(result['historical_declarations']==exp['historical_declarations'] and result['new_declarations']==exp['new_declarations'],'declaration totals');result['kernel_checked']=True
    (out/'summary.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8');return result
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);p.add_argument('--lean',type=Path,help='trusted local Lean 4.36.0 executable; otherwise regenerate sources only');a=p.parse_args();print(json.dumps(run(a.output,a.lean),indent=2))
