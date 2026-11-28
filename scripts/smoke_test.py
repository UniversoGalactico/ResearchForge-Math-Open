"""Portable local smoke test: exact results, replay, source and output safety."""
import json, os, subprocess, sys, tempfile
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
from researchforge_math import api, guide, integrity, science, wire

def require(x,msg):
    if not x:raise RuntimeError(msg)

def main():
    inv=integrity.check();require(inv['files']==68,'engine inventory')
    q={'guards':[[['x',0,0],'mod',2,0]],'target':[['prod',0,1],'mod',6,0],'truth':1}
    r=api.run('crt',q);require(r['status']=='REFUTED_INTEGER_SEQUENT','expected literal refutation; status='+str(r['status'])+'; caps='+str(r['resource_caps'])+'; error_type='+str(r['result'].get('error_type','none')))
    if sys.platform=='darwin':require('RLIMIT_AS' not in r['resource_caps'],'Darwin address-space cap must be omitted')
    if sys.platform.startswith('linux'):require('RLIMIT_AS' in r['resource_caps'],'Linux address-space cap missing')
    require(api.verify(q,r)['verified'] is True,'native replay')
    a=science.audit(q,r);require(a['reference']['status']=='REFERENCE_AGREES' and a['kernel_checked'] is False,'independent reference')
    bad=json.loads(json.dumps(r));bad['result']['status']='FORGED';require(api.verify(q,bad)['verified'] is False,'mutation accepted')
    with tempfile.TemporaryDirectory(prefix='rf test ') as d:
        p=Path(d)/'sesión.json';wire.exclusive_write(p,b'original')
        try:wire.exclusive_write(p,b'changed')
        except (OSError,ValueError):pass
        else:raise RuntimeError('overwrote existing output')
        require(p.read_bytes()==b'original','output changed')
        env=dict(os.environ);env['PYTHONUTF8']='1';env['PYTHONDONTWRITEBYTECODE']='1'
        proc=subprocess.run([sys.executable,'-B','-m','researchforge_math','guide','--preset','product','--save',str(Path(d)/'prueba.json')],cwd=ROOT,env=env,capture_output=True,timeout=90)
        require(proc.returncode==0,'guide failed: '+proc.stderr.decode('utf-8','replace')[:300]);require((Path(d)/'prueba.json').is_file(),'no session')
    print(json.dumps({'status':'PORTABLE_SMOKE_PASS','python':sys.version.split()[0],'platform':sys.platform,'engine_files':inv['files'],'refutation':r['status'],'native_replay':True,'independent_reference':True,'mutation_rejected':True,'exclusive_output':True},indent=2))
if __name__=='__main__':main()
