"""Reproduce historical evidence offline in a fresh directory; optional full campaigns."""
from pathlib import Path
import argparse, hashlib, json, subprocess, sys, os
HERE=Path(__file__).resolve().parent;ROOT=HERE.parents[1]
DROP={'elapsed_seconds','seconds','python'}
def normalize(z):
    if type(z) is dict:return {k:normalize(v) for k,v in z.items() if k not in DROP}
    if type(z) is list:return [normalize(v) for v in z]
    return z

def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);p.add_argument('--full',action='store_true',help='32 reference campaigns, including >4 million CRT sequents; optional SymPy required');a=p.parse_args();out=a.output.resolve();out.mkdir(parents=True,exist_ok=False)
    e=HERE/'evidence';m=json.loads((e/'MANIFEST.json').read_text());expected=set(m)|{'MANIFEST.json'}
    if len(m)!=16 or set(x.name for x in e.iterdir())!=expected:raise ValueError('evidence inventory mismatch')
    for n,h in m.items():
        if n!=Path(n).name or not n.endswith('.json') or (e/n).is_symlink() or hashlib.sha256((e/n).read_bytes()).hexdigest()!=h:raise ValueError('evidence hash mismatch')
    exp=json.loads((HERE/'expected_summary.json').read_text())['expected'];jobs=[];env={**os.environ,'PYTHONUTF8':'1','PYTHONDONTWRITEBYTECODE':'1'}
    def run(name,cmd,expected_file=None,timeout=300):
        print('RUN',name,flush=True)
        with (out/(name+'.log')).open('w',encoding='utf-8') as f:r=subprocess.run(cmd,cwd=ROOT,stdout=f,stderr=subprocess.STDOUT,timeout=timeout,env=env)
        job={'name':name,'exit_code':r.returncode,'matches_reference':None}
        if not r.returncode and expected_file:
            actual=json.loads((out/expected_file).read_text());job['matches_reference']=normalize(actual)==exp[expected_file]
        jobs.append(job);(out/'jobs.json').write_text(json.dumps(jobs,indent=2)+'\n',encoding='utf-8')
        if r.returncode or job['matches_reference'] is False:raise SystemExit(f'{name} failed or differs from reference; inspect output (difference is not automatically a false theorem)')
    def script(name,filename,*args):
        run(name,[sys.executable,'-B',str(HERE/filename),*map(str,args),str(out/(name+'.json'))],name+'.json')
    run('native',[sys.executable,'-B',str(ROOT/'researchforge_math/_engine/verify_m281_evidence.py'),str(e)])
    for s in ('historical_banks','historical_classification','historical_rankings','historical_literals'):script(s,s+'.py',e)
    b=json.loads((out/'historical_banks.json').read_text());r=json.loads((out/'historical_literals.json').read_text());c=json.loads((out/'historical_classification.json').read_text());rank=json.loads((out/'historical_rankings.json').read_text())
    if not all(b[n]['status']=='COMPLETE_REFERENCE' and b[n]['match'] is True for n in ('boolean','linear','affine','weighted')) or b['arrangement_crosschecks']['all_match'] is not True or r['failures'] or r['skipped_component_checks'] or c['all_match'] is not True or rank['all_match'] is not True:raise RuntimeError('incomplete or discrepant historical reference')
    if a.full:
        for s in ('crt','polynomial','affine','monomial','observe','rooted','prime','smith'):
            j=exp[s+'.json'];script(s,'run_differential.py',s,j['requested'],j['seed'])
        script('complete_minima','complete_minima.py',240)
        for s in ('crt-exhaustive','affine-exhaustive','monomial-exhaustive','cuts','ideal','threshold','weighted-targeted'):
            name='adversarial_'+s;script(name,'adversarial_campaign.py',s,exp[name+'.json']['requested'])
        for d,mods in [(2,'2,3,4,5,6,8'),(3,'2,3,4')]:
            for shard in range(4):script(f'crt_extended{d}_{shard}','extended_crt.py',d,mods,shard,4)
        for s in ('orbit','rays','concepts','prime'):script('structural_'+s,'structural_campaign.py',s)
    print(f'{len(jobs)} jobs completed; all selected reference comparisons match; read scope and budget exclusions.')
if __name__=='__main__':main()
