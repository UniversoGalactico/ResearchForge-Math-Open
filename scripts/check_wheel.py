"""Check a locally built wheel against the extracted, authorized source; no network."""
import argparse, base64, csv, email, hashlib, io, json, os, subprocess, sys, tempfile, zipfile
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
def require(c,msg):
    if not c:raise ValueError(msg)
def digest(b):return hashlib.sha256(b).hexdigest()
def verify(wheel):
    require((ROOT/'LICENSE').is_file(),'authorized release must include its reviewed root LICENSE')
    source={p.relative_to(ROOT).as_posix():p.read_bytes() for p in (ROOT/'researchforge_math').rglob('*') if p.is_file() and '__pycache__' not in p.parts and p.suffix!='.pyc'}
    with zipfile.ZipFile(wheel) as z:
        names=z.namelist();require(len(set(names))==len(names),'duplicate wheel path')
        metadata=[n for n in names if n.endswith('.dist-info/METADATA')];require(len(metadata)==1,'metadata');dist=metadata[0].rsplit('/',1)[0]
        rec=dist+'/RECORD';records=list(csv.reader(io.StringIO(z.read(rec).decode('utf-8'))));require(all(len(r)==3 for r in records) and len(records)==len(names) and {r[0] for r in records}==set(names),'RECORD coverage')
        for name,h,n in records:
            if name==rec:require(not h and not n,'RECORD self-entry');continue
            b=z.read(name);expected='sha256='+base64.urlsafe_b64encode(hashlib.sha256(b).digest()).decode().rstrip('=');require(h==expected and int(n)==len(b),'RECORD mismatch: '+name)
        require(set(source)=={n for n in names if n.startswith('researchforge_math/')},'package path mismatch')
        require(all(z.read(n)==b for n,b in source.items()),'package bytes mismatch')
        required={'METADATA','WHEEL','entry_points.txt','top_level.txt','RECORD','licenses/LICENSE','licenses/researchforge_math/_engine/LICENSE'}
        require({n for n in names if n not in source}=={dist+'/'+n for n in required},'unexpected wheel metadata or additional executable')
        m=email.message_from_bytes(z.read(metadata[0]));require(m['Name']=='researchforge-math' and m['Version']=='3.75.0rc3' and m['Requires-Python']=='>=3.11','name/version/Python metadata');require(not m.get_all('Requires-Dist'),'unexpected runtime dependencies');require(m['License-Expression']=='MIT','reviewed license metadata mismatch')
        require(z.read(dist+'/licenses/LICENSE')==(ROOT/'LICENSE').read_bytes(),'root notice mismatch');require(z.read(dist+'/licenses/researchforge_math/_engine/LICENSE')==source['researchforge_math/_engine/LICENSE'],'historical notice mismatch')
        require(z.read(dist+'/entry_points.txt').decode().strip()=='[console_scripts]\nresearchforge-math = researchforge_math.cli:main','unexpected entry point')
        require(z.read(dist+'/top_level.txt').decode().strip()=='researchforge_math','unexpected namespace')
        require('Tag: py3-none-any' in z.read(dist+'/WHEEL').decode(),'expected pure-Python tag')
    return {'wheel':wheel.name,'sha256':digest(wheel.read_bytes()),'package_files':len(source),'record_entries':len(names),'runtime_dependencies':0}
def smoke(wheel):
    with tempfile.TemporaryDirectory(prefix='rf wheel check ') as d:
        p=Path(d);venv=p/'env';env={**os.environ,'PYTHONUTF8':'1','PYTHONDONTWRITEBYTECODE':'1','PIP_NO_INDEX':'1'};env.pop('PYTHONPATH',None)
        subprocess.run([sys.executable,'-m','venv',str(venv)],cwd=p,env=env,check=True,timeout=90)
        exe=venv/('Scripts/python.exe' if os.name=='nt' else 'bin/python');cmd=venv/('Scripts/researchforge-math.exe' if os.name=='nt' else 'bin/researchforge-math')
        subprocess.run([str(exe),'-m','pip','install','--no-index','--no-deps',str(wheel.resolve())],cwd=p,env=env,check=True,timeout=90)
        subprocess.run([str(cmd),'doctor'],cwd=p,env=env,check=True,timeout=60)
        subprocess.run([str(cmd),'demo'],cwd=p,env=env,check=True,timeout=60)
        subprocess.run([str(exe),'-I','-c',"import importlib.util,researchforge_math; assert researchforge_math.__version__=='3.75.0rc3'; assert importlib.util.find_spec('researchforge') is None"],cwd=p,env=env,check=True,timeout=60)
    return True
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('wheel',type=Path);p.add_argument('--install-test',action='store_true');a=p.parse_args();r=verify(a.wheel);r['installed_smoke_pass']=smoke(a.wheel) if a.install_test else None;print(json.dumps(r,indent=2))
