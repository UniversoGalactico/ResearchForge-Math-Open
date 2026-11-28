"""Adversarial tests of the unified wrapper; no network or external dependencies."""
import copy
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest
from concurrent.futures import ThreadPoolExecutor
from unittest.mock import patch
from researchforge_math import api,wire,integrity,cli
from researchforge_math.registry import MODES

EX=integrity.HERE/'examples'
ROOT=integrity.HERE.parent

def example(name):return cli.bundled_example(name)
def put(p,v):p.write_bytes(wire.encode(v));return p

def command(*args,cwd=None,env=None):
    return subprocess.run([sys.executable,'-B','-m','researchforge_math',*map(str,args)],cwd=cwd or ROOT,env=env,capture_output=True,timeout=30)

class ResourcePortability(unittest.TestCase):
    def test_platform_limits_and_inherited_bounds(self):
        from researchforge_math import _worker
        from types import SimpleNamespace
        from unittest.mock import Mock
        for platform,expected_as in [('linux',True),('darwin',False)]:
            resource=SimpleNamespace(RLIM_INFINITY=-1,RLIMIT_AS=1,RLIMIT_CPU=2,RLIMIT_FSIZE=3,RLIMIT_NOFILE=4,RLIMIT_CORE=5)
            resource.getrlimit=lambda key:(32,40) if key==4 else (-1,-1)
            resource.setrlimit=Mock()
            with patch.dict(sys.modules,{'resource':resource}),patch.object(sys,'platform',platform):
                caps=_worker.limits(2,768,4096)
            self.assertEqual('RLIMIT_AS' in caps,expected_as)
            self.assertIn('RLIMIT_CPU',caps)
            self.assertIn('RLIMIT_FSIZE',caps)
            resource.setrlimit.assert_any_call(4,(32,32))
            if not expected_as:self.assertFalse(any(call.args[0]==1 for call in resource.setrlimit.call_args_list))
    def test_missing_resource(self):
        from researchforge_math import _worker
        with patch.dict(sys.modules,{'resource':None}):self.assertEqual(_worker.limits(2,768,4096),[])

class Wire(unittest.TestCase):
    def test_bad_json(self):
        for b in [b'{"x":1,"x":2}',b'{"x":NaN}',b'{"x":1e1}',b'{"x":1.0}',b'{"x":Infinity}',b'\xff',b'{"x":"\\ud800"}',b'['*80+b'0'+b']'*80,b'1'*3801]:
            with self.subTest(b=b[:50]),self.assertRaises((ValueError,UnicodeError,RecursionError)):wire.decode(b)
    def test_internal_numeric_keys(self):
        self.assertEqual(wire.decode(wire.bounded_encode({1:(2,3)},report=True,internal=True),report=True),{'1':[2,3]})
        for obj in ({1:2,'1':3},{True:1},{(1,):2}):
            with self.subTest(obj=obj),self.assertRaises(ValueError):wire.bounded_encode(obj,report=True,internal=True)
        with self.assertRaises(ValueError):wire.validate({1:2})
    def test_float_scope(self):
        self.assertEqual(wire.decode(b'{"seconds":1.25}',report=True),{'seconds':1.25})
        with self.assertRaises(ValueError):wire.decode(b'1e999',report=True)
        with self.assertRaises(ValueError):wire.validate({'seconds':1.25})
    def test_memory_structure_and_cycles(self):
        with patch.object(wire,'MAX_NODES',8):
            with self.assertRaises(ValueError):wire.validate([0]*8)
        x=[];x.append(x)
        with self.assertRaises(ValueError):wire.validate(x)
        with self.assertRaises(ValueError):wire.validate(object())
    def test_file_protection(self):
        with tempfile.TemporaryDirectory() as d:
            p=Path(d)/'résultat test.json';wire.exclusive_write(p,b'{}')
            with self.assertRaises(FileExistsError):wire.exclusive_write(p,b'changed')
            self.assertEqual(p.read_bytes(),b'{}')
            self.assertEqual(wire.regular_bytes(p,2),b'{}')
            with self.assertRaises(ValueError):wire.regular_bytes(p,1)
            if hasattr(os,'link'):
                h=p.with_name('hardlink')
                try:os.link(p,h)
                except OSError:pass
                else:
                    with self.assertRaises(ValueError):wire.regular_bytes(p,10)
                    h.unlink()
            if hasattr(os,'symlink'):
                s=p.with_name('symlink')
                try:s.symlink_to(p)
                except OSError:pass
                else:
                    with self.assertRaises(ValueError):wire.regular_bytes(s,10)
                    with self.assertRaises(FileExistsError):wire.exclusive_write(s,b'bad')
            if hasattr(os,'mkfifo'):
                f=p.with_name('fifo');os.mkfifo(f)
                with self.assertRaises(ValueError):wire.regular_bytes(f,10)

class Inventory(unittest.TestCase):
    def test_registry_exact_coverage(self):
        import ast
        p=integrity.HERE/'_engine/rf_m281.py'
        t=ast.parse(p.read_text())
        assign=next(n for n in t.body if isinstance(n,ast.Assign) and any(isinstance(x,ast.Name) and x.id=='MODES' for x in n.targets))
        names=ast.literal_eval(assign.value)
        self.assertEqual(set(names),{k for k,v in MODES.items() if v.engine=='M281'})
        self.assertEqual(len(MODES),40)
    def test_exact_snapshot_ignores_extra_files(self):
        with tempfile.TemporaryDirectory() as d:
            p=Path(d);src=p/'src';shutil.copytree(integrity.HERE/'_engine',src,ignore=shutil.ignore_patterns('__pycache__'))
            (src/'rogue.py').write_text('raise AssertionError("should never load")')
            s=integrity.snapshot(p/'out',src)
            self.assertEqual({x.relative_to(s).as_posix() for x in s.rglob('*') if x.is_file()},set(integrity.inventory()))
            target=src/'rf_m281.py';target.write_bytes(target.read_bytes()+b'\n')
            with self.assertRaises(ValueError):integrity.snapshot(p/'bad',src)
    def test_runtime_snapshot_and_interface_fingerprint(self):
        with tempfile.TemporaryDirectory() as d:
            p=Path(d);out=integrity.snapshot(p/'engine',runtime_only=True)
            names={f.relative_to(out).as_posix() for f in out.rglob('*') if f.is_file()}
            self.assertEqual(names,{n for n in integrity.inventory() if integrity.runtime_name(n)})
            self.assertEqual(len(names),42)
            self.assertEqual(len(integrity.inventory()),68)
            fp=integrity.interface_fingerprint()
            worker=integrity.snapshot_interface(p/'wrapper'/'researchforge_math',fp)
            self.assertTrue(worker.is_file());self.assertEqual(integrity.interface_fingerprint(integrity.interface_files(worker.parent)),fp)
            with self.assertRaises(ValueError):integrity.snapshot_interface(p/'bad','0'*64)
            with self.assertRaises(ValueError):integrity.snapshot(p/'bad2',expected={'../../escape.py':'0'*64})
    def test_hash_pinned_installed_hardlinks(self):
        with tempfile.TemporaryDirectory() as d:
            p=Path(d);src=p/'src'
            try:shutil.copytree(integrity.HERE/'_engine',src,copy_function=os.link,ignore=shutil.ignore_patterns('__pycache__'))
            except OSError:self.skipTest('hardlink filesystem unavailable')
            self.assertEqual(integrity.check(src)['files'],68)
            self.assertGreater((src/'rf_m281.py').stat().st_nlink,1)
            # Package reads are permitted only because they are hash pinned;
            # user-supplied file reading keeps the default rejection.
            with self.assertRaises(ValueError):wire.load(src/'rf_m281.py')

    def test_invalid_manifest(self):
        with tempfile.TemporaryDirectory() as d:
            f=Path(d)/'manifest.json';m={'schema':'rf.engine.v1','version':'3.75','files':{}}
            for keys in [('a.py','A.py'),('../evil.py',),('CON.py',),('/root.py',),('a//b.py',),('NUL',),('a/b.py. ',)]:
                m['files']={k:'0'*64 for k in keys};put(f,m)
                with self.subTest(keys=keys),self.assertRaises(ValueError):integrity.inventory(f)
    def test_parent_link_rejected(self):
        with tempfile.TemporaryDirectory() as d:
            p=Path(d);root=p/'engine';root.mkdir();outside=p/'outside';outside.mkdir();(outside/'f.py').write_text('pass')
            try:(root/'nested').symlink_to(outside,target_is_directory=True)
            except OSError:self.skipTest('symlinks unavailable')
            m={'schema':'rf.engine.v1','version':'3.75','files':{'nested/f.py':hashlib.sha256((outside/'f.py').read_bytes()).hexdigest()}}
            mf=put(p/'manifest.json',m)
            with self.assertRaises(ValueError):integrity.snapshot(p/'out',root,mf)

class Reports(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.q=example('crt-false');cls.r=api.run('crt',cls.q)
        assert api.verify(cls.q,cls.r)['verified'] is True
    def test_metadata_mutations(self):
        for k,v in [('schema','other'),('engine','M279'),('package_version','9'),('mode','madeup'),('kind','madeup'),('request_sha256','0'*64),('bank_sha256','0'*64),('engine_manifest_sha256','0'*64),('interface_sha256','0'*64),('scope','all_math'),('verification_method','export'),('status','PROVED'),('result_sha256','0'*64),('resource_caps',['fake'])]:
            r=copy.deepcopy(self.r);r[k]=v
            with self.subTest(k=k):self.assertFalse(api.verify(self.q,r)['verified'])
    def test_result_mutation_after_rehash(self):
        r=copy.deepcopy(self.r);r['result']['witness']['1']=3;r['result_sha256']=wire.digest(r['result'])
        self.assertFalse(api.verify(self.q,r)['verified'])
    def test_wrong_request_and_bank(self):
        q=example('crt-true');self.assertFalse(api.verify(q,self.r)['verified'])
        req=example('divisibility-small');b=api.run('divisibility',req)
        q=example('linear-small');other=api.run('linear',q)
        with self.assertRaises(ValueError):api.run('discover',req,bank=other,kind='divisibility',cap=5)
        altered=copy.deepcopy(b['result']);altered['status']='PARTIAL'
        r=api.run('discover',req,bank=altered,cap=5);self.assertTrue(r['status'].startswith('INVALID'))
        r=api.run('discover',req,bank=b,cap=5);self.assertFalse(api.verify(req,r,bank=altered)['verified'])
    def test_unknown_budget(self):
        q=example('crt-true');r=api.run('crt',q,seconds=.05)
        if r['status'].startswith('UNKNOWN'):self.assertFalse(api.verify(q,r)['verified'])
        else:self.assertTrue(api.verify(q,r)['verified'])
        for args in ({'seconds':0},{'seconds':121},{'seconds':float('nan')},{'cap':True},{'cap':0},{'memory_mib':255},{'memory_mib':4097}):
            with self.subTest(args=args),self.assertRaises(ValueError):api.run('crt',q,**args)
    def test_lean_export_not_proof(self):
        q=example('crt-true');r=api.run('crt',q)
        req=[{**q,'result':r['result']}];out=api.run('lean-crt',req)
        self.assertEqual(out['status'],'GENERATED_LEAN_SOURCE_NOT_CHECKED')
        self.assertEqual(out['scope'],'generated_lean_source_not_kernel_checked')
        verdict=api.verify(req,out);self.assertTrue(verdict['verified']);self.assertEqual(verdict['status'],'SOURCE_GENERATION_REPLAYED_NOT_KERNEL_CHECKED')
    def test_concurrent_isolation(self):
        q=example('crt-true')
        with ThreadPoolExecutor(max_workers=4) as pool:
            rs=list(pool.map(lambda _:api.run('crt',q),range(12)))
        self.assertTrue(all(x['result']==rs[0]['result'] for x in rs))
        self.assertFalse(any(k.startswith('tools_m281') for k in sys.modules))
    def test_worker_ignores_pythonpath(self):
        with tempfile.TemporaryDirectory() as d:
            p=Path(d);(p/'rf_m281.py').write_text('raise AssertionError("shadowed module")')
            (p/'sitecustomize.py').write_text('raise AssertionError("site hook")')
            with patch.dict(os.environ,{'PYTHONPATH':str(p),'PYTHONHOME':str(p)}):
                r=api.run('crt',self.q);self.assertEqual(r['result'],self.r['result'])
    def test_malformed_linear_result_is_rejected(self):
        self.assertEqual(api.result_status('prove',{'result':1}),'UNKNOWN_LITERAL_LINEAR')
        self.assertEqual(api.result_status('prove-batch',{'results':[None]}),'PARTIAL_LITERAL_LINEAR_BATCH')

class CLI(unittest.TestCase):
    def test_demo_and_exclusive_output(self):
        with tempfile.TemporaryDirectory(prefix='prueba ó ') as d:
            p=Path(d)/'new demo.json';r=command('demo','--output',p)
            self.assertEqual(r.returncode,0,r.stderr);self.assertIn(b'm=4, x=2, y=2',r.stdout);b=p.read_bytes()
            self.assertEqual(command('demo','--output',p).returncode,2);self.assertEqual(p.read_bytes(),b)
    def test_compose_and_replay(self):
        with tempfile.TemporaryDirectory(prefix='prueba ó ') as d:
            p=Path(d);q=example('campaign');q['limit']=200;t=put(p/'train.json',q)
            ch={**q,'rows':[[x,y,int(x*y%6==0)] for x in range(5,9) for y in range(-4,5)]};c=put(p/'challenge.json',ch)
            f=api.run('freeze',q);fr=put(p/'frozen.json',f);out=p/'input.json';report=p/'report.json'
            cmd=('compose','--field',f'training={t}','--field',f'challenge={c}','--certificate',f'frozen={fr}','--output',out)
            a=command(*cmd);self.assertEqual(a.returncode,0,a.stderr)
            expected={'training':q,'challenge':ch,'frozen':f['result']};self.assertEqual(wire.load(out),expected)
            r=command('run','audit',out,'--output',report);self.assertEqual(r.returncode,0,r.stderr)
            v=command('verify',out,report);self.assertEqual(v.returncode,0,v.stderr);self.assertTrue(json.loads(v.stdout)['verified'])
            self.assertEqual(command(*cmd).returncode,2)
            bad=copy.deepcopy(f);bad['result_sha256']='0'*64;put(fr,bad)
            dst=p/'bad.json';r=command('compose','--certificate',f'frozen={fr}','--output',dst);self.assertEqual(r.returncode,2);self.assertFalse(dst.exists())
            r=command('compose','--field',f'training={t}','--field',f'training={t}','--output',dst);self.assertEqual(r.returncode,2);self.assertFalse(dst.exists())
    def test_malformed_input(self):
        with tempfile.TemporaryDirectory() as d:
            p=Path(d)/'bad.json';p.write_bytes(b'{"q":1,"q":2}');out=p.with_name('output.json')
            r=command('run','crt',p,'--output',out);self.assertEqual(r.returncode,2);self.assertFalse(out.exists())

if __name__=='__main__':unittest.main()
