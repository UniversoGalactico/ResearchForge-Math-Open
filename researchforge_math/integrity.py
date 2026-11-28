"""Read and snapshot the exact engine inventory, independently of legal approval.
A matching hash proves identity relative to a trusted manifest, not authenticity.
"""
from __future__ import annotations
import hashlib
from pathlib import Path, PurePosixPath
import re
from .wire import regular_bytes, decode, digest, exclusive_write

HERE = Path(__file__).parent
MAX_FILE = 4 * 1024 * 1024
MAX_TOTAL = 8 * 1024 * 1024
HASH = re.compile(r'[0-9a-f]{64}\Z')
SEGMENT = re.compile(r'[A-Za-z0-9_][A-Za-z0-9_.-]*\Z')
RESERVED = {'CON','PRN','AUX','NUL',*(f'COM{i}' for i in range(1,10)),*(f'LPT{i}' for i in range(1,10))}

def valid_path(name):
    return type(name) is str and len(name)<=240 and all(SEGMENT.fullmatch(p) and not p.endswith('.') and p.split('.')[0].upper() not in RESERVED for p in name.split('/'))

def inventory(manifest=None):
    m=decode(regular_bytes(manifest or HERE/'engine_manifest.json',MAX_FILE,require_single_link=False))
    if type(m) is not dict or set(m)!={'schema','version','files'} or m['schema']!='rf.engine.v1' or m['version']!='3.75':
        raise ValueError('engine manifest schema')
    return validate_inventory(m['files'])

def validate_inventory(fs):
    if type(fs) is not dict or not 1<=len(fs)<=256 or len({n.casefold() for n in fs})!=len(fs):
        raise ValueError('engine manifest file count')
    for n,h in fs.items():
        if not valid_path(n) or type(h) is not str or not HASH.fullmatch(h):
            raise ValueError('invalid engine manifest entry')
    return fs

def checked_files(root=None,manifest=None,*,expected=None):
    root=Path(root or HERE/'_engine')
    if root.is_symlink() or not root.is_dir():
        raise ValueError('unsafe engine directory')
    fs=inventory(manifest) if expected is None else validate_inventory(expected)
    total=0
    # Only listed files can enter the snapshot. Reject links in parent paths.
    for n,h in sorted(fs.items()):
        pp=PurePosixPath(n)
        for parent in pp.parents:
            p=root/parent
            if p.is_symlink() or not p.is_dir():
                raise ValueError('unsafe engine path')
        b=regular_bytes(root/n,MAX_FILE,require_single_link=False)
        total+=len(b)
        if total>MAX_TOTAL or hashlib.sha256(b).hexdigest()!=h:
            raise ValueError('engine hash mismatch: '+n)
        yield n,b

def runtime_name(name):
    # The bundled test fixtures, historical documentation and Lean sources are
    # retained, but the worker needs only the legacy Python modules.
    return name.endswith('.py') and (name.startswith('tools_m') or name.startswith('rf_m'))

def snapshot(destination, root=None, manifest=None, *, runtime_only=False, expected=None):
    destination=Path(destination)
    destination.mkdir(mode=0o700,exist_ok=False)
    for n,b in checked_files(root,manifest,expected=expected):
        if runtime_only and not runtime_name(n):continue
        p=destination/n
        p.parent.mkdir(parents=True,exist_ok=True)
        exclusive_write(p,b)
    return destination

def check(root=None, manifest=None):
    n=total=0
    for _,b in checked_files(root,manifest):
        n+=1;total+=len(b)
    return {'files':n,'bytes':total,'status':'MATCHES_LOCAL_MANIFEST'}

# Bind the mathematical interface implementation as well as the engine bytes.
# These files are copied together so the worker cannot load a different adapter.
INTERFACE_FILES=('__init__.py','_worker.py','adapter.py','api.py','integrity.py','registry.py','wire.py')

def interface_files(root=None):
    root=Path(root or HERE)
    if root.is_symlink() or not root.is_dir():raise ValueError('unsafe interface directory')
    return {n:regular_bytes(root/n,MAX_FILE,require_single_link=False) for n in INTERFACE_FILES}

def interface_fingerprint(files=None):
    if files is None:files=interface_files()
    return digest({n:hashlib.sha256(files[n]).hexdigest() for n in INTERFACE_FILES})

def snapshot_interface(destination, expected):
    files=interface_files()
    if interface_fingerprint(files)!=expected:raise ValueError('interface changed during invocation')
    destination=Path(destination);destination.mkdir(parents=True,exist_ok=False)
    for n,b in files.items():exclusive_write(destination/n,b)
    return destination/'_worker.py'
