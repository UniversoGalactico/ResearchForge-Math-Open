"""Strict and bounded local JSON/file transport; no third-party dependencies."""
from __future__ import annotations
import hashlib
import json
import math
import os
from pathlib import Path
import stat

MAX_INPUT = 96 * 1024 * 1024
MAX_REPORT = 128 * 1024 * 1024
MAX_NODES = 16_000_000
MAX_DEPTH = 64
MAX_DIGITS = 3800  # some certified minimum moduli use up to 12000 bits

def unique(pairs):
    out = {}
    for k, v in pairs:
        if k in out:
            raise ValueError('duplicate JSON key')
        out[k] = v
    return out

def exact_int(s):
    if len(s.lstrip('-')) > MAX_DIGITS:
        raise ValueError('integer digit limit')
    return int(s)

def float_token(s):
    if len(s) > 64:
        raise ValueError('float token limit')
    v = float(s)
    if not math.isfinite(v):
        raise ValueError('nonfinite number')
    return v

def no_constant(_):
    raise ValueError('nonfinite JSON constant')

def validate(v, *, report=False, internal=False):
    # Check in-memory callers too, without a preliminary serialization of unbounded objects.
    # Iterator frames keep auxiliary storage proportional to nesting depth,
    # rather than allocating a second list for a million-element JSON array.
    stack = [iter((v,))]
    n = 0
    while stack:
        try:obj=next(stack[-1])
        except StopIteration:
            stack.pop();continue
        depth=len(stack)-1
        n += 1
        if n > MAX_NODES or depth > MAX_DEPTH:
            raise ValueError('JSON structure budget')
        typ = type(obj)
        if typ is dict:
            if len(obj) > MAX_NODES:
                raise ValueError('JSON object budget')
            seen_keys=set()
            for k in obj:
                # The historical engines use integer-keyed histogram maps. Only
                # internal results may use them; JSON serializes these as strings.
                if type(k) is int and internal and k.bit_length()<=840:
                    k=str(k)
                if type(k) is not str or len(k)>256 or k in seen_keys:
                    raise ValueError('JSON object key budget or collision')
                seen_keys.add(k);k.encode('utf-8',errors='strict')
            stack.append(iter(obj.values()))
        elif typ is list or (internal and typ is tuple):
            if len(obj) > MAX_NODES:
                raise ValueError('JSON array budget')
            stack.append(iter(obj))
        elif typ is str:
            if len(obj) > 16*1024*1024:
                raise ValueError('JSON string budget')
            obj.encode('utf-8', errors='strict')
        elif typ is int:
            if obj.bit_length() > 12600:
                raise ValueError('integer bit budget')
        elif typ is float:
            if not report or not math.isfinite(obj):
                raise ValueError('noninteger or nonfinite number')
        elif typ not in (bool, type(None)):
            raise ValueError('not a JSON value')
    return v

def encode(v):
    # Do not sort dictionary keys: M279 box variables and derived features are ordered.
    return json.dumps(v,ensure_ascii=False,allow_nan=False,separators=(',',':')).encode('utf-8')

def decode(b, *, report=False):
    if type(b) is not bytes or len(b) > (MAX_REPORT if report else MAX_INPUT):
        raise ValueError('JSON byte limit')
    def parse_float(s):
        if not report: raise ValueError('exact requests require integer JSON numbers')
        return float_token(s)
    v=json.loads(b.decode('utf-8',errors='strict'),object_pairs_hook=unique,parse_int=exact_int,parse_float=parse_float,parse_constant=no_constant)
    return validate(v,report=report)

def bounded_encode(v, *, report=False, internal=False):
    validate(v,report=report,internal=internal)
    b=encode(v)
    if len(b) > (MAX_REPORT if report else MAX_INPUT):
        raise ValueError('JSON byte limit')
    return b

def digest(v):
    return hashlib.sha256(encode(v)).hexdigest()

def regular_bytes(path, cap, *, require_single_link=True):
    path=Path(path)
    st=path.lstat()
    if not stat.S_ISREG(st.st_mode) or (require_single_link and st.st_nlink!=1) or st.st_size>cap:
        raise ValueError('expected bounded regular single-link file')
    fd=os.open(path,os.O_RDONLY|getattr(os,'O_NOFOLLOW',0)|getattr(os,'O_BINARY',0)|getattr(os,'O_NONBLOCK',0))
    with os.fdopen(fd,'rb') as f:
        s=os.fstat(f.fileno())
        if not stat.S_ISREG(s.st_mode) or (require_single_link and s.st_nlink!=1) or (s.st_dev,s.st_ino)!=(st.st_dev,st.st_ino):
            raise ValueError('unsafe or changed file')
        b=f.read(cap+1)
        if len(b)>cap or len(b)!=s.st_size:
            raise ValueError('oversize or changing file')
        return b

def load(path, *, report=False):
    return decode(regular_bytes(path,MAX_REPORT if report else MAX_INPUT),report=report)

def exclusive_write(path,b):
    fd=os.open(path,os.O_WRONLY|os.O_CREAT|os.O_EXCL|getattr(os,'O_BINARY',0)|getattr(os,'O_NOFOLLOW',0),0o600)
    with os.fdopen(fd,'wb') as f:
        f.write(b)
