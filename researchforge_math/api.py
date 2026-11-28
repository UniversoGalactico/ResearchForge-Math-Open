"""Stable candidate API for invoking a local, immutable ResearchForge engine.

Reports retain the raw engine certificate and its scope. A verified report is
not necessarily a proof: it may certify a counterexample or a bounded census.
"""
from __future__ import annotations
import os, subprocess, sys, tempfile, time
from pathlib import Path
from . import __version__
from .registry import MODES, BANK_KINDS, DIV_ONLY
from .integrity import HERE, snapshot, inventory, interface_fingerprint, snapshot_interface
from .wire import bounded_encode, decode, digest, regular_bytes, validate, MAX_REPORT, MAX_INPUT, exclusive_write

SCHEMA='rf.open.report.v1'
MAX_CAP=100_000_000
REPORT_KEYS={'schema','engine','package_version','mode','kind','cap','request_sha256','bank_sha256','engine_manifest_sha256','interface_sha256','scope','verification_method','status','resource_caps','result','result_sha256'}


def check_options(mode,kind,bank,cap,seconds,memory_mib):
    if type(mode) is not str or mode not in MODES:raise ValueError('unknown mode; use modes')
    if type(kind) is not str or kind not in BANK_KINDS:raise ValueError('unknown bank kind')
    spec=MODES[mode]
    if spec.bank=='required':
        if type(bank) is not dict:raise ValueError('mode requires a bank')
        if (mode in DIV_ONLY and kind!='divisibility') or (mode=='ranked' and kind=='modular'):raise ValueError('mode does not support this bank kind')
    elif bank is not None:raise ValueError('mode does not accept a bank')
    if spec.bank=='none' and kind!='divisibility':raise ValueError('kind is only used by bank-consuming modes')
    if cap is not None and (type(cap) is not int or not 1<=cap<=MAX_CAP):raise ValueError('invalid cap')
    if cap is not None and mode not in {'crt','pipeline','ideal','observe','modular','linear','affine','weighted','concept','discover','minimum-modulus'}:raise ValueError('cap not supported by mode')
    if type(seconds) not in (int,float) or not .05<=seconds<=120:raise ValueError('seconds must be in [.05, 120]')
    if type(memory_mib) is not int or not 256<=memory_mib<=4096:raise ValueError('memory-mib must be in [256, 4096]')
    return spec


def raw_bank(bank,kind):
    # Accept an old raw certificate, or unwrap a prior package report. Actual
    # mathematical validity is checked in the isolated worker against q.
    if type(bank) is dict and bank.get('schema')==SCHEMA:
        if set(bank)!=REPORT_KEYS or bank.get('mode')!=kind or bank.get('result_sha256')!=digest(bank.get('result')) or bank.get('engine_manifest_sha256')!=engine_digest():
            raise ValueError('incompatible bank envelope')
        return bank['result']
    return bank


def engine_digest():return digest(inventory())


def invoke(mode,q,bank,kind,cap,seconds,memory_mib,report=None,*,engine_expected=None,interface_expected=None):
    """One bounded worker process; elapsed wall time includes snapshot overhead."""
    start=time.monotonic()
    # Transport each large JSON document separately. Avoid serializing a second
    # giant aggregate envelope in the caller or parsing it in the worker.
    job={'mode':mode,'kind':kind,'cap':cap,'has_bank':bank is not None,'has_report':report is not None}
    env={k:os.environ[k] for k in ('SYSTEMROOT','WINDIR','TEMP','TMP') if k in os.environ}
    if os.name!='nt':env['LC_ALL']='C.UTF-8'
    with tempfile.TemporaryDirectory(prefix='researchforge_') as tmp:
        p=Path(tmp);jobfile=p/'job.json'
        exclusive_write(jobfile,bounded_encode(job))
        exclusive_write(p/'request.json',bounded_encode(q))
        if bank is not None:exclusive_write(p/'bank.json',bounded_encode(bank,report=True))
        if report is not None:exclusive_write(p/'report.json',bounded_encode(report,report=True))
        src=snapshot(p/'engine',runtime_only=True,expected=engine_expected)
        worker=snapshot_interface(p/'wrapper'/'researchforge_math',interface_expected or interface_fingerprint())
        stdout=p/'stdout';stderr=p/'stderr';remaining=seconds-(time.monotonic()-start)
        if remaining<=0:return {'status':'UNKNOWN_WALL_TIMEOUT'},[]
        with stdout.open('wb') as out, stderr.open('wb') as err:
            try:
                child=subprocess.run([sys.executable,'-I','-S','-B',str(worker),str(src),str(jobfile),str(remaining),str(memory_mib),str(MAX_REPORT)],cwd=tmp,env=env,stdout=out,stderr=err,timeout=remaining,check=False)
            except subprocess.TimeoutExpired:return {'status':'UNKNOWN_WALL_TIMEOUT'},[]
        if child.returncode!=0:return {'status':'UNKNOWN_WORKER_FAILURE'},[]
        try:
            wire=decode(regular_bytes(stdout,MAX_REPORT),report=True)
            if type(wire) is not dict or set(wire)!={'resource_caps','result'} or type(wire['resource_caps']) is not list:raise ValueError('worker envelope')
            if report is not None and type(wire['result']) is not bool and type(wire['result']) is not dict:raise ValueError('verification result')
            if report is None and type(wire['result']) is not dict:raise ValueError('result object')
            return wire['result'],wire['resource_caps']
        except (OSError,ValueError,TypeError,RecursionError,UnicodeError):return {'status':'UNKNOWN_INVALID_WORKER_OUTPUT'},[]


def result_status(mode,result):
    status=result.get('status')
    if type(status) is str:return status
    if result.get('complete') is False:return 'PARTIAL_RECORD_EVIDENCE'
    if mode=='prime':return 'PRIMALITY_CERTIFICATE'
    if mode=='prove':
        inner=result.get('result')
        outcome=inner.get('status') if type(inner) is dict else None
        if result.get('arithmetic_verified') is True and outcome in ('PROVED','REFUTED'):
            return outcome+'_LITERAL_LINEAR'
        return 'UNKNOWN_LITERAL_LINEAR'
    if mode=='prove-batch':
        entries=result.get('results',[])
        if type(entries) is not list or any(type(e) is not dict or e.get('arithmetic_verified') is not True for e in entries):return 'PARTIAL_LITERAL_LINEAR_BATCH'
        return 'COMPLETE_LITERAL_LINEAR_BATCH' if entries else 'EMPTY_LITERAL_LINEAR_BATCH'
    return 'REPORT_AVAILABLE'


def run(mode,request,*,bank=None,kind='divisibility',cap=None,seconds=30,memory_mib=768):
    spec=check_options(mode,kind,bank,cap,seconds,memory_mib)
    bank=raw_bank(bank,kind)
    fs=inventory();iface=interface_fingerprint()
    r,caps=invoke(mode,request,bank,kind,cap,seconds,memory_mib,engine_expected=fs,interface_expected=iface)
    return {'schema':SCHEMA,'engine':spec.engine,'package_version':__version__,'mode':mode,'kind':kind,'cap':cap,
            'request_sha256':digest(request),'bank_sha256':digest(bank) if bank is not None else None,
            'engine_manifest_sha256':digest(fs),'interface_sha256':iface,'scope':spec.scope,'verification_method':spec.verifier,
            'status':result_status(mode,r),'resource_caps':caps,'result':r,'result_sha256':digest(r)}


def check_envelope(request,report,bank,fs,iface):
    if type(report) is not dict or set(report)!=REPORT_KEYS or report['schema']!=SCHEMA:raise ValueError('report schema')
    mode,kind,cap=(report[k] for k in ('mode','kind','cap'))
    spec=MODES.get(mode)
    if spec is None:raise ValueError('report mode')
    if report['engine']!=spec.engine or report['package_version']!=__version__ or report['scope']!=spec.scope or report['verification_method']!=spec.verifier:
        raise ValueError('report metadata mismatch')
    if report['request_sha256']!=digest(request) or report['bank_sha256']!=(digest(bank) if bank is not None else None) or report['engine_manifest_sha256']!=digest(fs) or report['interface_sha256']!=iface:
        raise ValueError('report input, engine or interface mismatch')
    r=report['result']
    if type(r) is not dict or report['result_sha256']!=digest(r) or report['status']!=result_status(mode,r):raise ValueError('report integrity mismatch')
    if type(report['resource_caps']) is not list or any(type(c) is not str or c not in ('RLIMIT_AS','RLIMIT_CPU','RLIMIT_FSIZE','RLIMIT_NOFILE','RLIMIT_CORE') for c in report['resource_caps']):raise ValueError('invalid resource metadata')
    return mode,kind,cap,r


def verify(request,report,*,bank=None,seconds=30,memory_mib=768):
    """Validate envelope then replay the declared engine certificate.

    A true value concerns mathematical evidence in the declared scope, not
    authorship, universal validity of all conjectures, or resource telemetry.
    """
    try:
        validate(request);bounded_encode(report,report=True)
        if type(report) is not dict:raise ValueError('report object')
        mode=report.get('mode');kind=report.get('kind');cap=report.get('cap')
        check_options(mode,kind,bank,cap,seconds,memory_mib)
        bank=raw_bank(bank,kind)
        fs=inventory();iface=interface_fingerprint()
        mode,kind,cap,r=check_envelope(request,report,bank,fs,iface)
        if report['status'].startswith(('UNKNOWN','INVALID','INCOMPLETE','UNSUPPORTED')):
            return {'verified':False,'status':'NO_COMPLETE_CERTIFICATE','scope':report['scope']}
        out,_=invoke(mode,request,bank,kind,cap,seconds,memory_mib,r,engine_expected=fs,interface_expected=iface)
        if out is True:
            status=('SOURCE_GENERATION_REPLAYED_NOT_KERNEL_CHECKED' if report['verification_method']=='export' else
                    'PARTIAL_EVIDENCE_REPLAYED' if report['status'].startswith('PARTIAL') else 'CERTIFICATE_REPLAYED')
        else:status=out.get('status','REJECTED') if type(out) is dict else 'REJECTED'
        return {'verified':out is True,'status':status,'scope':report['scope'],'verification_method':report['verification_method']}
    except (OSError,ValueError,TypeError,KeyError,IndexError,OverflowError,RecursionError,UnicodeError):
        return {'verified':False,'status':'INVALID_OR_MISMATCHED_REPORT'}
