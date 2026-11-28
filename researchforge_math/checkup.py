"""Local, privacy-minimizing diagnostics for first-time users."""
from __future__ import annotations
import argparse,importlib.util,platform,sys
from . import __version__,guide,integrity,tableguide


def status(*,self_test=False):
    r={'python':platform.python_version(),'platform':platform.system(),'supported_python':sys.version_info>=(3,11),
       'engine_version':__version__,'tk_module_available':False,'tk_display_tested':False,'network_required':False,
       'publication':'NOT_DETERMINED_BY_LOCAL_DIAGNOSTIC','posix_resource_limits_expected':platform.system()!='Windows',
       'hard_address_space_limit_expected':platform.system()=='Linux'}
    try:r['tk_module_available']=importlib.util.find_spec('tkinter') is not None
    except (ImportError,ValueError):pass
    try:r['engine']=integrity.check();r['interface_sha256']=integrity.interface_fingerprint();r['integrity_ok']=True
    except (OSError,ValueError,TypeError):r['integrity_ok']=False
    if self_test and r['integrity_ok'] and r['supported_python']:
        try:
            s,v=guide.run_claim(guide.PRESETS[0][1]);q=s['report']['result']['queries'][0];r['divisibility_demo_passed']=v['verified'] is True and q['status']=='MINIMUM_COUNTEREXAMPLE_MODULUS' and q['witness']['modulus']==4
        except (OSError,ValueError,TypeError,KeyError,IndexError):r['divisibility_demo_passed']=False
        try:
            s,v=tableguide.run_table(tableguide.demo_data(),limit=100);r['table_demo_passed']=v['verified'] is True and s['report']['result']['summary']['universal_proofs']==0
        except (OSError,ValueError,TypeError,KeyError,IndexError):r['table_demo_passed']=False
    return r


def describe(r,lang):
    tr=lambda es,en:guide.msg(lang,es,en)
    lines=[tr('Diagnóstico de ResearchForge','ResearchForge diagnostics'),f'Python {r["python"]} · {r["platform"]}',tr('Python compatible: ','Supported Python: ')+str(r['supported_python']),tr('Integridad del motor: ','Engine integrity: ')+(tr('correcta','OK') if r['integrity_ok'] else tr('FALLO. Extraé una copia limpia del paquete.','FAILED. Extract a clean copy of the package.'))]
    if r['tk_module_available']:lines.append(tr('Tk disponible (no se ha comprobado la pantalla).','Tk available (display not tested).'))
    else:lines.append(tr('Tk no disponible. Usá el asistente de terminal: python -m researchforge_math guide','Tk unavailable. Use the terminal guide: python -m researchforge_math guide'))
    if r['platform']=='Windows':lines.append(tr('Los límites POSIX de memoria/CPU no se aplican en Windows; el tiempo de pared sigue acotado.','POSIX memory/CPU limits are not applied on Windows; wall-clock limits still apply.'))
    if r['platform']=='Darwin':lines.append(tr('macOS: el límite duro de memoria virtual no se aplica; siguen los límites de tiempo y salida.','macOS: the hard virtual-memory limit is not applied; time and output limits remain.'))
    for k,es,en in [('divisibility_demo_passed','Ejemplo aritmético','Arithmetic demo'),('table_demo_passed','Ejemplo CSV','CSV demo')]:
        if k in r:lines.append(tr(es,en)+': '+(tr('correcto','PASS') if r[k] else tr('falló','FAILED')))
    lines.append(tr('No se necesita Internet ni una cuenta de IA. Versión candidata; revisá el alcance matemático.','No internet or AI account needed. Release candidate; inspect mathematical scope.'))
    return '\n'.join(lines)


def main(argv=None):
    p=argparse.ArgumentParser(prog='researchforge-math checkup');p.add_argument('--lang',choices=['es','en'],default='es');p.add_argument('--self-test',action='store_true');p.add_argument('--json',action='store_true');a=p.parse_args(argv);r=status(self_test=a.self_test)
    if a.json:
        import json;print(json.dumps(r,ensure_ascii=False,indent=2))
    else:print(describe(r,a.lang))
    return 0 if r['integrity_ok'] and r['supported_python'] and all(r.get(k,True) for k in ('divisibility_demo_passed','table_demo_passed')) else 2
