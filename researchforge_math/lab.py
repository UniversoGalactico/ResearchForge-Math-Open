"""Reproducible, self-contained example workflows for every original operation.
Examples prepare prerequisites explicitly. No user code, automatic downloads,
or general-purpose interpretation of mathematical prose.
"""
from __future__ import annotations
import argparse,json,sys
from pathlib import Path
from . import api,wire,guide
from .registry import MODES,BANK_KINDS
from .cli import bundled_example

SCHEMA='rf.lab.session.v1'
MAX_SESSION=16*1024*1024
DIRECT={
 'crt':'crt-false','valuation':'valuation','sharp':'sharp','observe':'observe',
 'threshold':'threshold','alternation':'alternation','divisibility':'divisibility-small',
 'modular':'modular','linear':'linear-small','affine':'affine-small','weighted':'weighted-small',
 'ideal':'ideal','pipeline':'demo','prime':'prime','rooted-factor':'rooted-factor',
 'rooted-hunt':'rooted-hunt','rooted-bank':'rooted-bank','hybrid':'hybrid_large',
 'hybrid-padic':'hybrid_padic','asymptotic':'asymptotic','campaign':'campaign',
 'box':'box','gtc-dataset':'gtc-dataset','freeze':'campaign',
}
BANK_MODES={'minimum-modulus','gaps','basis','discover','concept','decide','ranked','smallest-counterexample','lean-bank'}
SPECIAL={'lean-crt','lean-ideal','refine','prove','prove-batch','audit','periodic'}
if set(DIRECT)|BANK_MODES|SPECIAL!=set(MODES):raise RuntimeError('recipe registry incomplete')
SPANISH={
 'crt':'Congruencias exactas (CRT)','valuation':'Implicación de divisibilidad','sharp':'Exponente óptimo','observe':'Refutación por observables',
 'threshold':'Límite de separadores polinómicos','alternation':'Alternancia y grado mínimo','divisibility':'Banco de monomios','modular':'Banco de congruencias fijas',
 'linear':'Banco de formas lineales','affine':'Banco de formas afines','weighted':'Banco de formas afines ponderadas','ideal':'Identidades polinómicas',
 'pipeline':'Campaña exacta completa','prime':'Certificado de primalidad','rooted-factor':'Árboles: factorización con raíz cero','rooted-hunt':'Árboles: búsqueda de colisiones',
 'rooted-bank':'Árboles: banco de residuos fijo','hybrid':'Árboles: obstrucción híbrida','hybrid-padic':'Árboles: obstrucción p-ádica','asymptotic':'Estabilidad en rayos afines',
 'minimum-modulus':'Módulos mínimos','gaps':'Fallos local-global','basis':'Base lógica','discover':'Descubrir implicaciones','concept':'Sintetizar conceptos','decide':'Decidir fórmula booleana',
 'ranked':'Ordenar refutaciones','smallest-counterexample':'Menor módulo de refutación','lean-bank':'Exportar banco a Lean','lean-crt':'Exportar congruencias a Lean','lean-ideal':'Exportar identidad a Lean',
 'campaign':'Conjeturas sobre datos','box':'Enumerar dominio finito','refine':'Refinar conjeturas','prove':'Certificar implicación lineal','prove-batch':'Certificar lote lineal',
 'gtc-dataset':'Árboles: generar registros restringidos','freeze':'Congelar hipótesis','audit':'Contrastar muestra disjunta','periodic':'Certificar secuentes modulares',
}

class PrerequisiteError(ValueError):
    def __init__(self,mode,status):self.mode=mode;self.status=status;super().__init__(f'{mode}: {status}')

def prepare(mode,*,seconds=40,progress=None):
    if mode not in MODES:raise ValueError('unknown recipe')
    notify=progress or (lambda *x:None)
    bank=None;cap=None
    def stage(m,q,**kwargs):
        notify('prepare',m);r=api.run(m,q,seconds=seconds,**kwargs);v=api.verify(q,r,seconds=seconds,bank=kwargs.get('bank'))
        if v.get('verified') is not True or r['status'].startswith(('PARTIAL','UNKNOWN','INVALID','INCOMPLETE','UNSUPPORTED')):raise PrerequisiteError(m,r['status'])
        return r
    if mode in DIRECT:
        q=bundled_example(DIRECT[mode])
        if mode=='freeze':q['limit']=500
    elif mode in BANK_MODES:
        b=bundled_example('divisibility-small');bank=stage('divisibility',b)
        if mode in ('concept','decide'):q=bundled_example(mode)
        elif mode in ('ranked','smallest-counterexample'):
            m=stage('minimum-modulus',b,bank=bank)['result'];q={'request':b,'minimum_report':m}
            if mode=='ranked':q['top']=10
            else:q['formula']=bundled_example('decide')['formula']
        else:q=b
        if mode=='discover':cap=15
    elif mode=='lean-crt':
        q=bundled_example('crt-true');r=stage('crt',q);q=[{**q,'result':r['result']}]
    elif mode=='lean-ideal':
        q=bundled_example('ideal');r=stage('ideal',q);q=[{'request':q,'report':r['result']}]
    elif mode in ('refine','prove','prove-batch'):
        b={'features':['x','y','ok'],'target':'ok','rows':[[x,y,int(x+y>=0)] for x in range(-4,5) for y in range(-4,5)],'limit':2000};r=stage('campaign',b)['result']
        if mode=='refine':q={'request':b,'base':r,'max_parents':20,'max_new':100,'per_parent':5}
        else:
            q={'request':b,'campaign':r,'domain':[],'target':[1,1,0]}
            if mode=='prove-batch':q['limit']=3
            else:
                i=next((i for i,l in enumerate(r['laws']) if l['target']==1 and len(l['guards'])==1 and r['atoms'][l['guards'][0]]==['ge',[[0,1],[1,1]],1,0]),None)
                if i is None:raise PrerequisiteError('campaign','NO_EXPECTED_LITERAL_EXAMPLE')
                q['law']=i
    else:
        t=bundled_example('campaign');t['limit']=500;ch={**t,'rows':[[x,y,int(x*y%6==0)] for x in range(5,9) for y in range(-4,5)]};f=stage('freeze',t)['result'];q={'training':t,'challenge':ch,'frozen':f}
        if mode=='periodic':
            a=stage('audit',q)['result'];q={**q,'audit':a,'target':[['prod',0,1],'mod',6,0],'limit':20}
    return q,bank,cap

def run_request(mode,q,*,bank=None,kind='divisibility',cap=None,seconds=40,progress=None):
    notify=progress or (lambda *x:None);notify('run',mode);r=api.run(mode,q,bank=bank,kind=kind,cap=cap,seconds=seconds);notify('verify',mode);v=api.verify(q,r,bank=bank,seconds=seconds)
    return {'schema':SCHEMA,'request':q,'bank':bank,'report':r},v

def run_recipe(mode,*,seconds=40,progress=None):
    q,b,c=prepare(mode,seconds=seconds,progress=progress);return run_request(mode,q,bank=b,cap=c,seconds=seconds,progress=progress)

def replay(s,*,seconds=40):
    try:
        if type(s) is not dict or set(s)!={'schema','request','bank','report'} or s['schema']!=SCHEMA:return {'verified':False,'status':'INVALID_SESSION'}
        return api.verify(s['request'],s['report'],bank=s['bank'],seconds=seconds)
    except (ValueError,TypeError,KeyError,IndexError,AttributeError):return {'verified':False,'status':'INVALID_SESSION'}

def save(path,s):
    b=wire.bounded_encode(s,report=True)
    if len(b)>MAX_SESSION:raise ValueError('lab session size; use advanced CLI for large reports')
    wire.exclusive_write(path,b+b'\n')

def load(path):return wire.decode(wire.regular_bytes(path,MAX_SESSION+1),report=True)

EXPORT_RECORDS={'gtc-dataset','campaign','observe','freeze','box','audit'}

def records(session,part='training'):
    """Return declared records only; caller must have successfully replayed session."""
    mode=session['report']['mode'];q=session['request'];r=session['report']['result']
    if mode not in EXPORT_RECORDS:raise ValueError('no exportable records')
    if mode=='gtc-dataset':source=r
    elif mode=='box':source={**r['campaign'],'target':'target'}
    elif mode=='audit':
        if part not in ('training','challenge'):raise ValueError('audit records part')
        source=q[part]
    else:source=q
    if not {'features','target','rows'}<=source.keys():raise ValueError('no declared record schema')
    return {k:source[k] for k in ('features','target','rows')}

def export_records(session,path,part='training'):
    from . import tableguide
    if replay(session)['verified'] is not True:raise ValueError('session must verify before export')
    q=records(session,part);data=tableguide.csv_bytes(q)
    # Spreadsheet formula injection: data are exact integers; names may otherwise
    # be arbitrary in advanced JSON. Refuse unsafe names instead of rewriting.
    if any(not tableguide.valid_name(n) for n in q['features']):raise ValueError('unsafe CSV column name')
    if any(type(r) is not list or len(r)!=len(q['features']) or any(type(x) is not int for x in r) for r in q['rows']):raise ValueError('noninteger records')
    wire.exclusive_write(path,data)
    return {'records':len(q['rows']),'target':q['target']}

def load_bank(path,kind):
    b=load(path)
    if type(b) is dict and b.get('schema')==SCHEMA:
        if b.get('report',{}).get('mode')!=kind or replay(b).get('verified') is not True:raise ValueError('bank session incompatible or not verified')
        return b['report']
    return b

def readable_details(mode,r,q,lang):
    tr=lambda es,en:guide.msg(lang,es,en)
    status=r.get('status','');lines=[]
    def num(es,en,n):lines.append(tr(es,en)+': '+str(n))
    if mode=='prime':num('Primo certificado','Certified prime',r['root']);num('Nodos del certificado','Certificate nodes',len(r['nodes']))
    elif mode=='rooted-factor':
        num('Módulo a+b+2','Modulus a+b+2',r['m']);num('Divisores comprobados','Divisors checked',r.get('divisor_count','—'))
        lines.append(tr('Existe un etiquetado con raíz cero.','A root-zero labeling exists.') if status=='ROOT_ZERO_EXISTS' else tr('No existe un etiquetado con raíz cero en esta familia.','No root-zero labeling exists in this family.'))
    elif mode in ('rooted-hunt','rooted-bank','hybrid','hybrid-padic') and 'good' in r and 'bad' in r:
        num('Ramas que admiten raíz cero','Branches admitting root-zero',r['good']);num('Ramas que no la admiten','Branches not admitting root-zero',r['bad']);lines.append(tr('Observables declarados coincidentes, respuesta diferente: el vocabulario no basta.','Declared observables coincide, outcomes differ: the vocabulary is insufficient.'))
    elif mode=='gtc-dataset':num('Registros generados','Generated records',len(r['rows']));num('Objetivo','Target',r['target'])
    elif mode=='sharp' and status=='SHARP':num('Exponente entero óptimo garantizado','Optimal guaranteed integer exponent',r['integer_exponent']);num('Cota racional exacta','Exact rational bound','/'.join(map(str,r['optimal_rational'])))
    elif mode=='valuation':
        if status=='PROVED_ALL_MODULI':lines.append(tr('La implicación vale para todos los módulos enteros m ≥ 2.','The implication holds for every integer modulus m ≥ 2.'))
        elif status=='PROVED_VACUOUS_DIVISIBILITY':lines.append(tr('La premisa es imposible; la verdad es vacua.','The premise is impossible; truth is vacuous.'))
        elif status=='REFUTED_UNIVERSAL_DIVISIBILITY':num('Valuaciones testigo (variables y módulo)','Witness valuations (variables and modulus)',r['valuation'])
    elif mode in ('divisibility','modular','linear','affine','weighted'):
        num('Patrones realizables certificados','Certified realizable patterns',len(r.get('global_patterns',r.get('patterns',[]))))
        lines.append(tr('Se clasifican patrones de los predicados, no una conjetura única.','Classifies predicate patterns, not a single conjecture.'))
    elif mode=='observe':num('Subconjuntos refutados por colisión','Subsets refuted by collision',str(r['refuted_feature_subsets'])+'/'+str(r['total_feature_subsets']));lines.append(tr('La ausencia de colisión no demuestra suficiencia universal.','Absence of a collision does not prove universal sufficiency.'))
    elif mode=='alternation':num('Grado mínimo necesario (cota inferior)','Necessary degree (lower bound)',r['minimum_degree'])
    elif mode=='threshold':
        if status=='REFUTED_POLYNOMIAL_THRESHOLD_CLASS':lines.append(tr('No existe separador de signos polinómico del grado indicado en los registros declarados.','No polynomial sign separator of the stated degree exists on the declared records.'))
    elif mode=='asymptotic':
        num('Período de la progresión','Progression period',r.get('period','—'));num('Residuo','Residue',r.get('residue','—'));num('Umbral certificado','Certified threshold',r.get('threshold','—'))
    elif mode=='concept':
        if status=='REFUTED_OBSERVABLE_VOCABULARY':num('Patrones incompatibles con el vocabulario','Patterns refuting the vocabulary',r['patterns']);lines.append(tr('Ninguna función de los observables seleccionados recupera ese objetivo en el banco declarado.','No function of the selected observables recovers that target in the declared bank.'))
        elif status in ('OPTIMAL_DNF','EXACT_DNF_NONOPTIMAL'):num('Literales de la fórmula sintetizada','Literals in synthesized formula',r['literal_count'])
    elif mode=='basis':num('Cláusulas primas','Prime clauses',len(r['prime_clauses']));num('Cláusulas en la base irredundante','Clauses in irredundant basis',len(r['irredundant_basis']))
    elif mode=='minimum-modulus':num('Patrones con módulo mínimo certificado','Patterns with certified smallest modulus',len(r.get('minima',[])))
    elif mode=='discover':num('Candidatas clasificadas','Classified candidates',r['candidate_count']);num('No vacuas mínimas','Minimal nonvacuous',r['minimal_count'])
    elif mode=='ranked':num('Refutadas','Refuted',r['refuted']);num('Irredundantes por umbral','Threshold-irredundant',r['threshold_irredundant_count'])
    elif mode=='box':
        c=r.get('campaign',{}).get('summary',{});num('Registros del dominio finito','Finite-domain records',c.get('unique_rows','—'));num('Candidatas','Candidates',c.get('generated','—'))
    elif mode=='periodic':num('Secuentes elegibles','Eligible sequents',r['eligible']);num('Secuentes analizados','Analyzed sequents',len(r['results']))
    elif mode=='prove':num('Estado del secuente literal','Literal sequent status',r['result']['status']);num('Verificación aritmética','Arithmetic verification',r['arithmetic_verified']);lines.append(tr('La reproducción aritmética no es una comprobación en Lean.','Arithmetic replay is not a Lean kernel check.'))
    elif mode=='prove-batch':num('Elegibles','Eligible',r['eligible']);num('Intentadas','Attempted',r['attempted'])
    elif mode=='ideal' and status=='PROVED_POLYNOMIAL_DIVISIBILITY':lines.append(tr('La identidad certifica la divisibilidad polinómica literal declarada.','The identity certifies the declared literal polynomial divisibility.'))
    elif mode=='smallest-counterexample' and 'witness' in r:num('Módulo mínimo certificado','Certified minimum modulus',r['witness']['modulus'])
    elif mode.startswith('lean-'):lines.append(tr('Guardá la sesión y exportá la fuente desde la CLI si necesitás comprobarla con Lean instalado.','Save the session and export the source using the CLI if you need to check it with an installed Lean kernel.'))
    return lines

def summary(s,v,lang='es'):
    tr=lambda es,en:guide.msg(lang,es,en)
    if v.get('verified') is not True:return tr('NO VERIFICADO. No se puede afirmar que la consulta haya sido demostrada o refutada.','NOT VERIFIED. No claim of proof or refutation can be made.')
    r=s['report'];result=r['result'];mode=r['mode'];scope=r['scope'];status=r['status']
    lines=[SPANISH[mode] if lang=='es' else MODES[mode].description,tr('Operación: ','Operation: ')+mode,tr('Estado del motor: ','Engine status: ')+status,tr('Ámbito: ','Scope: ')+scope]
    scope_es={
      'finite_records':'Solo evidencia en registros declarados; no es una demostración universal.',
      'finite_integer_box':'Solo dominio entero finito declarado.',
      'literal_arithmetic':'Aritmética literal en el lenguaje de la solicitud, no un problema arbitrario.',
      'literal_certified_bank':'Banco literal certificado; las hipótesis se clasifican individualmente.',
      'literal_linear_sequent':'Secuente lineal literal; no se valida automáticamente su interpretación.',
      'literal_modular_sequents':'Secuentes modulares literales; cada resultado tiene su propio estado.',
      'literal_affine_rays':'Estabilidad literal en rayos afines.',
      'restricted_root_zero_double_stars_not_GTC':'Caso restringido de raíz cero; NO demuestra ni refuta la conjetura de los árboles graciosos.',
      'generated_lean_source_not_kernel_checked':'Fuente Lean generada y reproducida; NO comprobada por el núcleo de Lean.',
    }
    if lang=='es':lines.append(scope_es.get(scope,'Consultar el ámbito exacto del informe.'))
    if r['verification_method']=='export':lines.append(tr('FUENTE REPRODUCIDA; NO ES VERIFICACIÓN EN LEAN.','SOURCE REPLAYED; NOT A LEAN KERNEL CHECK.'))
    elif status.startswith('PARTIAL'):lines.append(tr('EVIDENCIA PARCIAL REPRODUCIDA; quedan casos abiertos.','PARTIAL EVIDENCE REPLAYED; unresolved cases remain.'))
    else:lines.append(tr('CERTIFICADO REPRODUCIDO. Este estado no significa que todas las hipótesis sean verdaderas.','CERTIFICATE REPLAYED. This does not mean all hypotheses are true.'))
    if scope=='restricted_root_zero_double_stars_not_GTC' and lang=='en':lines.append('Restricted root-zero problem; NOT a proof or refutation of GTC.')
    if scope in ('finite_records','finite_integer_box') and lang=='en':lines.append('Finite declared data/domain only, not universal proof.')
    details=readable_details(mode,result,s['request'],lang)
    if details:lines+=['',*details]
    if type(result.get('summary')) is dict:lines+=['',tr('Resumen del motor:','Engine summary:'),json.dumps(result['summary'],ensure_ascii=False,indent=2)[:10000]]
    if type(result.get('counts')) is dict:lines+=['',tr('Clasificación:','Classification:'),json.dumps(result['counts'],ensure_ascii=False,indent=2)[:10000]]
    if type(result.get('minimum_modulus')) is int:lines.append(tr('Módulo mínimo: ','Minimum modulus: ')+str(result['minimum_modulus']))
    if result.get('witness') is not None:lines+=['',tr('Testigo del informe:','Report witness:'),json.dumps(result['witness'],ensure_ascii=False)[:2000]]
    return '\n'.join(lines)

def main(argv=None):
    from . import forms
    p=argparse.ArgumentParser(prog='researchforge-math lab',description='Reproducible recipes for all 40 original operations');g=p.add_mutually_exclusive_group(required=True);g.add_argument('--list',action='store_true');g.add_argument('--recipe',choices=sorted(MODES));g.add_argument('--replay',type=Path);g.add_argument('--configure',choices=sorted(forms.SCHEMAS));p.add_argument('--field',action='append',default=[],metavar='NAME=VALUE',help='override a form value; semicolons separate matrix rows');p.add_argument('--save',type=Path);p.add_argument('--export-csv',type=Path);p.add_argument('--part',choices=['training','challenge'],default='training');p.add_argument('--lang',choices=['es','en'],default='es');p.add_argument('--seconds',type=float,default=40);a=p.parse_args(argv)
    try:
        for path in (a.save,a.export_csv):
            if path is not None and (path.exists() or path.is_symlink()):raise FileExistsError(path)
        if a.save is not None and a.export_csv is not None and a.save.resolve()==a.export_csv.resolve():raise ValueError('distinct session and CSV paths required')
        if a.field and not a.configure:raise ValueError('field overrides require configure')
        if a.list:
            for m in sorted(MODES):print(f'{m:24} '+(SPANISH[m] if a.lang=='es' else MODES[m].description)+(' [formulario / form]' if m in forms.SCHEMAS else ''))
            return 0
        if a.replay:
            if a.save:raise ValueError('replay does not accept save')
            s=load(a.replay);v=replay(s,seconds=a.seconds)
        elif a.configure:
            entries=forms.defaults(a.configure);spec=forms.SCHEMAS[a.configure][1];known={f.key:f for f in spec}
            if a.field:
                seen=set()
                for field in a.field:
                    name,sep,value=field.partition('=')
                    if not sep or name not in known or name in seen:raise ValueError('invalid form field override')
                    seen.add(name);entries[name]=value.replace(';','\n') if known[name].kind=='matrix' else value
            else:
                print(guide.msg(a.lang,*forms.NOTES[a.configure]));print(guide.msg(a.lang,'Enter conserva el valor. Comas entre números; punto y coma entre filas.','Enter keeps the default. Commas between numbers; semicolons between rows.'))
                for f in spec:
                    default=entries[f.key].replace('\n','; ');reply=input(guide.msg(a.lang,f.es,f.en)+f' [{default}]: ').strip()
                    if reply:entries[f.key]=reply.replace(';','\n') if f.kind=='matrix' else reply
            q=forms.parse(a.configure,entries);s,v=run_request(a.configure,q,seconds=a.seconds,progress=lambda stage,mode:print(f'[{stage}] {mode}',file=sys.stderr,flush=True))
        else:s,v=run_recipe(a.recipe,seconds=a.seconds,progress=lambda stage,mode:print(f'[{stage}] {mode}',file=sys.stderr,flush=True))
        print(summary(s,v,a.lang))
        if v.get('verified') is not True:return 3
        if a.export_csv:
            info=export_records(s,a.export_csv,a.part);print(guide.msg(a.lang,'CSV guardado: ','CSV saved: ')+str(info['records'])+guide.msg(a.lang,' registros; objetivo ',' records; target ')+info['target'])
        if a.save:save(a.save,s)
        return 0
    except forms.FormError as e:print(e.text(a.lang),file=sys.stderr);return 2
    except PrerequisiteError as e:print(guide.msg(a.lang,'Paso previo no completado: ','Incomplete prerequisite: ')+str(e),file=sys.stderr);return 3
    except (OSError,ValueError,TypeError,KeyError,IndexError,OverflowError,RecursionError,EOFError,KeyboardInterrupt) as e:print(guide.error_text(e,a.lang),file=sys.stderr);return 2
