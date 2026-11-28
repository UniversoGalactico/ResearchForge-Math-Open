"""Beginner CSV exploration, explicitly finite-record only (M279)."""
from __future__ import annotations
import argparse,csv,io,re,sys,unicodedata
from pathlib import Path
from . import api,wire,guide
SCHEMA='rf.table.session.v1'
MAX_CSV=512*1024
MAX_SESSION=8*1024*1024
def valid_name(s):return 1<=len(s)<=40 and s.isidentifier() and all(c.isalnum() or c=='_' for c in s)
INTEGER=re.compile(r'[+-]?[0-9]{1,18}\Z')

class TableError(ValueError):
    def __init__(self,es,en):self.es=es;self.en=en;super().__init__(en)

def fail(es,en):raise TableError(es,en)

def parse_csv(data, target='target',limit=1000,delimiter=',',analysis='campaign'):
    if type(data) is not bytes or len(data)>MAX_CSV:fail('CSV demasiado grande (máximo 512 KiB).','CSV too large (maximum 512 KiB).')
    if analysis not in ('campaign','observe'):fail('Análisis no válido.','Invalid analysis.')
    if type(limit) is not int or not 1<=limit<=10000:fail('Elegí entre 1 y 10.000 candidatas.','Choose between 1 and 10,000 candidates.')
    if delimiter not in (',',';','\t'):fail('Separador inválido.','Invalid delimiter.')
    try:reader=csv.reader(io.StringIO(data.decode('utf-8-sig'),newline=''),delimiter=delimiter,strict=True);headers=next(reader,None)
    except (UnicodeError,csv.Error):fail('El CSV debe estar codificado en UTF-8 y tener formato válido.','CSV must be valid UTF-8.')
    if headers is not None:headers=[unicodedata.normalize('NFC',x) for x in headers]
    target=unicodedata.normalize('NFC',target)
    if headers is None or not 2<=len(headers)<=9 or any(not valid_name(x) for x in headers) or len(set(headers))!=len(headers):fail('Usá entre 2 y 9 nombres únicos: letras, números o _.','Use 2–9 unique column names with letters, numbers or _.')
    if target not in headers:fail('No existe la columna objetivo indicada.','The selected target column does not exist.')
    t=headers.index(target);rows=[];seen={}
    try:
        for row in reader:
            if not row or all(not x.strip() for x in row):continue
            if len(rows)>=2000:fail('Máximo 2.000 registros en el asistente.','The guide supports up to 2,000 records.')
            if len(row)!=len(headers) or any(not INTEGER.fullmatch(x.strip()) for x in row):fail(f'Fila {reader.line_num}: todos los valores deben ser enteros (máximo 18 dígitos).',f'Line {reader.line_num}: all values must be integers (up to 18 digits).')
            r=list(map(int,row));label=r[t]
            if label not in (0,1):fail(f'Fila {reader.line_num}: el objetivo debe ser 0 o 1.',f'Line {reader.line_num}: target must be 0 or 1.')
            key=tuple(r[:t]+r[t+1:])
            if analysis=='campaign' and key in seen and seen[key]!=label:fail(f'Fila {reader.line_num}: mismos observables y objetivos contradictorios. Revisá los datos o usá el modo avanzado observe.',f'Line {reader.line_num}: identical observables with conflicting targets. Review the data or use advanced observe mode.')
            seen[key]=label;rows.append(r)
    except csv.Error:fail('CSV malformado.','Malformed CSV.')
    if (analysis=='campaign' and len(seen)<8) or {r[t] for r in rows}!={0,1}:fail('Se requieren ambos valores del objetivo (0 y 1), y ocho vectores distintos para generar hipótesis.','Both target values (0 and 1) are required, with eight distinct vectors for hypothesis generation.')
    out={'features':headers,'target':target,'rows':rows}
    if analysis=='campaign':out['limit']=limit
    return out

def demo_data():
    return ('x,y,target\n'+''.join(f'{x},{y},{int(x*y%6==0)}\n' for x in range(-4,5) for y in range(-4,5))).encode()

def demo_challenge():
    return ('x,y,target\n'+''.join(f'{x},{y},{int(x*y%6==0)}\n' for x in range(5,9) for y in range(-4,5))).encode()

def csv_bytes(q):
    buf=io.StringIO(newline='');w=csv.writer(buf);w.writerow(q['features']);w.writerows(q['rows']);return buf.getvalue().encode()

def disjoint(t,c):
    if t['features']!=c['features'] or t['target']!=c['target']:fail('Los dos CSV deben tener las mismas columnas en el mismo orden.','Both CSV files must have the same columns in the same order.')
    i=t['features'].index(t['target']);keys=lambda q:{tuple(r[:i]+r[i+1:]) for r in q['rows']}
    if keys(t)&keys(c):fail('Hay observables compartidos entre entrenamiento y contraste. Usá registros disjuntos.','Training and challenge overlap on feature vectors. Use disjoint records.')

def run_audit(training,challenge,target='target',limit=1000,delimiter=',',seconds=30):
    t=parse_csv(training,target,limit,delimiter);c=parse_csv(challenge,target,limit,delimiter);disjoint(t,c)
    f=api.run('freeze',t,seconds=seconds);v=api.verify(t,f,seconds=seconds)
    if v.get('verified') is not True:raise ValueError('training freeze not verified')
    q={'training':t,'challenge':c,'frozen':f['result']};r=api.run('audit',q,seconds=seconds);v=api.verify(q,r,seconds=seconds)
    return {'schema':SCHEMA,'request':q,'report':r},v

def run_table(data,target='target',limit=1000,delimiter=',',seconds=30,analysis='campaign'):
    q=parse_csv(data,target,limit,delimiter,analysis);r=api.run(analysis,q,seconds=seconds);v=api.verify(q,r,seconds=seconds)
    return {'schema':SCHEMA,'request':q,'report':r},v

def replay(s,seconds=30):
    try:
        if type(s) is not dict or set(s)!={'schema','request','report'} or s['schema']!=SCHEMA or s['report'].get('mode') not in ('campaign','observe','audit'):return {'verified':False,'status':'INVALID_SESSION'}
        q=s['request'];mode=s['report']['mode']
        if mode=='audit':
            if set(q)!={'training','challenge','frozen'}:return {'verified':False,'status':'INVALID_SESSION'}
            for part in ('training','challenge'):
                d=q[part]
                if wire.digest(parse_csv(csv_bytes(d),d['target'],d['limit']))!=wire.digest(d):return {'verified':False,'status':'INVALID_SESSION'}
            disjoint(q['training'],q['challenge'])
            return api.verify(q,s['report'],seconds=seconds)
        headers=q['features'];rows=q['rows']
        if type(headers) is not list or type(rows) is not list or len(rows)>2000 or not all(type(r) is list and all(type(x) is int and abs(x)<10**18 for x in r) for r in rows):return {'verified':False,'status':'INVALID_SESSION'}
        buf=io.StringIO(newline='');w=csv.writer(buf);w.writerow(headers);w.writerows(rows)
        if wire.digest(parse_csv(buf.getvalue().encode(),q['target'],q.get('limit',1000),analysis=mode))!=wire.digest(q):return {'verified':False,'status':'INVALID_SESSION'}
        return api.verify(q,s['report'],seconds=seconds)
    except (ValueError,TypeError,KeyError,IndexError,AttributeError,UnicodeError,csv.Error):return {'verified':False,'status':'INVALID_SESSION'}

def save(path,s):
    b=wire.bounded_encode(s,report=True)
    if len(b)>MAX_SESSION:raise ValueError('table session size')
    wire.exclusive_write(path,b+b'\n')

def load(path):return wire.decode(wire.regular_bytes(path,MAX_SESSION+1),report=True)

def atom_text(a,names):
    k,terms,c,r=a
    expr=' + '.join(f'{w}·{names[i]}' for i,w in terms)
    return f'({expr}) ≥ {c}' if k=='ge' else f'({expr}) {"≡" if k=="mod" else "≠"} {r} (mod {c})'

def summarize_observation(s,v,lang='es'):
    tr=lambda es,en:guide.msg(lang,es,en)
    q=s['request'];r=s['report']['result'];names=r['features'];rows=q['rows'];target=q['target'];t=q['features'].index(target)
    def subset(mask):return ', '.join(n for i,n in enumerate(names) if mask>>i&1) or tr('ninguna variable','no variables')
    lines=[tr('Colisiones de observables','Observable collisions'),tr('Objetivo: ','Target: ')+target,tr('Subconjuntos refutados por colisiones certificadas: ','Subsets refuted by certified collisions: ')+f'{r["refuted_feature_subsets"]}/{r["total_feature_subsets"]}']
    if not r['complete']:lines.append(tr('Búsqueda incompleta: esta cifra es una cota inferior, no una clasificación exhaustiva.','Incomplete search: this is a lower bound, not an exhaustive classification.'))
    for item in r['maximal_collisions'][:4]:
        i,j=item['pair'];lines+=['',tr('Mismos observables: ','Same observables: ')+subset(item['mask']),tr('Registro A: ','Record A: ')+', '.join(f'{n}={x}' for n,x in zip(q['features'],rows[i])),tr('Registro B: ','Record B: ')+', '.join(f'{n}={x}' for n,x in zip(q['features'],rows[j]))]
    if r['complete'] and r['minimal_finite_distinguishers']:
        lines+=['',tr('Conjuntos mínimos sin colisiones en estos datos (NO garantía universal):','Minimal collision-free subsets in these data (NOT universally sufficient):')]+['  '+subset(m) for m in r['minimal_finite_distinguishers'][:10]]
    if r['refuted_feature_subsets']==r['total_feature_subsets']:lines+=['',tr('Ni siquiera todos los observables separan las etiquetas: pueden faltar variables o existir errores de datos.','Not even all observables distinguish the labels: variables may be missing or labels may be erroneous.')]
    lines+=['',tr('Una colisión invalida toda función de esos observables para los registros declarados. No certifica que las etiquetas sean correctas.','A collision refutes every function of those observables on the declared records. It does not certify label correctness.'),tr('Certificado reproducido localmente.','Certificate replayed locally.')]
    return '\n'.join(lines)

def summarize(s,v,lang='es'):
    tr=lambda es,en:guide.msg(lang,es,en)
    if v.get('verified') is not True:return tr('SIN EVIDENCIA VERIFICADA. No se puede concluir verdad ni falsedad.','NO VERIFIED EVIDENCE. Neither truth nor falsity can be concluded.')
    if s['report']['mode']=='observe':return summarize_observation(s,v,lang)
    if s['report']['mode']=='audit':
        q=s['request'];r=s['report']['result'];counts=r['summary']['counts']
        lines=[tr('Hipótesis congeladas antes del contraste','Hypotheses frozen before challenge'),tr('Filas de entrenamiento: ','Training rows: ')+str(len(q['training']['rows'])),tr('Filas de contraste: ','Challenge rows: ')+str(len(q['challenge']['rows']))]
        for k,es,en in [('REFUTED_TRAIN','Refutadas en entrenamiento','Refuted in training'),('REFUTED_CHALLENGE','Refutadas en contraste','Refuted in challenge'),('SURVIVES_BOTH_CORPORA','Sobreviven ambos conjuntos','Survive both corpora'),('NO_CROSS_SUPPORT','Sin apoyo cruzado','No cross-support'),('INSUFFICIENT_SUPPORT','Apoyo insuficiente','Insufficient support')]:lines.append(tr(es,en)+': '+str(counts.get(k,0)))
        lines+=['',tr('Demostraciones universales: 0. El contraste es disjunto en observables, no necesariamente independiente en origen.','Universal proofs: 0. Challenge feature vectors are disjoint, not necessarily independent in provenance.'),tr('Certificado reproducido localmente.','Certificate replayed locally.')]
        return '\n'.join(lines)
    r=s['report']['result'];q=s['request'];c=r['summary']['counts'];lines=[tr('Exploración de registros finitos','Finite-record exploration'),tr('Objetivo: ','Target: ')+q['target'],tr('Registros únicos: ','Unique records: ')+str(r['summary']['unique_rows']),tr('Hipótesis generadas: ','Generated hypotheses: ')+str(r['summary']['generated'])]
    for k,es,en in [('REFUTED_ON_RECORD','Refutadas en los registros','Refuted on records'),('SURVIVES_CORPUS','Sobreviven a esta muestra','Survive this sample'),('VACUOUS_ON_CORPUS','Sin premisas satisfechas en esta muestra','Premise never satisfied in this sample'),('INSUFFICIENT_SUPPORT','Apoyo insuficiente','Insufficient support')]:lines.append(tr(es,en)+': '+str(c.get(k,0)))
    lines+=['',tr('Demostraciones universales: 0. Las etiquetas aportadas por el usuario no se certifican como hechos del mundo.','Universal proofs: 0. User-provided labels are not certified as real-world facts.')]
    for key,label in [('SURVIVES_CORPUS',tr('Ejemplo que sobrevive (NO demostrado):','Surviving example (NOT proved):')),('REFUTED_ON_RECORD',tr('Ejemplo refutado en los datos:','Example refuted on data:'))]:
        law=next((l for l in r['laws'] if l['status']==key),None)
        if law:
            lines+=['',label,' AND '.join(atom_text(r['atoms'][i],q['features']) for i in law['guards'])+f' => {q["target"]} = {law["target"]}']
            if law['counterexample'] is not None:lines.append(tr('Registro contrario: ','Contrary record: ')+', '.join(f'{n}={x}' for n,x in zip(q['features'],r['rows'][law['counterexample']])))
    lines+=['',tr('Certificado reproducido. No hay prueba universal ni validación independiente de los datos.','Certificate replayed. No universal proof or independent data validation.')]
    return '\n'.join(lines)

def main(argv=None):
    p=argparse.ArgumentParser(prog='researchforge-math table',description='Explore finite CSV data, never universal proof');g=p.add_mutually_exclusive_group(required=True);g.add_argument('--csv',type=Path);g.add_argument('--demo',action='store_true');g.add_argument('--template',type=Path);g.add_argument('--replay',type=Path);p.add_argument('--analysis',choices=['campaign','observe','audit'],default='campaign');p.add_argument('--challenge',type=Path);p.add_argument('--target',default='target');p.add_argument('--delimiter',choices=[',',';','tab'],default=',');p.add_argument('--limit',type=int,default=1000);p.add_argument('--lang',choices=['es','en'],default='es');p.add_argument('--save',type=Path);p.add_argument('--seconds',type=float,default=30);a=p.parse_args(argv)
    try:
        if a.save is not None and (a.save.exists() or a.save.is_symlink()):raise FileExistsError(a.save)
        if a.template:
            if a.save:raise ValueError('template does not accept save')
            wire.exclusive_write(a.template,demo_data());print(guide.msg(a.lang,'Plantilla CSV guardada.','CSV template saved.'));return 0
        if a.replay:
            if a.save:raise ValueError('replay does not accept save')
            s=load(a.replay);v=replay(s,a.seconds)
        else:
            data=demo_data() if a.demo else wire.regular_bytes(a.csv,MAX_CSV);sep='\t' if a.delimiter=='tab' else a.delimiter
            if a.analysis=='audit':
                if a.challenge is None and not a.demo:fail('Seleccioná un segundo CSV con --challenge.','Select a second CSV with --challenge.')
                s,v=run_audit(data,demo_challenge() if a.challenge is None else wire.regular_bytes(a.challenge,MAX_CSV),a.target,a.limit,sep,a.seconds)
            else:
                if a.challenge is not None:raise ValueError('challenge requires audit mode')
                s,v=run_table(data,a.target,a.limit,sep,a.seconds,a.analysis)
        print(summarize(s,v,a.lang))
        if v.get('verified') is not True:return 3
        if a.save:save(a.save,s)
        return 0
    except TableError as e:print(guide.msg(a.lang,e.es,e.en),file=sys.stderr);return 2
    except (OSError,ValueError,TypeError,KeyError,IndexError,OverflowError,RecursionError) as e:print(guide.error_text(e,a.lang),file=sys.stderr);return 2
