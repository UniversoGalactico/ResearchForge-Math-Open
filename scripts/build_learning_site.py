#!/usr/bin/env python3
"""Render trusted course Markdown to a static offline site (optional builder: markdown-it-py).
No JavaScript, external styles, network, or automatic publication. Render the release candidate course.
"""
from pathlib import Path
import argparse,html,re
from urllib.parse import urlsplit
from markdown_it import MarkdownIt

SOURCES={
 'docs/learning/INDEX.md':('index','Learning hub / Centro de aprendizaje','es'),
 'docs/learning/ES.md':('curso','Curso en español','es'),
 'docs/learning/EN.md':('course','English course','en'),
 'docs/learning/RESEARCH_ES.md':('investigacion','Manual de investigación','es'),
 'docs/learning/RESEARCH_EN.md':('research','Research handbook','en'),
 'docs/learning/TEACHING.md':('teaching','Taller / Classroom workshop','es'),
 'docs/learning/EXPERIMENT_TEMPLATE.md':('experiment','Plantilla / Experiment template','es'),
 'docs/learning/CITATION_GUIDE.md':('citation','Citación / Citation','es'),
 'CONTRIBUTING.md':('contributing','Contribuir / Contributing','es'),
 'START_HERE.md':('start','Inicio / Start here','es'),
 'README.md':('about','ResearchForge Math','en'),
 'docs/OPERATIONS.md':('operations','Operations','en'),
 'docs/SCIENTIFIC_VALIDATION.md':('science','Validación científica / Scientific validation','es'),
 'docs/SECURITY.md':('security','Security','en'),
 'docs/COMPATIBILITY.md':('compatibility','Compatibility','en'),
}
CSS='''*{box-sizing:border-box}html{scroll-behavior:auto}body{margin:0;font:1rem/1.68 system-ui,-apple-system,BlinkMacSystemFont,"Segoe UI",sans-serif;color:#172637;background:#f5f7fa}a{color:#075985;text-underline-offset:.18em}a:focus-visible{outline:3px solid #b45309;outline-offset:4px}header{background:#122d40;color:#f5f8fc;padding:1.35rem max(1rem,calc((100% - 76rem)/2));}header strong{display:block;font-size:1.35rem;letter-spacing:.01em}header p{margin:.15rem 0 0;color:#d5e4f1;font-size:.9rem}nav{max-width:76rem;margin:auto;padding:1rem;display:flex;gap:.65rem;flex-wrap:wrap}nav a{font-weight:600;padding:.35rem .7rem;border-radius:.4rem;background:white;border:1px solid #cbd5e1;text-decoration:none}nav a[aria-current=page]{background:#dbeafe;border-color:#597a96}main{max-width:56rem;margin:0 auto 3rem;padding:1.5rem clamp(1rem,4vw,3rem) 3rem;background:#fff;border:1px solid #d7e0e9;border-radius:.8rem}h1,h2,h3{line-height:1.25;color:#15334a;overflow-wrap:anywhere}h1{font-size:clamp(1.75rem,4vw,2.5rem);margin:.35rem 0 1.3rem}h2{font-size:1.5rem;border-top:1px solid #dbe3ea;padding-top:1.5rem;margin-top:2.4rem}h3{font-size:1.15rem}p,li{max-width:76ch}pre{overflow-x:auto;white-space:pre;background:#edf2f7;border-left:4px solid #41657d;padding:1rem;border-radius:.35rem;color:#142d3d;font-size:.89rem;line-height:1.5}code{font-family:ui-monospace,SFMono-Regular,Consolas,monospace;overflow-wrap:anywhere}p code,li code,td code{background:#edf2f7;padding:.1rem .25rem;border-radius:.25rem}pre code{overflow-wrap:normal}table{width:100%;border-collapse:collapse;display:block;overflow:auto;font-size:.94rem}th,td{padding:.65rem;border-bottom:1px solid #d7e0e9;text-align:left;vertical-align:top}th{background:#e8f0f6}aside{background:#edf4f9;border:1px solid #c4d8e8;border-radius:.5rem;padding:.75rem 1rem;margin-bottom:1.5rem}aside p{margin:0 0 .4rem;font-weight:650}aside ul{margin:.2rem 0;padding-left:1.2rem;columns:2}footer{max-width:56rem;margin:1rem auto;padding:0 1rem 2rem;color:#40566c;font-size:.9rem} .skip{position:absolute;left:-9999px}.skip:focus{left:1rem;top:1rem;background:white;padding:1rem;z-index:10} @media(max-width:600px){main{margin:0 .5rem 1rem;padding:1rem;border-radius:.3rem}aside ul{columns:1}nav{padding:.6rem}nav a{padding:.3rem .5rem}th,td{padding:.45rem}} @media print{header,nav,footer,.skip,aside{display:none}body{background:white}main{border:0;margin:0;max-width:none;padding:0}pre{white-space:pre-wrap;overflow-wrap:anywhere}h2,h3{break-after:avoid}a{color:inherit}table{display:table}}'''

def build(source,out):
    source=source.resolve();out.mkdir(parents=True,exist_ok=False);md=MarkdownIt('commonmark',{'html':False}).enable('table')
    paths={(source/k).resolve():v[0]+'.html' for k,v in SOURCES.items()}
    pages=[]
    for rel,(name,title,lang) in SOURCES.items():
        src=source/rel;tokens=md.parse(src.read_text(encoding='utf-8'));toc=[]
        def traverse(tokens):
            for t in tokens:
                if t.type=='link_open':
                    href=t.attrGet('href');u=urlsplit(href)
                    if not u.scheme and not u.netloc and u.path:
                        target=(src.parent/u.path).resolve()
                        if target not in paths:raise ValueError('unmapped link: '+rel+' '+href)
                        t.attrSet('href',paths[target]+('#'+u.fragment if u.fragment else ''))
                    elif u.scheme not in ('','https','http'):raise ValueError('unexpected link protocol')
                if t.children:traverse(t.children)
        traverse(tokens)
        # Older technical Markdown may skip a heading level. Normalize the
        # rendered outline without changing the historical source.
        last=0; stack=[]
        for t in tokens:
            if t.type=='heading_open':
                level=min(int(t.tag[1:]), last+1) if last else 1
                t.tag=f'h{level}'; stack.append(t.tag);last=level
            elif t.type=='heading_close':t.tag=stack.pop()
        for i,t in enumerate(tokens[:-1]):
            if t.type=='heading_open' and t.tag=='h2':
                label=tokens[i+1].content;ident=f'section-{len(toc)+1}';t.attrSet('id',ident);toc.append((ident,label))
        rendered=md.renderer.render(tokens,md.options,{})
        nav=''.join(f'<a href="{n}.html"'+(' aria-current="page"' if n==name else '')+'>'+html.escape(label)+'</a>' for n,label in [('index','Inicio / Home'),('curso','Español'),('course','English'),('investigacion','Manual ES'),('research','Handbook EN'),('science','Validation'),('operations','40 modes'),('teaching','Teaching')])
        # Put table of contents after the first heading to preserve heading hierarchy.
        if toc:
            contents='<aside aria-label="Contents / Contenido"><p>Contenido / Contents</p><ul>'+''.join(f'<li><a href="#{i}">{html.escape(x)}</a></li>' for i,x in toc)+'</ul></aside>'
            rendered=rendered.replace('</h1>','</h1>'+contents,1)
        doc=f'<!doctype html>\n<html lang="{lang}"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><meta name="color-scheme" content="light"><title>{html.escape(title)} | ResearchForge Math</title><style>{CSS}</style></head><body><a class="skip" href="#main">Skip / Ir al contenido</a><header><strong>ResearchForge Learning</strong><p>3.75.0rc3 · Learning / Aprendizaje · Offline</p></header><nav aria-label="Navigation / Navegación">{nav}</nav><main id="main">{rendered}</main><footer>Release candidate — scope and limitations / Versión candidata — alcance y limitaciones.</footer></body></html>\n'
        p=out/(name+'.html');p.write_text(doc,encoding='utf-8');pages.append(p.name)
    return pages
if __name__=='__main__':
    a=argparse.ArgumentParser(description=__doc__);a.add_argument('source',type=Path);a.add_argument('output',type=Path);q=a.parse_args();print(build(q.source,q.output))
