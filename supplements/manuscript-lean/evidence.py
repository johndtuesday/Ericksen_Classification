"""Resolve the two studies against all three release ledgers and Lean source text.
Run from any directory with Python 3.10+. This is a locator check, not a Lean build.
"""
from pathlib import Path
import csv, re, hashlib, sys
here=Path(__file__).resolve().parent
root=here.parents[1]
paths=['paper-lean-map.tsv','lean-appendix-j/paper-map.tsv','lean-appendix-j/integration/paper-map.tsv']
def parse(name):
    with (root/name).open(encoding='utf8') as f:
        return list(csv.DictReader(f,delimiter='\t'))
items={}
for i,path in enumerate(paths):
    for obj in parse(path):
        loc='lean/'+obj['module'].replace('.','/')+'.lean' if not i else 'lean-appendix-j/'+obj['source']
        items.setdefault(Path(loc).stem,[]).append((obj,loc))
# The public interface definitions precede the main theorem ledger.
for key in ["listed","Family.current","pulledMetric","spatialB","elastic"]:
    items.setdefault("Statement",[]).append((dict(declaration="Ericksen.Local."+key,paper_reference="Statement interface (direct source)",tex_anchors=""),"lean/Ericksen/Statement.lean"))
for mod,key in [("FrameRows","qSlot"),("FrameRows","tSlot"),("FrameRank","DimensionBound")]:
    items.setdefault(mod,[]).append((dict(declaration="Ericksen.Frame."+key,paper_reference="State interface (direct source)",tex_anchors=""),"lean/Ericksen/"+mod+".lean"))
def clean(t):
    return ' '.join(t.split())
def pick(tok):
    mod,sep,name=tok.partition(':')
    matches=[(row,file) for row,file in items.get(mod,[]) if row['declaration'].endswith('.'+name)]
    if len(matches)!=1:
        print(tok,'has',len(matches),'matches. Options:', ' '.join(a['declaration'].split('.')[-1] for a,_ in items.get(mod,[]))[:280])
        return
    obj,file=matches[0]
    full=obj['declaration']
    raw=(root/file).read_text(encoding='utf8')
    pat=r'(?m)^[ \t]*(?:@\[[^]\n]*\][ \t]+)?(?:(?:noncomputable|private|protected|unsafe|scoped|local)\s+)*(?:theorem|lemma|def|abbrev|structure|inductive|class|axiom|instance|opaque)\s+([^\s\(\{\[:]+)'
    starts=[m for m in re.finditer(pat,raw) if full.endswith('.'+m[1]) or full==m[1]]
    if len(starts)!=1:
        print('source ambiguity',file,full,len(starts))
        return
    start=starts[0].start()
    line=raw.count('\n',0,start)+1
    chunk=raw[start:]
    end=re.search(pat,chunk[starts[0].end()-start:])
    if end: chunk=chunk[:end.start()+starts[0].end()-start]
    header=clean(re.split(r'\s*:=\s*(?:by\b|fun\b|\n)|\s+where\s*\n',chunk,maxsplit=1)[0].split('\n\n')[0])
    if re.match(r'\s*(?:noncomputable )?def ',chunk):
        header=clean(re.split(r'\n(?:\n|/--|end\b|variable\b)',chunk,maxsplit=1)[0])
    if len(header)>2800: header=header[:2797]+'...'
    return (full,file,str(line),obj['paper_reference'],obj['tex_anchors'],header,' '.join(re.findall(r'(?m)^import (.+)$',raw)),hashlib.sha256((root/file).read_bytes()).hexdigest())
def safe(t):
    return t.replace('\\S','§').replace('~',' ').replace('--','–').replace('\\&','&').replace("''",'"').replace('``','"')
records=[]
md=['# Source readings for the two studies','',
    'The keys follow the printed essays. Each location opens the original file. Line numbers refer to the Lean sources in this repository. The displayed source fragments are locators. Enclosing namespaces, notation, variables, typeclasses, and `include` commands in the linked file remain in force. Start there for the full theorem and proof. The TSV also gives each file’s direct imports. An import alone does not establish use by a theorem.','']
def save(name,body):
    target=here/name
    if '--check' in sys.argv:
        assert target.read_text(encoding='utf8')==body, name
    else: target.write_text(body,encoding='utf8')
errors=[]
for vol in ['Classification','Appendix_J_Comparison']:
    f=here/(vol+'.tex')
    if not f.exists():raise FileNotFoundError(f)
    txt=f.read_text(encoding='utf8')
    listing=[]; trails=[]
    parts=re.split(r'\\study\{',txt)[1:]
    for st in parts:
        idx,title,pap,kind=re.match(r'([^}]+)\}\{(.+?)\}\{(.+?)\}\{(.+?)\}\s*\n',st).groups()
        summary=re.search(r'\\bridge\{(.*)\}\s*\n',st)[1]
        label,contrast,scope=re.search(r'\\comparison\{([^}]+)\}\{([^}]+)\}\{([^}]+)\}',st).groups()
        if label not in {'Same argument','Translation','Different proof','Scope','Companion interpretation'}:
            raise ValueError(idx)
        names=re.search(r'\\sources\{(.*?)\}',st)[1].split()
        listing.append(r'\entry{'+idx+'}{'+title+'}{'+pap+'}')
        md.extend(['## '+idx+' · '+safe(title),'',safe(pap)+' · '+kind,'', '**'+label+'.** '+safe(contrast),'','**Formal scope.** '+safe(scope),''])
        view=[]; groups={}
        for selector in names:
            hit=pick(selector)
            if not hit: errors.append(selector);continue
            dec,loc,line,ref,anchors,head,imports,sha=hit
            side = 'main' if loc.startswith('lean/') else ('joint' if loc.startswith('lean-appendix-j/integration/') else 'standalone J')
            status='source definition' if re.match(r'(?:noncomputable )?def ',head) else 'theorem under stated hypotheses'
            origin='source only' if '(direct source)' in ref else paths[['main','standalone J','joint'].index(side)]
            records.append([idx,safe(title),safe(pap),kind,safe(summary),*hit,side,status,origin,label,safe(contrast),safe(scope)])
            md.extend([f'- [`{dec}`](../../{loc}#L{line}) · {Path(loc).name}, line {line} · {ref}',f'  `{head}`'])
            group={'main':'Main','standalone J':'J','joint':'Joint'}[side]
            groups.setdefault(group,{}).setdefault(Path(loc).stem,line)
            tag=Path(loc).stem+':'+line
            if len(view)<3: view.append(r'\locationrow{'+selector.split(':')[1]+'}{'+tag+'}')
        md.append('')
        chunks=[]
        for project,entries in groups.items():
            mods=[r'\filenameat{'+stem+'}{'+number+'}' for stem,number in entries.items()]
            chunks.append(r'\projectlabel{'+project+r'}\nobreak '+r'\hskip .85em\relax '.join(mods))
        trails.append(r'\expandafter\def\csname modules'+idx+r'\endcsname{\moduleline{'+r'\hskip 1em\relax '.join(chunks)+'}}')
        trails.append(r'\expandafter\def\csname trail'+idx+r'\endcsname{'+''.join(view)+'}')
    labels=['Same argument','Translation','Different proof','Scope','Companion interpretation']
    keys=list(dict.fromkeys((r[0],r[-3]) for r in records if r[0] in {part[:3] for part in parts}))
    index=[]
    for label in labels:
        links=[r'\hyperref['+key+r']{'+key+'}' for key,kind in keys if kind==label]
        if links:
            index.append(r'\noindent\makebox[134pt][l]{\textbf{\color{ink}'+label+r'}}'+r'\quad '.join(links)+r'\par')
    trails.append(r'\def\comparisonindex{'+''.join(index)+'}')
    if not errors:
        save(vol+'.list','\n'.join(listing)+'\n')
        save(vol+'.trails','\n'.join(trails)+'\n')
expected={f'{a}{i:02}' for a,n in [('A',36),('J',28)] for i in range(1,n+1)}
if {r[0] for r in records}!=expected: raise ValueError('Missing or extra essay')
if errors:sys.exit(str(len(errors))+' unresolved declarations')
import io
buf=io.StringIO()
w=csv.writer(buf,delimiter='\t',lineterminator='\n')
w.writerow('study title printed_focus relationship mathematical_comparison_tex declaration source line ledger_reference ledger_anchors local_source_fragment module_imports source_sha256 project source_kind index_origin assessment comparison formal_scope'.split())
w.writerows(records)
save('correspondence.tsv',buf.getvalue())
save('sources.md','\n'.join(md)+'\n')
print(len(set(i[0] for i in records)),'essays,',len(records),'readings,',len(set(i[5] for i in records)),'distinct declarations in',len(set(i[6] for i in records)),'files')

