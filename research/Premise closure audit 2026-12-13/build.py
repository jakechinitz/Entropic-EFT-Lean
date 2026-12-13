"""Build a local four-paper index and ledger delta. Run with python -B build.py."""
from pathlib import Path
import json, re, hashlib, collections, csv, html
from urllib.parse import quote
here=Path(__file__).resolve().parent
root=here.parents[1]
pub=root/'01 Current Papers'
def read(p):return p.read_text(encoding='utf-8-sig')
def load(p):return json.loads(read(here/p))
def save(p,d): (here/p).write_text(json.dumps(d,indent=2,ensure_ascii=False),encoding='utf8')
topics=load('topics.json')
up=load('sources/upstream.json')
blob=(here/'sources/LEDGER.md').read_bytes()
assert hashlib.sha1(('blob %d\0'%len(blob)).encode()+blob).hexdigest()==up['files']['ledger/LEDGER.md']
github='https://github.com/'+up['repo']+'/blob/'+up['revision']+'/'
def parse(p):
    d={}
    for i,l in enumerate(read(p).splitlines(),1):
        if not re.match(r'^\| C\d',l):continue
        k,kind,diff,title,status=l[2:-2].split(' | ')
        assert k not in d and status
        d[k]=(kind,diff,title,status,i)
    return d
old=here.parent/'Unified closure 2026-10-21/formalization/ledger/LEDGER.md'
before=parse(old)
data=parse(here/'sources/LEDGER.md')
assert len(data)==1468 and len(before)==1443 and not before.keys()-data.keys()
hashes={}
def record(f):
    hashes[f.relative_to(root).as_posix()]=hashlib.sha256(f.read_bytes()).hexdigest()
record(old)
record(pub/'PUBLICATION SET.json')
main={e['key']:pub/e['folder']/e['main_tex'] for e in json.loads(read(pub/'PUBLICATION SET.json'))['papers']}
files={}
def collect(k,p):
    if p in files[k]:return
    record(p)
    files[k][p]=read(p).splitlines()
    for l in files[k][p]:
        for x in re.findall(r'\\(?:input|include)\{([^}]+)\}',l.split('%')[0]):
            collect(k,main[k].parent/(x if x.endswith('.tex') else x+'.tex'))
for k,p in main.items():
    files[k]={}
    collect(k,p)
def classify(field):
    pairs=[(i,k) for k,t in topics.items() for i in t[field]]
    assert len(dict(pairs))==len(pairs)
    return dict(pairs)
mapping=classify('ids')
assert set(mapping)=={i for i,x in data.items() if re.match(r'(?i)^premise\b',x[3])}
allrows=[]
def add(view,id,topic,title,stat,detail,src,url,delta=''):
    allrows.append(dict(view=view,id=id,topic=topic,title=title,status=stat,detail=detail,src=src,url=url,delta=delta))
def statusgroup(s):
    m=re.match(r'^(proved|premise|partial|not formalized|data|simulation|withdrawn|refuted|corrected)\b',s,re.I)
    return m.group().lower() if m else 'other'
delta=[]
for id,(kind,diff,title,s,i) in data.items():
    change='Added' if id not in before else 'Edited' if before[id][:4]!=data[id][:4] else 'Same'
    if change!='Same':
        delta.append([id,change,*before.get(id,['']*4)[:4],kind,diff,title,s])
    add('Ledger',id,mapping.get(id,''),title,statusgroup(s),s,'Kind '+kind+' · '+diff+' · line '+str(i),github+'ledger/LEDGER.md#L'+str(i),change)
with (here/'changes.csv').open('w',newline='',encoding='utf-8-sig') as f:
    w=csv.writer(f)
    w.writerow(['ID','Change']+[a+b for a in ('Old ','New ') for b in ('kind','difficulty','title','status')])
    w.writerows(delta)
def link(p):return '../../'+quote(p.relative_to(root).as_posix())
for k,a,b,name in [('full',3104,3306,'Full'),('compact',2115,2143,'Compact')]:
    f=main[k]
    lines=files[k][f]
    anchors=classify(k)
    starts=[i for i in range(a,b+1) if lines[i-1].count(' & ')>=2]
    assert set(starts)==anchors.keys(),(k,anchors.keys()^set(starts))
    for i in starts:
        j=i
        while not lines[j-1].rstrip().endswith('\\\\'):j+=1
        x=' '.join(lines[i-1:j]).strip()[:-2].split(' & ')
        assert len(x)==(5 if k=='full' else 3),(i,len(x))
        group=anchors[i]
        desc=' · '.join(x[2:] if k=='full' else x[1:])
        add(name,('§26' if k=='full' else '§18')+' L'+str(i),group,x[0],topics[group]['kind'],desc,f.name+' · L'+str(i),link(f))
for k in ['empirical','cdt']:
    anchors=classify(k)
    found=set()
    for f,lines in files[k].items():
        for i,l in enumerate(lines,1):
            if k=='empirical' and re.match(r'^S\d\d & ',l):
                id,title,desc,ref=l.split(' & ')
                g=anchors[id]
                add('Empirical',id,g,title,'Test',desc,f.name+' · L'+str(i),link(f))
            elif k=='cdt' and l.startswith(r'\section{'):
                id=f.name[:2]+':'+str(i)
                g=anchors[id]
                add('CDT',id,g,l[9:-1],topics[g]['kind'],topics[g]['stop'],f.name+' · L'+str(i),link(f))
            else: continue
            assert id not in found
            found.add(id)
    assert anchors.keys()==found,(found^anchors.keys())
for k,t in topics.items():
    add('Decisions',k,k,t['name'],t['kind'],t['stop'],str(len(t['ids']))+' premise labels','AUDIT.md')
for f in (here.parent/'CDT angular normalization 2026-12-12').iterdir():
    if f.suffix in ('.lean','.md'):record(f)
for f in ['chart_from_geometry/RULE_33_RESULTS.txt','scout/RULE_34_SCOUT.txt','scout/SCOUT_READY_2026-12-11.txt']:
    record(here.parent/'Graviton campaign 2026-12-10'/f)
counts=dict(views=collections.Counter(r['view'] for r in allrows),prefix=collections.Counter(r['status'] for r in allrows if r['view']=='Ledger'),changes=collections.Counter(r['delta'] for r in allrows if r['view']=='Ledger'),tex={k:len(v) for k,v in files.items()})
print(counts)
save('inventory.json',dict(counts=counts,sha256=hashes))
assert counts['changes']=={'Added':25,'Same':1432,'Edited':11}
def dump(d):return json.dumps(d,ensure_ascii=False).replace('</','<\\/')
def inline(s):
    s=html.escape(s)
    s=re.sub(r'\*\*([^*]+)\*\*',r'<strong>\1</strong>',s)
    return re.sub(r'\[([^\]]+)\]\(([^)]+)\)',r'<a href="\2">\1</a>',s)
report=[]
for b in read(here/'AUDIT.md').strip().split('\n\n'):
    if b.startswith('# '): continue
    if b.startswith('- '):
        report.append('<ul>'+''.join('<li>'+inline(x[2:])+'</li>' for x in b.splitlines())+'</ul>')
    else:
        level=len(b)-len(b.lstrip('#'))
        tag='h'+str(level) if level else 'p'
        report.append('<'+tag+'>'+inline(b[level:].strip())+'</'+tag+'>')
template=read(here/'template.html').replace('@@REPORT@@','\n'.join(report))
(here/'INDEX.html').write_text(template.replace('@@DATA@@',dump(allrows)).replace('@@TOPICS@@',dump(topics)),encoding='utf8')
