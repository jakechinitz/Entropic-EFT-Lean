"""Repeat the local normalization proofs sequentially. No builds or simulations."""
import sys, subprocess, hashlib, json
from pathlib import Path
sys.dont_write_bytecode=True
here=Path(__file__).resolve().parent
research=here.parent
src=research/'CDT angular normalization 2026-12-12'
sys.path.insert(0,str(research/'Unified closure 2026-10-21'))
from lean_environment import pinned_environment
compiler,_,env,version=pinned_environment()
env['LEAN_NUM_THREADS']='1'
results={}
for f in sorted(src.glob('*.lean')):
    if f.name=='AngularSewing.lean': continue
    data=f.read_bytes()
    used=f
    if f.name=='CapacityFilter.lean':
        data=(src/'AngularSewing.lean').read_bytes()+b'\n'+data
    if f.name=='Reconnection.lean':
        a=(research/'Lean extensions 2026-11-19/Entropic/Extensions20261119/AngularRule.lean').read_bytes()
        assert data.split(b'\n',1)[0].strip()==b'import Entropic.Extensions20261119.AngularRule'
        data=a+b'\nend\n'+data.split(b'\n',1)[1]
    if data!=f.read_bytes():
        used=next(x for x in src.glob('checks/*/Combined.lean') if x.read_bytes()==data)
    print(f.name,used.name,flush=True)
    p=subprocess.run([str(compiler),'-j1',used.name],cwd=used.parent,env=env,creationflags=getattr(subprocess,'BELOW_NORMAL_PRIORITY_CLASS',0),stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    log=p.stdout.decode('utf-8','replace')
    results[f.name]=dict(file=used.relative_to(research).as_posix(),sha256=hashlib.sha256(data).hexdigest(),exit=p.returncode,log=log)
    if p.returncode or 'sorryAx' in log or 'uses \x60sorry\x60' in log: raise RuntimeError(log[:450])
(here/'lean_checks.json').write_text(json.dumps(dict(version=version,results=results),indent=2,ensure_ascii=False),encoding='utf8')
print('Verified',len(results),'compilations',version)
