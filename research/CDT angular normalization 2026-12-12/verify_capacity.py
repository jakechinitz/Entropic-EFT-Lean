"""Check the two Lean sources together with the pinned compiler."""
import sys, subprocess, hashlib
from pathlib import Path
from datetime import datetime
sys.dont_write_bytecode=True
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'Unified closure 2026-10-21'))
from lean_environment import pinned_environment
compiler,_,env,version=pinned_environment()
env['LEAN_NUM_THREADS']='1'
out=here/'checks'/datetime.now().strftime('capacity_%Y%m%d_%H%M%S_%f')
out.mkdir(parents=True,exist_ok=False)
data=b'\n'.join((here/name).read_bytes() for name in ('AngularSewing.lean','CapacityFilter.lean'))
source=out/'Combined.lean'
source.write_bytes(data)
sha=hashlib.sha256(data).hexdigest()
print(out,version,sha,flush=True)
p=subprocess.run([str(compiler),'-j1',source.name],cwd=out,env=env,
  creationflags=getattr(subprocess,'BELOW_NORMAL_PRIORITY_CLASS',0),
  stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
log=f'Lean {version}, source SHA256 {sha}, exit {p.returncode}\n'+p.stdout.decode('utf-8','replace')
(out/'lean.txt').write_text(log,encoding='utf-8')
print(log)
sys.exit(p.returncode or int('sorryAx' in log))
