"""Check the local proofs in the existing pinned environment, with one low-priority compiler."""
import sys, subprocess, hashlib
from pathlib import Path
from datetime import datetime
sys.dont_write_bytecode=True
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'Unified closure 2026-10-21'))
from lean_environment import pinned_environment
compiler,_,env,version=pinned_environment()
env['LEAN_NUM_THREADS']='1'
src=here/'SourceCount.lean'
p=subprocess.run([str(compiler),'-j1',src.name],cwd=here,env=env,creationflags=getattr(subprocess,'BELOW_NORMAL_PRIORITY_CLASS',0),stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
log=p.stdout.decode('utf8','replace')
out=here/'checks'/datetime.now().strftime('%Y%m%d_%H%M%S_%f')
out.mkdir(parents=True)
msg=f'Lean {version}, SHA256 {hashlib.sha256(src.read_bytes()).hexdigest()}, exit {p.returncode}\n'+log
(out/'lean.txt').write_text(msg,encoding='utf8')
(out/src.name).write_bytes(src.read_bytes())
print(out,msg,sep='\n')
sys.exit(p.returncode or int('sorryAx' in log or 'uses ' + chr(96)+'sorry' in log))
