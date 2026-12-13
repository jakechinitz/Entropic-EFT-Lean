"""Verify against the local November source using the pinned October mathlib cache."""
from datetime import datetime
from pathlib import Path
import os, sys, subprocess, hashlib
sys.dont_write_bytecode = True
here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent / 'Unified closure 2026-10-21'))
from lean_environment import pinned_environment
base = here.parent / 'Lean extensions 2026-11-19'
module = Path("Entropic/Extensions20261119/AngularRule.lean")
out = here / 'checks' / datetime.now().strftime('%Y%m%d_%H%M%S_%f')
out.mkdir(parents=True, exist_ok=False)
compiler, _, env, version = pinned_environment()
env['LEAN_NUM_THREADS'] = '1'
def verify(root, rel, args):
    source = root / rel
    print(version, source.name, hashlib.sha256(source.read_bytes()).hexdigest(), flush=True)
    proc = subprocess.run([str(compiler), '-j1', *args, str(rel)], cwd=root, env=env,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                          creationflags=getattr(subprocess,'BELOW_NORMAL_PRIORITY_CLASS',0))
    (out / (rel.stem + '.txt')).write_bytes(proc.stdout)
    print(proc.stdout.decode('utf-8','replace'),flush=True)
    proc.check_returncode()
print(out, flush=True)
# The first Entropic directory on Lean's search path shadows the other.
# Inline the unchanged dependency and close its noncomputable section.
old=(base/module).read_bytes()
new=(here/'Reconnection.lean').read_bytes()
line,body=new.split(b'\n',1)
assert line.strip()==b'import Entropic.Extensions20261119.AngularRule'
print('AngularRule.lean',hashlib.sha256(old).hexdigest(),'Reconnection.lean',hashlib.sha256(new).hexdigest())
(out/'Combined.lean').write_bytes(old+b'\nend\n'+body)
verify(out, Path('Combined.lean'), [])
