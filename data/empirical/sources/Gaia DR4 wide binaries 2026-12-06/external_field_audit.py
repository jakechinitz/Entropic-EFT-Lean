"""Post hoc sensitivity of median ratios, no change to the frozen fit.
Run python -B external_field_audit.py. Uses the stored pairs and fixed DR4
nuisances from decompose.py. Treating all Gaia acceleration as the physical
external field for a simple-nu MOND model is a sensitivity scenario only.
"""
from pathlib import Path
import sys, hashlib
import numpy as np
import pandas as pd
root = Path(__file__).resolve().parent
sys.path.insert(0, str(root/'scripts'))
import wb
for line in (root/'FROZEN.txt').read_text().splitlines()[1:]:
    digest, name = line.split()
    path = (root/'scripts' if name.endswith('.py') else root)/name
    assert hashlib.sha256(path.read_bytes()).hexdigest() == digest

def sample(release):
    p = pd.read_csv(root/'results'/f'pairs_dr{release}.csv')
    return p[p.clean & p.has_rv & (p.sigtil < .1) & p.M.between(1,2)
             & (p.s >= 600) & (p.s < 30000)].copy()

def ids(p):
    return {tuple(sorted(pair)) for pair in zip(p.ida,p.idb)}

p = sample(4)
print('Shared pair IDs with DR3',len(ids(p) & ids(sample(3))))
groups = [p[(p.s>=a)&(p.s<b)] for a,b in [(600,2500),(2500,10000),(10000,30000)]]
print('Before and after velocity cap', [(len(g),sum(g.vtil<2.5)) for g in groups])
def ratios(values):
    return np.array(values[1:])/values[0]
raw = ratios([g.vtil[g.vtil<2.5].median() for g in groups])
print('Mid/inner, outer/inner')
print('Observed',raw)
lib = wb.orbit_library(3000000,beta=1.6,p_sep=1.6,seed=5)
def simulated(alpha,field):
    wb.GNE = field
    rng = np.random.default_rng(351)
    meds = []
    for g in groups:
        v,ok = wb.mock_vtil(g,lib,alpha,160,rng)
        w,keep = wb.mock_vtil(g,lib,alpha,160,rng,kick=(.3,.4),mass_boost=1.25)
        merged = np.concatenate([v[ok], rng.choice(w[keep],int(ok.sum()/9))])
        meds.append(np.median(merged[merged<2.5]))
    return ratios(meds)
orig = wb.GNE
x = 2.69e-10/wb.A0
try:
    newton = simulated(0,orig)
    print('Newton',newton)
    print('Observed/Newton - 1',raw/newton-1)
    for field in (orig,x*x/(1+x)):
        model = simulated(1,field)
        print('Newtonian external field/a0',field,'MOND ratios',model,'MOND/Newton - 1',model/newton-1)
finally:
    wb.GNE = orig
