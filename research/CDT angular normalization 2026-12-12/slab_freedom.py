"""Finite measure identifiability check. Read-only use of the existing replication bundle."""
import os,sys,json,hashlib
from pathlib import Path
from collections import Counter,defaultdict
from itertools import combinations,permutations
from math import exp,log,fsum
sys.dont_write_bytecode=True
for key in ('OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS'):
    os.environ[key]='1'
base=Path(__file__).resolve().parents[2]/'01 Current Papers/Microstructure CDT/replication/reference/workspace/Matter sector/chain_clock_2026-10-13'
sys.path.insert(0,str(base/'unified_micro_model'))
import covariant_causal_host as host
host.ALPHA=7.
host.simplex_data.cache_clear()
clock=base/'clock_matter_bridge_2026-10-16'
src=clock/'marked_clock_histories.json'
print('Source SHA256',hashlib.sha256(src.read_bytes()).hexdigest())
rows=json.loads(src.read_bytes())
ref=json.loads((clock/'marked_clock_results.json').read_bytes())
seeds={host.staircase(order) for order in permutations(range(5))}
neigh={h for s in seeds for h in host.two_four(s)}
slabs=sorted(seeds|neigh,key=lambda h:tuple(sorted(h)))
assert len(slabs)==len(rows)==1920 and len(seeds)==120
def data(h):
    P=sum(sum(v<5 for v in s) in (1,4) for s in h)
    c=Counter(t for s in h for t in combinations(s,3) if t[0]<5<=t[-1])
    return (P,len(h)-P),sum(n*n for n in c.values())
features={h:data(h) for h in slabs}
boundary=host.boundary(slabs[0])
groups=defaultdict(list)
for i,(h,r) in enumerate(zip(slabs,rows)):
    assert i==r['index'] and len(h)==r['N4'] and host.boundary(h)==boundary
    assert features[h]==features[host.reflection(h)]
    pq,F=features[h]
    groups[pq].append(i)
    r['F']=F
    if i%139==0:
        g=host.geometry(h)
        assert (g['N41'],g['N32'])==pq and abs(g['log_weight']-r['log_weight'])<1e-10
for pq,I in sorted(groups.items()):
    vals=[rows[i]['log_weight'] for i in I]
    assert max(vals)-min(vals)<1e-10
    print('P,Q',pq,'histogram of sum(q^2)',sorted(Counter(rows[i]['F'] for i in I).items()))
