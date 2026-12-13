"""Rebuild the four marked boundary families in the bundled enumerator."""
import sys,os
from collections import Counter
from itertools import combinations,permutations
from pathlib import Path
sys.dont_write_bytecode=True
for key in ('OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS'):
    os.environ[key]='1'
root=Path(__file__).resolve().parents[2]/'01 Current Papers/Microstructure CDT/replication/reference/workspace/Matter sector/chain_clock_2026-10-13'
op=root/'orbital_transfer_2026-10-16'
sys.path[:0]=[str(op),str(root/'unified_micro_model')]
import causal_boundary_transfer as cb
cb.host.ALPHA=7.
cb.host.simplex_data.cache_clear()
def families():
    base={frozenset(tuple(v if v<5 else v+1 for v in s) for s in cb.host.staircase(order)) for order in permutations(range(5))}
    for l,u in ((0,0),(0,1),(1,0),(1,1)):
        seeds=base
        if l:seeds={cb.refine_boundary(h,False) for h in seeds}
        if u:seeds={cb.refine_boundary(h,True) for h in seeds}
        family=seeds|{n for h in seeds for n in cb.neighbours(h)}
        yield str(l)+str(u),family
def features6(h,split=6):
    def hist(k):
        return Counter(Counter(t for s in h for t in combinations(s,k) if t[0]<split<=t[-1]).values())
    return tuple(sorted(hist(3).items())),tuple(sorted(hist(2).items()))
if __name__=='__main__':
    for key,hs in families():
        print(key,len(hs))
        for n in sorted(set(map(len,hs))):
            fs=[features6(h) for h in hs if len(h)==n]
            print(n,len(fs),len(set(fs)),[dict(sorted(Counter(i for x in fs for i in dict(x[j])).items())) for j in [0,1]])
