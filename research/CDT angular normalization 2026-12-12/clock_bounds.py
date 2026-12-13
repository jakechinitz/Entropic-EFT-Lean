"""Sharp covariance ranges for arbitrary nonnegative orbit weights.
Run with python -B clock_bounds.py. Uses exact fractions of the archived decimals."""
import sys
sys.dont_write_bytecode=True
from fractions import Fraction as F
from itertools import permutations,combinations
from decimal import Decimal
import json
import slab_freedom as sf
S={h:i for i,h in enumerate(sf.slabs)}
reps={}
owner={}
for idx,h in enumerate(sf.slabs):
    if idx in owner: continue
    O={}
    for p in permutations(range(5)):
        g=frozenset(tuple(sorted(5*(v//5)+p[v%5] for v in s)) for s in h)
        O[S[g]]=p
    assert len(O)==120 and set(O).isdisjoint(owner)
    reps[idx]=O
    owner.update({j:idx for j in O})
assert len(owner)==1920 and len(reps)==16
rev={i:owner[S[sf.host.reflection(sf.slabs[i])]] for i in reps}
assert all(rev[rev[i]]==i for i in reps)
oriented={i:sorted(O) for i,O in reps.items()}
sym={i:sorted(set(O)|set(reps[rev[i]])) for i,O in reps.items() if i<=rev[i]}
assert len(sym)==9
def moment(xy):
    n=len(xy)
    a=sum(x for x,y in xy)/n
    b=sum(y for x,y in xy)/n
    return a,b,sum(x*y for x,y in xy)/n-a*b
def bounds(m):
    """At fixed E[X], covariance is linear in the mixing probabilities,
    so all extrema can be attained with <=2 components."""
    pts=[(q[2],i,i,0) for i,q in m.items()]
    kernels=[q[2] for q in m.values()]
    for (i,(a,b,c)),(j,(d,e,f)) in combinations(m.items(),2):
        k=(a-d)*(b-e)
        kernels.append((c+f+k)/2)
        if k:
            t=(c-f+k)/(2*k)
            if 0<t<1:
                pts.append((t*c+(1-t)*f+t*(1-t)*k,i,j,t))
    return min(pts),max(pts),max(kernels)
def fmt(p):return (float(p[0]),p[1],p[2],float(p[3]))
def main():
    rows=json.loads(sf.src.read_bytes(),parse_float=Decimal)
    for field in ['length_E','tau_L']:
        raw=[tuple(map(F,r[field])) for r in rows]
        assert all(max(v)-min(v)<1 for v in zip(*raw))
        for name,g in [('labels',oriented),('labels+reflection',sym)]:
            m={i:moment([raw[j] for j in I]) for i,I in g.items()}
            lo,hi,ker=bounds(m)
            print(field,name,len(g),'lo',fmt(lo),'hi',fmt(hi),'max pair kernel',float(ker))
            if field=='length_E':
                assert hi[0]<F(-5,100000) and ker<F(-5,100000)
            if name=='labels+reflection':
                assert hi[0]<0 and ker<0
            if field=='tau_L' and name=='labels':
                assert hi[0]>0
        # Remove the symmetry assumption. Two selected histories can suffice.
        x0,y0=raw[0]
        plus=next(j for j,(x,y) in enumerate(raw) if (x-x0)*(y-y0)>F(1,1000))
        x,y=raw[plus]
        print(field,'unrestricted positive pair 0,',plus,'cov',float((x-x0)*(y-y0)/4))
    print('PASS')
if __name__=='__main__':main()
