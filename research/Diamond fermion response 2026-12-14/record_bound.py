"""Finite checks for the conditional rate bound in Record bound.md. Python standard library."""
from fractions import Fraction as F
from itertools import product
from math import comb
from cmath import exp, pi

# Explicit number-conserving fermion bilinear on a four-neighbor, two-spin star.
# Units of 1/4 make the entire check integer arithmetic.
def action(state):
    v={}
    for j in range(8):
        if not (state >> j)&1: continue
        mid=state^(1<<j)
        for i in range(j%2,8,2):
            if (mid >> i)&1: continue
            sign=(-1)**((mid&((1<<i)-1)).bit_count()+(mid&((1<<j)-1)).bit_count())
            target=mid|(1<<i)
            v[target]=v.get(target,0)+sign*(4*int(i==j)-1)
    return v

N=[action(j) for j in range(256)]
for j,row in enumerate(N):
    for i,val in row.items():
        assert N[i].get(j,0)==val
    # Particle-hole conjugation c -> c^dagger with vacuum mapped to filled:
    # |j> -> (-1)^sum(occupied indices) |complement j>.
    phase=lambda k:(-1)**sum(i for i in range(8) if (k>>i)&1)
    for i in set(row) | {255-k for k in N[255-j]} | {j}:
        assert phase(j)*phase(i)*N[255-j].get(255-i,0)==24*(i==j)-row.get(i,0)
    # The number spectrum must lie in {0,...,6}. Check the annihilating polynomial.
    v={j:1}
    for n in range(7):
        t={}
        for k,a in v.items():
            t[k]=t.get(k,0)-4*n*a
            for i,b in N[k].items():
                t[i]=t.get(i,0)+b*a
        v={k:a for k,a in t.items() if a}
    assert not v
assert N[0]=={} and N[255]=={255:24}
print("256 star basis states: exact particle-hole sign and number polynomial passed")

# Check the star sum on a periodic diamond sublattice against the Wilson Fourier symbol.
L=3
sites=list(product(range(L),repeat=3))
offsets=[(0,0,0),(1,0,0),(0,1,0),(0,0,1)]
def phase(k,x):
    return exp(2j*pi*sum(i*j for i,j in zip(k,x))/L)
for side in (1,-1):
    for k in sites:
        phi={x:phase(k,x) for x in sites}
        total=dict.fromkeys(sites,0j)
        for b in sites:
            star=[tuple((i+side*j)%L for i,j in zip(b,o)) for o in offsets]
            avg=sum(phi[x] for x in star)/4
            for x in star: total[x]+=phi[x]-avg
        factors=[phase(k,o) for o in offsets]
        W=sum(1-(u*v.conjugate()).real for i,u in enumerate(factors) for v in factors[:i])
        assert max(abs(total[x]-W*phi[x]/2) for x in sites)<1e-12
print("Both sublattices: all 27 Fourier modes passed")

# Port phases at k.a_i = i*pi/2 (i=1,2,3). A common phase e^(i*pi/4)
# enforces product one. Then z^4=-1, so the improved vector is 5/6 times
# the original. Use the reduced Gaussian integers to check the null vector.
z=(1,1j,-1,-1j)
dirs=((1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1))
V=[sum(a*x[j] for a,x in zip(z,dirs)) for j in range(3)]
assert sum(z)==0 and sum(a*a for a in V)==0 and sum(abs(a)**2 for a in V)>0
assert all(a**4==1 for a in z)
assert sum(1-(x*y.conjugate()).real for i,x in enumerate(z) for y in z[:i])==8
print("Exact extra branch at W=8 passed for both spatial prescriptions")

for g in (6,18):
    assert sum(comb(g,n) for n in range(g+1))==2**g
    for R in (F('0.2683'),F('0.2732')):
        for span in (1,2):
            s=F(span,g)
            spectrum=[1-s*n for n in range(g+1)]
            assert min(spectrum)==1-span and max(spectrum)==1
            assert F(8)*R*s<1
            target=F('0.168')/R
            print(f'g={g} factor={float(R)} span={span} r_max={float(R*s):.6f}'
                  f' 8*r_max={float(8*R*s):.5f} minimum rate multiple at 0.168={float(target/s):.3f}')
    for s in (F(1,5),F(3,5),F(1)):
        assert 2*s-(1-(1-s)**2)==s*s
        # One uniform mode chosen per event at g times the rate.
        for n in range(g+1):
            assert g*(1-((g-n)+n*(1-s))/g)==s*n
print("Conditional rate bounds and independent-mode construction passed")
