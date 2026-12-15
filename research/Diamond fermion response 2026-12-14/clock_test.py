"""Small deterministic tests of the conditional one-layer and one-star arguments."""
from math import exp, factorial, log, isclose
from fractions import Fraction as F
from itertools import combinations, product

def close(x,y):
    assert isclose(x,y,rel_tol=2e-13,abs_tol=2e-14),(x,y)

# Synthetic two-state electric spectrum. Its tilted intensities 0.5 and 1.5
# at equal weights have mean one and variance 1/4. The prior mean is five.
# This is a diagnostic fixture, not a fitted gauge spectrum.
a=(.1,.3)
rho=5
w=tuple(exp(rho*(1-x)) for x in a)
def raw(z):
    return sum(wi*exp(rho*(z*x-1)) for wi,x in zip(w,a))
def Fcount(k):
    return raw(k)/raw(1)
counts=[sum(wi*exp(-rho)*(rho*x)**n/factorial(n) for wi,x in zip(w,a))/raw(1)
        for n in range(50)]
close(sum(counts),1)
close(sum(n*p for n,p in enumerate(counts)),1)
close(sum((n-1)**2*p for n,p in enumerate(counts)),1.25)
for k in (-1,-.6,0,.3,.9,1):
    close(Fcount(k),sum(p*k**n for n,p in enumerate(counts)))
    assert -log(Fcount(k))<=1-k+1e-13
print("Poisson mixture, count moments and signed Jensen bound passed")
print("normalized costs at k=0,-1:",-log(Fcount(0)),-log(Fcount(-1)))

# For a single star, isotropically erase a uniformly chosen subset of modes.
# Exact one- and two-excitation losses. Two-particle equality for a Poisson
# clock requires at most one erased mode per event.
for g in (6,18):
    for r in (0,1,2,g):
        subsets=list(combinations(range(g),r))
        s=F(sum(0 in sub for sub in subsets),len(subsets))
        d2=F(sum(0 in sub or 1 in sub for sub in subsets),len(subsets))
        assert s==F(r,g) and 2*s-d2==F(r*(r-1),g*(g-1))
        assert (2*s==d2)==(r<=1)
        if r:
            assert Fcount(1-float(d2))>Fcount(1-float(s))**2
    for span in (1,2):
        s=F(span,g)
        for n in range(g+1):
            # Choose one mode uniformly. Its multiplier is 1-span when occupied.
            k=F((g-n)+(1-span)*n,g)
            assert (1-k)==n*s
            close(exp(float(k-1)),exp(-float(s))**n)
    print("g",g,"shared mark, single-mode saturation and mixing checks passed")

# Simultaneous diagonalization of two commuting, overlapping electric weights.
# Check the positive mixture formula even with a nondiagonal outside amplitude.
base=(.4,.6)
rates=(2.,3.)
spec=((.8,.1),(.2,.5))
def layer(z):
    return sum(b*exp(sum(t*(x*k-1) for t,x,k in zip(rates,row,z)))
               for b,row in zip(base,spec))
post=[b*exp(sum(t*(x-1) for t,x in zip(rates,row)))/layer((1,1)) for b,row in zip(base,spec)]
mean=[sum(wi*row[j]*rates[j] for wi,row in zip(post,spec)) for j in range(2)]
for z in product((-1.,0.,.5,1.),repeat=2):
    assert -log(layer(z)/layer((1,1)))<=sum(t*(1-k) for t,k in zip(mean,z))+1e-12
print("Correlated two-site layer passed")
