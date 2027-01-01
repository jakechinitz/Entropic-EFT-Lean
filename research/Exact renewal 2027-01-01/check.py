"""Independent enumeration, shell tests and a deliberately approximate readout."""
from collections import Counter, defaultdict
from decimal import Decimal as D, getcontext
from fractions import Fraction
from itertools import permutations, product
from math import gcd
getcontext().prec=65
labels=range(-3,4)
states=list(permutations(labels,4))
def level(s):
    return 144-sum(s)**2+sum(i*i for i in s)

shells=Counter()
tags=defaultdict(Counter)
for s in states:
    # The rank of the port order is independent of the unordered set.
    perm=tuple(sorted(range(4),key=s.__getitem__))
    rank=list(permutations(range(4))).index(perm)
    for orientation in (0,1):
        label=2*rank+orientation
        k=level(s)
        shells[k]+=1
        tags[k][label]+=1
assert len(states)==840 and sum(shells.values())==1680
assert all(len(h)==48 and len(set(h.values()))==1 for h in tags.values())
print("3K^2  states  count per tag")
for k,m in sorted(shells.items()):
    print(k,m,tags[k][0])
block=Counter({0:1})
for n in range(1,9):
    new=Counter()
    for j,u in block.items():
        for k,m in shells.items():
            new[j+k]+=u*m
    block=new
    g=gcd(*block.values())
    assert g==block[170*n]==48**n
    assert sum(block.values())==1680**n
    print("ticks",n,"shells",len(block),"gcd",g,"v2",(g & -g).bit_length()-1)

def weights(eta):
    return {k:(-D(k)*eta/3).exp() for k in shells}

def residual(eta):
    return sum(shells[k]*p*(eta*k/3-D('1.5')) for k,p in weights(eta).items())
lo,hi=D("0.0298668443934"),D("0.0298668443936")
assert residual(lo)<0<residual(hi)
for _ in range(120):
    mid=(lo+hi)/2
    if residual(mid)<0:
        lo=mid
    else:
        hi=mid
eta=(lo+hi)/2
print("stationary parameter, numerical only",str(eta)[:35])
w=weights(eta)
Z=sum(shells[k]*p for k,p in w.items())
# An approximate readout allocating first the heaviest remaining state
# to the lightest bin. No optimality claim.
for bits in (4,5,6,8,10):
    bins=[D(0)]*(2**bits)
    for k,m in sorted(shells.items()):
        for _ in range(m):
            i=min(range(len(bins)),key=bins.__getitem__)
            bins[i]+=w[k]/Z
    tv=sum(abs(p-1/D(len(bins))) for p in bins)/2
    print("greedy output bits",bits,"TV",f"{tv:.8E}")
# No energy dependence for the exact readout.
for eta in [D(0),eta,D("1.25")]:
    w=weights(eta)
    counts=[sum(tags[k][t]*w[k] for k in tags) for t in range(48)]
    assert len(set(counts))==1
print("48 tags equiprobable in every shell, all tested temperatures")

def observe(x,word,q):
    out=[]
    for b in word:
        x=2*x+b
        out.append(int(x//1)%q)
    return tuple(out),x%1
for q,n in [(16,3),(48,2)]:
    for x in (Fraction(0),Fraction(1,3),Fraction(7,19)):
        words=set()
        for w in product(range(q), repeat=n):
            obs,fine=observe(x,w,q)
            assert fine==(2**n*x)%1
            words.add(obs)
        assert len(words)==q**n
        print("wall",q,n,"initial",x,"distinct words",len(words),"residual",(2**n*x)%1)

print("Optimal skip test with total energy shells")
w=weights((lo+hi)/2)
Z=sum(shells[k]*p for k,p in w.items())
H=-sum(shells[k]*p/Z*(p/Z).ln() for k,p in w.items())/D(2).ln()
print("entropy bits per oriented tick",f"{H:.12f}")
block=Counter({0:1})
for n in range(1,65):
    new=Counter()
    for j,u in block.items():
        for k,m in shells.items():
            new[j+k]+=u*m
    block=new
    if n not in [1,2,4,8,16,32,64]:
        continue
    pw={k:(-D(k)*(lo+hi)/6).exp()/Z**n for k in block}
    assert abs(sum(block[k]*p for k,p in pw.items())-1)<D("1e-56")
    for bits in ([4,5,6,7,8,9,10] if n==1 else [9*n,10*n]):
        out=2**bits
        skip=sum((block[k]%out)*p for k,p in pw.items())
        each=sum((block[k]//out)*p for k,p in pw.items())
        assert abs(out*each+skip-1)<D("1e-56")
        print(f"n={n:2} bits={bits:3} skip={float(skip):.10g} accepted bits/tick={float(bits*out*each/n):.9g}")

# Ordered scalar detector, one fair bit on nonconstant dyadic words.
P={k:shells[k]*w[k]/Z for k in shells}
assert abs(sum(P.values())-1)<D("1e-60")
def sign(z):
    if len(z)==1:
        return 0
    a,b=z[:len(z)//2],z[len(z)//2:]
    return (1 if a>b else -1) if a!=b else sign(a)

print("Ordered scalar comparison")
for n in (1,2,4,8,16,32):
    fail=sum(p**n for p in P.values())
    if n<=4:
        check=Counter()
        for z in product(shells,repeat=n):
            mult=1
            for a in z:
                mult*=shells[a]
            b=sign(z)
            assert (b==0)==(len(set(z))==1)
            check[sum(z),b]+=mult
        assert all(check[k,1]==check[k,-1] for k,b in check)
    print(n,"skip",f"{fail:.11g}")

# Exact half-sector detector with negative, positive and dyadic launches.
trials=0
for d in range(1,34):
    for a in range(-d,d+1):
        x=Fraction(a,d)
        u=(2*x)%1
        for q in (16,48):
            phase=x
            decoded=0
            for n in range(1,33):
                kick=((n**3+5*a)%q)-q//2
                phase=2*phase+kick
                decoded=2*decoded+int(phase%1>=Fraction(1,2))
                assert decoded==(2**n*u)//1
                assert 0<=u-Fraction(decoded,2**n)<Fraction(1,2**n)
                trials+=1
print("Exact half-sector reconstructions checked",trials)
