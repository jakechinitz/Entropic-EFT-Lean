"""Recount H.15's finite slab family and check every action increment.
The family is the staircase family of causal_boundary_transfer.py plus
one legal 2-to-4 move. This is a deterministic combinatorial check.
"""
from collections import Counter, defaultdict
from itertools import combinations, permutations
import mpmath as m

def seed(order, left, right):
    cells=set()
    for tet in combinations(order,4):
        for i in range(4):
            cells.add(frozenset(tet[:i+1]+tuple(6+j for j in tet[i:])))
    for time,active in enumerate((left,right)):
        if active:
            face=set(range(6*time,6*time+4))
            owner,=[s for s in cells if face<=s]
            cells.remove(owner)
            for vertex in face:
                cells.add((owner-{vertex})|{6*time+5})
    return frozenset(cells)

def legal_moves(S):
    owners=defaultdict(list)
    edges=set()
    for s in S:
        for x in s:
            owners[s-{x}].append(s)
        edges.update(frozenset(pair) for pair in combinations(s,2))
    for face,L in owners.items():
        if len(L)!=2:
            continue
        edge=(L[0]|L[1])-face
        if edge in edges or len({v//6 for v in edge})<2:
            continue
        yield (S-set(L))|{(face-{x})|edge for x in face}

def counts(S):
    h={frozenset(t) for s in S for t in combinations(s,3)}
    spatial=sum(len({v//6 for v in t})==1 for t in h)
    n41=sum(sum(v//6 for v in s) in (1,4) for s in S)
    return spatial,len(h)-spatial,n41,len(S)-n41

base=counts(seed(range(5),False,False))
print("reference (spatial,mixed,41,32)",base)
for i,j in ((0,0),(1,0),(0,1),(1,1)):
    k=i+j
    seeds={seed(o,i,j) for o in permutations(range(5))}
    moves={z for s in seeds for z in legal_moves(s)}
    assert seeds.isdisjoint(moves)
    print((i,j),len(seeds),len(moves))
    assert (len(seeds),len(moves))==(120,1800+72*k)
    for f,T in enumerate((seeds,moves)):
        bins=Counter(counts(s) for s in T)
        assert len(bins)==1
        assert next(iter(bins))==tuple(b+d for b,d in zip(base,(6*k,4*k+4*f,3*k,2*f)))

m.mp.dps=60
def wedge(p,m=m):
    q=5-p
    h2=7-m.mpf(p-1)/(2*p)-m.mpf(q-1)/(2*q)
    def gram(i,j):
        a,b=(p if k<p else q for k in (i,j))
        if a!=b:
            return -1/(a*b*h2)
        return 2*((i==j)-m.mpf(1)/a)+1/(a*a*h2)
    def contribution(i,j):
        n=p-(i<p)-(j<p)
        c=-gram(i,j)/m.sqrt(gram(i,i)*gram(j,j))
        return (1 if n in (0,3) else 3)*m.atan2(m.sqrt(1-c*c),c)
    return sum(contribution(i,j) for i,j in combinations(range(5),2))
iv=m.iv
iv.dps=35
beta_i=iv.log(2)/(2*iv.pi)
ri=iv.exp(beta_i*(30*iv.pi-3*wedge(4,iv)))
ti=iv.exp(beta_i*(24*iv.pi-2*wedge(3,iv)))
print("interval checks",ri,ti)
assert ri>iv.mpf('2.82055996209') and ri<iv.mpf('2.82055996211')
assert ti>iv.mpf('0.9581725368') and ti<iv.mpf('0.9581725369')
beta=m.log(2)/(2*m.pi)
r=m.exp(beta*(30*m.pi-3*wedge(4)))
t=m.exp(beta*(24*m.pi-2*wedge(3)))
def slab(k):
    return r**k*(120+(1800+72*k)*t)
a,b=slab(0)/slab(2),slab(1)/slab(2)
D=m.sqrt((1-a)**2+4*b*b)
L=m.log((1+a+D)/(D-1-a))
W=4*b*b/D**2
P=W*m.sin(L)**2
for name in ('r','t','a','b','D','L','W','P'):
    print(name, m.nstr(globals()[name],32))
assert abs(a-m.mpf("0.11695083113895063"))<m.mpf("1e-14")
assert abs(b-m.mpf("0.34220318033747954"))<m.mpf("1e-14")
# Exact upper envelope from the Lean bound, homogeneous examples below.
rho=m.sqrt(105**5*(m.mpf(2)/147)**8)
print("amplitude bound",m.nstr(rho,14))
u=m.cos(L)+1j*(a-1)/D*m.sin(L)
v=1j*2*b/D*m.sin(L)
U=m.matrix([[u,v],[-v.conjugate(),u.conjugate()]])
assert m.norm(U.H*U-m.eye(2))<m.mpf('1e-53')
print("intervals   aligned     disjoint      bounded complex overlap")
states=[m.matrix([[1,0],[0,0]]) for _ in range(3)]
for n in range(101):
    p=[z[0,0].real for z in states]
    assert abs(p[0]-(1-W*m.sin(n*L)**2))<m.mpf('1e-53')
    assert abs(p[1]-(1+(1-2*P)**n)/2)<m.mpf('1e-53')
    assert max(abs(j-m.mpf('.5')) for j in p[1:])<=m.mpf('.91')**n/2
    if n in (0,1,2,5,10,20,50,100):
        print(n,*[m.nstr(z,12) for z in p])
    for j,g in enumerate((1,0,rho*m.exp(1j*n))):
        z=U*states[j]*U.H
        z[0,1]*=g
        z[1,0]*=m.conj(g)
        states[j]=z
