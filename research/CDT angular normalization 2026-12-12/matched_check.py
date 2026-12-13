"""Small deterministic S1 x S3 fixtures. Python standard library, no simulation.
Use length squared 1 and x. For the geometric action only, continue x to -7
in the upper half plane. No complex dimension is assigned to a bond."""
from collections import Counter, defaultdict
from itertools import combinations
from math import pi, log, sqrt, exp, fsum
import cmath

def closed(m,n,move=False):
    # C_m * C_n triangulates S^3; split every prism over one time edge.
    top=set()
    for i in range(m):
        for j in range(n):
            f=sorted([i,(i+1)%m,m+j,m+(j+1)%n])
            for t in range(4):
                lo=[(t,k) for k in f]
                hi=[((t+1)%4,k) for k in f]
                for k in range(4):
                    top.add(tuple(sorted(lo[:k+1]+hi[k:])))
    if move:
        tet={(0,j) for j in (0,1,m,m+1)}
        pair=[s for s in top if tet.issubset(s)]
        assert len(pair)==2
        for s in pair:
            top.remove(s)
            for j in tet:
                top.add(tuple(sorted(set(s)-{j}|{(0,m+n)})))
    return top

# Order: spatial 41, spatial 32, mixed 41, mixed 32 opposite two
# majority vertices, mixed 32 opposite one vertex of each slice.
def angles(x):
    s=cmath.sqrt
    return tuple(map(cmath.acos, [1/s(24*x-8), (6*x-5)/(6*x-2),
                   (2*x-1)/(6*x-2),(4*x-3)/(4*(2*x-1)),
                   1/(2*s(2)*s(2*x-1)*s(3*x-1))]))

def inspect(top):
    nodes=set()
    facets=Counter()
    stars=defaultdict(Counter)
    halves=defaultdict(Counter)
    P=Q=0
    for s in top:
        nodes.update(s)
        facets.update(combinations(s,4))
        ts=Counter(t for t,_ in s)
        assert len(ts)==2 and (max(ts)-min(ts)) in (1,3)
        major,p=ts.most_common(1)[0]
        assert p in (3,4)
        P+=p==4
        Q+=p==3
        for h in combinations(s,3):
            j=sum(t==major for t,_ in h)
            if j==3: k=0 if p==4 else 1
            elif p==4: k=2
            else: k=3 if j==1 else 4
            stars[h][k]+=1
            if j==3:
                side=(next(t for t in ts if t!=major)-major)%4
                halves[h,side][k]+=1
    assert set(facets.values())=={2}
    N=len(nodes)
    # Direct incidence counts, without substituting the CDT identities.
    sl=[v for h,v in stars.items() if len({t for t,_ in h})==1]
    tl=[v for h,v in stars.items() if len({t for t,_ in h})==2]
    assert len(sl)+len(tl)==len(stars)
    assert all(v[0]==4 and set(v)<={0,1} for v in sl)
    assert len(halves)==2*len(sl)
    for (_,side),v in halves.items():
        assert side in (1,3) and v[0]==2 and set(v)<={0,1}
        theta=sum(a*angles(L)[k] for k,a in v.items())
        assert abs(theta.real-pi)<1e-13
        # Separate the independently imposed unit-modulus requirement
        # from the half-state identity that follows at the resulting rate.
        beta=log(2)/(2*theta.real)
        assert abs(abs(cmath.exp(-beta*theta))**2-.5)<1e-14
    assert (len(sl),len(tl))==(P,2*N+P+2*Q)
    H=len(sl)+3*len(tl)
    assert H==6*N+4*P+6*Q
    hist=sum(stars.values(),Counter())
    assert [hist[i] for i in range(5)]==[4*P,Q,6*P,3*Q,6*Q]
    return (N,P,Q,H),sl,tl

def deficit(stars,ang):
    return [2*pi-sum(v*ang[i] for i,v in h.items()) for h in stars]

def total(sl,tl,x):
    ang=angles(x)
    pieces=deficit(sl,ang)+[cmath.sqrt((4*x-1)/3)*d for d in deficit(tl,ang)]
    return complex(fsum(z.real for z in pieces),fsum(z.imag for z in pieces))

E=7
L=7*cmath.exp(1j*pi)
a=angles(E)
u=(4*a[0]+18*a[2]).real/(2*pi)
v=(a[1]+9*a[3]+18*a[4]).real/(2*pi)
assert abs(u-4.501339464190723)<1e-13 and abs(v-6.030821315692526)<1e-13
A,B=sqrt(53)/96,sqrt(77)/96
det=u*B-v*A
assert det<-.04
print('U,V, volume determinant',u,v,det)
g=[inspect(closed(*args)) for args in [(4,9),(6,6),(4,9,True),(4,10)]]
R=[]
for counts,sl,tl in g:
    N,P,Q,H=counts
    eu=total(sl,tl,E)
    lor=total(sl,tl,L)
    assert abs(eu/(2*pi)-(H-u*P-v*Q))<1e-10
    assert abs(lor.real)<1e-9
    # Local phase condition concerns only the spatial channel.
    assert max(abs(d.real) for d in deficit(sl,angles(L)))<1e-12
    assert max(abs(d.imag) for d in deficit(tl,angles(L)))<1e-12
    R.append(eu.real/(2*pi))
    print('N P Q H',counts,'spatial 32 incidence histogram',dict(sorted(Counter(h[1] for h in sl).items())),
          'sum of deficits in turns',round(R[-1],10))
assert [s[0][:3] for s in g]==[(52,288,288),(48,288,288),(53,294,288),(56,320,320)]
dH=g[0][0][-1]-g[1][0][-1]
assert dH==24 and abs(R[0]-R[1]-dH)<1e-10
# Compare the continued geometric actions at interior points of the path.
worst=0
for j in range(65):
    x=7*cmath.exp(1j*pi*j/64)
    change=(total(*g[0][1:],x)-total(*g[1][1:],x))/(2*pi)
    worst=max(worst,abs(change-8*cmath.sqrt((4*x-1)/3)))
assert worst<1e-10
print('65-point path maximum absolute difference in turns',worst)
print('spatial half-stars checked',sum(2*len(s) for _,s,_ in g))
print('microscopic ratio',2**dH,'inferred rate',dH*log(2)/(2*pi*(R[0]-R[1])))
for f in (.9,1,1.1):
    w=f*log(2)
    mismatch=exp((w-log(2))*dH)
    mod=2*exp(-w)
    print('rate multiple, geometric/count ratio, spatial modulus',f,mismatch,mod)
    assert (abs(mismatch-1)<1e-10)==(f==1)
    # A single physical-volume shift chosen to hide a wedge shift in
    # the 2->8 comparison fails on the change in prism count.
    D=w-log(2)
    F=-D*u/A
    assert abs(6*(D*u+F*A))<1e-13
    miss=32*(D*(u+v)+F*(A+B))
    print('second residual in log weight after volume adjustment',miss)
    assert (abs(miss)<1e-10)==(f==1)
    # A real residual assigned to the measure instead gives a pure
    # curvature phase at every rate on spatial hinges.
    for j in range(5):
        theta=4*angles(L)[0]+j*angles(L)[1]
        amplitude=2*cmath.exp(-w*theta/(2*pi))
        assert abs(abs(amplitude)-mod)<1e-12
        assert abs(abs(amplitude/mod)-1)<1e-12
    # Negative control: two unconstrained type fugacities hide any change
    # to the wedge coefficient when the binary trace remains fixed.
    for (N,P,Q,H),_,_ in g:
        corrected=log(2)*H-w*(u*P+v*Q)+(w-log(2))*(u*P+v*Q)
        assert abs(corrected-log(2)*(H-u*P-v*Q))<1e-10
        # An independent vertex term as well can even hide the change
        # in geometric curvature rate. Its sign follows pair_iff in Lean.
        shifted=w*(H-u*P-v*Q)+(log(2)-w)*(6*N+(4-u)*P+(6-v)*Q)
        assert abs(shifted-log(2)*(H-u*P-v*Q))<1e-10
print('PASS including both measure controls')
