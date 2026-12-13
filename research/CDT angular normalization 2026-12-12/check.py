"""Independent alpha=7 angular check. No simulation or file I/O. Python 3 + SymPy."""
from collections import Counter
from itertools import combinations, product
from math import acos, log, pi, fsum
import sympy as s

# Certify the six-decimal angle brackets from rational cos^2 via Taylor bounds.
brackets={}
def enclose(c,theta):
    def series(x,n):
        return sum((-1)**k*x**(2*k)/s.factorial(2*k) for k in range(n+1))
    i=int(theta*10**6)
    lo,hi=s.Rational(i,10**6),s.Rational(i+1,10**6)
    assert 0<lo<hi<s.Rational(157,100) and c>0
    assert series(lo,9)**2 > c**2 > series(hi,10)**2 and series(lo,9)>0
    brackets[theta]=(i,i+1)

def simplex(p, D):
    # Vertex 4 is the origin. Normal dot products follow from barycentric gradients.
    def d(i,j):
        return 0 if i==j else (1 if (i<p)==(j<p) else 7)
    g=s.Matrix(4,4,lambda i,j:s.Rational(d(i,4)+d(j,4)-d(i,j),2))
    B=s.eye(4).col_join(-s.ones(1,4))
    H=B*g.inv()*B.T
    angles={}
    z=s.Integer(1)
    for i,j in combinations(range(5),2):
        h=tuple(k for k in range(5) if k not in (i,j))
        sl=len({k<p for k in h})==1
        ch=1 if sl else 3
        c=s.simplify(-H[i,j]/s.sqrt(H[i,i]*H[j,j]))
        angles[h]=(ch,acos(float(c)))
        enclose(c,angles[h][1])
        # e^(2 i theta) = a + b sqrt(-D) with a,b rational.
        a,b=s.simplify(2*c*c-1),s.simplify(2*c*s.sqrt((1-c*c)/D))
        assert a.is_Rational and b.is_Rational and a*a+D*b*b==1
        z=s.expand(z*(a+s.I*b*s.sqrt(D))**ch)
    assert s.im(z)!=0 and s.simplify(z*s.conjugate(z))==1
    print(p, 'nonreal phase in Q(sqrt(-%d))'%D, 'imaginary sign',s.sign(s.im(z)))
    return angles,fsum(ch*t for ch,t in angles.values())/(2*pi)

A,U=simplex(4,159)
B,V=simplex(3,231)
x,y=4-U,6-V
print('S41, S32',U,V,'Delta, k0',log(2)*(y-x),6*log(2)*(1-y+x))
assert abs(log(2)*(y-x)-0.326138328034)<1e-11
for ch in (1,3):
    angles=sorted({t for h,t in [*A.values(),*B.values()] if h==ch})
    gap=min((abs(2*pi-sum(n*t for n,t in zip(counts,angles))),counts)
            for counts in product(*(range(int(2*pi/t)+2) for t in angles)))
    print('channel, angles, relaxed gap and counts',ch,angles,gap)
    assert gap[0]>.02
    # Units 1e-6 rad. 6283185 < 2*pi*10^6 < 6283186.
    assert all(17*brackets[t][0]>6283186+20000 for t in angles)
    for counts in product(range(17),repeat=len(angles)):
        lo,hi=(sum(n*brackets[t][i] for n,t in zip(counts,angles)) for i in (0,1))
        assert hi<6283185-20000 or lo>6283186+20000

def family(m,n,T):
    # n copies of C_m * C_m joined along disjoint left/right tetrahedra
    v,t=n*(2*m-4)+4,n*(m*m-2)+2
    N,P,Q=T*v,2*T*t,2*T*t
    moves=round(-(6*N+x*P+y*Q)/(6+6*x))
    assert 0<=moves<=T*t
    return N+moves,P+6*moves,Q,moves

def build(m,n,T,moves):
    sphere=set()
    for j in range(n):
        label=list(range(2*m*j,2*m*(j+1)))
        if j:
            sphere.remove(right)
            for i,k in zip((0,1,m,m+1),right):
                label[i]=k
        for a,b in product(range(m),repeat=2):
            if j and a==b==0: continue
            face=tuple(sorted(label[i] for i in (a,(a+1)%m,m+b,m+(b+1)%m)))
            assert face not in sphere
            sphere.add(face)
            if a==b==m//2: right=face
    assert len(sphere)==n*(m*m-2)+2
    top=set()
    for time,f in product(range(T),sorted(sphere)):
        lo=[(time,i) for i in f]
        hi=[((time+1)%T,i) for i in f]
        for k in range(4):
            top.add(tuple(sorted(lo[:k+1]+hi[k:])))
    pairs={}
    for simplex in top:
        for tet in combinations(simplex,4):
            if len({t for t,i in tet})==1:
                pairs.setdefault(tet,[]).append(simplex)
    assert len(pairs)==T*len(sphere) and all(len(v)==2 for v in pairs.values())
    for j,tet in enumerate(sorted(pairs)[:moves]):
        extra=(tet[0][0],2*m*n+j)
        for old in pairs[tet]:
            top.remove(old)
            for z in tet:
                top.add(tuple(sorted((set(old)-{z})|{extra})))
    return top

def verify(top):
    facets=Counter()
    vertices=set()
    P=Q=0
    hinges=Counter()
    for simplex in top:
        vertices.update(simplex)
        facets.update(combinations(simplex,4))
        counts=Counter(t for t,i in simplex)
        assert len(counts)==2
        main,p=counts.most_common(1)[0]
        assert p in (3,4)
        P+=p==4
        Q+=p==3
        ordered=sorted(simplex,key=lambda z:z[0]!=main)
        for indices,(ch,t) in (A if p==4 else B).items():
            h=tuple(sorted(ordered[i] for i in indices))
            assert ch==(1 if len({i for i,j in h})==1 else 3)
            hinges[h]+=t
    assert set(facets.values())=={2}
    turn=fsum((1 if len({i for i,j in h})==1 else 3)*(2*pi-t) for h,t in hinges.items())/(2*pi)
    return (len(vertices),P,Q),turn

for m in (12,16):
    for n in (3,100,10000):
        N,P,Q,k=family(m,n,4)
        R=6*N+x*P+y*Q
        if n==3:
            actual,turn=verify(build(m,n,4,k))
            assert actual==(N,P,Q) and abs(turn-R)<1e-9
            print('independent hinge sum vs counts',actual,turn,R,'moves',k)
        print('m, n, R/N4, 10% excess b log-weight/N4',m,n,R/(P+Q),log(2)*(R-.1*(U*P+V*Q))/(P+Q))
    lam=(2*(U+V-10)-6*(2*m-4)/(m*m-2))/(6+6*x)
    print('limiting moves per original tetrahedron, N32/N41',lam,1/(1+3*lam))
