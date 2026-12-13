"""Exact incidence certificates for the conditional order-weight theorem.
No geometric weight evaluations. Run python -B order_rigidity.py.
"""
import sys
sys.dont_write_bytecode=True
from slab_classes import cb,features6
from itertools import combinations,permutations
from collections import Counter,defaultdict
import sympy as sp

def middle(h,k):
    return Counter(Counter(f for s in h for f in combinations(s,k) if f[0][0]!=f[-1][0]).values())
def bd(h):
    n=Counter(f for c in h for f in combinations(c,4))
    assert set(n.values())=={1,2}
    out={f for f,v in n.items() if v==1}
    assert all(f[0][0]==f[-1][0]!=1 for f in out)
    return out
def prism(m):
    # Boundary of a bipyramid on an m-gon, suspended again to a 3-sphere.
    y=m; z=m+1; x=m+3
    h=set()
    for i in range(m):
        for pole in (y,z):
            for apex in (m+2,x):
                tet=sorted([i,(i+1)%m,pole,apex])
                for j in range(4):
                    for t in (0,2):
                        h.add(tuple(sorted([(1,k) for k in tet[:j+1]]+[(t,k) for k in tet[j:]])))
    assert len(h)==32*m
    return h
def star(h,tet,v,x):
    T={(1,j) for j in tet}
    old={s for s in h if T<=set(s)}
    assert old=={tuple(sorted(T|{(s,x)})) for s in (0,2)}
    new={tuple(sorted((set(s)-{i})|{(1,v)})) for i in T for s in old}
    assert len(new)==8 and not (new&h)
    return (h-old)|new
def diff(hs,k):
    z=Counter()
    for h,sign in zip(hs,[1,-1,-1,1]):
        for u,v in middle(h,k).items():z[u]+=sign*v
    return {i:j for i,j in z.items() if j}
def mixed(m,samepole):
    x=m+3;y=m
    T=(x,y,0,1);U=(x,y if samepole else y+1,2,3)
    h=prism(m)
    a=star(h,T,m+4,x);b=star(h,U,m+5,x)
    z=star(a,U,m+5,x)
    assert z==star(b,T,m+4,x)
    H=[h,a,b,z]
    assert all(bd(w)==bd(h) for w in H)
    # Affected mixed edges are the four edges from the apex to T.
    # Affected old triangles are the six containing two vertices of T.
    def degree(v):return sum({(1,v),(2,x)}<=set(s) for s in h)
    assert degree(x)==2*m
    shared=[2*m]+([degree(y)] if samepole else [])
    assert min(shared)>=8
    expected=Counter()
    for k in shared:expected.update({k:2,k+2:-4,k+4:2})
    assert diff(H,2)=={i:j for i,j in expected.items() if j}
    assert diff(H,3)==({m:2,m+1:-4,m+2:2} if samepole else {})
    return shared
def certificate():
    # Same seed, same removed tetrahedron type, two different insertion sites.
    target={(1,0,0),(0,0,1),(0,1,-2)}
    hits={}; D=set();count=0;seeds=0
    for l,u in [(0,0),(0,1),(1,0),(1,1)]:
        for order in permutations(range(5)):
            h=frozenset(tuple(v if v<5 else v+1 for v in s) for s in cb.host.staircase(order))
            if l:h=cb.refine_boundary(h,False)
            if u:h=cb.refine_boundary(h,True)
            seeds+=1; groups=defaultdict(list)
            for a in cb.neighbours(h):
                count+=1
                s,t=h-a;f=tuple(sorted(set(s)&set(t)))
                k=sum(v<6 for v in f)
                assert 1<=k<=3 and cb.host.boundary(a)==cb.host.boundary(h)
                tri,edge=map(dict,features6(a))
                assert set(tri)<=set(range(3,9)) and set(edge)<=set(range(4,17,2))
                X=[tri.get(i,0) for i in range(3,9)]+[edge.get(i,0) for i in range(4,17,2)]
                P=sum(sum(v<6 for v in c) in (1,4) for c in a)
                Q=len(a)-P
                E=sum(edge.values());F=sum(tri.values())
                assert 2*(F-E)==2*P+3*Q
                assert sum(i*j for i,j in tri.items())==6*P+9*Q
                assert sum(i*j for i,j in edge.items())==4*P+6*Q
                for g,Y in groups[k]:
                    d=tuple(i-j for i,j in zip(X,Y))
                    D.add(d)
                    for sign in (1,-1):
                        key=(sign*d[0],sign*d[6],sign*d[7])
                        if key in target and key not in hits:
                            hits[key]=((l,u),order,(f,g) if sign==1 else (g,f),tuple(v*sign for v in d))
                groups[k].append((f,X))
    assert hits.keys()==target
    for key in sorted(hits):print('residual (triangle3,edge4,edge6)',key,'boundary, order, removed faces, difference',hits[key])
    J=sp.Matrix(sorted(D))
    assert J.rank()==9
    for v in [[1]*6+[0]*7,list(range(3,9))+[0]*7,[0]*6+[1]*7,[0]*6+list(range(4,17,2))]:
        assert (J*sp.Matrix(v)).is_zero_matrix
    print('seeds',seeds,'insertions',count,'rank',J.rank(),'nullity',J.cols-J.rank())
if __name__=='__main__':
    for m in [*range(4,17),24,32,48,64,97]:
        x=mixed(m,False);y=mixed(m,True)
        print('polygon',m,'degrees (one shared vertex / two)',x,y)
    certificate()
    print('PASS')
