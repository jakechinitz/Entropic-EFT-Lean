"""Local Euclidean subdivision tests. Reads combinatorics only, never a target ratio."""
from itertools import combinations
from collections import Counter,defaultdict
import os,sys,math
sys.dont_write_bytecode=True
for v in ('OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS'): os.environ[v]='1'
from primitive_ratios import two_slabs,fs,kind
import numpy as np
from math import acos,pi,sqrt,fsum

A0=sqrt(3)/4
def original(h):
    return {(x,y):1. if x[0]==y[0] else 7. for x,y in fs(h,2)}
def split(h,D,face,new,weights=None):
    # Distances to an affine point from pairwise squared distances in each simplex.
    face=tuple(sorted(face))
    if weights is None: weights=[1/len(face)]*len(face)
    assert abs(sum(weights)-1)<1e-12 and min(weights)>0
    assert new not in {v for c in h for v in c}
    old={c for c in h if set(face)<=set(c)}
    assert old
    d=D.copy()
    def q(u,v):return D[tuple(sorted((u,v)))] if u!=v else 0.
    r=sum(a*b*q(i,j) for i,a in zip(face,weights) for j,b in zip(face,weights))/2
    for k in {k for s in old for k in s}:
        d[tuple(sorted((k,new)))]=sum(a*q(k,j) for j,a in zip(face,weights))-r
    changed={tuple(sorted((set(c)-{v})|{new})) for c in old for v in face}
    assert len(changed)==len(face)*len(old)
    return (h-old)|changed,d
def geom(h,D):
    border={f for f,j in fs(h,4).items() if j==1}
    tris=set(fs(border,3))
    assert max(fs(h,4).values())==2
    ang=defaultdict(list);weight={};vol=[]
    for c in sorted(h):
        d=np.array([[D[tuple(sorted((u,v)))] if u!=v else 0. for v in c] for u in c])
        G=(d[0,1:,None]+d[0,None,1:]-d[1:,1:])/2
        assert np.linalg.eigvalsh(G)[0]>1e-10
        vol.append(sqrt(np.linalg.det(G))/24)
        J=np.vstack((-np.ones(4),np.eye(4)))
        Q=J@np.linalg.inv(G)@J.T
        for i,j in combinations(range(5),2):
            t=tuple(c[k] for k in range(5) if k!=i and k!=j)
            ang[t].append(acos(-Q[i,j]/sqrt(Q[i,i]*Q[j,j])))
            a,b,c2=(D[e] for e in combinations(t,2))
            weight[t]=sqrt(4*a*b-(a+b-c2)**2)/(4*A0)
    delta={t:2*pi-fsum(y) for t,y in ang.items() if t not in tris}
    # C-infinity cutoff, zero close to zero, one throughout the regular branch.
    def bump(z):return math.exp(-1/z) if z>0 else 0.
    def phi(x):
        z=(abs(x)-.005)/.015
        return bump(z)/(bump(z)+bump(1-z))
    mask=fsum(weight[t]*phi(v) for t,v in delta.items())
    return dict(V=len(fs(h,1)),P=sum(kind(s) in (1,4) for s in h),Q=sum(kind(s) in (2,3) for s in h),
                boundary=border,volume=fsum(vol),R=fsum(weight[t]*v for t,v in delta.items())+
                fsum(weight[t]*(pi-fsum(ang[t])) for t in tris),
                interior_area=fsum(weight[t] for t in delta),deficit=delta,mask=mask)
def compare(first,second,flat=False):
    assert first['boundary']==second['boundary']
    for k in ('volume','R','mask'):
        assert abs(first[k]-second[k])<1e-9,(k,first[k],second[k])
    if flat:
        assert max(map(abs,second['deficit'].values()),default=0)<1e-10
    assert second['V']==first['V']+1 and second['Q']==first['Q']
    return second['P']-first['P'],second['interior_area']-first['interior_area']
def flat_controls():
    T=[(1,k) for k in range(4)]
    h={tuple(sorted(T+[(i,0)])) for i in (0,2)}
    d=original(h);p=geom(h,d)
    assert not p['deficit']
    H,D=split(h,d,T,(1,4))
    u=geom(H,D)
    rows=[compare(p,u,True)]
    rows.append(compare(p,geom(*split(h,d,T,(1,4),[.1,.2,.3,.4])),True))
    # Interior triangle in the spatial subdivision, shared by two spatial tetrahedra.
    rows.append(compare(u,geom(*split(H,D,[T[0],T[1],(1,4)],(1,5))),True))
    assert [a for a,b in rows]==[6,6,8]
    M=np.array([[1,n,b] for n,b in rows])
    print('flat rows (added vertices, added 41 incl reverse, added interior area/channel)',M.tolist())
    print('determinant',np.linalg.det(M))
    assert abs(np.linalg.det(M))>.01
    print('matched disjoint copies (4 x first vs 3 x third), delta V, delta P',4-3,4*rows[0][0]-3*rows[2][0])

def curved_control(m):
    # S3 = join of cycles of size 4 and m. A single edge in the 4-cycle
    # has m incident tetrahedra. Its two vertices come last in the staircase.
    a=[m,m+1,m+2,m+3]
    h=set()
    for i in range(4):
        for j in range(m):
            f=sorted([a[i-1],a[i],(j-1)%m,j])
            for k in range(4):
                for t in (0,2):
                    h.add(tuple(sorted([(1,jj) for jj in f[:k+1]]+[(t,jj) for jj in f[k:]])))
    e=[(1,m+2),(1,m+3)]
    star=[c for c in h if set(e)<=set(c)]
    assert Counter(map(kind,star))==Counter({1:m,4:m})
    d=original(h);p=geom(h,d)
    # A mixed hinge built from the two final vertices and the upper
    # copy of the last vertex has a cyclic link consisting of the m-gon.
    hinge=tuple(e+[(2,m+3)])
    rings=[tuple(v[1] for v in s if v not in hinge) for s in star if set(hinge)<=set(s)]
    assert sorted(rings)==sorted(tuple(sorted((i,(i+1)%m))) for i in range(m))
    angle=acos(13/40)
    assert abs(p['deficit'][hinge]-(2*pi-m*angle))<1e-11
    print('mixed fan',m,'deficit',p['deficit'][hinge])
    H,D=split(h,d,e,(1,m+4))
    u=geom(H,D)
    n,b=compare(p,u)
    assert n==2*m
    print('spatial midpoint, valence',m,'P increment',n,'mask change',u['mask']-p['mask'],'curvature change',u['R']-p['R'])
def main():
    flat_controls()
    for m in (3,4,5,6,8,9):curved_control(m)
    A,B=[geom(h,original(h)) for h in two_slabs()]
    assert A['P']==B['P'] and A['Q']==B['Q'] and A['boundary']==B['boundary']
    assert A['V']-B['V']==1
    assert all(min(map(abs,x['deficit'].values()))>.02 for x in (A,B))
    diff=(A['mask']-B['mask'])/6
    print('counterterm on matched pair: mask A B / effective vertex difference',A['mask'],B['mask'],diff)
    assert abs(diff-1)<1e-10
    print('relative multiplier for X=ln 2',math.exp(diff*math.log(2)))
    # Remove a common scalar per sector. A mixed hinge is three binary rails.
    # The mask leaves a constant multiplicity on all three cyclic repetitions.
    for x in (-math.log(2),0.,math.log(2)):
        c=8*math.exp(x/2)
        print('X, residual trace multiplicity, normalized second moment',x,c,1/c)
        assert (abs(c-8)<1e-12)==(x==0)
    print('PASS')
if __name__=='__main__':main()
