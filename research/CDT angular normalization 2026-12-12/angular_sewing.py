"""Tests of angular vs time-slice sewing. No simulation, fits or manuscript edits."""
import os,sys
for key in ('OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','MKL_NUM_THREADS'):
    os.environ[key]='1'
sys.dont_write_bytecode=True
from fractions import Fraction as Q
from math import pi,sin,cos,acos,sqrt,log,exp,expm1
from itertools import combinations
from collections import Counter
from pathlib import Path
import hashlib
import numpy as np
from slab_classes import cb, families
from primitive_ratios import two_slabs
from vertex_probe import geom,original

def phi(x):
    def bump(z):return exp(-1/z) if z>0 else 0.
    z=(abs(x)-.005)/.015
    return bump(z)/(bump(z)+bump(1-z))

def fan(x,y):
    # One fixed alpha=7 mixed triangle. Six sectors. Only opposite sectors vary.
    # Each individual simplex has a 2-plane perpendicular to the common triangle.
    # Local frames need no common Euclidean embedding after closing the ring.
    tri=np.array([[-.5,0,0,0],[.5,0,0,0],[0,sqrt(7-.25),0,0]])
    t=(0,1,2)
    cells=[];angles=[];seams=[]
    for i in range(6):
        theta=pi/3+(x if i==1 else y if i==4 else 0)
        X=np.vstack((tri,[0,0,1,0],[0,0,cos(theta),sin(theta)]))
        d=((X[:,None,:]-X[None,:,:])**2).sum(2)
        for j in (3,4):
            ids=[0,1,2,j]
            seams.append(d[np.ix_(ids,ids)])
        G=(X[1:]-X[0])@(X[1:]-X[0]).T
        assert np.linalg.eigvalsh(G)[0]>0
        inv=np.linalg.inv(G)
        angles.append(acos(-inv[2,3]/sqrt(inv[2,2]*inv[3,3])))
        cells.append(tuple(sorted((*t,3+i,3+(i+1)%6))))
    assert max(np.max(abs(z-seams[0])) for z in seams)<1e-12
    facets=Counter(f for c in cells for f in combinations(c,4))
    btris={f for a,k in facets.items() if k==1 for f in combinations(a,3)}
    assert {f for c in cells for f in combinations(c,3)}-btris=={t}
    assert abs(sum(angles)-2*pi-x-y)<1e-13
    return sum(angles)-2*pi

def angular():
    offsets=[0.,.0024,.005]
    for X in (log(2),-log(2)):
        F=lambda t:exp(.5*X*phi(t))
        G=np.array([[F(fan(x,y)) for y in offsets] for x in offsets])
        det=np.linalg.det(G);target=-(F(.005)-F(.0074))**2
        print('X, angular Gram determinant, predicted, min eigenvalue',X,det,target,np.linalg.eigvalsh(G)[0])
        assert det<0 and abs(det-target)<1e-13
    # Exact support for the triangular deviation minor, independent of floating-point conditioning.
    # Rows and columns below are offsets from half a full turn.
    for N in (3,10,66,258,4098):
        h=Q(1,200*N); corner=N*h+h/2
        assert Q(5,1000)<corner<Q(20,1000)
        assert 0<corner-(N-1)*h<=corner-h<Q(5,1000)
        # For i > j the offset is corner+(j-i)*h, in the zero interval.
        # For i == j the offset is corner, in the strictly active interval.
        if N<=66:
            assert all(phi(fan(float(corner-i*h),float(j*h)))==0 for i in range(N) for j in range(i))
            assert all(phi(fan(float(corner-i*h),float(i*h)))>0 for i in range(N))
        print('exact residual rank certificate size',N,'diagonal offset',corner,'max below diagonal',corner-h)
    # Finite rank alone does not exclude analytic higher-order corrections.
    pts=[0.,.1,.2]
    H=np.array([[1+(expm1(-(x+y)))**4 for x in pts] for y in pts])
    assert np.linalg.eigvalsh(H)[0]<-1e-6
    print('analytic fourth-order control, min eigenvalue',np.linalg.eigvalsh(H)[0])

def slice_data(tets):return (len(set().union(*map(set,tets))),len(tets))
def residual(s):return 3*s[0]-s[1]-10
def factor(s,X):return exp(X*residual(s)/6)
def time_check():
    # exp[X/2 (V - T/3 - 10/3)] per boundary. The coefficient of T
    # is a change of the 41 fugacity. The last term fixes a common normalization.
    X=log(2); total=0
    for lab,hs in families():
        for h in hs:
            boundary=cb.host.boundary(h)
            slices=[slice_data([f for f in boundary if f[0]//6==j]) for j in (0,1)]
            assert all(residual(s)==0 for s in slices)
            assert sum(s[1] for s in slices)==sum(sum(v<6 for v in c) in (1,4) for c in h)
        print('boundary',lab,'slabs unchanged',len(hs),'slice inventories',slices)
        total+=len(hs)
    assert total==7968
    mids=[];counts=[]
    for h in two_slabs():
        internal={t for c in h for t in combinations(c,4) if all(v[0]==1 for v in t)}
        mids.append(slice_data(internal))
        counts.append(geom(h,original(h))['mask'])
    ratio=(factor(mids[0],X)/factor(mids[1],X))**2
    print('middle slices (vertices,tetrahedra)',mids,'relative change',ratio)
    assert abs(ratio-2)<1e-13 and abs(exp(X*(counts[0]-counts[1])/6)-ratio)<1e-11
    assert mids==[(11,27),(10,27)]
    assert residual((5,5))==residual((6,8))==0
    determinant=round(np.linalg.det([[1,5,5],[1,6,8],[1,*mids[0]]]))
    assert determinant==4
    print('independent boundary constraint determinant',determinant)
if __name__=='__main__':
    print('source SHA256',hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
    angular()
    time_check()
    print('PASS')
