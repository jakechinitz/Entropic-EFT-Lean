"""Bare-electric occupied ring checks. No modified link derivatives."""
import os
for key in ('OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','MKL_NUM_THREADS'):
    os.environ[key]='1'
from itertools import product
from math import comb,cos,pi,sqrt
from collections import defaultdict
from fractions import Fraction as Q
import numpy as np
from scipy.linalg import eigh, eigvalsh
from check import root,slope

def paths(n):
    """One occupied orbital of charge one. Twice the metric at order n."""
    ans=defaultdict(int)
    for start in range(6):
        for signs in product((-1,1),repeat=n):
            end=sum(signs)
            if end%6: continue
            x=[start]
            moves=[]
            for sign in signs:
                y=(x[-1]+sign)%6
                moves.append(x[-1] if sign==1 else y)
                x.append(y)
            def coeff(seg):
                a=seg.count(0)
                return 0 if not a else (-1)**(a-1)*comb(len(seg)-2,a-1)
            whole=[sum(s for e,s in zip(moves,signs) if e==j) for j in range(6)]
            left=[0]*6
            for k in range(1,n):
                left[moves[k-1]]+=signs[k-1]
                c=coeff(x[:k+1])*coeff(x[k:])
                ans[end//6]-=c*sum(l*(w-l) for l,w in zip(left,whole))
    return {w:Q(v,2) for w,v in sorted(ans.items()) if v}

def gauge_generators():
    # T_a = Gell-Mann / 2 with Tr(T_a T_b)=delta_ab/2.
    mats=[]
    for i,j in ((0,1),(0,2),(1,2)):
        a=np.zeros((3,3),complex)
        a[i,j]=.5
        mats.extend([a+a.T,1j*(a.T-a)])
    mats.extend([np.diag([.5,-.5,0]),np.diag([1,1,-2])/(2*sqrt(3))])
    def coords(A):
        return np.array([[2*np.trace(x@y).real for y in A] for x in mats])
    generators=np.array([coords([1j*(g@h-h@g) for h in mats]) for g in mats])
    assert np.max(abs((generators@generators).sum(0)+3*np.eye(8)))<1e-12
    def ad(U):
        return coords([U@h@U.conj().T for h in mats])
    return generators,ad

def metric(t,links,gen):
    """Sum of occupied-to-empty squared projector derivatives via perturbation theory."""
    r=len(links[0])
    h=np.diag(np.repeat([0.]+[float(t)]*5,r)).astype(complex)
    blocks=[slice(i*r,(i+1)*r) for i in range(6)]
    for j,U in enumerate(links):
        a,b=blocks[j],blocks[(j+1)%6]
        h[b,a]=-U
        h[a,b]=-U.conj().T
    E,V=eigh(h)
    gap=E[None,r:]-E[:r,None]
    g=0.
    for j,U in enumerate(links):
        a,b=blocks[j],blocks[(j+1)%6]
        D=gen@U
        elem=V[b,:r].conj().T@D@V[a,r:]+V[a,:r].conj().T@D.conj().transpose(0,2,1)@V[b,r:]
        g+=(abs(elem/gap)**2).sum()
    return g

def check_metrics():
    gen,ad=gauge_generators()
    T=np.diag([-1,-1,1])
    rng=np.random.default_rng(143)
    frames=[]
    for _ in range(6):
        U=np.linalg.qr(rng.normal(size=(3,3))+1j*rng.normal(size=(3,3)))[0]
        frames.append(ad(U))
    print("theta, scaled metric shift per (1-cos) and per 3*(8-chi8)")
    for t in (6,8,12,16,24,32):
        a=np.ones((6,1,1),complex)
        ga0=metric(t,a,np.array([[[1j]]]))
        a[-1]*=-1
        ga=metric(t,a,np.array([[[1j]]]))
        b=[np.eye(8)]*6
        gb0=metric(t,b,gen)
        b[-1]=ad(T)
        gb=metric(t,b,gen)
        b2=[frames[(i+1)%6]@u@frames[i].T for i,u in enumerate(b)]
        assert abs(gb-metric(t,b2,gen))<1e-11
        da=(ga-ga0)*t**8/2
        db=(gb-gb0)*t**8/(3*(8-np.trace(b[-1])))
        print(t,da,db)

def charged(t,N,ke=.25,km=1.):
    """Gauss-law basis |n, i+, j->. Seam flux n, the other five fixed by the charges."""
    lo,hi=root(t,1)
    J=km*float(slope(t,lo))/4
    flux=np.arange(-N,N+1)
    W=np.diag(6*ke*flux**2+km)
    W+=np.diag(np.full(len(flux)-1,-km/2),1)+np.diag(np.full(len(flux)-1,-km/2),-1)
    ref=eigvalsh(W)[:4]
    H=np.zeros((36*len(flux),36*len(flux)))
    def index(n,i,j):
        return 36*(n+N)+6*i+j
    for n,i,j in product(flux,range(6),range(6)):
        r=index(n,i,j)
        electric=sum((n+int(e<i)-int(e<j))**2 for e in range(6))
        H[r,r]=ke*electric+J*(t*(int(i>0)+int(j>0))+2*float(lo))
        if n+int(i==5)<=N:
            r2=index(n+int(i==5),(i+1)%6,j)
            H[r,r2]=H[r2,r]=-J
        if n-int(j==5)>=-N:
            r2=index(n-int(j==5),i,(j+1)%6)
            H[r,r2]=H[r2,r]=-J
    E=eigvalsh(H,subset_by_index=(0,3))
    shift=ke*2*metric(t,np.ones((6,1,1),complex),np.array([[[1j]]]))
    return ref,E,shift

def check_spectra():
    print("t, vacuum shift, calculated offset, max shifted error, max excitation error, truncation check")
    for t in (4,5,6,8,10,12):
        ref,E,c=charged(t,7)
        ref2,E2,_=charged(t,9)
        diff=E2-ref2
        cut=max(abs(E-E2))
        print(t,diff[0],c,max(abs(diff-c)),max(abs(diff-diff[0])),cut)
        assert cut<5e-8
        assert max(abs(diff-c))<50/t**6

if __name__=='__main__':
    for n in (2,4,6,8,10):
        print(n,paths(n))
    assert [paths(n) for n in (2,4,6,8)]==[{0:2},{0:-6},{0:24},{0:-100,-1:-24,1:-24}]
    check_metrics()
    check_spectra()
