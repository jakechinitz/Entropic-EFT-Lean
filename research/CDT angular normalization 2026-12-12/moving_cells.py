"""Finite Euclidean clock insertions in the original 3-cell trial ground state.
No CDT data, clock histories or fitted coefficients enter the calculation.
"""
import sys,os,hashlib,json
from pathlib import Path
for k in ('OMP_NUM_THREADS','MKL_NUM_THREADS','OPENBLAS_NUM_THREADS'):
    os.environ[k]='1'
sys.dont_write_bytecode=True
base=Path(__file__).resolve().parent.parent/'Matter sector/chain_clock_2026-10-13/unified_micro_model'
sys.path.insert(0,str(base))
import numpy as np
from scipy.linalg import eigh
from scipy.sparse.linalg import LinearOperator,cg
import interacting_clock_source as lib
from clock_volume_matching import equivalent_duration
p=lib.parameters()
a=p['tetra_edge']
T=a*np.sqrt(7+3/8)
TV=equivalent_duration(a,7,1.2,False)
for name in ('interacting_clock_source.py','interacting_clock_source_results.json'):
    print(name,hashlib.sha256((base/name).read_bytes()).hexdigest())
saved=json.loads((base/'interacting_clock_source_results.json').read_bytes())
def check(row):
    h=row['count_step']
    q,n,K,unit=lib.local_operator(h,2*np.pi/3,p['G_bare'])
    W=lib.potential_tensor(q,n,2*np.pi/3,p['G_bare'])/unit
    W-=.5*(W.min()+W.max())
    w=np.max(abs(W))
    d,U=eigh(K)
    d=d-d[0]
    D=d[:,None,None]+d[None,:,None]+d[None,None,:]
    gap=(d[1]-2*w)*unit
    print('step, states, gap bound',h,W.size,gap)
    assert abs(gap-row['many_cell_gap_lower_in_inverse_ticks'])<1e-8
    def transform(y,M):
        for i in range(3):y=lib.on_axis(M,y,i)
        return y
    def V(y):return transform(W*transform(y,U),U.T)
    # Isolated lowest state of the interacting Hamiltonian in the product energy basis.
    y=np.zeros_like(W);y.flat[0]=1
    for _ in range(6):
        vy=V(y);e=vy.flat[0]
        den=D-e;den.flat[0]=1
        y=-vy/den;y.flat[0]=1
    y/=np.linalg.norm(y.ravel())
    g=y.ravel()
    res=np.linalg.norm(((D-e)*y+V(y)).ravel())
    assert res<1e-14
    A=U.T@(n[:,None]*U)
    b=np.array([lib.on_axis(A,y,k).ravel() for k in range(3)])
    means=b@g
    b-=means[:,None]*g[None,:]
    assert np.ptp(means)<1e-13
    den=D.ravel().copy();den[0]=1
    def mv(z):return (D.ravel()-e)*z+V(z.reshape(W.shape)).ravel()+g*(g@z)
    H=LinearOperator((g.size,g.size),matvec=mv,dtype=float)
    PC=LinearOperator(H.shape,matvec=lambda z:z/den,dtype=float)
    R=[]
    for x in b:
        v,info=cg(H,x,M=PC,rtol=2e-14,atol=0,maxiter=30)
        assert info==0 and np.linalg.norm(mv(v)-x)<1e-12
        R.append(v/unit)
    R=np.array(R)
    chi=2*b@R.T
    B=R@R.T
    assert np.max(abs(chi-row['static_susceptibility_in_ticks']))<1e-14
    print('ground residual scaled',res,'site means',means,'static chi row',chi[0],'finite boundary correction B row',B[0])
    probs=transform(y,U)**2
    nmax=np.maximum(np.maximum(n[:,None,None],n[None,:,None]),n[None,None,:])
    maxrate=np.sum(probs*nmax)
    print('best instantaneous diagonal choice, max mean rate',maxrate)
    assert maxrate*T<6.2
    # Bound the signed cross-site correlation relative to the exactly factorized Hamiltonian.
    eta=w/(d[1]-w)
    half=np.ptp(n)/2
    bracket=2*(1+np.sqrt(2))*eta+2*w*unit/gap+eta
    neg10=20*half**2/gap*bracket
    print('negative covariance magnitude ceiling for arbitrary prescribed routes with T <=10',neg10)
    assert neg10<0.000003
    for t in [T,TV]:
        u=t/3
        # Integral of exp(-A |s-r|) over one time block and two adjacent blocks.
        # Dropping exp(-u A) costs <= 2 b^2 exp(-u gap)/gap^2 per block pair.
        err=18*half**2*np.exp(-u*gap)/gap**2
        assert err<1e-24
        def response(left,right):
            return sum(x@(u*chi-2*B if i==j else B if abs(i-j)==1 else B*0)@z
                       for i,x in enumerate(left) for j,z in enumerate(right))
        eye=np.eye(3);fixed=eye[[0,0,0]];other=eye[[1,1,1]]
        cycle=eye;shift=eye[[1,2,0]];uniform=np.ones((3,3))/3
        top=response(fixed,fixed)
        print('time',t,'prescribed mean',t*means[0],'adaptive ceiling',t*maxrate,'tail bound',err)
        print('stationary, cyclic, uniform self',top,response(cycle,cycle),response(uniform,uniform))
        print('two fixed cells, cyclic offset, intersecting routes cross',response(fixed,other),response(cycle,shift),response(cycle,fixed))
        assert abs(top-(t*chi[0,0]-2*B[0,0]))<1e-14
        assert response(uniform,uniform)<response(cycle,cycle)<top<.0051
        # The perturbation bound controls only the negative side. Overlap
        # on the same site across adjacent time blocks can give a positive term.
        assert response(cycle,shift)>-neg10
for row in saved['runs']:check(row)
print('PASS')
