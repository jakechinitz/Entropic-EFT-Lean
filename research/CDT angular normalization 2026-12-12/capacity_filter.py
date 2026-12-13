"""Coherent and recorded controls for the angular cut. Purely finite diagnostics.
No real-time interpretation of the Euclidean path weights is presumed.
"""
import os,sys,math,hashlib
from pathlib import Path
for name in ('OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS'):
    os.environ[name]='1'
sys.dont_write_bytecode=True
import numpy as np
from angular_sewing import fan,phi

def entropy(p):
    v=p[p>1e-16]
    return -float(v@np.log2(v))
def stats(M):
    s=np.linalg.svd(M,compute_uv=False)
    p=s@s
    return p,entropy(s**2/p),s
def control():
    # Analytic upper bound using the compactly supported difference
    # from the constant background and the Fourier L1 estimate.
    c=math.sqrt(2)
    L2=math.sqrt(.04)*(c-1)
    slope=c*.5*math.log(2)*4/.015
    TV=2*(c-1)
    deriv_L2=math.sqrt(slope*TV)
    trace_cap=c+math.sqrt(L2*deriv_L2)
    print('uniform product-control bound: norm, bits',trace_cap,2*math.log2(trace_cap))
    assert 2*math.log2(trace_cap)<2.5
    # The 17 left and right fan preparations have the same seam metric.
    # Step strictly above the end of the smooth transition.
    N=17;step=.025
    u=step*(np.arange(N)-(N-1)/2)
    angles=np.array([[fan(x,-y) for y in u] for x in u])
    M=np.exp(.5*math.log(2)*np.array([[phi(t) for t in row] for row in angles]))
    I=np.eye(N);J=np.ones((N,N))
    assert np.max(abs(M-(c*J+(1-c)*I)))<1e-13
    # Product normalization factors of the bare hinge can be stripped by choices
    # of nonzero input weights or local filtering. Here the residual is the input.
    W=M/np.linalg.norm(M)
    raw=stats(W)
    assert abs(raw[0]-1)<1e-13
    # Two-outcome instrument on the left only, a projector and its complement.
    P=I-J/N
    assert np.linalg.norm(P@P-P)<1e-13
    a=P@W;b=(I-P)@W
    p,S,s=stats(a);q,S0,_=stats(b)
    pred=(N-1)*(1-c)**2/(N*(2*N-1))
    assert abs(p-pred)<1e-14 and abs(p+q-1)<1e-13
    assert np.max(abs((a.T@a+b.T@b)-W.T@W))<1e-14
    assert abs(S-4)<1e-12 and S0<1e-12 and p*S<=raw[1]
    print('N',N,'raw pure-state bits',raw[1],'success probability',p,'success bits',S,'average bits',p*S+q*S0)
    print('successful filter, normalized Schmidt coefficients',s/math.sqrt(p))
    # Dephase both control labels. The joint state is now a mixture of product
    # basis vectors. Each left projector branch remains separable.
    recorded=W**2
    pc=np.dot(np.diag(P.T@P),recorded.sum(1))
    print('fully recorded: same diagonal readings, projection probability',pc,'separable after filter')
    assert np.isclose(pc,16/17)
    # The Lean identity on the d=16 grid, as physical contractions.
    d=N-1
    L=I[:d]-I[-1]
    B=I[:,:d]
    F=M-J
    R=np.linalg.solve(F,B)
    assert np.linalg.norm(L@M@R-np.eye(d))<1e-11
    K=L/np.linalg.norm(L,2);H=R.T/np.linalg.norm(R.T,2)
    for op in (K,H):
        assert np.min(np.linalg.eigvalsh(I-op.T@op))>-1e-13
    p2,ebits,_=stats(K@W@H.T)
    assert p2>0 and abs(ebits-4)<1e-11
    print('general two-filter construction probability',p2,'bits',ebits)
    # Distinct filter assumptions: a classically parameterized signless response
    # can be evaluated by one scalar-controlled success gate for a fixed setting.
    print('source SHA256',hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
    print('PASS')
if __name__=='__main__':control()
