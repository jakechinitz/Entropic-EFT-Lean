"""Audit the independent-fragment and shell-budget proposals. Uses no observational input."""
from pathlib import Path
from itertools import permutations
import json, math, hashlib
import numpy as np
np.set_printoptions(precision=12)
here=Path(__file__).resolve().parent
def err(x):
    return float(np.max(abs(x)))
def run():
    eta=.0298668443935
    labels=np.array(list(permutations(range(-3,4),4)))
    cost=48-(labels.sum(1)**2-(labels**2).sum(1))/3
    w=np.exp(-eta*cost);w/=w.sum()
    # The second orientation duplicates the weight with probability one half.
    # All vectors use the shared symmetric orientation state.
    g=-float(w@np.log(w/2))
    a=g/(4*math.pi**2)
    assert abs(g-7.41980002)<1e-7
    v=np.sqrt(w)
    allowed=np.column_stack([labels[:,j]!=m for j in range(4) for m in range(-3,4)])
    q=w@allowed;p=1-q;D=-np.log(q)
    assert abs(q.mean()-6/7)<1e-13 and abs(D.mean()-math.log(7/6)-5.7353e-6)<1e-9
    d=v[:,None]*allowed/np.sqrt(q)
    states=np.column_stack((v,d))
    gram=states.T@states
    # One face, simultaneous positive square-root overlaps
    shared=gram[:8,:8]
    eigen=np.linalg.eigvalsh(np.sqrt(shared))
    identity=err(d[:,:7]@np.sqrt(q[:7])-6*v)
    assert identity<1e-13 and eigen[0]<-0.0004
    # For an individual source, equal subrecords are possible for the pair only.
    fragment=[]
    for n in (1,2,10,100,10000):
        prob=-np.expm1(-D/n)
        assert err((1-prob)**n-q)<1e-11
        assert np.all(n*prob<=D+1e-14) and np.all(n*prob>=D-D**2/n-1e-14)
        fragment.append(dict(n=n,mean_count_per_nat=float(n*prob.sum()/D.sum())))
    # Normalized one-click contrasts, all four faces together.
    U=(d-v[:,None]*np.sqrt(q))/np.sqrt(p)
    assert err(v@U)<1e-13
    G=U.T@U
    L,S,_=np.linalg.svd(U,full_matrices=False)
    basis=np.column_stack([v,L[:,S>1e-10]])
    dim=basis.shape[1]
    assert dim==25 and err(basis.T@basis-np.eye(dim))<2e-13
    X=basis.T@states
    Uc=basis.T@U
    P=np.eye(dim); P[0,0]=0
    initial=np.eye(dim)-P
    def counters(rate):
        if rate is None:
            # Only one unit can ever be written in this branch.
            weights=np.zeros(28)
            target=p
        else:
            # Solve for one common two-unit effect across all 28 source types.
            weights=np.linalg.solve(G*G,rate*D/p-1)
            target=rate*D
        T=(Uc*weights)@Uc.T
        T=P@T@P
        vals,Q=np.linalg.eigh(T[1:,1:])
        assert min(weights)>=0 and vals.min()>=-1e-12 and vals.max()<1
        def root(lam):
            A=np.zeros_like(T)
            A[1:,1:]=(Q*np.sqrt(np.clip(lam,0,1)))@Q.T
            return A
        # A coherent export tagged by 0,1 or 2, with a two-unit supply.
        # Each output sector has stock k and supply 2-k, so the *same*
        # fixed energy operator in units of one parcel has eigenvalue 2.
        V=np.vstack([initial,root(1-vals),root(vals)])
        Y=V@X
        probs=np.sum(Y.reshape(3,dim,-1)**2,axis=1)
        mean=probs[1]+2*probs[2]
        stock=np.repeat([0,1,2],dim)[:,None]
        supply=2-stock
        checks=dict(isometry=err(V.T@V-np.eye(dim)),combined_gram=err(Y.T@Y-gram),
            energy=err((stock+supply)*Y-2*Y),silent_vacuum=abs(float(mean[0])),
            silence=err(probs[0,1:]-q),mean=err(mean[1:]-target),
            normalization=err(probs.sum(0)-1))
        assert max(checks.values())<2e-12
        return dict(rate=rate,coefficient_range=[float(min(weights)),float(max(weights))],
            largest_two_effect_eigenvalue=float(vals.max()),mean_per_nat=float(mean[1:].sum()/D.sum()),
            first_face_means=mean[1:8].tolist(),checks=checks)
    tests=[counters(r) for r in (None,.98,1.,1.05)]
    def C(x):
        if x==0:return 1.
        return (x/(2*math.sinh(.5*x)))**2
    lo,hi=.05,.35
    for _ in range(75):
        mid=(lo+hi)/2
        if a*C(mid)>math.expm1(mid):lo=mid
        else:hi=mid
    cap=1/a
    shells=[]
    for x in (0.,1.6e-6,4.7e-5,.001,.05,mid,.2):
        shells.append(dict(x=x,CE=C(x),uniform_bound_if_minimum_x=cap/C(x),
                           excess_fraction=1/C(x)-1))
    assert abs(cap-5.320684854)<1e-7 and abs(cap/C(mid)-5.33379)<2e-5
    return dict(g=g,a=a,states=2*len(w),exclusion_types=len(q),first_face_p=p[:7].tolist(),
        first_face_D=D[:7].tolist(),mean_source_cost=float(D.mean()),
        one_click_over_cost=[float(min(p/D)),float(max(p/D))],
        relation_error=identity,positive_gram_square_root_eigenvalues=eigen.tolist(),
        scalar_independent_fragments=fragment,isometry_checks=tests,
        shell_bounds=shells,calculation_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
if __name__=='__main__':
    output=run()
    print(json.dumps(output,indent=2))
