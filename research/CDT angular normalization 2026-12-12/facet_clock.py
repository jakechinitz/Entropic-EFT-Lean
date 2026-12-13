"""Independent canonical rays on fixed causal slabs. No saved durations used for transport."""
import sys,os
sys.dont_write_bytecode=True
for name in ('OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','MKL_NUM_THREADS'):
    os.environ[name]='1'
from pathlib import Path
from itertools import permutations,combinations
import math,json,hashlib
import numpy as np
root=Path(__file__).resolve().parents[2]
base=root/'01 Current Papers/Microstructure CDT/replication/reference/workspace/Matter sector/chain_clock_2026-10-13'
sys.path.insert(0,str(base/'unified_micro_model'))
import covariant_causal_host as host
from corner_model import parameters
host.ALPHA=7.
host.simplex_data.cache_clear()
a=parameters()['tetra_edge']
# Unit spatial edge. t is the barycentric sum on the upper slice.
# n changes t by one while keeping both groups' deviations fixed.
def frame(r):
    b=5-r
    n=np.array([-1/r]*r+[1/b]*b)
    S=np.zeros((5,5))
    S[:r,:r]=2*(np.eye(r)-1/r)
    S[r:,r:]=2*(np.eye(b)-1/b)
    rho=(r-1)/(2*r)+(b-1)/(2*b)
    L=math.sqrt(7+rho)
    E=math.sqrt(7-rho)
    return n,S,L,E,S-np.outer(n,n)/L**2
frames={r:frame(r) for r in range(1,5)}
def prepare(cells):
    faces={}; lower=[]
    for c in cells:
        for j,k in enumerate(c):
            f=c[:j]+c[j+1:]
            faces.setdefault(f,[]).append((c,j))
            if max(f)<5: lower.append((f,c))
    assert len(lower)==5
    return faces,sorted(lower)

def ray(geo,number):
    faces,lower=geo
    f,c=lower[number]
    w=dict(zip(f,np.random.default_rng(2026101600+number).dirichlet(np.full(4,2.))))
    # Zero initial spatial covector. On subsequent faces the common
    # tangential covector has already been propagated.
    p=dict.fromkeys(f,0.)
    t=0.;out=np.zeros(4);maxerr=0.
    for step in range(1,101):
        j=next(j for j,k in enumerate(c) if k not in f)
        r=sum(k<5 for k in c)
        n,S,L,E,B=frames[r]
        z=np.array([p.get(k,0.) for k in c])
        # (z + x e_j)^T B (z + x e_j) = -1.
        # Choose the root with inward derivative, including the initial face.
        b=B[j]@z
        d=b*b-B[j,j]*(1+z@B@z)
        assert d>0 and abs(B[j,j])>1e-9
        z[j]=(math.sqrt(d)-b)/B[j,j]
        gamma=math.sqrt(1+z@S@z)
        assert abs(n@z+L*gamma)<1e-10
        # Hamilton equations for energy per rest mass. Spatial kinetic term
        # is evaluated independently of the derivative of the rest energy.
        v=S@z*L/gamma
        rate=n+v
        assert rate[j]>0
        speed2=0.5*(v@v)
        tau=L/gamma
        e=math.sqrt(E*E+speed2)
        maxerr=max(maxerr,abs(tau*tau+e*e-14))
        X=np.array([w.get(k,0.) for k in c])
        dt,i=min((-X[i]/u,i) for i,u in enumerate(rate) if u < -1e-12)
        assert dt>1e-12 and t+dt<1+1e-10
        out+=dt*np.array([tau,e,L,E])
        X+=dt*rate
        t+=dt
        f=c[:i]+c[i+1:]
        if min(f)>=5:
            assert abs(t-1)<1e-10
            return a*out,step,maxerr
        w={k:X[l] for l,k in enumerate(c) if l!=i}
        p={k:z[l] for l,k in enumerate(c) if l!=i}
        # Covectors on a barycentric face are defined up to a constant.
        offset=sum(p.values())/4
        p={k:y-offset for k,y in p.items()}
        c,= [h for h,jj in faces[f] if h!=c]
    raise RuntimeError('face budget')
def main():
    seeds={host.staircase(order) for order in permutations(range(5))}
    slabs=sorted(seeds|{h for s in seeds for h in host.two_four(s)},key=lambda h:tuple(sorted(h)))
    assert len(slabs)==1920
    vals=[];counts=[];error=0.
    for h in slabs:
        geo=prepare(h)
        paths=[ray(geo,k) for k in (0,2)]
        vals.append([p[0] for p in paths]);counts.append([p[1] for p in paths])
        error=max(error,*(p[2] for p in paths))
    Y=np.array(vals)
    print('rays',Y.shape[:2],'segments',np.sum(counts),'largest local Wick identity error',error)
    print('ranges over both seeds for L, E, L normal, E normal',Y.min((0,1)),Y.max((0,1)))
    print('local extrema E normal max, L normal min',a*frames[4][3],a*frames[4][2])
    print('least finite correction E, L',np.min(Y[:,:,1]-Y[:,:,3]),np.min(Y[:,:,2]-Y[:,:,0]))
    print('first seed minimum E',np.min(Y[:,0,1]),'rays above maximum normal E by seed',np.sum(Y[:,:,1]>a*frames[4][3],axis=0))
    assert error<1e-10 and np.min(Y[:,0,1])>a*frames[4][3]
    assert np.min(Y[:,:,1]-Y[:,:,3])>0
    # The archived clock data enter only for validation from this point on.
    src=base/'clock_matter_bridge_2026-10-16/marked_clock_histories.json'
    rows=json.loads(src.read_bytes())
    print('archive',hashlib.sha256(src.read_bytes()).hexdigest())
    assert all(len(h)==r['N4'] and i==r['index'] for i,(h,r) in enumerate(zip(slabs,rows)))
    assert np.array_equal(counts,np.array([r['segments'] for r in rows]))
    for k,key in enumerate(['tau_L','length_E']):
        diff=np.abs(Y[:,:,k]-np.array([r[key] for r in rows]))
        print(key,'max abs difference',diff.max())
        assert diff.max()<1e-10
    idx=[i for i,h in enumerate(slabs) if len(h)==22]
    assert len(idx)==1800
    assert np.ptp([rows[i]['log_weight'] for i in idx])<1e-10
    # All local Euclidean normal rates are between these two numbers.
    # (X-lo)(hi-X)>=0 implies Var(X)/E[X]^2 <= (hi-lo)^2/(4 lo hi).
    lo=a*frames[3][3]; hi=a*frames[4][3]
    cap=(hi-lo)/(2*math.sqrt(lo*hi))
    from clock_bounds import oriented,sf
    assert sf.slabs==slabs
    groups=list(oriented.values())
    vals=Y[:,0,1]
    floor=min(np.var(vals[o]) for o in groups)
    minCV=math.sqrt(floor)/max(np.mean(vals[o]) for o in groups)
    print('normal range, CV ceiling, first-line CV floor under relabelling',lo,hi,cap,minCV)
    assert cap<.0081 and minCV>.0105
    for k,key in enumerate(['tau_L','length_E']):
        v=Y[idx,:,k];n=Y[idx,:,k+2];u=v-n
        def cov(x,y):return np.mean((x-x.mean())*(y-y.mean()))
        print(key,'first mean and variance, mixed covariance')
        for label,q in [('normal only',n),('motion increment',u),('total',v)]:
            print(label,q[:,0].mean(),q[:,0].var(),cov(*q.T))
        print('two cross terms in first variance and mixed covariance',2*cov(n[:,0],u[:,0]),cov(n[:,0],u[:,1])+cov(u[:,0],n[:,1]))
    print('PASS')
if __name__=='__main__':main()
