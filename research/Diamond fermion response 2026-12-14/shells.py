"""Integrate the thermodynamic-limit Bloch response on nested cubes around Gamma."""
from response import np, G, report, axis, pol, v, pi
from itertools import product

def shells(m,n):
    a,b=np.polynomial.legendre.leggauss(n)
    grids=[]; weights=[]
    cuts=np.array([-1.,-.5,0.,.5,1.])
    s=.5
    while True:
        last=s*8 <= m
        bounds=cuts if not last else np.array([-1.,0.,1.])
        # Retain one member of each inversion pair by positive first coordinate.
        for ix in product(range(len(bounds)-1),repeat=3):
            if bounds[ix[0]] < 0: continue
            if not last and all(i in (1,2) for i in ix): continue
            lo=s*bounds[list(ix)]
            hi=s*bounds[np.array(ix)+1]
            x=(lo+hi+(hi-lo)*a[:,None])/2
            grids.append(np.stack(np.meshgrid(*x.T,indexing='ij'),axis=-1).reshape(-1,3))
            weights.append(np.einsum('i,j,k->ijk',b,b,b).ravel()*np.prod((hi-lo)/2))
        if last: break
        s/=2
    X=np.concatenate(grids)@G.T
    W=np.concatenate(weights)
    assert abs(2*W.sum()-1)<1.e-12
    return np.concatenate([X,-X]),np.tile(W,2)

def run(m,n,r=.2,scale=.12,unit=axis,e=pol):
    k,w=shells(m,n)
    ze,zb=report(k,m,r,m*scale,unit,e,w)
    return ze,zb

if __name__=='__main__':
    for n in (4,6):
        last=None
        for m in (.3,.03,.003,.0003):
            ze,zb=run(m,n)
            print('finite difference ZE-3ZB',ze-3*zb,flush=True)
            if last is not None:
                print('slopes normalized to Dirac', (np.array([ze,zb])-last)*6*pi**2*np.array([v,1/v])/np.log(10),flush=True)
            last=np.array([ze,zb])
