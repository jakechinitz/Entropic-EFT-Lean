"""Distance-matched point comparison on LVK's spectral-siren posteriors."""
from histories import ROOT, np, histories, dist, project
from samples import CACHE,names
from scipy.stats import gaussian_kde
import csv

def symmix(a,b):
    # LVK plotting_utils.mix_arrays
    rng=np.random.RandomState(42)
    n=min(len(a),len(b))//2
    return np.concatenate([x[rng.choice(len(x),n,replace=False)] for x in (a,b)])

def quantile(x,w):
    ix=np.argsort(x)
    cdf=np.cumsum(w[ix])-.5*w[ix]
    return np.interp([.15865,.5,.84135],cdf/w.sum(),x[ix])

def lnratio(X,points,mult):
    # Gaussian KDE at the two nearby prediction points. All selected
    # cosmological priors are uniform, so interior prior factors cancel.
    kde=gaussian_kde(X.T,bw_method=lambda k:mult*k.scotts_factor())
    delta=X[None,:,:]-points[:,None,:]
    weights=np.exp(-.5*np.einsum('sni,ij,snj->sn',delta,kde.inv_cov,delta))
    sums=weights.sum(1)
    q=weights/sums[:,None]
    # Fixed-kernel iid sample variation diagnostic, not the physical uncertainty.
    mc=np.linalg.norm(q[0]-q[1])
    value=np.log(sums[1]/sums[0])
    assert np.isclose(value,np.diff(kde.logpdf(points.T))[0])
    return value,mc

def run():
    with np.load(CACHE) as a:
        gx,gy=a['bright'].T
        assert np.all(np.diff(gx)>0) and np.all(gy>=0)
        bright=lambda h:np.interp(h,gx,gy,left=0,right=0)
        x=symmix(a[names[4]][:,0],a[names[3]][:,0])
        print('DES dark + GW170817 reproduction',quantile(x,bright(x)))
        assert np.max(abs(quantile(x,bright(x))-[65.6,71.9,80.7]))<0.6
        z=np.linspace(0,5,10001)
        L,G=histories(z)
        dl,dg=dist(z,L),dist(z,G)
        # GW170817 used as a separate H0-only curve, following LVK.
        br=np.log(bright(G[0])/bright(L[0]))
        print('GW170817 standalone point density ratio',np.exp(br))
        dh,_=lnratio(x[:,None],np.array([[L[0]],[G[0]]]),1)
        print('DES+bright H0-only ratio',np.exp(dh+br))
        rows=[]
        proxies={(w,u,method):[project(z,h,w,u,method) for h in (L,G)]
                 for w in (False,True) for u in (1,2,3,5) for method in ('distance','joint')}
        for name in names[:3]:
            samples=a[name]
            for u in (1,2,3,5):
                for method in ('distance','joint'):
                    pairs=proxies['wCDM' in name,u,method]
                    pts=np.vstack([v[0] for v in pairs])
                    for scale in (.5,.75,1.,1.25,1.5):
                        ln,mc=lnratio(samples,pts,scale)
                        row=[name,u,method,scale,*pts[0],*([-1] if pts.shape[1]==2 else []),
                             *pts[1],*([-1] if pts.shape[1]==2 else []),*pairs[0][1],*pairs[1][1],
                             np.exp(ln),np.exp(ln+br),mc]
                        rows.append(row)
                        if u==2 and method=='distance' and scale==1.:
                            print(name,'spectral and with bright, iid MC scale',row[-3:])
        print('spectral + bright, ranges across projection and smoothing choices')
        for s in (.5,.75,1.,1.25,1.5):
            v=[x[-2] for x in rows if x[3]==s]
            print(s,min(v),max(v))
        with (ROOT/'ratios.csv').open('w',newline='') as out:
            w=csv.writer(out)
            w.writerow('source zmax fit bandwidth LCDM_H0 LCDM_Om_proxy LCDM_w_proxy GEO_H0 GEO_Om_proxy GEO_w_proxy LCDM_DL_error LCDM_H_error LCDM_dV_error GEO_DL_error GEO_H_error GEO_dV_error spectral_ratio with_bright_ratio iid_logratio_mc_scale'.split())
            w.writerows(rows)
        with (ROOT/'distances.csv').open('w',newline='') as out:
            w=csv.writer(out)
            w.writerow('z H_LCDM H_GEO DL_LCDM_Mpc DL_GEO_Mpc shift_pct'.split())
            for i in range(20,len(z),20):
                w.writerow([z[i],L[i],G[i],dl[i],dg[i],100*(dg[i]/dl[i]-1)])

if __name__=='__main__':run()
