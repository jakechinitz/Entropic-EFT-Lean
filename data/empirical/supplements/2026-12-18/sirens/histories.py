"""Matched December 8 fits. No GW information is used for the two histories."""
import os, ctypes, json
from pathlib import Path
for key in ['OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS']:
    os.environ[key]='1'
if os.name=='nt':
    k=ctypes.windll.kernel32
    assert k.SetPriorityClass(ctypes.c_void_p(k.GetCurrentProcess()),64)
import numpy as np
from scipy.integrate import cumulative_trapezoid
from scipy.interpolate import PchipInterpolator
from scipy.optimize import least_squares

ROOT=Path(__file__).resolve().parent
COS=ROOT.parent/'inputs'
ETA=.02986684439352237
RAD=2.4728e-5*(1+.2271*2.046)
NU=.06/93.14
LIGHT=299792.458

def inputs():
    return json.loads((COS/'siren_fits.json').read_text())

def histories(z):
    # GEO follows the geo_background function in harness_rev.py, including
    # its 6000-point grid and late-time nonrelativistic neutrino convention.
    l,g=inputs()
    wb,f=g['params']['ombh2'],g['params']['f']
    wc=5.3333*wb
    table=np.load(ROOT.parent/'inputs/release.npy',allow_pickle=False)
    la=np.linspace(np.log(1e-9),0,6000)
    a=np.exp(la)
    i=int(f/.05)
    t=(f-i*.05)/.05
    fr=(1-t)*table[i]+t*table[i+1]
    F=np.interp(1-1/a,-np.round(np.arange(30,-1e-9,-.01),4),fr,left=0,right=fr[-1])
    V=ETA*wc*cumulative_trapezoid(np.gradient(F,la)/a**3,la,initial=0)
    E=V-ETA*wc*F/a**3
    om=wb+NU+wc
    hgeo=100*np.sqrt(RAD*(1+z)**4+om*(1+z)**3+PchipInterpolator(la,E)(-np.log1p(z)))
    assert abs(hgeo[0]-g['info']['H0_geo'])<1.e-6
    assert abs(om/(hgeo[0]/100)**2-g['info']['Om'])<1.e-8
    h0=l['params']['H0']
    omL=l['info']['Om']
    hlcdm=h0*np.sqrt(1+omL*((1+z)**3-1)+RAD/(h0/100)**2*((1+z)**4-1))
    return hlcdm,hgeo

def dist(z,H):
    return LIGHT*(1+z)*cumulative_trapezoid(1/H,z,initial=0)

def project(z,H,wfree,upto,method='distance'):
    # Match only the already fixed H(z) shape. H0 remains fixed. No fitting to GW.
    z=z[z<=upto]
    H=H[:len(z)]
    D=dist(z,H)
    def curves(p):
        w=p[1] if wfree else -1.
        h=H[0]*np.sqrt(p[0]*(1+z)**3+(1-p[0])*(1+z)**(3*(1+w)))
        return h/H-1,dist(z,h)[1:]/D[1:]-1
    def obj(p):
        a,b=curves(p)
        return b if method=='distance' else np.r_[a,b]
    fit=least_squares(obj,[.3,-1.] if wfree else [.3],gtol=1e-13)
    assert fit.success
    er,dr=curves(fit.x)
    vol=(1+dr)**2/(1+er[1:])-1
    return np.r_[H[0],fit.x],np.array([max(abs(v)) for v in (dr,er,vol)])

if __name__=='__main__':
    z=np.linspace(0,5,10001)
    L,G=histories(z)
    DL,DG=dist(z,L),dist(z,G)
    print('z, LCDM H, release H, LCDM DL, release DL, percent distance shift')
    for j in [20,200,400,1000,2000,3000,4000,6000,10000]:
        print(*(round(v,6) for v in (z[j],L[j],G[j],DL[j],DG[j],100*(DG[j]/DL[j]-1))))
    for lim in [1,2,3,5]:
        use=(z>0)&(z<=lim)
        print('z<=',lim, 'max relative distance difference',max(abs(DG[use]/DL[use]-1)))
        for w in (False,True):
            for H in (L,G):
                params,errs=project(z,H,w,lim)
                print('proxy',params,'max relative errors D,H,dV',errs)
