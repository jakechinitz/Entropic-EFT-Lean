"""Projection exercise on the published DES-SV profile shape. No survey fits."""
from voids import *
from scipy.integrate import cumulative_simpson
from scipy.special import roots_legendre

def project(x,dens,step=.002,n=192):
    # Density excess in physical units scaled by rho_100*(1+z)^3.
    # Distances in units of the same physical Rv. Smooth compact truncation
    # is unnecessary here because the outer density is already negligible.
    u,w=roots_legendre(n)
    R=np.linspace(0,3,int(round(3/step))+1)
    d=PchipInterpolator(x,dens)
    sigma=np.zeros_like(R)
    for lo,hi in [(0,1),(1,2),(2,5),(5,12),(12,30)]:
        t=lo+(hi-lo)*(u+1)/2
        sigma+=(hi-lo)*(d(np.hypot(R[:,None],t))@w)
    mean=2*cumulative_simpson(R*sigma,x=R,initial=0)
    DS=np.zeros_like(R)
    DS[1:]=mean[1:]/R[1:]**2-sigma[1:]
    return R,DS

def make(z=.57):
    bg=background()
    # For a family of enclosed spheres use uniform background radiation.
    G,g,edge=solve(z,True,bg,rad_local=False)
    L,l,_=solve(z,False,bg,rad_local=False)
    print('At z',z,'cold-side onset (matter fraction)',edge['m'])
    print('fixed central matter',G('m',.4),L('m',.4))
    # The shape is calibrated on *matter*, used here as an assumed baryon
    # template in both models to study sensitivity. No observed baryon map.
    x=np.linspace(0,31,31001)
    b=1-.60*(1-(x/1.05)**2.1)/(1+x**9.1)
    avg=b.copy()
    avg[1:]=3*cumulative_simpson(x*x*b,x=x,initial=0)[1:]/x[1:]**3
    assert avg.min()>.399 and avg.max()<1.
    # m_local = m_enc + r/3 d(m_enc)/dr
    #         = m_enc + (b_local - b_enc) d(m_enc)/d(b_enc).
    mapped=G('b',np.linspace(.37,1,1801))
    curve=PchipInterpolator(mapped['b'],mapped['m'])
    m=curve(avg)+curve.derivative()(avg)*(b-avg)
    assert np.all(m>0)
    print('central baryons, release matter',b[0],m[0])
    def calc(step,n):
        R,D0=project(x,(b-1)*l['matter_units'],step,n)
        _,D1=project(x,(m-1)*g['matter_units'],step,n)
        return R,D0,D1
    R,A,B1=calc(.002,160)
    R2,A2,B2=calc(.001,256)
    mask=(R>=.2)&(R<=2)
    scale=np.max(abs(A[mask]))
    err=np.max(abs((A-B1)[mask]-(A2-B2)[::2][mask]))/scale
    print('peak relative change, max abs diff / peak, convergence',
          np.max(abs(B1[mask]))/scale-1,np.max(abs(A[mask]-B1[mask]))/scale,err)
    assert err<1e-6
    rows=[dict(R_over_Rv=rr,lcdm=aa,release=bb,diff_over_lcdm_peak=(bb-aa)/scale)
          for rr,aa,bb in zip(R[::5],A[::5],B1[::5])]
    write('projected_profile.csv',rows)
if __name__=='__main__':make()
