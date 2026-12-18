"""Spherical voids up to first contact with the pressure branch. No N-body runs."""
import os,ctypes
for k in ('OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS'):
    os.environ[k]='1'
if os.name=='nt':
    lib=ctypes.windll.kernel32
    assert lib.SetPriorityClass(ctypes.c_void_p(lib.GetCurrentProcess()),64)
import json,csv
from pathlib import Path
import numpy as np
from scipy.interpolate import PchipInterpolator
from scipy.integrate import cumulative_trapezoid

ROOT=Path(__file__).resolve().parent
DATA=ROOT.parent/'inputs'
FIT=json.loads((DATA/'void_fits.json').read_text())
WB,MIX=FIT['fit_parameters'][:2]
B=5.333*WB
LB,LC,LH=FIT['lcdm_parameters'][:3]
WR=2.4728e-5*(1+.2271*3.044)
ETA=.029866844393522368
FTAB=np.load(DATA/'release.npy',allow_pickle=False)
j=int(MIX/.05)
t=MIX/.05-j
FS=PchipInterpolator(-np.log1p(np.round(np.arange(30,-1e-9,-.01),4)),
                     (1-t)*FTAB[j]+t*FTAB[j+1],extrapolate=False)
ZLIST=(0.,.25,.5,1.,1.5,2.)

def background(n=160000):
    # Same fitted exponential branch, units and clock as adaptive_boundary.py.
    x=np.linspace(np.log(1e-8),0,n)
    ix=x>=-np.log(31)
    s=np.ones_like(x)
    s[ix]=np.exp(-ETA*FS(x[ix]))
    minus_ds=np.zeros_like(x)
    minus_ds[ix]=s[ix]*ETA*FS.derivative()(x[ix])
    V=cumulative_trapezoid(B*np.exp(-3*x)*minus_ds,x,initial=0)
    K=V[-1]+B*(s[-1]-np.exp(-ETA))
    return PchipInterpolator(x,s),PchipInterpolator(x,V),K

def solve(z,geo,bg,N=1024,nseed=800,ai=.01,rad_local=True):
    # y = local scale / a, p=dy/d ln a; D = integrated loss in units B
    # in initial comoving volume. Evolve the loss as a Stieltjes integral
    # by using the *exact change of interpolated survival* on each step.
    x=np.linspace(np.log(ai),-np.log1p(z),2*N+1)
    a=np.exp(x)
    wb,bc=(WB,B) if geo else (LB,LC)
    s,v,K=bg
    S=s(x) if geo else np.ones_like(x)
    V=v(x) if geo else np.full_like(x,LH**2-wb-bc-WR)
    M=wb+bc*S
    R=WR/a
    W=M+R+V*a**3
    H=np.sqrt(W/a**3)
    drag=2-(3*M+4*R)/(2*W)
    threshold=3*(K-V)*a**3/(bc*S) if geo else np.zeros_like(x)
    # Descending initial underdensity grid, denser near the mean.
    u=np.linspace(0,1,nseed+1)
    di=-.65*u**2
    init=1+di
    rate=ai/(ai+2*WR/(3*(wb+bc)))
    y=np.ones_like(di)
    p=-rate*di/3
    D=np.zeros_like(di)
    curvature=ai**2*((M[0]*init+R[0]+V[0]*ai**3)/ai**3-(H[0]*(1+p))**2)
    h=x[2]-x[0]
    min_gap=np.ones_like(di)
    def accel(i,y,p,D):
        diff=((wb+bc)*init-bc*D)/y**3-M[i]
        if rad_local: diff+=2*R[i]*(y**(-4)-1)
        return -drag[i]*p-y*diff/(2*W[i])
    for i in range(0,2*N,2):
        # RK4 stage weights from the quadratic interpolant of S over each step.
        ds=S[i]-S[i+2]
        bend=S[i]-2*S[i+1]+S[i+2]
        k1=accel(i,y,p,D)
        d1=(ds+2*bend)*y**3
        y2=y+.5*h*p
        p2=p+.5*h*k1
        k2=accel(i+1,y2,p2,D+.5*d1)
        d2=ds*y2**3
        y3=y+.5*h*p2
        p3=p+.5*h*k2
        k3=accel(i+1,y3,p3,D+.5*d2)
        d3=ds*y3**3
        y4=y+h*p3
        p4=p+h*k3
        k4=accel(i+2,y4,p4,D+d3)
        d4=(ds-2*bend)*y4**3
        y=y+(h/6)*(p+2*p2+2*p3+p4)
        p=p+(h/6)*(k1+2*k2+2*k3+k4)
        D=D+(d1+2*d2+2*d3+d4)/6
        gap=(init-D)/(y**3*S[i+2])-threshold[i+2]
        min_gap=np.minimum(min_gap,gap)
    # Mathematical continuation beyond first touch is used ONLY to bracket
    # the boundary. All comparisons are restricted to the cold side.
    bm=init/y**3
    cm=(init-D)/y**3/S[-1]
    dm=(bm*wb+bc*S[-1]*cm)/M[-1]
    stop=np.flatnonzero(min_gap<=0)
    last=stop[0] if len(stop) else len(di)-1
    ok=slice(0,last+1)
    if rad_local:
        residual=(1+p/y)**2-(dm*M[-1]+R[-1]/y**4+V[-1]*a[-1]**3)/W[-1]+curvature/(a[-1]*y*H[-1])**2
        assert np.max(np.abs(residual[ok]))<2.e-5
    fields=dict(seed=di,b=bm,c=cm,m=dm,U=p/y,loss=D/init)
    assert np.max([abs(bm[0]-1),abs(cm[0]-1),abs(p[0])])<2e-8
    assert np.all(np.diff(dm[ok])<0)
    def sample(key,val):
        axis=fields[key][ok][::-1]
        return {k:PchipInterpolator(axis,arr[ok][::-1],extrapolate=False)(val).item() if np.ndim(val)==0
                else PchipInterpolator(axis,arr[ok][::-1],extrapolate=False)(val)
                for k,arr in fields.items()}
    boundary=None
    if len(stop):
        ss=slice(last-2,last+2)
        boundary={k:float(PchipInterpolator(min_gap[ss][::-1],v[ss][::-1])(0))
                  for k,v in fields.items()}
        assert abs(boundary['c']-threshold[-1])<1.e-7
    info=dict(z=z,H=100*H[-1],S=S[-1],limit=threshold[-1],limit_max=max(threshold),
              matter_units=M[-1],K=K,contrast_bound=bc*(1-S[-1])/M[-1],
              baryon_bound=1-S[-1]+S[-1]*threshold[-1])
    return sample,info,boundary

def compare(z,bg,**kw):
    G,info,edge=solve(z,True,bg,**kw)
    L,ref,_=solve(z,False,bg,**kw)
    rows=[]
    for delta in (.05,.1,.2,.4,.6,.8):
        if delta<=edge['m']: continue
        g=G('m',delta)
        l=L('m',delta)
        assert abs(l['b']-delta)<1.e-9
        # v is peculiar outflow at a common proper radius of 20 Mpc.
        vg=info['H']*20*g['U']
        vl=ref['H']*20*l['U']
        sameb=G('b',delta) if delta>=edge['b'] else None
        boost=(delta-sameb['m'])/(1-delta) if sameb else np.nan
        if sameb: assert -1.e-8< boost <info['contrast_bound']+1.e-8
        rows.append(dict(z=z,matter_fraction=delta,baryon_fraction_of_mean=g['b'],
             baryon_enrichment_pct=100*(g['b']/delta-1),loss_pct=100*g['loss'],
             flow_geo=g['U'],flow_lcdm=l['U'],km_s_geo=vg,km_s_lcdm=vl,
             extra_km_s=vg-vl,extra_contrast_at_fixed_b_pct=100*boost,
             physical_deficit_ratio_at_fixed_b=(1+boost)*info['matter_units']/ref['matter_units']))
    return {**info,**{'edge_'+k:v for k,v in edge.items()}},rows

def write(name,rows):
    with (ROOT/name).open('w',newline='') as f:
        w=csv.DictWriter(f,fieldnames=list(rows[0]))
        w.writeheader()
        w.writerows(rows)

if __name__=='__main__':
    bg=background()
    edges,rows=[],[]
    for z in ZLIST:
        edge,batch=compare(z,bg)
        edges.append(edge)
        rows.extend(batch)
        print(z,'H, onset C,b,m,seed, bound',*[round(edge[k],7) for k in ('H','limit','edge_b','edge_m','edge_seed','contrast_bound')],flush=True)
        if not z:
            print('K',edge['K'])
            for d in batch:
                print(*[round(d[k],6) for k in ('matter_fraction','baryon_enrichment_pct','km_s_geo','km_s_lcdm','extra_km_s','extra_contrast_at_fixed_b_pct')])
    write('onset.csv',edges)
    write('predictions.csv',rows)
