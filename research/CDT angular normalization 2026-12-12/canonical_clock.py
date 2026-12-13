"""Test the direct Euclidean clock identification. Read-only inputs, no Monte Carlo."""
import os, sys, json, hashlib, math
from pathlib import Path
from fractions import Fraction as F
from decimal import Decimal
for key in ('OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS','BLIS_NUM_THREADS'):
    os.environ[key]='1'
sys.dont_write_bytecode=True
here=Path(__file__).resolve().parent
base=here.parent/'Matter sector/chain_clock_2026-10-13/unified_micro_model'
sys.path.insert(0,str(base))
import numpy as np
from scipy.linalg import eigh
from scipy.optimize import brentq
from scipy.special import logsumexp
from metric_measure import finite_lift
from corner_model import parameters
from clock_volume_matching import equivalent_duration

def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
for stem in ['metric_measure','clocked_reconnection_step','corner_model','area_metric_dynamics','clock_volume_matching']:
    print(stem,sha(base/(stem+'.py')))
p=parameters()
T=p['tetra_edge']*math.sqrt(7+3/8)
Tv=equivalent_duration(p['tetra_edge'],7,12/10,False)
unit=16*np.pi*p['G_bare']/.02**2
audit,sp=finite_lift(weyl=True,return_matrix=True)
H=sp.toarray()
assert H.shape==(729,729) and np.allclose(H,H.T)
i=364 # 111111 base three
probe=np.sqrt(1-(.05+.7*(np.arange(729)//243)/2))
saved=json.loads((base/'clocked_reconnection_step_results.json').read_bytes())
assert abs(unit/saved['computational_energy_unit_in_inverse_ticks']-1)<1e-12
assert np.allclose([min(probe),max(probe)],saved['lapse_eigenvalue_range'])
print('half H15 reference time, alternative volume time, unit',T,Tv,unit)
print('microscopic lift error',audit['relative_intertwining_error'])
eig0=eigh(H,eigvals_only=True)
print('H two lowest inverse ticks',eig0[:2])
# Verify safe (rounded out) bounds via inertia at two cuts.
from scipy.linalg import ldl
for shift,expected in [(-66061,1),(-57120,1)]:
    L,D,perm=ldl(H-shift*np.eye(len(H)))
    err=np.linalg.norm(L@D@L.T-(H-shift*np.eye(len(H))))
    inertia=int(np.sum(np.linalg.eigvalsh(D)<0))
    assert err<1e-6 and inertia==expected and min(abs(eig0-shift))>.5
    print('inertia negative count at',shift,inertia,'reconstruction residual',err)

def matrix(N): return np.sqrt(N)[:,None]*H*np.sqrt(N)[None,:]
def moments(N,t,show=False):
    # Leading spectral term, with source derivatives of BOTH eigenvalue and overlap.
    K=matrix(N)
    e,V=eigh(K)
    v=V[:,0]
    assert min(abs(v))>1e-10 and t*(e[1]-e[0])>10000
    def R(w): return V[:,1:]@((V[:,1:].T@w)/(e[1:]-e[0]))
    mu=v@(N*v)
    vp=-R(N*v)
    vpp=-2*R((N-mu)*vp)-v*(vp@vp)
    ep2=2*vp@(N*v)
    mean=t*mu-2*vp/v
    var=-t*ep2+2*(vpp/v-(vp/v)**2)
    if show:
        print('lapse extremes, gap, overlap at center, least abs overlap',min(N),max(N),e[1]-e[0],abs(v[i]),min(abs(v)))
        print('center',mean[i],var[i],'trace',t*mu,-t*ep2)
        print('all basis means min max',min(mean),max(mean),'log curvatures min max',min(var),max(var))
        # Independent finite differences on the complete spectrum with ground shift.
        def logz(s):
            a,W=eigh(K+np.diag(s*N))
            return logsumexp(-t*(a-e[0]),b=W[i,:]**2)
        h=4.
        b,c,d=logz(-h),logz(0.),logz(h)
        err1=abs((b-d)/(2*h)-mean[i])
        err2=abs((b+d-2*c)/h**2-var[i])
        print('central finite difference errors',err1,err2)
        assert err1<2e-6 and err2<2e-8
    return mean,var

print('UNFITTED N.15 fixture, direct Euclidean continuation')
m,v=moments(probe,T,True)
print('same fixture at volume-based interval')
mv,vv=moments(probe,Tv,True)
print('unit lapse exact mean and curvature',T,0)
# Load the covariant benchmarks only after computing direct canonical results.
from clock_bounds import sf, oriented, sym
assert abs(T-sf.ref['parameters']['tetra_edge']*math.sqrt(7+3/8))<1e-12
raw=json.loads(sf.src.read_bytes(),parse_float=Decimal)
Y=[F(r['length_E'][0]) for r in raw]
I=[j for j,r in enumerate(raw) if r['N4']==22]
assert len(I)==1800
def stats(I):
    u=sum(Y[j] for j in I)/len(I)
    return u,sum((Y[j]-u)**2 for j in I)/len(I)
target,var=map(float,stats(I))
print('22 first mean variance',target,var)
assert np.ptp([sf.rows[j]['log_weight'] for j in I])<1e-10
z=np.array([r['log_weight'] for r in sf.rows])
w=np.exp(z-logsumexp(z))
y=np.array(list(map(float,Y)))
print('unfiltered 1920 mean and variance',w@y,w@((y-w@y)**2))
for label,O in [('22', [a for a in oriented.values() if a[0] in I]),('all',list(oriented.values()))]:
    assert all(len({raw[j]['N4'] for j in a})==1 for a in O)
    u,r=zip(*(stats(a) for a in O))
    print('orbits',label,len(O),'mean range',float(min(u)),float(max(u)),'variance floor',float(min(r)))
    assert min(r)>F(51,10000)
    # Test against the entire fixed set of count-basis endpoints.
    assert max(m)<float(min(u))
    assert max(v)<.0051 and max(vv)<.0051
a=np.sort(y[I])
print('distinct readings separated by >1e-7',1+int((np.diff(a)>1e-7).sum()))
assert (np.diff(a)>1e-7).sum()>=73
print('CALIBRATED controls only. Target used from here.')
print('constant lapse fitting mean',target/T,'curvature 0')
def family(x): return 1-x*(1-probe)
x=brentq(lambda f:moments(family(f),T)[0][i]-target,0,1,xtol=1e-11)
print('contrast fit',x)
mf,vf=moments(family(x),T,True)
assert abs(mf[i]-target)<1e-9 and vf[i]<.0051
print('curvature ratio CDT/fitted',var/vf[i])
# Uniform analytic bound in the high-lapse window. See CANONICAL_CLOCK.md.
assert 6<T<9 and 6<Tv<9
g=F(9,10)*66061-57120
assert g>2334
B=2*F(1,100)*(F(9,1)/g+F(1002000,1)/g**2)+F(1,10**20)
print('gap lower bound',float(g),'upper bound on log curvature',float(B))
assert B<F(38,10000)
print('PLACEMENT AVERAGE. Exact rational checks on archived decimals.')
# A P-Q-P term has two ground-to-excited transitions. Half the
# spectral width bounds EACH one. Other terms keep the full-width bound.
B2=2*F(1,400)*9/g+2*F(1,100)*1680/g**2+F(1,10**20)
print('sharpened bound for ground amplitude >=0.025',float(B2))
assert B2<F(26,10**6)
Y2=[F(r['length_E'][1]) for r in raw]
M,V=stats(I)
C=sum((Y[j]-M)*Y2[j] for j in I)/len(I)
for label,G in [('simultaneous relabelling',oriented),('also pooled with reverse',sym)]:
    groups=[a for a in G.values() if a[0] in I]
    assert sorted(j for a in groups for j in a)==I
    pts=[]
    within=between=wc=bc=F(0)
    for a in groups:
        u,r=stats(a)
        v2=sum(Y2[j] for j in a)/len(a)
        wt=F(len(a),len(I))
        pts.append((u,v2))
        within+=wt*r
        between+=wt*(u-M)**2
        wc+=wt*sum((Y[j]-u)*Y2[j] for j in a)/len(a)
        bc+=wt*(u-M)*v2
    assert V==within+between and C==wc+bc
    print(label,'within, between, within fraction, between/fitted',float(within),float(between),float(within/V),float(between)/vf[i])
    print('cov within, between, full',float(wc),float(bc),float(C))
    assert wc<0<bc and C<0
    left=max(u for u,_ in pts if u<M)
    right=min(u for u,_ in pts if u>M)
    assert all((u-left)*(u-right)>=0 for u,_ in pts)
    print('nearest means, exact-target variance floor',float(left),float(right),float((M-left)*(right-M)))
    for m0 in (M-F(1,10000),M+F(1,10000)):
        assert left<m0<right and (m0-left)*(right-m0)>F(28,10**6)>B2
print('PASS')
