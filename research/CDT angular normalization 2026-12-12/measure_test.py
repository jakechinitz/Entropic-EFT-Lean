"""Local positive weights on the four existing boundary families.
Read-only. No simulations. Run with python -B measure_test.py."""
from slab_classes import *
import slab_freedom as sf
import numpy as np
import sympy as sy
import json, math
from scipy.optimize import root as solve
from scipy.special import logsumexp
from fractions import Fraction as Fr

def vec(h,split):
    a,b=features6(h,split)
    H,E=Counter(dict(a)),Counter(dict(b))
    assert set(H)<=set(range(3,9))
    return tuple(H[i] for i in range(3,9))+(E[10],)

baseline=json.loads((op/'causal_boundary_transfer_results.json').read_bytes())
classes={}
logentries={}
for key,hs in families():
    assert len(hs)==baseline['history_counts']['01' if key=='10' else key]
    boundary=cb.host.boundary(next(iter(hs)))
    hist={}
    L=[]
    for h in hs:
        assert cb.host.boundary(h)==boundary
        pq=sum(sum(v<6 for v in s) in (1,4) for s in h),len(h)
        v=vec(h,6)
        hlog=cb.logweight(h)
        L.append(hlog)
        if pq not in hist:hist[pq]=(Counter(),hlog)
        counts,h0=hist[pq]
        assert abs(hlog-h0)<2e-10
        counts[v]+=1
    assert len(hist)==2
    logentries[key]=float(logsumexp(L))
    assert abs(logentries[key]-baseline['log_transfer'][int(key[0])][int(key[1])])<1e-10
    for (p,n),(counts,h0) in sorted(hist.items()):
        print('class',key,p,n-p,'slabs',sum(counts.values()))
        classes[key,n]=counts
assert all(classes['10',n]==classes['01',n] for n in [23,25])
C=[c for (key,n),c in sorted(classes.items()) if key!='10']
V=[(np.array(list(c.keys()),dtype=float),np.array(list(c.values()),dtype=float)) for c in C]
J=sy.Matrix([[sum(k*v[i] for v,k in c.items()) for i in range(7)] for c in C])
ix=[0,1,2,3,4,6]
det=J[:,ix].det()
d=sy.Matrix([18,26,-146,102,-70,793,0])
assert det!=0 and J*d==sy.zeros(6,1)
print('exact Jacobian of class sums\n',J,'\nminor determinant',det,'\ntangent',list(d))
# Exact tangent-cone obstruction to a nonzero nearby hinge-only solution.
assert J[:,:6].rank()==5 and J[0,:6]-2*J[2,:6]+J[4,:6]==sy.zeros(1,6)
z0=(20,12,6,2,0,0)
va=(1,1,1,1,0,0)
vb=(1,1,2,-1,1,0)
vc=(1,3,-2,1,1,0)
def combine(*xs):return tuple(map(sum,zip(*xs)))
def hinge_counts(group):
    out=Counter()
    for key,n in C[group].items():
        out[key[:6]]+=n
    return out
assert hinge_counts(0)==Counter({z0:120})
assert hinge_counts(2)==Counter({combine(z0,va):72,combine(z0,vb):24,combine(z0,vc):24})
assert hinge_counts(4)==Counter({combine(z0,va,va):48,combine(z0,vb,vb):24,combine(z0,va,vc):48})
assert [sy.Matrix(v).dot(d[:6,0]) for v in (va,vb,vc)]==[0,-420,420]
print('seed cone checked, triangle-only Jacobian rank 5, tangent scores 0, -420, 420')
# The six means are log moment generating functions evaluated at t.
def residual(t):
    return np.array([logsumexp(x@t,b=w)-math.log(sum(w)) for x,w in V])
def jac(t):
    return np.array([np.average(x,axis=0,weights=w*np.exp(x@t)) for x,w in V])

features=[vec(h,5) for h in sf.slabs]
for n in [20,22]:
    assert Counter(v for h,v in zip(sf.slabs,features) if len(h)==n)==classes['00',n]
logs=np.array([r['log_weight'] for r in sf.rows])
Y=np.array([r['length_E'] for r in sf.rows])
X=np.array(features,float)
def clock(t):
    p=logs+X@t
    p=np.exp(p-logsumexp(p))
    mean=p@Y
    return mean,float(p@((Y[:,0]-mean[0])*(Y[:,1]-mean[1])))
zero=np.zeros(7)
mean,basecov=clock(zero)
assert abs(basecov-sf.ref['zero_mass_mixed_log_source_derivative'])<1e-13
print('baseline lengths, covariance',mean,basecov)
# A derivative using the saved clock lengths. Exact decimal arithmetic within
# the 22-simplex class also avoids any analytic continuity assumption on log weights.
score=[sum(a*int(b) for a,b in zip(v,d)) for v in features]
I=[i for i,h in enumerate(sf.slabs) if len(h)==22]
assert all(score[i]==0 for i,h in enumerate(sf.slabs) if len(h)==20)
assert sum(score[i] for i in I)==0
L=[[Fr(str(x)) for x in r['length_E']] for r in sf.rows]
def avg(vals):return sum(vals,Fr(0))/len(I)
mu=[avg(L[i][j] for i in I) for j in [0,1]]
deriv22=avg(score[i]*(L[i][0]-mu[0])*(L[i][1]-mu[1]) for i in I)/793
assert deriv22!=0
assert len(I)==1800
print('range of integer direction scores within class 22',min(score[i] for i in I),max(score[i] for i in I))
print('class 22 derivative in saved decimals',deriv22,float(deriv22))
p=np.exp(logs-logsumexp(logs))
deriv=p@((Y[:,0]-mean[0])*(Y[:,1]-mean[1])*np.array(score)/793.)
print('full clock covariance derivative per unit log weight at order 8',deriv)
assert abs(deriv)>1e-10
def step(param,prev):
    def full(u):
        t=np.zeros(7)
        t[ix]=u
        t[5]=param
        return t
    r=solve(lambda u:residual(full(u)),prev[ix],jac=lambda u:jac(full(u))[:,ix],tol=1e-11)
    t=full(r.x)
    assert np.max(np.abs(residual(t)))<1e-11
    return t
eps=1e-4
finite=(clock(step(eps,zero))[1]-clock(step(-eps,zero))[1])/(2*eps)
print('finite difference',finite)
assert abs(finite-deriv)<1e-8
for sign in [-1,1]:
    t=zero
    for i in range(1,11):t=step(i*sign*.01,t)
    m,cov=clock(t)
    print('log factors',list(map(float,t)))
    print('largest absolute class log error',max(abs(residual(t))),
          'range of multipliers over 00',np.exp([min(X@t),max(X@t)]))
    print('clock',m,cov,'change in magnitude (%)',100*(cov/basecov-1))
print('PASS')
