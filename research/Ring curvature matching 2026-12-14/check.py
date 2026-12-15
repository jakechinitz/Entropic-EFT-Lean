"""Test I.7a with its ring strength fixed by the curvature at zero flux."""
import os
for k in ('OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS'):
    os.environ[k]='1'
import numpy as np
from fractions import Fraction as Q
from math import pi

def D(x):
    return x**5-4*x**3+3*x

def F(t,s):
    x=t+s
    return s*D(x)-2*(x**4-3*x**2+1)

def slope(t,s):
    x=t+s
    return D(x)+s*(5*x**4-12*x**2+3)-8*x**3+12*x

def curvature(t,s):
    x=t+s
    return 10*x**4-48*x*x+18+s*(20*x**3-24*x)

def root(t,u):
    lo,hi=Q(0),Q(2,t-2)
    assert F(t,lo)<2*u<F(t,hi)
    for _ in range(85):
        s=(lo+hi)/2
        if F(t,s)<2*u: lo=s
        else: hi=s
    return lo,hi

def check(t):
    a,b=root(t,1)
    c,d=root(t,-1)
    err=2*curvature(t,Q(2,t-2))/D(t)**2
    # These bounds enclose the exact maximum relative excess, at flux pi.
    lower=slope(t,a)*(a-d)/4-1
    upper=slope(t,b)*(b-c)/4-1
    assert 0<lower<upper<err and upper-lower<Q(1,10**14)
    A=float(slope(t,a))
    print(f"{t:2d}  {A/t**5:.9f}   {float(upper):.9g}   {float(err):.9g}    {float(upper*t**6):.6g}")
    # Direct six-site check without the scalar resolvent. Use a twisted last bond.
    phi=np.linspace(0,pi,257)
    H=np.broadcast_to(np.diag([2.]+[2.+t]*5),(len(phi),6,6)).astype(complex).copy()
    for i in range(5): H[:,i,i+1]=H[:,i+1,i]=-1
    H[:,0,5]=-np.exp(1j*phi)
    H[:,5,0]=H[:,0,5].conj()
    E,V=np.linalg.eigh(H)
    assert np.min(E[:,1]-E[:,0])>=t-2-1e-12
    assert np.min(abs(V[:,0,0])**2)>1-2/t
    assert abs(E[0,0]-(2-float(a)))<2e-13
    cost=(E[:,0]-E[0,0])*A/2
    target=1-np.cos(phi)
    tol=A*1e-13
    assert (cost>=target-tol).all() and (cost<=target*(1+float(upper))+tol).all()
    assert abs(cost[-1]/2-1-float(upper))<tol
    # The same scalar ratios apply to a sum over adjoint phases.

if __name__=='__main__':
    print(' t   J/J_old       max excess     analytic bound   t^6 excess')
    for t in (4,5,6,8,10,12,16,32,64):
        check(t)
