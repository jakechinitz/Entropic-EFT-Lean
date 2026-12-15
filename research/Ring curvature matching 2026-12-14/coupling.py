"""Conditional matching to the I.6 count action. No empirical couplings enter."""
import os
for key in ('OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS'):
    os.environ[key]='1'
import mpmath as m
import sympy as sy
import numpy as np
m.mp.dps=65

def signs():
    x,z=sy.symbols('x z')
    s=2*(x*x-2)/(x*(x*x-3))
    A=x**5-4*x**3+3*x+s*(5*x**4-12*x**2+3)-8*x**3+12*x
    B=10*x**4-48*x**2+18+s*(20*x**3-24*x)
    eta=sy.factor(6*B/A**2)
    assert eta.subs(x,2)==sy.Rational(35,36)
    for f in (x-s,-eta):
        p,q=sy.cancel(sy.diff(f,x)).as_numer_denom()
        for poly in (p,q):
            assert min(sy.Poly(poly.subs(x,z+2),z).all_coeffs())>=0
            assert poly.subs(x,3)>0
    print("Exact monotonicity on x>2 passed")

def local(x):
    s=2*(x*x-2)/(x*(x*x-3))
    A=x**5-4*x**3+3*x+s*(5*x**4-12*x*x+3)-8*x**3+12*x
    B=10*x**4-48*x*x+18+s*(20*x**3-24*x)
    return x-s,A,6*B/A**2

def character(t,N):
    # Include triality-zero (p,q). Kernel weights d_R^2 exp(-t C_R/2).
    a=b=c=m.mpf(0)
    for p in range(N+1):
        for q in range(p%3,N+1,3):
            d=(p+1)*(q+1)*(p+q+2)//2
            C=m.mpf(p*p+q*q+p*q+3*(p+q))/3
            w=d*d*m.exp(-t*C/2)
            a+=w; b+=w*C; c+=w*C*(2*C-1)
    return b/(8*a), (b/a)**2/128-c/(320*a)

def solve(beta,M,r):
    target=3*beta/(2*M)
    assert 0<target<m.mpf(35)/36
    x=m.findroot(lambda x:local(x)[2]-target,(m.mpf('2.01'),m.mpf('2.2')))
    assert x>2
    t,A,eta=local(x)
    Jdt=beta*A/16
    print('beta,eta,x,theta,J*a_t,J*d,gap*d bound:',
          *[m.nstr(v,13) for v in (beta,eta,x,t,Jdt,Jdt/r,Jdt*t/(6*r))])
    assert abs(-3*beta*(1-eta)/64-(-3*beta/64+9*beta**2/(128*M)))<m.mpf('1e-58')
    # Test the 6-site band bounds on the full flux interval.
    phases=np.linspace(0,np.pi,1001)
    H=np.broadcast_to(np.diag([2.]+[2.+float(t)]*5),(len(phases),6,6)).astype(complex).copy()
    for j in range(5): H[:,j,j+1]=H[:,j+1,j]=-1
    H[:,0,5]=-np.exp(1j*phases)
    H[:,5,0]=H[:,0,5].conj()
    E,U=np.linalg.eigh(H)
    gap=(E[:,1].min()-E[:,0].max())
    anchor=np.min(abs(U[:,0,0])**2)
    assert gap>float(t)/6 and anchor>1/6
    print('sampled global gap*d, min anchor:',gap*float(Jdt/r),anchor)
    assert abs(E[:,1].min()-(2+float(t)-np.sqrt(3)))<1e-12
    assert abs(E[:,0].max()-E[-1,0])<1e-12
    # Independent high precision six-site diagonalization along inequivalent Cartan rays.
    def shift(phi):
        h=m.diag([2]+[2+t]*5)
        for j in range(5): h[j,j+1]=h[j+1,j]=-1
        h[0,5]=-m.exp(1j*phi);h[5,0]=-m.exp(-1j*phi)
        return m.eighe(h,eigvals_only=True)[0]-(2+t-x)
    for ray in ((1,-1,0),(1,1,-2)):
        norm=m.sqrt(2*sum(y*y for y in ray))
        vals=[]
        for a in (m.mpf('.04'),m.mpf('.02'),m.mpf('.01')):
            ph=[(j-k)*a/norm for j in ray for k in ray]
            delta=sum(1-m.cos(z) for z in ph)/8
            ring=Jdt*sum(shift(z) for z in ph)
            count=-M*m.log1p(-beta*delta/M)
            vals.append((ring-count)/a**6)
        print(ray,'(ring-count)/angle^6',*[m.nstr(y,10) for y in vals])
        assert abs(vals[-1]/vals[-2]-1)<m.mpf('.002')
    return t

if __name__=='__main__':
    signs()
    r=4*m.sqrt(2)/3
    h=2*m.log(m.mpf(14)/13)/3
    k,b=character(4*h,64)
    km,bm=character(6*h,64)
    for t,ans in [(4*h,(k,b)),(6*h,(km,bm))]:
        assert max(abs(i-j) for i,j in zip(ans,character(t,48)))<m.mpf('1e-30')
    betaE=8*k/3
    beta=3*r**2*betaE/16
    g2=8/(3*m.sqrt(betaE*beta))
    M=int(m.ceil(beta/m.mpf('0.6325961979')))
    print('h,beta_E,beta_M,g2,slots',*[m.nstr(y,13) for y in (h,betaE,beta,g2,M)])
    print('continuous generator d*kE, d*kM (speed 1), g2; spatial curvature speed check',
          *[m.nstr(y,13) for y in (2*h/r,r/(8*h),16*h/(m.sqrt(3)*r),m.sqrt(8*h*8*km/3)/r)])
    print('min slots from ring, from return',float(54*beta/35),float(beta/m.mpf('0.6325961979')))
    assert 13<54*beta/35<14
    print('heat-only magnetic beta and quartic target',float(8*km/3),float(1+8*bm/km))
    assert 1+8*bm/km>m.mpf(35)/36
    assert M==14
    solve(beta,M,r)
    e=m.mpf('3.7874525223');mag=m.mpf('3.8083143498')
    correction=(e-mag)*2*r/m.sqrt(3)
    print('I.5 one-loop counterterm, inverse alpha',float(correction),float(4*m.pi*e))
    assert 13<54*(beta+correction)/35<14
    solve(beta+correction,M,r)
