"""Appendix S.7, negative-energy diamond bands, continuous time and unit charge."""
import os
for key in ('OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS'):
    os.environ[key]='1'
if os.name == 'nt':
    import ctypes
    ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(),0x4000)
import numpy as np
from math import pi

d=np.array([[1,1,1],[1,-1,-1],[-1,1,-1],[-1,-1,1]],float)/4
G=2*pi*np.linalg.inv(d[1:]-d[0])
vol=0.25
v=1/np.sqrt(3.)
axis=G[:,0]/np.linalg.norm(G[:,0])
pol=np.cross(axis,[1.,0,0]); pol/=np.linalg.norm(pol)
pauli=np.array([[[0,1],[1,0]],[[0,-1j],[1j,0]],[[1,0],[0,-1]]])

def hops(r):
    paths=[]; Ts=[]
    for i,x in enumerate(d):
        T=np.zeros((4,4),complex)
        T[:2,2:]=-1j*np.einsum('a,aij->ij',x/np.linalg.norm(x),pauli)
        paths.append([x,0*x]); Ts.append(T)
        for y in d[:i]:
            for a,s in [(0,1),(2,-1)]:
                T=np.zeros((4,4),complex)
                T[a:a+2,a:a+2]=-r*s*np.eye(2)/2
                paths.append([s*x,-s*y]); Ts.append(T)
    return np.array(paths),np.array(Ts).reshape(-1,16)

def adj(a):
    return a.conj().swapaxes(-1,-2)

def grid(N,shift=0):
    u=(np.arange(N)+shift)/N
    return np.stack(np.meshgrid(u,u,u,indexing='ij'),axis=-1).reshape(-1,3)@G.T

def evaluate(k,m,r,qvals,e=pol,finite=False,weight=None,model=hops):
    """qvals are Cartesian wavevectors. Center the bubble at k for BZ integration."""
    paths,T=model(r)
    end=paths.sum(axis=1)
    mid=paths.cumsum(axis=1)-paths/2-end[:,None,:]/2
    onsite=(m+6*r)*np.diag([1,1,-1,-1])
    ans=np.zeros((len(qvals)+1,3))
    if weight is None:
        weight=np.full(len(k),1/len(k))
    for i in range(0,len(k),4096):
        z=np.exp(1j*(k[i:i+4096]@end.T))
        w=weight[i:i+4096]/vol
        def mat(a):
            return (a@T).reshape(-1,4,4)
        def bands(a):
            h=mat(a)
            E,U=np.linalg.eigh(h+adj(h)+onsite)
            return E,U
        E,U=bands(z)
        occ=U[:,:,:2]
        for j,q in enumerate([np.zeros(3),*qvals]):
            f=((paths@e)*np.sinc((paths@q)/(2*pi))*np.exp(1j*(mid@q))).sum(axis=1)
            contact=mat(-z*(abs(f)**2))
            C=2*(occ.conj()*(contact@occ)).real.sum(axis=(1,2))
            a=np.exp(0.5j*(end@q))
            if j==0:
                Em,Um,Ep,Up,zm=E,U,E,U,z
            elif finite:
                Em,Um=E,U
                Ep,Up=bands(z*(a*a))
                zm=z*a
            else:
                Em,Um=bands(z*a.conj())
                Ep,Up=bands(z*a)
                zm=z
            J=mat(1j*zm*f)+adj(mat(1j*zm*f.conj()))
            amp=abs(adj(Up[:,:,2:])@J@Um[:,:,:2])**2
            gap=Ep[:,2:,None]-Em[:,None,:2]
            # Time reversal equates the two directed integrated bubbles.
            P=-2*(amp/gap).sum(axis=(1,2))
            el=2*(amp/gap**3).sum(axis=(1,2)) if j==0 else 0*C
            ans[j]+=np.array([C,P,el])@w
    return ans

def test():
    for N,m,r,C,P in [(3,.3,.2,2.319569,-2.058025),(4,.3,.2,5.622040,-5.268218),
                      (4,.6,.2,5.212003,-4.937010),(4,.3,.1,6.237258,-5.976798)]:
        q=G[:,0]/N
        t=evaluate(grid(N),m,r,[q],finite=True)
        out=t[1,:2]*N**3*vol/2
        print('S.7',N,m,r,out,t[0,2],flush=True)
        assert np.max(abs(out-[C,P]))<5.1e-7
        if m==.3 and r==.2:
            assert abs(t[0,2]-{3:.94478,4:.42975}[N])<5.1e-6
        g=evaluate(grid(N),m,r,[q],axis,True)
        assert abs(g[1,:2].sum())<1e-12

def report(k,m=.3,r=.2,step=.04,unit=axis,e=pol,weight=None,model=hops):
    qs=step*np.array([2,1,.5])
    t=evaluate(k,m,r,qs[:,None]*unit,e,weight=weight,model=model)
    k0=t[0,:2].sum()
    ze=t[0,2]
    b=(t[1:,:2].sum(axis=1)-k0)/qs**2
    fit=(4*b[1:]-b[:-1])/3
    zb=(16*fit[1]-fit[0])/15
    print(f'Npts={len(k)} m={m} r={r} K0={k0:.3g} ZE={ze:.9f} B(q)={b} ZB={zb:.9f} speed^2/v^2={3*zb/ze:.8f}',flush=True)
    return ze,zb

if __name__=='__main__':
    test()
    for n in (12,20,32,48):
        report(grid(n))
