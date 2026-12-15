"""Shared directional renewal in a filled, symmetry-preserving Slater sea.
Each site has four neighboring ports. I.9 units d=c=1 and t=3/4.
"""
from response import np, d, pauli, grid, adj
from math import sqrt


class Sea:
    def __init__(self, n, improved=True, shift=0.):
        z=np.exp(1j*(grid(n,shift)@d.T))
        normal=d*4/sqrt(3.)
        v=z@normal
        self.w=.75*((.75*z-z.conj()**3/12 if improved else z)@normal)
        self.t=(v.conj()*v).real.sum(1)/4
        self.p=(.25j*np.cross(v,v.conj())).real
        self.w2=(self.w.conj()*self.w).real.sum(1)
        self.j=(1j*np.cross(self.w,self.w.conj())).real
        self.pp=(self.p*self.p).sum(1)
        self.pj=(self.p*self.j).sum(1)
        self.jj=(self.j*self.j).sum(1)
        self.pw2=abs((self.p*self.w).sum(1))**2
        self.v=v
        assert abs(self.t.mean()-1)<1e-12

    def fill(self,a,b,m):
        # Positive energies sqrt(A +- B) by squaring the 4x4 Bloch matrix.
        M=m+(2*a+4*b)*self.t
        l=2*(a-b)
        X=2*M*l
        A=M*M+l*l*self.pp+self.w2
        B2=(X*X*self.pp+2*X*self.pj+self.jj)+4*l*l*self.pw2
        # E+ + E- = sqrt(2(A+sqrt(A^2-B^2))). A positive regulator avoids poles.
        gap=A*A-B2
        if gap.min()<=0:
            raise ArithmeticError("Gap too small on this mesh")
        D=np.sqrt(gap)
        S=np.sqrt(2*(A+D))
        def occ(dM,dl,deg):
            dX=2*(dM*l+M*dl)
            dA=2*(M*dM+l*dl*self.pp)
            half_dB2=dX*(X*self.pp+self.pj)+4*l*dl*self.pw2
            return .5-((dA+(A*dA-half_dB2)/D)/S).mean()/(4*deg)
        return np.array([occ(2*self.t,2,2),occ(4*self.t,-2,4)]), S.mean()

    def direct(self,a,b,m):
        # Independent check in the full six-direction-spin covariance.
        # Generate Q, A and B masses by compressing the original spin projectors.
        eye=np.eye(2)
        sig=pauli.transpose(1,0,2).reshape(2,6)
        P=sig.conj().T@sig/3
        R=2*(a*P+b*(np.eye(6)-P))
        L=(sqrt(3)/2*self.v[:,:,None,None]*eye).reshape(-1,6,2)
        Q=-1j*np.einsum('ni,ijk->njk',self.w,pauli)
        H=np.empty((len(Q),4,4),complex)
        H[:,:2,:2]=m*eye+adj(L.conj())@R@L.conj()
        H[:,2:,2:]=-m*eye-adj(L)@R@L
        H[:,:2,2:]=Q
        H[:,2:,:2]=adj(Q)
        E,U=np.linalg.eigh(H)
        u,S=self.fill(a,b,m)
        expected=u[0]*P+u[1]*(np.eye(6)-P)
        errors=[abs(S-E[:,2:].sum(1).mean())]
        for Z in [L.conj()@U[:,:2,:2],L@U[:,2:,2:]]:
            errors.append(np.max(abs((Z@adj(Z)).mean(0)-expected)))
        return max(errors)

    def solve(self,s=1.,nc=1,R=.2683,m=.00225,start=0.,tol=1e-10):
        # a,b in I.9 Wilson units, before division by hopping.
        x=np.full(2,start,dtype=float)
        for i in range(160):
            u,S=self.fill(*x,m)
            p=(1-s*u[0])**(2*nc)*(1-s*u[1])**(4*nc)
            y=R*s*p/(1-s*u)
            if max(abs(y-x))<tol:
                energy=nc*(-S+2*x@([2,4]*(1-2*u)))+4*R*(1-p)
                return x,u,energy,i
            x=y
        raise ArithmeticError("fixed point failed to settle")


if __name__=='__main__':
    small=Sea(8)
    for a,b in ((.12,.04),(.003,.01),(.2683,.2683)):
        err=small.direct(a,b,.00225)
        print("independent covariance error",err)
        assert err<1e-10
    for n in (12,20,32):
        sea=Sea(n)
        for nc in (1,3):
            for s in (1.,2/(6*nc)):
                x,u,E,it=sea.solve(s,nc)
                high=sea.solve(s,nc,start=.2683)[0]
                print(n,nc,s,'Wilson',x,'occupation',u,'energy',E,'iterations',it,'start diff',max(abs(x-high)),flush=True)
                assert max(abs(x-high))<1e-8
