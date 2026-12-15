"""Energy test in the two-multiplet, homogeneous, color-symmetric Slater family.
Integer square roots for the Bloch grid. Rational inequalities for the remaining bounds.
"""
from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import isqrt

N=64
L=10**18
def cos_table():
    # cos(pi/32) and sin(pi/32), starting from cos(pi/2)=0.
    c=0
    for _ in range(4):
        c,s=isqrt(L*(L+c)//2),isqrt(L*(L-c)//2)
    x,y=L,0
    out=[]
    for _ in range(N):
        out.append(x)
        x,y=(x*c-y*s)//L,(x*s+y*c)//L
    return out

lo_z=[150,180,230,320]
hi_z=[20,35,50]
lo_E=[F(i,1000) for i in (-1018,-916,-781,-613)]
hi_E=[F(i,1000) for i in (-1792,-1656,-1536)]

def bands():
    # D(z) = 12z - mean(E_+ + E_-), one primitive pair, one color.
    # Lower bounds use m=9/4000, upper bounds use m=0.
    C=cos_table()
    cases=[(z,9) for z in lo_z]+[(z,0) for z in hi_z]
    sums=[0]*len(cases)
    den=4000*L
    total=0
    for i,j,k in combinations_with_replacement(range(N),3):
        mult=1 if i==k else 3 if i==j or j==k else 6
        total+=mult
        W=6*L-C[i]-C[j]-C[k]-C[j-i]-C[k-i]-C[k-j]
        t=i+j+k
        def cart(offset):
            a,b,c,d=(9*C[(q+offset)%N]-C[(t-3*q+offset)%N] for q in (0,i,j,k))
            return (a+b-c-d,a-b+c-d,a-b-c+d)
        x,y=cart(0),cart(-16)
        xx=sum(a*a for a in x)
        yy=sum(a*a for a in y)
        xy=sum(a*b for a,b in zip(x,y))
        # w=sqrt(3)*(x+iy)/(48 L). Keep an extra factor 768 in squared units.
        norm=(xx+yy)*4000**2
        det=((xx-yy)**2+4*xy**2)*4000**4
        for h,(z,m) in enumerate(cases):
            M2=768*(m*L+4*z*W)**2
            root=isqrt(M2*M2+2*M2*norm+det)
            sums[h]+=mult*isqrt(2*(M2+norm+root)//768)
    assert total==N**3
    for h,(z,m) in enumerate(cases):
        a=F(z,1000)
        center=12*a-F(sums[h],total*den)
        eps=F(1,10**9)
        # Convex trace norm: periodic linear interpolation above, cell averages below.
        err=F(10,3*N*N)*(3+9*a)
        if m:
            assert center-2*err-eps>lo_E[h]
        else:
            assert center+err+eps<hi_E[h-len(lo_z)]
        print('z, mass, mesh, lower/upper',float(a),m/4000,float(center),float(center-2*err-eps),float(center+err+eps))

def trial(s):
    # For x=s/2, bound h=-2 log(1-x) from above, then log(R h/z) below.
    x=s/2
    h=2*(sum(x**i/i for i in range(1,13))+x**13/(13*(1-x)))
    h=F(-(-h*10000//1),10000)
    values=[]
    for a,e in zip(hi_z,hi_E):
        z=F(a,1000)
        ratio=F(2683,10000)*h/z
        assert ratio>1
        u=(ratio-1)/(ratio+1)
        log_lower=2*sum(u**i/i for i in range(1,50,2))
        values.append(e-4*z*(1+log_lower)/h)
    return min(values)

def bound():
    threshold=F(3991,32000) # (1-0.00225)/8
    R=F(2732,10000)
    assert F(456,1000)*R<threshold and threshold/R>F(17,20)**5
    z=[F(i,1000) for i in lo_z]
    corners=[(b-a)/(4*(y-x)) for i,(a,x) in enumerate(zip(lo_E,z))
             for b,y in list(zip(lo_E,z))[i+1:]]
    # Three colors: n <= (4/11) log(Rs/threshold)/s < 0.30.
    assert sum(F(4,5)**i/F([1,1,2,6,24][i]) for i in range(5))>R/threshold
    assert lo_E[-1]-4*z[-1]*F(3,10)-4*R/3>hi_E[0]
    margin=F(1)
    for j in range(456,1000):
        s,t=F(j,1000),F(j+1,1000)
        # Rational upper endpoint for n from b <= R*t*(1-s*n/4)^3.
        low,high=F(0),F(2)
        for _ in range(16):
            mid=(low+high)/2
            if R*t*(1-s*mid/4)**3>=threshold: low=mid
            else: high=mid
        assert high<1
        U=trial(t)
        for n in [F(0),high]+[p for p in corners if 0<p<high]:
            lower=max(e-4*h*n for e,h in zip(lo_E,z))-4*R*(1-s*n/6)**6
            margin=min(margin,lower-U)
    print('Energy margin, one color',float(margin))
    assert margin>F(1,100)

if __name__=='__main__':
    bands()
    bound()
