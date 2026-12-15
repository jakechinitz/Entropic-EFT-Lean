"""Full diamond x time scalar determinant. Standard library only."""
from math import comb
from fractions import Fraction as F
from decimal import Decimal as D, getcontext

RT2 = F(32, 9)

def moments(limit):
    # Multinomial squared sums weighted by elementary symmetric polynomials.
    a = [[int(i == 0), 0, 0, 0] for i in range(limit+1)]
    for _ in range(4):
        b = [[0]*4 for _ in a]
        for p in range(limit+1):
            w = 1
            for j in range(p+1):
                u = a[p-j]
                for k in range(4):
                    b[p][k] += w*w*(u[k] + (j*u[k-1] if k else 0))
                w = w*(p-j)//(j+1)
        a = b
    rows = []
    for p, (S, _, e2, e3) in enumerate(a):
        V = F(8*e2, 3*p*p) if p else F(0)
        assert V == (F(4,3)*(S-4*a[p-1][0]) if p else 0)
        B = F(p**3,6*(p-1))*F(32*e3,3*p**3) if p >= 2 else F(0)
        E = RT2*F(2*p,2*p+1)*(F(p+1,3)*V+(S-V)/2) if p else F(0)
        rows.append((S,B,E))
    return rows

def direct(n):
    # All rooted walks, no moment formulas. Integer coordinates before rescaling.
    d = [(1,1,1), (1,-1,-1), (-1,1,-1), (-1,-1,1)]
    totals = [[0,0,0] for _ in range(n+1)]
    def walk(left,p,x,y,z,t,a,b,c,u,v,w):
        if max(abs(x),abs(y),abs(z))+abs(t)>left:
            return
        if left == 0:
            row = totals[p//2]
            row[0] += 1
            row[1] += a*a+b*b+c*c
            row[2] += u*u+v*v+w*w
            return
        s = 1-2*(p%2)
        for i,j,k in d:
            walk(left-1,p+1,x+s*i,y+s*j,z+s*k,t,
                 a+s*(x*j-y*i),b+s*(y*k-z*j),c+s*(z*i-x*k),u,v,w)
        for h in (-1,1):
            walk(left-1,p,x,y,z,t+h,a,b,c,u+h*x,v+h*y,w+h*z)
    walk(2*n,0,0,0,0,0,0,0,0,0,0,0)
    return totals

def run(limit=120):
    rows = moments(limit)
    getcontext().prec = 45
    B = E = F(0)
    r = F(7,50)
    for p, target in [(3,F(3,22)),(4,F(5,36)),(5,F(99,532))]:
        assert rows[p][1]*((p+1)//2)/(2*p*(2*p-1)*rows[p-1][2]) == target
    assert F(189,512) + F(441,880) < F(9,10)
    for n in range(1,limit+1):
        brute = direct(n) if n <= 5 else None
        bn = en = F(0)
        for p in range(n+1):
            q = n-p
            mult = comb(2*n,2*p)*comb(2*q,q)
            S,b,e = rows[p]
            if brute:
                count, mag, elec = brute[p]
                assert (count,F(mag,36),RT2*elec/3)==(mult*S,mult*b,mult*q*e), (n,p,brute[p],b,e)
            bn += mult*b
            en += mult*q*e
        if n >= 2:
            assert bn < F(9,10)*en
        if brute:
            print('Direct enumeration passed, length', 2*n, 'B, E', bn, en)
        weight = r**(2*n)/(2*n)
        B += weight*bn
        E += weight*en
    # Each of three areas <= rt * length^2. Bound all unseen walks.
    m = 2*limit+2
    t = 6*r
    tail = 12*m**3*t**m/(1-t*t*F(m+2,m)**3)
    lo, hi = B/(E+tail), (B+tail)/E
    assert F('0.05893092') < lo <= hi < F('0.05893095')
    assert F('0.2427569')**2 < lo <= hi < F('0.2427570')**2
    dec = lambda x: D(x.numerator)/x.denominator
    print('B, E, tail',dec(B),dec(E),dec(tail))
    print('c^2 bounds',dec(lo),dec(hi))
    print('c bounds',dec(lo).sqrt(),dec(hi).sqrt())

if __name__ == '__main__':
    run()
