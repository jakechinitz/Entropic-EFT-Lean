"""Deterministic cross-checks of the predeclared wave marks. Standard library only."""
from cmath import exp
from fractions import Fraction as F
from math import cos, sin, pi, sqrt, isclose, floor, ceil, tau, log1p, expm1
from collections import Counter


def propagate(n, gain, fold, theta, bounded=False):
    # Unit final scale, v=1/3, pulse shape proportional to z²(1-z)².
    # Integrate over characteristic time by midpoint quadrature.
    v, b, count = 1/3, 1.25, 1024
    a = 2.**(-n)
    dt = (b-1)*a/count
    flux = 0.
    mark = 0j
    for i in range(count):
        s = (i + 0.5)/count
        profile = sqrt(630/(b-1))*s**2*(1-s)**2
        u = a*(1+(b-1)*s)
        signal = profile*exp(1j*tau*theta)
        if not bounded:
            signal /= sqrt(a)
        for _ in range(n):
            hit = u/(1-v)
            u = hit + v*hit
            signal = gain*(signal*signal/abs(signal) if fold else signal)
        assert abs(u-(1+(b-1)*s)) < 1e-11
        flux += abs(signal)**2 * dt*2**n
        mark += signal * profile * dt*2**n
    expected = (a if bounded else 1)*(2*gain**2)**n
    angle = theta*(2**n if fold else 1)
    assert isclose(flux, expected, rel_tol=2e-10)
    assert abs(mark-sqrt(expected)*exp(1j*tau*angle)) < 1e-9
    return flux, mark


def bins(n, center, delta, size=8):
    # Intersection lengths on the lift, before reduction modulo one.
    lo = (center-delta/2)*2**n
    width = delta*2**n
    hi = lo+width
    out = [F(0)]*size
    for k in range(floor(lo*size),ceil(hi*size)):
        out[k % size] += (min(hi,F(k+1,size))-max(lo,F(k,size)))/width
    assert sum(out)==1
    return out


def check_bins(n, center, delta, size=8):
    exact = bins(n,center,delta,size)
    w = delta*2**n
    err = sum(abs(p-F(1,size)) for p in exact)/2
    r = w % 1
    tv = r*(1-r)/w
    assert err <= tv
    # Independently iterate binned midpoint samples using exact integer modular arithmetic.
    count = 65536
    start = center - delta/2 + delta/(2*count)
    stride = delta/count
    den = start.denominator * stride.denominator
    x, step = int(start*den), int(stride*den)
    hist = [0]*size
    for i in range(count):
        y = (x+i*step) % den
        for _ in range(n):
            y = 2*y % den
        hist[y*size//den] += 1
    assert max(abs(F(c,count)-p) for c,p in zip(hist,exact)) <= F(ceil(w)+1,count)
    return float(tv),float(err)


if __name__ == "__main__":
    print("energy and signed vector at R=1, launch phase=1/7 turn")
    for n in [2,6,12]:
        for name,gain,fold,bounded in [('ordinary',.5,False,False),
                                      ('copy',sqrt(.5),False,False),
                                      ('double',sqrt(.5),True,False),
                                      ('bounded',sqrt(.5),True,True)]:
            e,m = propagate(n,gain,fold,1/7,bounded)
            print(f"{n:2d} {name:9s} E={e:.8g} mark=({m.real:.7f},{m.imag:.7f})")
    print("angle bins: N center q width exact_TV eight_bin_TV")
    for n in [5,12]:
        for center in [F(0), F(1,3)]:
            for q in [F(3,4), F(1,2), F(1,4)]:
                tv,grid=check_bins(n,center,q**n)
                print(n,center,q,f"{float((2*q)**n):.7g}",f"{tv:.8g}",f"{grid:.8g}")
    # The smooth input density 1+0.7 cos(6πx) has no surviving modes after one fold.
    for n in [0,1,5]:
        counts=[0.]*8
        for i in range(65536):
            x=(i+.5)/65536
            counts[int(8*((x*2**n)%1))]+=(1+.7*cos(6*pi*x))/65536
        deviation=max(abs(p-1/8) for p in counts)
        assert deviation<1e-12 if n else deviation>1e-3
        print("smooth density max bin error",n,f"{deviation:.3g}")
    print("N=10, 2^-5 launch interval; b distinct_outputs")
    for b in [8,10,11,16,20]:
        hist=Counter((k*2**10) % 2**b for k in range(2**(b-5)))
        assert len(hist)==2**max(b-10,0) and len(set(hist.values()))==1
        print(b,len(hist))
    # Exact dyadic midpoint phases, chronological half-circle records.
    for n in range(1,13):
        labels=[]
        for k in range(2**n):
            y=2*k+1
            z=0
            for _ in range(n):
                z=2*z+(y>=2**n)
                y=(2*y)%2**(n+1)
            labels.append(z)
        assert labels==list(range(2**n))
    print("fair words: every word appears once for all lengths 1..12")
    for n in [1,4,8,16,32]:
        theta=pi/(2*2**n)
        gap=-expm1(4**n*log1p(-sin(theta)**2))
        assert gap>=.5
        print("orthogonal detection",n,"copies",4**n,"gap",f"{gap:.10f}")
    # Inhomogeneous A4 counterexample with a 1/(n+1) refresh.
    law=[0.,1.]
    for j in range(12):
        target=1-j%2
        for n in range(2**j,2**(j+1)):
            law=[(n*x+target)/(n+1) for x in law]
        assert abs(law[1]-law[0]-2**(-j-1))<1e-13
        if j>=8:
            print("block end",j+1,law)
