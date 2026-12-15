"""Appendix S.9. Evaluate the positive series directly, with no fitted inputs."""
from decimal import Decimal as D, getcontext

getcontext().prec = 65

def evaluate(t):
    term = D(1)
    z, a, b = term, D(0), D(0)
    for n in range(1, 241):
        term *= t / (8 + n)
        z += term
        a += n * term
        b += n * (n - 1) * term
    assert term < D('1e-100')
    p = a / (t*z)
    v = b / (t*t*z) - p*p
    s = (9*p - 1)/8
    K = t/s
    return t*(p + D(1)/9)/2 - z.ln(), K/8, s, 1 - K*9*v/8

lo, hi = D(25), D(26)
assert evaluate(lo)[0] > 0 > evaluate(hi)[0]
for _ in range(130):
    mid = (lo + hi)/2
    if evaluate(mid)[0] > 0:
        lo = mid
    else:
        hi = mid
for t in (lo, hi):
    residual, kappa, s, stability = evaluate(t)
    assert 0 < kappa < D('11.25') and stability > 0
    print(f't={t}\nF={residual:.5E}  kappa={kappa:.15f}  s={s:.15f}  s^2={s*s:.15f}  stability={stability:.8f}')
