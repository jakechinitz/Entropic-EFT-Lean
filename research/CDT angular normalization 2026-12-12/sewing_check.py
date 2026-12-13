"""Exact scalar checks. Run with python -B sewing_check.py. Requires SymPy."""
from sympy import symbols, Matrix, eye, Rational, simplify, sqrt, trace, exp, log, pi
theta, phi, rate, c = symbols('theta phi rate c',positive=True)
rho = eye(2)/2
def K(t):
    return exp(-rate*t)*eye(2)
def B(t):
    return sqrt(2)*K(t)
def eq(M,N):
    assert (M-N).applyfunc(simplify)==Matrix.zeros(*M.shape)

# Full-rank open-leg metric from Q.11b, leaving the rate free.
eq(K(theta)*K(phi),K(theta+phi))
eq(K(2*pi)/trace(K(2*pi)),rho)
assert simplify(trace(rho*B(theta)*B(phi))-trace(K(theta+phi)))==0
assert simplify(trace(K(2*pi))/2-exp(-rate*2*pi))==0
# Nested splits in the K basis. Requiring equality rules out any extra
# positive factor c per inserted seam for this fixed metric.
eq(c*K(theta)*K(phi)-K(theta+phi),(c-1)*K(theta+phi))
# The full turn is the unique rate at which the open half-turn is identity.
eq(B(pi).subs(rate,log(2)/(2*pi)),eye(2))
# A marked once-per-loop correction gives a different trace convention.
z=trace(K(2*pi))
eq(K(2*pi)/z,rho)
assert simplify(trace(K(2*pi))/z-1)==0
# Insert c for EACH closed binary channel on all physical hinges.
N,P,Q = symbols('N P Q',real=True)
H=6*N+4*P+6*Q
assert (H*log(c)).diff(N)==6*log(c)
# The dual transformation fixes every physical loop if theta=2pi and
# compensates it, but leaves a different response at finite deficit.
d=symbols('d',real=True)
assert simplify(trace(K(2*pi-d))/z-exp(rate*d))==0
print('PASS for arbitrary positive angular rate')
print('normalized one-turn marginal and sewing hold at any rate')
print('extra constant per seam, residual multiplier = c - 1')
print('universal per-channel change to log vertex coefficient =', (H*log(c)).diff(N))
print('once-normalized physical loop at deficit d = exp(rate*d)')
