"""Cold check of the numbers the galactic response premise rests on. 13 December 2026.
Independent of the November scripts: the frame occupation is computed from eigenvectors (Hellmann-Feynman),
not from finite differences of ln Z.  Units: energies in Theta = k_B T_H = hbar H / 2 pi.
Model checked (RULE_24 of 19 November, as stated there): a rigid frame of N registers is a linear rotor with
inertia N eps and signed well -kappa cos(theta), kappa = N eps x^2; thermal occupation per polarization
n_s = -(1/2) d ln Z_th / dx at fixed N; cap eps x^2 n_s^2 (1 + n_s) = 1; abundance = 1.0024 n_s."""
import json, math, numpy as np
from scipy.linalg import eigh_tridiagonal
from scipy.optimize import brentq
G = 7.41980002357; EPS = G / (4 * math.pi ** 2); CONV = 1.0024
out = {"g": G, "eps": EPS}

CUT = 38.0                           # keep levels within CUT of the ground level (weights below 1e-16)
def frame_ns(N, x):
    I = N * EPS; kap = N * EPS * x * x
    lmax = int(math.sqrt(2 * I * (CUT + 2 * kap + 4))) + 40
    def sector(m, hi=None):
        l = np.arange(m, lmax + 1, dtype=float)
        d = l * (l + 1) / (2 * I)
        c = np.sqrt(((l[:-1] + 1) ** 2 - m * m) / ((2 * l[:-1] + 1) * (2 * l[:-1] + 3)))
        if hi is None: ev, vec = eigh_tridiagonal(d, -kap * c, select='i', select_range=(0, 0))
        else: ev, vec = eigh_tridiagonal(d, -kap * c, select='v', select_range=(-kap - 1.0, hi))
        return ev, 2 * np.einsum('ik,ik->k', vec[:-1], vec[1:] * c[:, None])
    e0, c0 = sector(0); e0 = float(e0[0]); c0 = float(c0[0]); num = den = 0.0
    for m in range(0, lmax - 2):
        if m * (m + 1) / (2 * I) - kap > e0 + CUT: break
        ev, ce = sector(m, e0 + CUT)
        w = (1.0 if m == 0 else 2.0) * np.exp(-(ev - e0)); num += float((w * ce).sum()); den += float(w.sum())
    return (kap / x) * (c0 - num / den)

nB = lambda x: 1 / math.expm1(x)
CE = lambda x: (x / (2 * math.sinh(x / 2))) ** 2
hcl = lambda k: 1 - 2 * k / math.expm1(2 * k)

# 1. identities
I_reg = G / (2 * math.pi)            # register inertia in units hbar/H
Theta = 1 / (2 * math.pi)            # Theta in units hbar H
out["identities"] = {"I Theta / hbar^2": I_reg * Theta, "minus eps": I_reg * Theta - EPS,
                     "harmonic check: frame_ns(N=4000, x=0.5) / n_B(0.5)": frame_ns(4000, 0.5) / nB(0.5),
                     "classical check at kappa=2: x n_s vs h(kappa)": [0.02 * frame_ns(2 / (EPS * 0.02 ** 2), 0.02), hcl(2.0)]}

# 2. cap against the grip
def cap(kap):
    def f(x):
        n = frame_ns(kap / (EPS * x * x), x); return EPS * x * x * n * n * (1 + n) - 1
    h = hcl(kap); xe = h / (1 / (EPS * h * h) - 0.5)
    x = brentq(f, xe / 1.8, xe * 1.8, xtol=1e-6); n = frame_ns(kap / (EPS * x * x), x)
    return dict(kappa=kap, x_cap=x, N=kap / (EPS * x * x), n_s=n, abundance=n * CONV)
nov = {1: 11.3166, 1.5: 7.5250, 2: 6.2441, 2.5: 5.7291, 3: 5.5100, 4: 5.3755, 5: 5.3514, 6: 5.3474}
rows = [cap(k) for k in nov]
for r in rows: r["november"] = nov[r["kappa"]]; r["difference"] = r["abundance"] - nov[r["kappa"]]
out["cap_vs_grip"] = rows
pl = 0.1200 / 0.02237; sig = pl * math.hypot(0.0012 / 0.1200, 0.00015 / 0.02237)
ks = [r["kappa"] for r in rows]; ab = [r["abundance"] for r in rows]
out["planck_ratio"] = [pl, sig]
out["kappa_min_2sigma"] = float(np.interp(pl + 2 * sig, ab[::-1], ks[::-1]))
out["kappa_min_1sigma"] = float(np.interp(pl + 1 * sig, ab[::-1], ks[::-1]))
out["ideal_ladder"] = {"x_cap": brentq(lambda x: EPS * x * x * nB(x) ** 2 * (1 + nB(x)) - 1, 0.1, 0.3), }
out["ideal_ladder"]["abundance"] = nB(out["ideal_ladder"]["x_cap"]) * CONV
out["ideal_ladder"]["pull"] = (out["ideal_ladder"]["abundance"] - pl) / sig

# 3. the theory's own register count (horizon nats at uniform density, resident in one two-ladder cell)
KH = 12 * math.pi ** 2 / G ** 2
def w4(x):
    C = 0.9
    for _ in range(40):
        n = frame_ns(KH / (EPS * x * x * C), x); Cn = x * x * n * (1 + n)
        if abs(Cn / C - 1) < 1e-6: break
        C = math.sqrt(C * Cn)
    return n, KH / C
def fw(x):
    n = w4(x)[0]; return EPS * x * x * n * n * (1 + n) - 1
xc = brentq(fw, 0.09, 0.3, xtol=1e-6); n, kap = w4(xc)
out["own_count"] = {"12 pi^2 / g^2": KH, "3/(g eps)": 3 / (G * EPS), "x_cap": xc, "grip": kap, "abundance": n * CONV, "pull_sigma": (n * CONV - pl) / sig,
                    "response over ideal at x = 0.1, 0.3, 1": [w4(x)[0] / nB(x) for x in (0.1, 0.3, 1.0)]}

# 4. the two laws that share the deep regime
y = np.exp(np.linspace(math.log(1e-4), math.log(1e4), 200001))
nuL = 1 / (1 - np.exp(-np.sqrt(y))); nuE = 0.5 + np.sqrt(0.25 + 1 / y); d = np.log10(nuL / nuE); i = int(np.argmax(np.abs(d)))
out["two_laws"] = {"max_dex": float(abs(d[i])), "at g_b/a_0": float(y[i]), "deep limit ratio at 1e-4": float(nuL[0] / nuE[0])}
json.dump(out, open("cold_check.json", "w"), indent=1)
print(json.dumps(out, indent=1))
