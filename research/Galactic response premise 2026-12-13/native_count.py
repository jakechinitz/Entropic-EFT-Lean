"""The O.3 count in native units. 13 December 2026. Identities checked numerically in SI units.
Inputs: g = 7.41980002357, eps = g/4 pi^2, Theta = hbar H/2 pi, displaced nats n_nat = g_b c/(2 G hbar) (N.8),
count per displaced nat eps (deep regime; eps C_E(x) with the quantum ladder), half Theta per polarization ladder (O.3)."""
import json, math, numpy as np
from scipy.integrate import quad
G_ = 6.67430e-11; hbar = 1.054571817e-34; c = 299792458.0; h = 2 * math.pi * hbar
g = 7.41980002357; eps = g / (4 * math.pi ** 2)
H0 = 68.46e3 / 3.0856775814913673e22; a0 = eps * c * H0; Theta = hbar * H0 / (2 * math.pi)
Lstar = math.sqrt(G_ * hbar / c ** 3); mP = hbar / (c * Lstar)
CE = lambda x: 1.0 if x < 1e-8 else (0.0 if x > 600 else (x / (2 * math.sinh(x / 2))) ** 2)
out = {"eps": eps, "a0": a0}
Msun = 1.98847e30; kpc = 3.0856775814913673e19
rows = []
for name, M in (("proton", 1.67262192369e-27), ("1e6 Msun", 1e6 * Msun), ("6e10 Msun", 6e10 * Msun)):
    lamC = h / (M * c); rM = math.sqrt(G_ * M / a0)
    for R in (3 * rM, 30 * rM):
        nnat = lambda r: (G_ * M / r ** 2) * c / (2 * G_ * hbar)
        Snat = quad(lambda r: nnat(r) * 4 * math.pi * r ** 2, 0, R)[0]                       # displaced nats inside R
        NE = eps * Snat                                                                      # count eps per displaced nat
        NL = quad(lambda r: eps * CE(math.sqrt(G_ * M / r ** 2 / a0)) * nnat(r) * 4 * math.pi * r ** 2, 0, R, points=[rM / 30, rM / 10, rM / 3, rM, 3 * rM], limit=800)[0]
        rows.append({"source": name, "R over MOND radius": R / rM, "displaced nats / (2 pi M c R / hbar)": Snat / (2 * math.pi * M * c * R / hbar),
                     "ladders (count eps) / (g R / lambda_C)": NE / (g * R / lamC), "ladders (count eps C_E) / (g R / lambda_C)": NL / (g * R / lamC)})
out["point_source"] = rows
# per lattice layer and per committed bit (Section 13.2: kappa_m,UV = hbar / (c L* ln 2), so one committed bit is one radian of Compton phase per tick)
M1 = mP                                           # one committed bit
out["per_layer_per_committed_bit"] = {"Compton phase per tick, radians": M1 * c * Lstar / hbar, "displaced nats": 2 * math.pi * M1 * c * Lstar / hbar,
                                      "polarization ladders": eps * 2 * math.pi * M1 * c * Lstar / hbar, "g / 2 pi": g / (2 * math.pi),
                                      "two-ladder cells": eps * math.pi * M1 * c * Lstar / hbar, "pi eps (Codex, 20 November)": math.pi * eps}
out["angular_form"] = {"register rate g / 2 pi (nats per radian, Q.11 rule with entropy g)": g / (2 * math.pi), "Unruh rate (nats per radian of source phase)": 2 * math.pi,
                       "ratio": (g / (2 * math.pi)) / (2 * math.pi), "minus eps": (g / (2 * math.pi)) / (2 * math.pi) - eps, "ladders per full turn": g, "cost of a full turn of one binary channel, bits": 1.0}
# deep law and energy flux from the count plus half Theta per ladder
chk = []
for y in (1e-3, 1e-2, 0.1, 1.0, 10.0):
    gb = y * a0; n = eps * gb * c / (2 * G_ * hbar)                                          # ladders per volume, count eps
    prod = 8 * math.pi * G_ * n * Theta / 2                                                  # g_R g_obs from half Theta per ladder
    gR = (-gb + math.sqrt(gb * gb + 4 * prod)) / 2; nuE = 1 + gR / gb
    x = math.sqrt(y); nuL = 1 / (1 - math.exp(-x)); nL = eps * CE(x) * gb * c / (2 * G_ * hbar)
    chk.append({"g_b/a0": y, "g_R g_obs / (a0 g_b), count eps": prod / (a0 * gb), "nu simple law": nuE, "closed form": 0.5 + math.sqrt(0.25 + 1 / y),
                "exponential law: g_R g_obs / (8 pi G) over (n_L Theta / 2)": (nuL - 1) * nuL * gb * gb / (8 * math.pi * G_) / (nL * Theta / 2), "nu exponential law": nuL})
out["laws_from_count"] = chk
M = 6e10 * Msun
rM = math.sqrt(G_ * M / a0); fl = []
for R in (30 * rM, 300 * rM):                                                               # deep regime
    gb = G_ * M / R ** 2; x = math.sqrt(gb / a0); nuL = 1 / (1 - math.exp(-x))
    nlad = eps * gb * c / (2 * G_ * hbar)                                                    # ladders per volume, count eps
    fl.append({"R over MOND radius": R / rM,
               "half Theta per ladder, through the sphere at c, over a0 M c": nlad * (Theta / 2) * 4 * math.pi * R ** 2 * c / (a0 * M * c),
               "g_R g_obs / (8 pi G) of the exponential law, through the sphere at c, over a0 M c": (nuL - 1) * nuL * gb * gb / (8 * math.pi * G_) * 4 * math.pi * R ** 2 * c / (a0 * M * c)})
out["flux_form"] = {"ladders leaving per second / (g M c^2 / h)": (eps * (G_ * M / kpc ** 2) * c / (2 * G_ * hbar)) * 4 * math.pi * kpc ** 2 * c / (g * M * c * c / h),
                    "mutual field energy flux": fl, "a0 M c / 2 in watts for 6e10 Msun": a0 * M * c / 2, "eps M c^2 H / 2 in watts": eps * M * c * c * H0 / 2,
                    "mutual field energy inside the horizon radius over M c^2 (count eps)": eps / 2}
out["caps"] = {"count eps: 1/eps": 1 / eps, "times 1.0024": 1.0024 / eps, "(2 pi)^2 / g": 4 * math.pi ** 2 / g}
json.dump(out, open("native_count.json", "w"), indent=1); print(json.dumps(out, indent=1))
