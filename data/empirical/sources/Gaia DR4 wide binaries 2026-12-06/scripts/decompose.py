#!/usr/bin/env python3
"""Where does the Newtonian model's rise of median v-tilde with separation come from? (DR4 primary selection)"""
import sys, json
import numpy as np, pandas as pd
import wb
rel = sys.argv[1] if len(sys.argv) > 1 else "4"
cfg = wb.load_cfg(); A = cfg["analysis"]
pt = pd.read_pickle(f"{wb.HERE}/pairs_dr{rel}.pkl")
P = pt[pt.clean & pt.has_rv & (pt.sigtil < A["sigtil_max"]) & (pt.M >= A["M_min"]) & (pt.M <= A["M_max"])].reset_index(drop=True)
groups = {"inner 0.6-2.5": (600, 2500), "mid 2.5-10": (2500, 10000), "outer 10-30": (10000, 30000)}
beta = float(sys.argv[2]) if len(sys.argv) > 2 else 1.6
lib = wb.orbit_library(3_000_000, beta=beta, p_sep=A["p_sep"], seed=5)
rng = np.random.default_rng(3)
def med_model(sub, alpha, f, k0, noise=True, depth=True):
    q = sub.copy()
    if not noise: q["sig"] = 0.0
    if not depth: q["vt"] = 0.0
    vt, ok = wb.mock_vtil(q, lib, alpha, 60, rng)
    v = vt[ok]
    if f > 0:
        vk, okk = wb.mock_vtil(q, lib, alpha, 60, rng, kick=(k0, A["kick_dex"]), mass_boost=A["mass_boost"])
        vk = vk[okk]
        nk = int(len(v) * f / (1 - f))
        v = np.concatenate([v, rng.choice(vk, nk)])
    v = v[v < A["vtil_fit_max"]]
    return np.median(v)
out = {}
print(f"DR{rel}, beta={beta}: median v-tilde by separation group")
print(f"{'group':15s} {'n':>5s} {'observed':>14s} | {'Newton ideal':>12s} {'+noise,depth':>12s} {'+companions':>12s} | {'MOND ideal':>10s} {'+noise,depth':>12s} {'+companions':>12s}")
rb = np.random.default_rng(8)
fN, kN = (0.10, 0.3) if rel == "4" else (0.18, 0.5)
for g, (lo, hi) in groups.items():
    sub = P[(P.s >= lo) & (P.s < hi)]
    v = sub.vtil.values; v = v[v < A["vtil_fit_max"]]
    bs = [np.median(rb.choice(v, len(v))) for _ in range(500)]
    r = dict(n=len(v), obs=float(np.median(v)), err=float(np.std(bs)),
             N0=med_model(sub, 0, 0, 0, False, False), N1=med_model(sub, 0, 0, 0), N2=med_model(sub, 0, fN, kN),
             M0=med_model(sub, 1, 0, 0, False, False), M1=med_model(sub, 1, 0, 0), M2=med_model(sub, 1, fN, kN))
    out[g] = r
    print(f"{g:15s} {r['n']:5d} {r['obs']:.3f}+-{r['err']:.3f}  | {r['N0']:12.3f} {r['N1']:12.3f} {r['N2']:12.3f} | {r['M0']:10.3f} {r['M1']:12.3f} {r['M2']:12.3f}")
i = out["inner 0.6-2.5"]
for g in ("mid 2.5-10", "outer 10-30"):
    o = out[g]
    ratio = o["obs"] / i["obs"]; e = ratio * np.hypot(o["err"] / o["obs"], i["err"] / i["obs"])
    print(f"ratio {g} / inner: observed {ratio:.3f}+-{e:.3f} | Newton: ideal {o['N0']/i['N0']:.3f}, +noise,depth {o['N1']/i['N1']:.3f}, +companions {o['N2']/i['N2']:.3f}"
          f" | MOND: ideal {o['M0']/i['M0']:.3f}, +noise,depth {o['M1']/i['M1']:.3f}, +companions {o['M2']/i['M2']:.3f}")
    o["ratio"] = ratio; o["ratio_err"] = e
json.dump(out, open(f"{wb.HERE}/decompose_dr{rel}.json", "w"), indent=1)
