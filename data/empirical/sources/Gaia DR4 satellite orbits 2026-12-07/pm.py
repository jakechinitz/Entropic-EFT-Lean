#!/usr/bin/env python3
"""Systemic proper motions of Crater II and Antlia 2 from Gaia DR3 and DR4 (mixture model in position and proper motion)."""
import glob, json, numpy as np, pandas as pd
from scipy.optimize import minimize
D = dict(cra2=dict(ra=177.310, dec=-18.413, rh=31.2 / 60, dm=20.35, ebv=0.03, rmax=1.2),
         ant2=dict(ra=143.8868, dec=-36.7673, rh=1.27, dm=20.60, ebv=0.19, rmax=2.5))
def load(name, rel):
    if rel == 3: d = pd.read_csv(f"{name}_3.csv")
    else:
        a = pd.concat([pd.read_csv(f) for f in glob.glob(f"{name}_a*.csv")]).drop_duplicates("source_id")
        b = pd.concat([pd.read_csv(f) for f in glob.glob(f"{name}_b*.csv")]).drop_duplicates("source_id")
        d = a.merge(b, on="source_id")
    return d
def prep(d, P):
    d = d[(d.ruwe < 1.4) & (np.abs(d.parallax) < 3 * d.parallax_error + 0.05)].copy()
    MG = d.phot_g_mean_mag - 2.74 * P["ebv"] - P["dm"]; col = d.bp_rp - 1.31 * P["ebv"]
    ridge = np.where(MG < 0, 1.05 - 0.154 * MG, 1.05 - 0.087 * MG)
    d = d[(np.abs(col - ridge) < 0.22) & (MG > -2.8) & (MG < 0.6)].copy()
    cd = np.cos(np.radians(P["dec"]))
    d["x"] = (d.ra - P["ra"]) * cd; d["y"] = d.dec - P["dec"]; d["r"] = np.hypot(d.x, d.y)
    return d[d.r < P["rmax"]]
def fit(d, P, boot=None):
    if boot is not None: d = d.iloc[boot]
    r, R = d.r.values, P["rmax"]; a = P["rh"]
    sm = (a * a / (r * r + a * a) ** 2) / (np.pi * R * R / (R * R + a * a)); sb = np.full(len(r), 1 / (np.pi * R * R))
    mx, my = d.pmra.values, d.pmdec.values; ex, ey, c = d.pmra_error.values, d.pmdec_error.values, d.pmra_pmdec_corr.values
    def g2(dx, dy, sxx, syy, sxy):
        det = sxx * syy - sxy ** 2
        return np.exp(-0.5 * (dx * dx * syy - 2 * dx * dy * sxy + dy * dy * sxx) / det) / (2 * np.pi * np.sqrt(det))
    def nll(p):
        f = 1 / (1 + np.exp(-p[0])); w = 1 / (1 + np.exp(-p[7]))
        Lm = g2(mx - p[1], my - p[2], ex * ex + 0.03 ** 2, ey * ey + 0.03 ** 2, c * ex * ey)
        Lb = w * g2(mx - p[3], my - p[4], ex * ex + np.exp(2 * p[5]), ey * ey + np.exp(2 * p[6]), c * ex * ey) \
            + (1 - w) * g2(mx - p[8], my - p[9], ex * ex + np.exp(2 * p[10]), ey * ey + np.exp(2 * p[11]), c * ex * ey)
        return -np.log(f * sm * Lm + (1 - f) * sb * Lb + 1e-300).sum()
    best = None
    for s0 in ((-0.1, -0.1), (0.0, 0.0), (-0.2, 0.1)):
        p0 = [-1.0, s0[0], s0[1], -0.5, -0.3, 0.0, 0.0, 0.0, 0.5, -1.0, 0.5, 0.5]
        r_ = minimize(nll, p0, method="Nelder-Mead", options=dict(maxiter=6000, xatol=1e-4, fatol=1e-4))
        r_ = minimize(nll, r_.x, method="BFGS")
        if best is None or r_.fun < best.fun: best = r_
    f = 1 / (1 + np.exp(-best.x[0]))
    return best.x[1], best.x[2], f * len(d), best
out = {}
for name, P in D.items():
    for rel in (3, 4):
        d = prep(load(name, rel), P)
        mu_a, mu_d, nm, best = fit(d, P)
        try: cov = best.hess_inv[1:3, 1:3]; ea, ed = np.sqrt(cov[0, 0]), np.sqrt(cov[1, 1])
        except Exception: ea = ed = np.nan
        out[f"{name}_dr{rel}"] = dict(pmra=float(mu_a), pmdec=float(mu_d), e_pmra=float(ea), e_pmdec=float(ed), n_stars=int(len(d)), n_members=float(nm),
                                      med_err=float(np.median(np.hypot(d.pmra_error, d.pmdec_error))))
        print(f"{name} DR{rel}: {len(d)} stars in the selection, about {nm:.0f} members; systemic PM = ({mu_a:+.3f} +- {ea:.3f}, {mu_d:+.3f} +- {ed:.3f}) mas/yr; median per-star error {out[f'{name}_dr{rel}']['med_err']:.2f}", flush=True)
json.dump(out, open("pm_results.json", "w"), indent=1)
