#!/usr/bin/env python3
"""Wide-binary gravity fit.
usage: analyze.py <pairs.pkl> <label> [plan.json] [--set '{json overrides}'] [--mockstudy N]
Fits alpha_grav (0 = Newton, 1 = MOND comparator) to the distribution of scaled relative velocities
in bins of projected separation, with a hidden-companion mixture as nuisance.
--mockstudy N: fit N simulated data sets (alpha_true 0 and 1) built on the same pair list (validation)."""
import sys, json
import numpy as np, pandas as pd
import wb

args = sys.argv[1:]
nmock = 0
variant = {}
if "--mockstudy" in args:
    k = args.index("--mockstudy"); nmock = int(args[k + 1]); del args[k:k + 2]
if "--set" in args:
    k = args.index("--set"); variant = json.loads(args[k + 1]); del args[k:k + 2]
pairs_file, label = args[0], args[1]
cfg = wb.load_cfg(args[2] if len(args) > 2 else None)
A = dict(cfg["analysis"]); A.update(variant)

pt = pd.read_pickle(pairs_file)
sel = pt["clean"] & (pt["sigtil"] < A["sigtil_max"]) & (pt["M"] >= A["M_min"]) & (pt["M"] <= A["M_max"])
if A["require_rv"]:
    sel &= pt["has_rv"]
if A.get("d_max"):
    sel &= pt["d"] < A["d_max"]
P = pt[sel].reset_index(drop=True)
sb = np.array(A["s_bins_au"], float)
nb, nv = len(sb) - 1, A["n_vbins"]
vmax = A["vtil_fit_max"]
P["sbin"] = np.digitize(P["s"].values, sb) - 1
P = P[(P["sbin"] >= 0) & (P["sbin"] < nb)].reset_index(drop=True)
sbin = P["sbin"].values
alphas = np.round(np.arange(A["alpha_grid"][0], A["alpha_grid"][1] + 1e-9, A["alpha_grid"][2]), 3)
k0s = list(A["k0_grid"])
fs = np.linspace(0, A["f_max"], A["n_f"])
EPS = 1e-7


class Draws:
    """Fixed random draws for one orbit library; histograms for any alpha / kick reuse the same draws."""
    def __init__(self, P, lib, per_bin, seed, reps=None):
        rng = np.random.default_rng(seed)
        VX, VY, QZ, QR = lib
        sbin = P["sbin"].values
        if reps is None:
            cnt = np.maximum(np.bincount(sbin, minlength=nb), 1)
            reps = np.ceil(per_bin / cnt).astype(int)[sbin]
        rows = np.repeat(np.arange(len(P)), reps)
        self.rows, self.w, self.sb = rows, 1.0 / reps[rows], sbin[rows]
        n = len(rows)
        idx = rng.integers(0, len(VX), n)
        g = lambda c: P[c].values[rows]
        s, M, vc = g("s"), g("M"), g("vc")
        self.vx, self.vy = VX[idx], VY[idx]
        self.eta1 = wb.mond_eta(wb.GN_AU * M / (s * QR[idx]) ** 2 / wb.A0) - 1.0
        z = s * QZ[idx]
        self.depth = -(z / (g("d") * wb.AU_PC)) * g("vt") / vc
        sg = g("sig") / vc
        self.nx, self.ny = rng.normal(0, 1, n) * sg, rng.normal(0, 1, n) * sg
        ph = rng.random(n) * 2 * np.pi
        kf = 10 ** (rng.normal(0, 1, n) * A["kick_dex"]) / vc
        self.kx, self.ky = kf * np.cos(ph), kf * np.sin(ph)
        dpl = g("plx") ** 2 / 1000.0 * (z / wb.AU_PC) + rng.normal(0, 1, n) * g("sdplx")
        self.ok = np.abs(dpl) < 3 * g("sdplx") + g("allow")
        self.norm = np.bincount(self.sb, weights=self.w, minlength=nb)

    def vtil(self, alpha, k0=None):
        gam = np.sqrt(np.maximum(1 + alpha * self.eta1, 0.05))
        if k0 is None:
            return np.hypot(self.vx * gam + self.depth + self.nx, self.vy * gam + self.ny)
        gam = gam * np.sqrt(A["mass_boost"])
        return np.hypot(self.vx * gam + self.depth + self.nx + k0 * self.kx, self.vy * gam + self.ny + k0 * self.ky)

    def hist(self, alpha, k0=None):
        v = self.vtil(alpha, k0)
        kb = np.minimum((v / vmax * nv).astype(int), nv)
        good = self.ok & (kb < nv)
        H = np.bincount(self.sb[good] * nv + kb[good], weights=self.w[good], minlength=nb * nv).reshape(nb, nv)
        return H / self.norm[:, None]


def data_hist(v, sbin_):
    kb = np.minimum((v / vmax * nv).astype(int), nv)
    good = kb < nv
    return np.bincount(sbin_[good] * nv + kb[good], minlength=nb * nv).reshape(nb, nv).astype(float)


model = {}
for ib, b in enumerate(A["betas"]):
    lib = wb.orbit_library(A["n_lib"], beta=b, p_sep=A["p_sep"], seed=11 + ib)
    dr = Draws(P, lib, A["draws_per_bin"], 1000 + ib)
    for a in alphas:
        model[(b, a)] = (dr.hist(a), [dr.hist(a, k0) for k0 in k0s])
    del dr, lib


def profile(Dm, per_bin_f):
    out = np.full(len(alphas), -np.inf); best = [None] * len(alphas)
    for ia, a in enumerate(alphas):
        for b in A["betas"]:
            hc, hks = model[(b, a)]
            for ik, k0 in enumerate(k0s):
                p = (1 - fs)[:, None, None] * hc[None] + fs[:, None, None] * hks[ik][None]
                p = (p + EPS) / (p.sum(2, keepdims=True) + EPS * nv)
                L = (Dm[None] * np.log(p)).sum(2)                    # [nf, nb]
                if per_bin_f:
                    tot = L.max(0).sum(); fb = fs[L.argmax(0)]
                else:
                    t = L.sum(1); tot = t.max(); fb = fs[t.argmax()]
                if tot > out[ia]:
                    out[ia] = tot; best[ia] = (b, k0, fb)
    return -2 * out, best


def estimate(m2):
    i = int(np.argmin(m2))
    j = min(max(i, 1), len(alphas) - 2)
    c = np.polyfit(alphas[j - 1:j + 2], m2[j - 1:j + 2], 2)
    a0 = -c[1] / (2 * c[0]) if c[0] > 0 else alphas[i]
    return float(np.clip(a0, alphas[j - 1], alphas[j + 1]))


res = {"label": label, "n_candidates": int(len(pt)), "n_selected": int(len(P)),
       "n_per_sbin": np.bincount(sbin, minlength=nb).tolist(), "variant": variant}

if nmock:
    mlib = wb.orbit_library(A["n_lib"], beta=A["mock_beta"], p_sep=A["p_sep"], seed=777)
    ones = np.ones(len(P), int)
    out = {}
    for a_true in (0.0, 1.0):
        est = {"f_common": [], "f_per_bin": []}
        for r in range(nmock):
            dm = Draws(P, mlib, 0, 50000 + r + int(1000 * a_true), reps=ones)
            isk = np.random.default_rng(90000 + r).random(len(P)) < A["mock_f"]
            v = np.where(isk, dm.vtil(a_true, A["mock_k0"]), dm.vtil(a_true))
            Dm = data_hist(v[dm.ok], sbin[dm.ok])
            for name, pbf in (("f_common", False), ("f_per_bin", True)):
                est[name].append(estimate(profile(Dm, pbf)[0]))
        out[a_true] = {k: (float(np.mean(v)), float(np.std(v)), float(np.median(v))) for k, v in est.items()}
        print(f"mock study alpha_true={a_true}: " + "  ".join(f"{k}: mean {m:+.3f} sd {s:.3f} median {md:+.3f}" for k, (m, s, md) in out[a_true].items()), flush=True)
    res["mockstudy"] = {str(k): v for k, v in out.items()}
    json.dump(res, open(f"{wb.HERE}/result_{label}.json", "w"), indent=1)
    sys.exit(0)

vt_obs = P["vtil"].values
D = data_hist(vt_obs, sbin)
for name, pbf in (("f_common", False), ("f_per_bin", True)):
    m2, best = profile(D, pbf)
    a0 = estimate(m2)
    ib_ = int(np.argmin(m2))
    rb = np.random.default_rng(99)
    boots = []
    for _ in range(A["n_boot"]):
        ii = rb.integers(0, len(P), len(P))
        boots.append(estimate(profile(data_hist(vt_obs[ii], sbin[ii]), pbf)[0]))
    boots = np.array(boots)
    i0, i1 = int(np.argmin(np.abs(alphas - 0.0))), int(np.argmin(np.abs(alphas - 1.0)))
    res[name] = dict(alpha=a0, boot_sd=float(boots.std()), boot_16=float(np.quantile(boots, .16)),
                     boot_84=float(np.quantile(boots, .84)), boot_025=float(np.quantile(boots, .025)),
                     boot_975=float(np.quantile(boots, .975)),
                     d2lnL_newton=float(m2[i0] - m2.min()), d2lnL_mond=float(m2[i1] - m2.min()),
                     best_beta=best[ib_][0], best_k0=best[ib_][1], best_f=np.round(np.atleast_1d(best[ib_][2]), 3).tolist(),
                     curve=np.round(m2 - m2.min(), 2).tolist())

m2, best = profile(D, False)
preds = {}
for a_ref, nm in ((0.0, "newton"), (1.0, "mond")):
    ia = int(np.argmin(np.abs(alphas - a_ref)))
    b, k0, f = best[ia]
    hc, hks = model[(b, alphas[ia])]
    p = (1 - f) * hc + f * hks[k0s.index(k0)]
    cdf = np.cumsum(p / p.sum(1, keepdims=True), 1)
    edges = np.linspace(0, vmax, nv + 1)
    preds[nm] = [float(np.interp(0.5, np.r_[0, cdf[i]], edges)) for i in range(nb)]
    res["nuis_" + nm] = (b, k0, float(f))
tab = []
rb = np.random.default_rng(5)
for i in range(nb):
    v = vt_obs[(sbin == i) & (vt_obs < vmax)]
    if len(v) < 5:
        tab.append(None); continue
    bm = [np.median(rb.choice(v, len(v))) for _ in range(400)]
    tab.append(dict(s_lo=sb[i], s_hi=sb[i + 1], n=int(len(v)), med=float(np.median(v)), med_err=float(np.std(bm)),
                    q25=float(np.quantile(v, .25)), q75=float(np.quantile(v, .75)), tail=float(np.mean(v > 1.5)),
                    newton_med=preds["newton"][i], mond_med=preds["mond"][i]))
res["table"] = tab
res["alphas"] = alphas.tolist()
json.dump(res, open(f"{wb.HERE}/result_{label}.json", "w"), indent=1)

print(f"== {label}: {len(P)} pairs in fit (of {len(pt)} candidates); per separation bin {res['n_per_sbin']}")
for name in ("f_common", "f_per_bin"):
    r = res[name]
    print(f"  {name:10s} alpha_grav = {r['alpha']:+.3f} +- {r['boot_sd']:.3f} (bootstrap; 68% {r['boot_16']:+.3f}..{r['boot_84']:+.3f}; 95% {r['boot_025']:+.3f}..{r['boot_975']:+.3f})"
          f" | d(-2lnL): Newton {r['d2lnL_newton']:.1f}, MOND {r['d2lnL_mond']:.1f} | beta {r['best_beta']} k0 {r['best_k0']} f {r['best_f']}")
print("  s-bin [kAU]      n   median vtil      q25   q75  tail>1.5 | Newton-med  MOND-med | obs/Newton")
for t in tab:
    if t:
        print(f"  {t['s_lo']/1e3:5.1f}-{t['s_hi']/1e3:5.1f} {t['n']:6d}  {t['med']:.3f}+-{t['med_err']:.3f}   {t['q25']:.3f} {t['q75']:.3f}   {t['tail']:.3f}  |   {t['newton_med']:.3f}     {t['mond_med']:.3f}  |  {t['med']/t['newton_med']:.3f}+-{t['med_err']/t['newton_med']:.3f}")
