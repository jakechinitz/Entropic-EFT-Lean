"""Shifted-sky chance pairs for the 300 pc sample: the last three lines of run_pairs.py, run alone to fit in memory.
Uses wb.py and plan.json unchanged; the function below is copied from run_pairs.py."""
import numpy as np, pandas as pd, wb
cfg = wb.load_cfg('plan.json'); rel = 4
df = wb.load_bright(rel); ridge = wb.ms_ridge(df)
qc = dict(cfg["star"]); qc["ipd_gof_ha_max"] = cfg["ipd_gof_ha_max"]["dr4"]; qc["ruwe_max"] = cfg["ruwe_max"]["dr4"]
df = wb.star_quality(df, qc, ridge); S = cfg["pair"]; smax = S["s_max_au"]
dq = df[df["q"]].reset_index(drop=True); del df
def science_pairs(dq, shift_deg=0.0):
    ra_t = dq["ra"].values + (shift_deg / np.cos(np.radians(dq["dec"].values)) if shift_deg else 0.0)
    i, j = wb.neighbour_pairs(dq["ra"].values, dq["dec"].values, dq["parallax"].values, ra_t, dq["dec"].values, smax * 1.05)
    keep = (i != j) if shift_deg else (i < j)
    i, j = i[keep], j[keep]
    d2 = dq.copy(); d2["ra"] = ra_t
    both = pd.concat([dq, d2], ignore_index=True)
    pt = wb.pair_table(both, i, j + len(dq), S["depth_k"])
    m = (pt["s"] >= S["s_min_au"]) & (pt["s"] <= smax) & (np.degrees(pt["theta"]) * 3600 > S["theta_min_arcsec"])
    m &= np.abs(pt["dplx"]) < 3 * pt["sdplx"] + pt["allow"]
    m &= pt["vtil"] < S["vtil_keep"]
    return pt[m].reset_index(drop=True)
ch = science_pairs(dq, shift_deg=S["chance_shift_deg"]); ch.to_pickle('chance_dr4.pkl')
A = cfg["analysis"]; sb = np.array(A["s_bins_au"])
sel = (ch["sigtil"] < A["sigtil_max"]) & (ch["M"] >= A["M_min"]) & (ch["M"] <= A["M_max"]) & ch["has_rv"] & (ch["vtil"] < A["vtil_fit_max"])
print("shifted-sky chance pairs:", len(ch), "| passing the analysis cuts with vtil < %.1f:" % A["vtil_fit_max"], int(sel.sum()), "| per separation bin", np.histogram(ch["s"][sel], sb)[0].tolist(), "| shell only", np.histogram(ch["s"][sel & (ch["d"] >= 200)], sb)[0].tolist())
