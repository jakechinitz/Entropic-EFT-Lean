#!/usr/bin/env python3
"""Build the wide-binary pair table for one Gaia release.  usage: run_pairs.py <3|4> [plan.json]
Writes pairs_dr<N>.pkl (science pairs) and chance_dr<N>.pkl (shifted-sky control)."""
import sys, glob, json
import numpy as np, pandas as pd
import wb

rel = int(sys.argv[1])
cfg = wb.load_cfg(sys.argv[2] if len(sys.argv) > 2 else None)
df = wb.load_bright(rel)
ridge = wb.ms_ridge(df)
qc = dict(cfg["star"])
qc["ipd_gof_ha_max"] = cfg["ipd_gof_ha_max"][f"dr{rel}"]
qc["ruwe_max"] = cfg["ruwe_max"][f"dr{rel}"]
df = wb.star_quality(df, qc, ridge)
print(f"DR{rel}: {len(df)} stars, {int(df['q'].sum())} pass quality cuts", flush=True)

S = cfg["pair"]
smax = S["s_max_au"]


def science_pairs(dq, shift_deg=0.0):
    ra_t = dq["ra"].values + (shift_deg / np.cos(np.radians(dq["dec"].values)) if shift_deg else 0.0)
    i, j = wb.neighbour_pairs(dq["ra"].values, dq["dec"].values, dq["parallax"].values, ra_t, dq["dec"].values, smax * 1.05)
    keep = (i != j) if shift_deg else (i < j)
    i, j = i[keep], j[keep]
    if shift_deg:
        d2 = dq.copy()
        d2["ra"] = ra_t
        both = pd.concat([dq, d2], ignore_index=True)
        pt = wb.pair_table(both, i, j + len(dq), S["depth_k"])
    else:
        pt = wb.pair_table(dq, i, j, S["depth_k"])
    m = (pt["s"] >= S["s_min_au"]) & (pt["s"] <= smax) & (np.degrees(pt["theta"]) * 3600 > S["theta_min_arcsec"])
    m &= np.abs(pt["dplx"]) < 3 * pt["sdplx"] + pt["allow"]
    m &= pt["vtil"] < S["vtil_keep"]
    return pt[m].reset_index(drop=True)


dq = df[df["q"]].reset_index(drop=True)
pt = science_pairs(dq)
print("candidate pairs (quality stars, parallax-consistent, vtil <", S["vtil_keep"], "):", len(pt), flush=True)

# --- exclusivity: a star in more than one candidate pair
cnt = pd.concat([pt["ida"], pt["idb"]]).value_counts()
pt["multi"] = pt["ida"].map(cnt).gt(1) | pt["idb"].map(cnt).gt(1)

# --- third-object veto against the full star list (bright stars of any quality plus the faint lists)
cols = ["source_id", "ra", "dec", "parallax", "parallax_error", "pmra", "pmdec", "phot_g_mean_mag"]
allst = [df[cols], pd.concat([pd.read_csv(f) for f in sorted(glob.glob(f"{wb.HERE}/data/f3/f_*.csv"))])[cols]]
faint_src = "DR3 faint list"
def _done(path):
    try: return "ALLDONE" in open(path).read() and "GIVEUP" not in open(path).read()
    except Exception: return False
if rel == 4 and _done(f"{wb.HERE}/data/f4/fa.log") and _done(f"{wb.HERE}/data/f4/fb.log"):
    fa = pd.concat([pd.read_csv(f) for f in sorted(glob.glob(f"{wb.HERE}/data/f4/fa_*.csv"))]).drop_duplicates("source_id")
    fb = pd.concat([pd.read_csv(f) for f in sorted(glob.glob(f"{wb.HERE}/data/f4/fb_*.csv"))]).drop_duplicates("source_id")
    allst.append(fa.merge(fb, on="source_id")[cols])
    faint_src = "DR3 + DR4 faint lists"
allst = pd.concat(allst, ignore_index=True).drop_duplicates("source_id").reset_index(drop=True)
allst = allst[np.isfinite(allst["pmra"])].reset_index(drop=True)
print("third-object search list:", len(allst), "stars (", faint_src, ")", flush=True)
comp = pd.concat([pt[["ida"]].rename(columns={"ida": "source_id"}),
                  pt[["idb"]].rename(columns={"idb": "source_id"})]).drop_duplicates("source_id")
comp = comp.merge(df[cols], on="source_id", how="left")
ci, tj = wb.neighbour_pairs(comp["ra"].values, comp["dec"].values, comp["parallax"].values,
                            allst["ra"].values, allst["dec"].values, S["veto_radius_au"])
C, T = comp.iloc[ci].reset_index(drop=True), allst.iloc[tj].reset_index(drop=True)
uc, _, _ = wb.unit_vectors(C["ra"].values, C["dec"].values)
ut, _, _ = wb.unit_vectors(T["ra"].values, T["dec"].values)
sep_as = np.degrees(2 * np.arcsin(np.linalg.norm(uc - ut, axis=1) / 2)) * 3600
same = (C["source_id"].values == T["source_id"].values) | (sep_as < 2.0)
dpl = np.abs(C["parallax"].values - T["parallax"].values)
sdp = np.hypot(C["parallax_error"].values, T["parallax_error"].values)
dv = wb.K / C["parallax"].values * np.hypot(C["pmra"].values - T["pmra"].values, C["pmdec"].values - T["pmdec"].values)
near = (~same) & (dpl < 3 * sdp + C["parallax"].values ** 2 / 1000.0 * 1.0) & (dv < S["veto_dv_kms"])
nb = pd.DataFrame(dict(c=C["source_id"].values[near], t=T["source_id"].values[near],
                       ra=T["ra"].values[near], dec=T["dec"].values[near]))
partner = dict(zip(pt["ida"], pt["idb"]))
partner.update(dict(zip(pt["idb"], pt["ida"])))
# the partner itself is not a third object (matched by id, or by position for a list from another release)
pc = df.set_index("source_id")[["ra", "dec"]]
pid = nb["c"].map(partner)
pra, pdec = pc["ra"].reindex(pid).values, pc["dec"].reindex(pid).values
u1, _, _ = wb.unit_vectors(nb["ra"].values, nb["dec"].values)
u2, _, _ = wb.unit_vectors(pra, pdec)
psep = np.degrees(2 * np.arcsin(np.linalg.norm(u1 - u2, axis=1) / 2)) * 3600
nb = nb[(nb["t"].values != pid.values) & (psep > 2.0)]
third = set(nb["c"].values)
pt["third"] = pt["ida"].isin(third) | pt["idb"].isin(third)

# --- DR4 only: resolved close pairs and multiplicity table (a component with another partner)
pt["rp"] = False
if rel == 4:
    rp = pd.read_csv(f"{wb.HERE}/data/flag4_resolved_pair.csv")
    a = pd.concat([rp[["source_id", "source_id_secondary"]].rename(columns={"source_id": "c", "source_id_secondary": "t"}),
                   rp[["source_id", "source_id_secondary"]].rename(columns={"source_id": "t", "source_id_secondary": "c"})])
    a = a[a["t"] != a["c"].map(partner)]
    inrp = set(a["c"].values)
    pt["rp"] = pt["ida"].isin(inrp) | pt["idb"].isin(inrp)

pt["clean"] = ~(pt["multi"] | pt["third"] | pt["rp"])
print("multi:", int(pt["multi"].sum()), " third-object veto:", int(pt["third"].sum()), " resolved-pair veto:", int(pt["rp"].sum()),
      " clean:", int(pt["clean"].sum()), flush=True)
pt.to_pickle(f"{wb.HERE}/pairs_dr{rel}.pkl")

ch = science_pairs(dq, shift_deg=S["chance_shift_deg"])
ch.to_pickle(f"{wb.HERE}/chance_dr{rel}.pkl")
print("shifted-sky chance pairs:", len(ch), flush=True)
