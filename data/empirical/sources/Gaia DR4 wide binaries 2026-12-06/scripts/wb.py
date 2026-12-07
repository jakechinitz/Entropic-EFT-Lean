#!/usr/bin/env python3
"""Wide-binary gravity test on Gaia DR3 / DR4: catalogue assembly, pair finding, forward model.

Units: parallax mas, proper motion mas/yr, velocities km/s, separations AU, masses Msun.
"""
import glob, json, os
import numpy as np
import pandas as pd
from scipy.spatial import cKDTree

HERE = os.path.dirname(os.path.abspath(__file__))
K = 4.740470            # km/s per (mas/yr)/mas
VC1 = 29.78469          # sqrt(G Msun / AU) in km/s
AU_PC = 206264.806
GN_AU = 5.930e-3        # G Msun / AU^2 in m/s^2
A0 = 1.2e-10            # MOND acceleration scale (comparator only)
GNE = 1.18              # external Newtonian field at the Sun in units of A0 (g_ext = 1.83 A0, simple nu)


# ----------------------------------------------------------------------------- catalogue
def load_bright(release):
    if release == 3:
        df = pd.read_csv(f"{HERE}/data/dr3_near.csv")
        df = df.rename(columns={"astrometric_params_solved": "astrometric_params"})
        df["unreliable_astrometry"] = 0
        df["blended"] = 0
        flagged = set()
        for f in glob.glob(f"{HERE}/data/flag3_*.csv"):
            flagged |= set(pd.read_csv(f)["source_id"].values)
        df["nss"] = df["source_id"].isin(flagged) | (df["non_single_star"] > 0)
    else:
        df = None
        for g in ["g1", "g2", "g3", "g4", "g5", "g6", "g7", "g8"]:
            parts = [pd.read_csv(f) for f in sorted(glob.glob(f"{HERE}/data/g4/{g}_*.csv"))]
            d = pd.concat(parts, ignore_index=True).drop_duplicates("source_id")
            df = d if df is None else df.merge(d, on="source_id", how="inner")
        for c in ["unreliable_astrometry", "blended", "has_systemic_rv", "rv_assumed_sb2"]:
            if df[c].dtype == object:
                df[c] = df[c].astype(str).str.lower().isin(["true", "1", "t"]).astype(int)
            df[c] = df[c].fillna(0).astype(int)
        flagged = set()
        for f in glob.glob(f"{HERE}/data/flag4_*.csv"):
            if "resolved_pair" in f or "multiplicity" in f:
                continue
            flagged |= set(pd.read_csv(f)["source_id"].values)
        df["nss"] = df["source_id"].isin(flagged)
    df["bp_rp"] = df["phot_bp_mean_mag"] - df["phot_rp_mean_mag"]
    df["MG"] = df["phot_g_mean_mag"] + 5 * np.log10(df["parallax"] / 100.0)
    return df.reset_index(drop=True)


def ms_ridge(df, lo=0.5, hi=3.2, step=0.05):
    """Empirical main-sequence ridge M_G(BP-RP) from well-measured nearby stars."""
    ok = (df["ruwe"] < 1.2) & (df["parallax"] > 8) & np.isfinite(df["bp_rp"])
    c = df.loc[ok, "bp_rp"].values
    m = df.loc[ok, "MG"].values
    edges = np.arange(lo, hi + step, step)
    xs, ys = [], []
    for a, b in zip(edges[:-1], edges[1:]):
        sel = (c >= a) & (c < b)
        if sel.sum() > 50:
            mm = m[sel]
            mm = mm[(mm > np.percentile(mm, 5)) & (mm < np.percentile(mm, 95)) & (mm > 2)]
            xs.append(0.5 * (a + b))
            ys.append(np.median(mm))
    return np.array(xs), np.array(ys)


def mass_from_MG(MG):
    t = np.loadtxt(f"{HERE}/ms_relation.txt")
    mg, ms = t[:, 0], t[:, 1]
    ms = np.minimum.accumulate(ms)
    return np.interp(MG, mg, ms)


def star_quality(df, cfg, ridge):
    xs, ys = ridge
    d_ms = df["MG"].values - np.interp(df["bp_rp"].values, xs, ys)
    df["d_ms"] = d_ms
    df["mass"] = mass_from_MG(df["MG"].values)
    q = np.isfinite(df["bp_rp"].values)
    q &= (df["bp_rp"].values > cfg["color_min"]) & (df["bp_rp"].values < cfg["color_max"])
    q &= (d_ms > cfg["dms_min"]) & (d_ms < cfg["dms_max"])
    q &= (df["MG"].values > cfg["MG_min"]) & (df["MG"].values < cfg["MG_max"])
    q &= df["ruwe"].values < cfg["ruwe_max"]
    q &= ~df["nss"].values
    q &= df["ipd_frac_multi_peak"].fillna(100).values <= cfg["ipd_frac_multi_peak_max"]
    q &= df["ipd_gof_harmonic_amplitude"].fillna(9).values < cfg["ipd_gof_ha_max"]
    q &= df["unreliable_astrometry"].values == 0
    q &= np.isfinite(df["pmra"].values) & np.isfinite(df["pmra_error"].values)
    q &= df["blended"].values == 0
    if "has_systemic_rv" in df:                       # DR4 spectroscopic-binary indicators
        q &= (df["has_systemic_rv"].values == 0) & (df["rv_assumed_sb2"].values == 0)
        q &= ~(df["rv_renormalised_gof"].values > cfg["rv_gof_max"])
    df["q"] = q
    return df


def unit_vectors(ra, dec):
    a, d = np.radians(ra), np.radians(dec)
    r = np.stack([np.cos(d) * np.cos(a), np.cos(d) * np.sin(a), np.sin(d)], 1)
    e = np.stack([-np.sin(a), np.cos(a), np.zeros_like(a)], 1)
    n = np.stack([-np.sin(d) * np.cos(a), -np.sin(d) * np.sin(a), np.cos(d)], 1)
    return r, e, n


# ----------------------------------------------------------------------------- pairs
def neighbour_pairs(ra_c, dec_c, plx_c, ra_t, dec_t, smax_au, chunk=50000):
    """All (i, j): centre i, target j with projected separation < smax_au at the centre's distance."""
    rc, _, _ = unit_vectors(ra_c, dec_c)
    rt, _, _ = unit_vectors(ra_t, dec_t)
    tree = cKDTree(rt)
    theta = np.radians(smax_au * plx_c / 1000.0 / 3600.0)
    rad = 2 * np.sin(np.minimum(theta, 0.2) / 2)
    I, J = [], []
    for a in range(0, len(rc), chunk):
        res = tree.query_ball_point(rc[a:a + chunk], rad[a:a + chunk])
        ln = np.fromiter((len(x) for x in res), int, len(res))
        if ln.sum() == 0:
            continue
        I.append(np.repeat(np.arange(a, a + len(res)), ln))
        J.append(np.concatenate([np.asarray(x, int) for x in res if len(x)]))
    if not I:
        return np.zeros(0, int), np.zeros(0, int)
    return np.concatenate(I), np.concatenate(J)


def pair_table(df, i, j, depth_k=4.0):
    """Kinematic quantities for star pairs (rows i, j of df)."""
    A, B = df.iloc[i].reset_index(drop=True), df.iloc[j].reset_index(drop=True)
    wa, wb = 1 / A["parallax_error"].values ** 2, 1 / B["parallax_error"].values ** 2
    plx = (A["parallax"].values * wa + B["parallax"].values * wb) / (wa + wb)
    d = 1000.0 / plx
    ra_, ea, na = unit_vectors(A["ra"].values, A["dec"].values)
    rb_, eb, nb = unit_vectors(B["ra"].values, B["dec"].values)
    cosang = np.clip((ra_ * rb_).sum(1), -1, 1)
    chord = np.linalg.norm(ra_ - rb_, axis=1)
    theta = 2 * np.arcsin(chord / 2)
    s = theta * AU_PC * d                                  # AU
    # common radial velocity for the perspective correction
    rva, rvb = A["radial_velocity"].values, B["radial_velocity"].values
    ea_, eb_ = A["radial_velocity_error"].values, B["radial_velocity_error"].values
    ha, hb = np.isfinite(rva) & np.isfinite(ea_), np.isfinite(rvb) & np.isfinite(eb_)
    wra, wrb = np.where(ha, 1 / np.maximum(ea_, 0.2) ** 2, 0), np.where(hb, 1 / np.maximum(eb_, 0.2) ** 2, 0)
    has_rv = ha | hb
    with np.errstate(invalid="ignore", divide="ignore"):
        rv = (np.where(ha, rva, 0) * wra + np.where(hb, rvb, 0) * wrb) / (wra + wrb)
        rv_err = 1 / np.sqrt(wra + wrb)
    rv = np.where(has_rv, rv, 0.0)
    rv_err = np.where(has_rv, rv_err, np.nan)
    drv = np.where(ha & hb, rva - rvb, np.nan)
    va = K / plx[:, None] * (A["pmra"].values[:, None] * ea + A["pmdec"].values[:, None] * na) + rv[:, None] * ra_
    vb = K / plx[:, None] * (B["pmra"].values[:, None] * eb + B["pmdec"].values[:, None] * nb) + rv[:, None] * rb_
    rm = ra_ + rb_
    rm /= np.linalg.norm(rm, axis=1)[:, None]
    dv = va - vb
    dvp = dv - (dv * rm).sum(1)[:, None] * rm
    dv_p = np.linalg.norm(dvp, axis=1)
    # uncorrected version (no perspective correction), for reference
    dv_raw = K / plx * np.hypot(A["pmra"].values - B["pmra"].values, A["pmdec"].values - B["pmdec"].values)
    vmean = 0.5 * (va + vb)
    vt = np.linalg.norm(vmean - (vmean * rm).sum(1)[:, None] * rm, axis=1)
    sig = K / plx * np.sqrt((A["pmra_error"].values ** 2 + A["pmdec_error"].values ** 2 +
                             B["pmra_error"].values ** 2 + B["pmdec_error"].values ** 2) / 2)
    sig = np.sqrt(sig ** 2 + np.where(has_rv, (theta * rv_err) ** 2, 0))
    M = A["mass"].values + B["mass"].values
    vc = VC1 * np.sqrt(M / s)
    dplx = A["parallax"].values - B["parallax"].values
    sdplx = np.hypot(A["parallax_error"].values, B["parallax_error"].values)
    allow = plx ** 2 / 1000.0 * depth_k * s / AU_PC          # mas: depth allowance of depth_k * s
    out = pd.DataFrame(dict(
        ida=A["source_id"].values, idb=B["source_id"].values, i=i, j=j, plx=plx, d=d, theta=theta, s=s,
        M=M, ma=A["mass"].values, mb=B["mass"].values, vc=vc, dv=dv_p, dv_raw=dv_raw, vt=vt, sig=sig,
        vtil=dv_p / vc, sigtil=sig / vc, has_rv=has_rv, rv=rv, drv=drv, dplx=dplx, sdplx=sdplx, allow=allow,
        ga=A["phot_g_mean_mag"].values, gb=B["phot_g_mean_mag"].values))
    return out


# ----------------------------------------------------------------------------- orbits / forward model
def orbit_library(n, beta=1.0, p_sep=1.6, seed=1):
    """Scale-free Newtonian two-body library conditioned on projected separation.
    Returns vx, vy (in units of sqrt(GM/s)), qz = z/s, qr = r/s. f(e) ~ e^beta; dN/da ~ a^-p_sep."""
    rng = np.random.default_rng(seed)
    e = rng.random(n) ** (1.0 / (1.0 + beta))
    e = np.minimum(e, 0.995)
    Mn = rng.random(n) * 2 * np.pi
    E = Mn.copy()
    for _ in range(60):
        E = E - (E - e * np.sin(E) - Mn) / (1 - e * np.cos(E))
    b = np.sqrt(1 - e ** 2)
    x, y = np.cos(E) - e, b * np.sin(E)
    r = 1 - e * np.cos(E)
    vx, vy = -np.sin(E) / r, b * np.cos(E) / r             # units sqrt(GM/a)
    # random orientation
    ci = rng.random(n) * 2 - 1
    si = np.sqrt(1 - ci ** 2)
    w, Om = rng.random(n) * 2 * np.pi, rng.random(n) * 2 * np.pi
    def rot(px, py):
        x1, y1 = px * np.cos(w) - py * np.sin(w), px * np.sin(w) + py * np.cos(w)
        X = x1 * np.cos(Om) - y1 * ci * np.sin(Om)
        Y = x1 * np.sin(Om) + y1 * ci * np.cos(Om)
        Z = y1 * si
        return X, Y, Z
    X, Y, Z = rot(x, y)
    VX, VY, VZ = rot(vx, vy)
    s = np.hypot(X, Y)
    sc = np.sqrt(s)                                        # sqrt(GM/a) -> sqrt(GM/s)
    wgt = s ** (p_sep - 1.0)                               # prior on a at fixed projected separation
    keep = rng.random(n) < wgt / wgt.max()
    return (VX * sc)[keep], (VY * sc)[keep], (Z / s)[keep], (r / s)[keep]


def mond_eta(g_ni_a0):
    """QUMOND radial boost with external field (Banik & Zhao 2018 fitting form, simple nu). Comparator only."""
    yt = np.sqrt(g_ni_a0 ** 2 + GNE ** 2)
    root = np.sqrt(0.25 + 1.0 / yt)
    nu = 0.5 + root
    Kk = -1.0 / (2 * yt * nu * root)
    return nu * (1 + np.tanh(0.825 * GNE / g_ni_a0) ** 3.7 * Kk / 3.0)


def mock_vtil(pairs, lib, alpha, ndraw, rng, kick=None, depth_k=4.0, mass_boost=1.0):
    """Mock observed v-tilde for each pair (ndraw each) under gravity parameter alpha
    (0 Newton, 1 MOND comparator), with depth term, measurement noise and the parallax cut.
    kick = (median km/s, dex) adds a log-normal 2D velocity kick (hidden companion)."""
    VX, VY, QZ, QR = lib
    n = len(pairs)
    idx = rng.integers(0, len(VX), (n, ndraw))
    s = pairs["s"].values[:, None]
    M = pairs["M"].values[:, None]
    vc = pairs["vc"].values[:, None]
    d_au = pairs["d"].values[:, None] * AU_PC
    r3 = s * QR[idx]
    eta = mond_eta(GN_AU * M / r3 ** 2 / A0)
    gam = np.sqrt(np.maximum(1 + alpha * (eta - 1), 0.05) * mass_boost)
    vx = VX[idx] * gam * vc
    vy = VY[idx] * gam * vc
    z = s * QZ[idx]
    vx = vx - (z / d_au) * pairs["vt"].values[:, None]      # depth term along the systemic motion
    sg = pairs["sig"].values[:, None]
    vx = vx + rng.normal(0, 1, (n, ndraw)) * sg
    vy = vy + rng.normal(0, 1, (n, ndraw)) * sg
    if kick is not None:
        k = kick[0] * 10 ** (rng.normal(0, 1, (n, ndraw)) * kick[1])
        ph = rng.random((n, ndraw)) * 2 * np.pi
        vx = vx + k * np.cos(ph)
        vy = vy + k * np.sin(ph)
    vt = np.hypot(vx, vy) / vc
    # parallax-consistency cut applied to the mock exactly as to the data
    plx = pairs["plx"].values[:, None]
    dpl = plx ** 2 / 1000.0 * (z / AU_PC) + rng.normal(0, 1, (n, ndraw)) * pairs["sdplx"].values[:, None]
    ok = np.abs(dpl) < 3 * pairs["sdplx"].values[:, None] + pairs["allow"].values[:, None]
    return vt, ok


def load_cfg(path=None):
    return json.load(open(path or f"{HERE}/plan.json"))
