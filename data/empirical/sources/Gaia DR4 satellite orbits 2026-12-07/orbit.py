#!/usr/bin/env python3
"""Pericentres of Crater II and Antlia 2 in the preregistration's LCDM Milky Way, for old and new proper motions."""
import json, numpy as np
G = 4.30091727e-6
RM = np.array([[-0.0548755604162154, -0.8734370902348850, -0.4838350155487132],
               [0.4941094278755837, -0.4448296299600112, 0.7469822444972189],
               [-0.8676661490190047, -0.1980763734312015, 0.4559837761750669]])
def acc(p, m200):
    x, y, z = p; r = np.sqrt(x * x + y * y + z * z); R2 = x * x + y * y
    ab = -G * 1e10 / (r + 0.6) ** 2 / r                                   # Hernquist bulge
    B = np.sqrt(z * z + 0.3 ** 2); D3 = (R2 + (3.0 + B) ** 2) ** 1.5      # Miyamoto-Nagai stand-in for the exponential disk
    rs = 21.9 * (m200 / 1.2e12) ** (1 / 3); xx = r / rs
    ah = -G * m200 / 1.489 * (np.log1p(xx) - xx / (1 + xx)) / r ** 3
    return np.array([x * (ab + ah) - G * 5e10 * x / D3, y * (ab + ah) - G * 5e10 * y / D3, z * (ab + ah) - G * 5e10 * z * (3.0 + B) / (B * D3)])
def peri(ra, dec, dist, rv, pmra, pmdec, m200=1.2e12, T=6.0, dt=0.002):
    """arrays of draws -> most recent pericentre, apocentre before it [kpc], time since pericentre [Gyr]."""
    a, d = np.radians(ra), np.radians(dec); n = len(dist)
    r = np.array([np.cos(d) * np.cos(a), np.cos(d) * np.sin(a), np.sin(d)]); e = np.array([-np.sin(a), np.cos(a), 0.0]); nn = np.array([-np.sin(d) * np.cos(a), -np.sin(d) * np.sin(a), np.cos(d)])
    pos = RM @ (r[:, None] * dist[None, :]); vel = RM @ (4.74047 * dist[None, :] * (e[:, None] * pmra[None, :] + nn[:, None] * pmdec[None, :]) + r[:, None] * rv[None, :])
    p = np.array([pos[0] - 8.2, pos[1], pos[2] + 0.0208]); v = -(vel + np.array([11.1, 248.0, 7.25])[:, None])       # backwards in time
    rr = [np.linalg.norm(p, axis=0)]; A = acc(p, m200)
    for _ in range(int(T / dt)):
        v += 0.5 * dt * A; p = p + dt * v; A = acc(p, m200); v += 0.5 * dt * A; rr.append(np.linalg.norm(p, axis=0))
    rr = np.array(rr); out = []
    for k in range(n):
        s = rr[:, k]; mn = np.where((s[1:-1] < s[:-2]) & (s[1:-1] <= s[2:]))[0] + 1
        if len(mn) == 0: out.append((np.nan, np.nan, np.nan)); continue
        i = mn[0]; mx = np.where((s[1:-1] > s[:-2]) & (s[1:-1] >= s[2:]) & (np.arange(1, len(s) - 1) > i))[0]
        out.append((s[i], s[mx[0] + 1] if len(mx) else np.nan, i * dt * 0.978))
    return np.array(out)
pm = json.load(open("pm_results.json")); rng = np.random.default_rng(1); N = 1500
S = dict(cra2=dict(ra=177.310, dec=-18.413, d=(117.5, 1.1), rv=(87.5, 0.4), old=(-0.07, -0.11, 0.02, 0.02)),
         ant2=dict(ra=143.8868, dec=-36.7673, d=(132.0, 6.0), rv=(290.7, 0.5), old=(-0.095, 0.059, 0.018, 0.024)))
res = {}
for name, s in S.items():
    cases = {"preregistration input": s["old"],
             "DR3, this work": (pm[name + "_dr3"]["pmra"], pm[name + "_dr3"]["pmdec"], np.hypot(pm[name + "_dr3"]["e_pmra"], 0.023), np.hypot(pm[name + "_dr3"]["e_pmdec"], 0.023)),
             "DR4, this work": (pm[name + "_dr4"]["pmra"], pm[name + "_dr4"]["pmdec"], np.hypot(pm[name + "_dr4"]["e_pmra"], 0.010), np.hypot(pm[name + "_dr4"]["e_pmdec"], 0.010))}
    for lab, (a, b, ea, eb) in cases.items():
        for m200 in (1.2e12, 0.9e12):
            o = peri(s["ra"], s["dec"], rng.normal(*s["d"], N), rng.normal(*s["rv"], N), rng.normal(a, ea, N), rng.normal(b, eb, N), m200)
            q = lambda c: np.nanpercentile(o[:, c], [16, 50, 84])
            pe, ap, tt = q(0), q(1), q(2)
            res[f"{name} | {lab} | {m200:.1e}"] = dict(peri=pe.tolist(), apo=ap.tolist(), t=tt.tolist(), frac_peri_lt20=float(np.nanmean(o[:, 0] < 20)), frac_peri_lt30=float(np.nanmean(o[:, 0] < 30)))
            print(f"{name} {lab:22s} PM=({a:+.3f},{b:+.3f})+-({ea:.3f},{eb:.3f}) M200={m200:.1e}: pericentre {pe[1]:5.1f} (+{pe[2]-pe[1]:.1f}/-{pe[1]-pe[0]:.1f}) kpc, apocentre {ap[1]:4.0f}, {tt[1]:.2f} Gyr ago; P(peri<20)={np.nanmean(o[:,0]<20):.2f} P(<30)={np.nanmean(o[:,0]<30):.2f}", flush=True)
json.dump(res, open("orbit_results.json", "w"), indent=1)
