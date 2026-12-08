"""Background-only check: what DESI DR2 BAO (and DES-Dovekie supernovae) fix without any CMB input is the product
h * r_drag.  For each late-time model the sound horizon that a given H0 requires follows directly.
BAO table and supernova handling are those of the harness."""
import sys, json, numpy as np
sys.argv = ['x', 'LCDM', 'sn=dovekie', 'off=0', 'mnu=0.06', 'tau=fp', 'cal=free']
sys.path.insert(0, '/home/claude/cos')
import harness_de as H
from scipy.optimize import minimize
from scipy.integrate import cumulative_trapezoid
zg = np.linspace(0, 2.6, 5201)
def dist(om, de):                     # returns E(z) and comoving distance in units of c/H0 on zg
    orad = 4.18e-5 / 0.68**2 * 1.0    # photons + massless-neutrino radiation, negligible here
    E = np.sqrt(om * (1 + zg)**3 + orad * (1 + zg)**4 + (1 - om - orad) * de(zg))
    return E, cumulative_trapezoid(1 / E, zg, initial=0)
def chi2(par, model, use_sn, off=False):
    om, hrd = par[0], par[1]          # hrd = h * r_d / Mpc
    if model == 'LCDM': de = lambda z: np.ones_like(z)
    else:
        w0, wa = par[2], par[3]; de = lambda z: (1 + z)**(3 * (1 + w0 + wa)) * np.exp(-3 * wa * z / (1 + z))
    if not (0.05 < om < 0.6): return 1e9
    E, chi = dist(om, de)
    DM = np.interp(H.BZ, zg, chi) * 2997.92458 / hrd; DH = 2997.92458 / (np.interp(H.BZ, zg, E) * hrd)
    th = np.array([{'M': DM[i], 'H': DH[i], 'V': (H.BZ[i] * DM[i]**2 * DH[i])**(1 / 3)}[H.BQ[i]] for i in range(len(H.BZ))])
    c = float((H.BV - th) @ H.BIC @ (H.BV - th))
    if use_sn:
        mu = 5 * np.log10((1 + H.SZH) * np.interp(H.SZ, zg, chi))
        r = H.SMU - mu; U = np.ones((H.NS, 1)) if not off else np.column_stack([np.ones(H.NS), (H.SZ < 0.1).astype(float)])
        W = H.SIC; A = U.T @ W @ U; b = U.T @ W @ r
        c += float(r @ W @ r - b @ np.linalg.solve(A, b))
    return c
out = {}
for use_sn, off, lab in ((False, False, 'BAO only'), (True, False, 'BAO + Dovekie'), (True, True, 'BAO + Dovekie, low-z offset')):
    for model, x0 in (('LCDM', [0.30, 100.0]), ('CPL', [0.33, 98.0, -0.8, -0.7])):
        best = None
        for s in range(3):
            r = minimize(chi2, np.array(x0) * (1 + 0.02 * s), args=(model, use_sn, off), method='Nelder-Mead', options=dict(xatol=1e-5, fatol=1e-5, maxiter=6000))
            if best is None or r.fun < best.fun: best = r
        r = best
        # error on hrd from a profile: Delta chi2 = 1
        def prof(h):
            f = lambda q: chi2(np.concatenate([[q[0], h], q[1:]]), model, use_sn, off)
            return minimize(f, np.delete(r.x, 1), method='Nelder-Mead', options=dict(xatol=1e-5, fatol=1e-5, maxiter=4000)).fun - r.fun
        hs = r.x[1] + np.linspace(-3, 3, 13); pr = np.array([prof(h) for h in hs])
        up = np.interp(1.0, pr[6:], hs[6:]); lo = np.interp(1.0, pr[:7][::-1], hs[:7][::-1])
        sig = 0.5 * (up - lo)
        out[f'{lab} | {model}'] = dict(chi2=r.fun, Om=r.x[0], hrd=r.x[1], hrd_err=sig, w0wa=r.x[2:].tolist(),
                                        rd_for_H0_73p5=r.x[1] / 0.735, rd_err=sig / 0.735, H0_at_rd_147p3=100 * r.x[1] / 147.3, H0_at_rd_146p4=100 * r.x[1] / 146.4, H0_err=100 * sig / 147.3)
        print('%-30s %-5s chi2 %8.2f  Om %.3f  h*rd %.2f +- %.2f  %s | r_d needed for 73.5: %.1f +- %.1f Mpc | H0 at r_d 147.3: %.2f, at 146.4: %.2f (+- %.2f)' % (lab, model, r.fun, r.x[0], r.x[1], sig, np.round(r.x[2:], 2), r.x[1] / 0.735, sig / 0.735, 100 * r.x[1] / 147.3, 100 * r.x[1] / 146.4, 100 * sig / 147.3), flush=True)
json.dump(out, open('/home/claude/cosrev/out/inverse_ladder.json', 'w'), indent=1)
