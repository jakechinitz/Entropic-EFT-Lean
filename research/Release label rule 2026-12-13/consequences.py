"""Consequences of the two label-timing rules for the release integral, from the saved O.12 chain.
13 December 2026. Uses gate_mass.py, o12_release.py, sigmaM.py of
`02 Research/Retention gate from feedback simulations 2026-10-31` unchanged (same seed and trajectory count),
and the Renaissance occupation curve of mixtures.py. Run after the rules were fixed (READINGS.md)."""
import json, sys, time
import numpy as np
sys.path.insert(0, sys.argv[1])
import gate_mass as GM

ref = json.load(open(sys.argv[2]))
lMs = np.round(np.arange(6.8, 8.51, 0.1), 2)
FS = [1e-6, 0.1, 0.2, 0.3, 0.5, 0.75, 1.0, 1.5, 2.0, 3.0, 4.0, 6.0]
K0S = [0.0, 0.25, 0.5, 0.65, 0.8, 1.0]
res, t0, worst = {}, time.time(), 0.0
for lM in lMs:
    FZ = GM.first_entry_M(float(lM))
    row = {"measured": {}, "measured_tail_no_entry_loss": {}, "pure_exponential": {}, "entry_loss_dial_f2.7": {}}
    for k, (K0, f) in GM.KERNELS.items():
        I, F0 = GM.I_rel(FZ, K0, f); row["measured"][k] = [I, F0]
        worst = max(worst, abs(I - ref[str(lM)][k]))
        row["measured_tail_no_entry_loss"][k] = list(GM.I_rel(FZ, 0.0, f))
    for f in FS:
        row["pure_exponential"][str(f)] = list(GM.I_rel(FZ, 0.0, f))
    for K0 in K0S:
        row["entry_loss_dial_f2.7"][str(K0)] = list(GM.I_rel(FZ, K0, 2.7))
    res[str(lM)] = row
    print(lM, round(time.time() - t0), "s", flush=True)

def mix(get):
    xs, cs = np.array([(6.85, 0), (7.0, 0.1), (8.0, 0.5), (8.5, 1.0)]).T
    grid = np.linspace(xs[0], xs[-1], 400); c = np.interp(grid, xs, cs); w = np.diff(c); mid = 0.5 * (grid[1:] + grid[:-1])
    out = []
    for j in (0, 1):
        col = np.array([get(res[str(l)])[j] for l in lMs])
        out.append(float(np.sum(w * np.interp(mid, lMs, col)) / np.sum(w)))
    return out

def line(I, F0):
    h, OL = GM.cosmo(I, F0)
    return {"I_rel": I, "F_rel_today": F0, "h": h, "Omega_Lambda": OL}

out = {"check_max_abs_difference_from_grid_ref": worst, "required_by_likelihood": {"I_rel": 94.2, "h": 0.689, "Omega_Lambda": 0.707},
       "occupation_gate": {}, "sharp_gate_10^8.0": {}, "sharp_gate_10^7.5": {}}
for name, sel in (("occupation_gate", mix), ("sharp_gate_10^8.0", lambda g: g(res["8.0"])), ("sharp_gate_10^7.5", lambda g: g(res["7.5"]))):
    o = out[name]
    o["measured_kernels"] = {k: line(*sel(lambda r, k=k: r["measured"][k])) for k in GM.KERNELS}
    o["measured_tails_no_entry_loss"] = {k: line(*sel(lambda r, k=k: r["measured_tail_no_entry_loss"][k])) for k in GM.KERNELS}
    o["pure_exponential"] = {str(f): line(*sel(lambda r, f=f: r["pure_exponential"][str(f)])) for f in FS}
    o["entry_loss_dial_tail_2.7"] = {str(K): line(*sel(lambda r, K=K: r["entry_loss_dial_f2.7"][str(K)])) for K in K0S}
    fs = np.array(FS); Is = np.array([o["pure_exponential"][str(f)]["I_rel"] for f in FS])
    o["pure_exponential_f_for_94.2"] = float(np.interp(-94.2, -Is, fs)) if Is.max() > 94.2 > Is.min() else None
    o["pure_exponential_f_for_86.2_and_102.2"] = [float(np.interp(-x, -Is, fs)) if Is.max() > x > Is.min() else None for x in (102.2, 86.2)]
json.dump(out, open("consequences.json", "w"), indent=1)
json.dump(res, open("consequences_by_gate.json", "w"))
print(json.dumps(out, indent=1)[:200])
