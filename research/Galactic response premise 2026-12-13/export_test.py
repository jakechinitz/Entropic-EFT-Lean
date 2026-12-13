"""Export test of the count (S). Readings are in READINGS.md, written first."""
import itertools, json, math
import numpy as np

ETA = 0.0298668443935
ZE = 1.005308283809514
LABELS = list(range(-3, 4))

def K2(m):
    return 48 - (sum(m) ** 2 - sum(x * x for x in m)) / 3

states = list(itertools.permutations(LABELS, 4))          # 840 injective assignments
w = np.array([math.exp(-ETA * K2(m)) for m in states])
p = np.concatenate([w, w]) / (2 * w.sum())                 # orientation doubling: 1680 states
st2 = states + states
H = lambda q: float(-(q[q > 0] * np.log(q[q > 0])).sum())
g = H(p)
k2 = np.array([K2(m) for m in st2])
out = {"states": len(p), "g": g, "eta_K2": float(ETA * (p * k2).sum()), "lnZ": math.log(2 * w.sum()),
       "target_per_radian": g / (2 * math.pi), "tolerance": 0.012}

rows = []
for face in range(4):
    for m in LABELS:
        allow = np.array([s[face] != m for s in st2])
        q = float(p[allow].sum())
        pd = np.where(allow, p, 0.0) / q
        D = -math.log(q)                                   # Stein record per update, nats
        dH = g - H(pd)                                     # entropy deficit of the exported register
        phase = D / math.log(2)                            # radians of Compton phase per update (13.2)
        rows.append({"face": face, "label": m, "D": D, "dH": dH, "H_def": H(pd), "phase_per_update": phase,
                     "E1": D / phase, "E2": dH / phase, "E3": H(pd) / phase,
                     "FS_angle": math.acos(math.sqrt(q))})
D = np.array([r["D"] for r in rows])
out["exclusion"] = {
    "D_min": float(D.min()), "D_max": float(D.max()), "D_mean": float(D.mean()), "ln_7_6": math.log(7 / 6),
    "E1_min": min(r["E1"] for r in rows), "E1_max": max(r["E1"] for r in rows),
    "E2_min": min(r["E2"] for r in rows), "E2_max": max(r["E2"] for r in rows),
    "E3_min": min(r["E3"] for r in rows), "E3_max": max(r["E3"] for r in rows),
    "FS_angle_min": min(r["FS_angle"] for r in rows), "FS_angle_max": max(r["FS_angle"] for r in rows)}

# One-bit fermionic defect of Section 3.2: dS = ln 2, phase 1 radian per update.
out["one_bit"] = {"E1": math.log(2), "E3_whole_register": g,
                  "bits_per_cell_for_S": 2 * math.pi, "nats_per_cell_for_S": 2 * math.pi * math.log(2)}
# Cell inventory, for the INSERTED reading: is 2 pi bits (4.355 nats) a quantity of the cell?
sig = g - 4 * math.log(2)
out["cell_inventory_nats"] = {"g": g, "bond_part_4ln2": 4 * math.log(2), "S_sigma": sig, "closure_energy": 1.5,
                              "lnZ": out["lnZ"], "four_face_bits": 4 * math.log(2), "ln_1680": math.log(1680),
                              "needed": 2 * math.pi * math.log(2)}

# E4: electron. Phase per update = (3/2) Z_e (-ln(1-r)); marked weight per update r.
lr = -7 * g                                                # ln r
per_rad = 1 / (1.5 * ZE)                                   # recurrences per radian, r -> 0 limit exact to 1e-23
out["electron"] = {"ln_r": lr, "recurrences_per_radian": per_rad, "recurrences_per_turn": 2 * math.pi * per_rad,
                   "E4_one_register_each": g * per_rad, "E4_seven_registers_each": 7 * g * per_rad,
                   "Ze_needed_for_one_register_per_turn": 2 * math.pi / 1.5}
# E5: stable source, E_A = 0.
out["marked_dilation_stable_source"] = 0.0

# The one construction that returns the target: one radian of the register's own angular transfer.
out["register_one_radian"] = {"mean_modular_cost": g / (2 * math.pi),
                              "renyi_form_minus_ln_tr_rho_1plus": -math.log(float((p ** (1 + 1 / (2 * math.pi))).sum())),
                              "full_turn_cost": g}
t = out["target_per_radian"]
cands = {"E1": math.log(2), "E2_mean": float(np.mean([r["E2"] for r in rows])),
         "E3_one_bit": g, "E3_exclusion_mean": float(np.mean([r["E3"] for r in rows])),
         "E4_one": g * per_rad, "E4_seven": 7 * g * per_rad, "E5": 0.0}
out["ratios_to_target"] = {k: v / t for k, v in cands.items()}
out["pass"] = {k: abs(v / t - 1) <= 0.012 for k, v in cands.items()}
out["per_radian_summary"] = {"stein_record_ln2": math.log(2), "ladders_needed_g_over_2pi": t,
                             "displaced_nats_2pi": 2 * math.pi, "ladders_per_record_nat": t / math.log(2),
                             "epsilon": g / (4 * math.pi ** 2), "b_angular": math.log(2) / (2 * math.pi)}
json.dump(out, open("export_test.json", "w"), indent=1)
print(json.dumps(out, indent=1))
