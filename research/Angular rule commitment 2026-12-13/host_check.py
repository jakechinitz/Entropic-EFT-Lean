"""Independent check of the alpha = 7 host numbers used in the commitment draft. 13 December 2026.
Euclidean regulator: squared spatial edge 1, squared mixed edge alpha = 7; one channel per spatial triangle,
three per mixed triangle. Dihedral angles from Gram matrices; no input from the 12-13 December notes."""
import itertools, json, math
import numpy as np

ALPHA = 7.0

def d2(i, j, lev):
    return 1.0 if lev[i] == lev[j] else ALPHA

def dihedral(tri, others, lev):
    a, b, c = tri
    vs = [b, c] + list(others)
    ip = lambda x, y: 0.5 * (d2(a, x, lev) + d2(a, y, lev) - (0.0 if x == y else d2(x, y, lev)))
    G = np.array([[ip(x, y) for y in vs] for x in vs])
    A, B, C = G[:2, :2], G[:2, 2:], G[2:, 2:]
    S = C - B.T @ np.linalg.solve(A, B)                       # Gram matrix of the two normals to the hinge
    return math.acos(S[0, 1] / math.sqrt(S[0, 0] * S[1, 1]))

def simplex(lev):
    rows = []
    for tri in itertools.combinations(range(5), 3):
        others = [v for v in range(5) if v not in tri]
        kind = "spatial" if len({lev[v] for v in tri}) == 1 else "mixed"
        rows.append((kind, tuple(sorted(lev[v] for v in tri)), dihedral(tri, others, lev)))
    return rows

out = {}
tot = {}
angles = {"spatial": set(), "mixed": set()}
for name, lev in (("41", (0, 0, 0, 0, 1)), ("32", (0, 0, 0, 1, 1))):
    rows = simplex(lev)
    s = sum((1 if k == "spatial" else 3) * th for k, _, th in rows) / (2 * math.pi)
    tot[name] = s
    for k, _, th in rows:
        angles[k].add(round(th, 12))
    out["simplex_" + name] = {"hinges": len(rows), "spatial": sum(k == "spatial" for k, _, _ in rows),
                              "mixed": sum(k == "mixed" for k, _, _ in rows), "channel_weighted_angle_in_turns": s}
U, V = tot["41"], tot["32"]
ln2 = math.log(2)
out["U"], out["V"] = U, V
out["Delta"] = (2 + U - V) * ln2
out["kappa0"] = 6 * ln2 - 6 * out["Delta"]
out["kappa0_plus_6Delta_over_ln2"] = (out["kappa0"] + 6 * out["Delta"]) / ln2
out["dDelta_dlnb"] = -(V - U) * ln2
out["angles"] = {k: sorted(v) for k, v in angles.items()}

def nearest_flat(ths, nmax=17):
    best = (9.0, None)
    for ns in itertools.product(range(nmax + 1), repeat=len(ths)):
        if sum(ns) < 3:
            continue
        d = abs(sum(n * t for n, t in zip(ns, ths)) - 2 * math.pi)
        if d < best[0]:
            best = (d, ns)
    return {"min_abs_deficit_rad": best[0], "counts": best[1]}

out["no_flat_hinge"] = {k: nearest_flat(sorted(v)) for k, v in angles.items()}

# Finite angular sewing: F(s+t) of separable rank d that vanishes on d consecutive grid points vanishes on the next.
rng = np.random.default_rng(7)
worst = 0.0
for d in (1, 2, 3, 5, 8):
    lam = rng.uniform(-1.5, 1.5, d); cf = rng.normal(size=d)
    grid = np.arange(0, 3 * d + 4) * 0.1
    F = lambda x: float((cf * np.exp(lam * x)).sum())        # any rank-d separable function
    n0 = 2
    M = np.array([[F(grid[n0 + d - i + j]) for j in range(d + 1)] for i in range(d + 1)])
    worst = max(worst, abs(np.linalg.det(M)) / (np.abs(M).max() ** (d + 1)))
out["rank_bound_check_scaled_det_max"] = worst

# Three-size trace test: positive spectra with equal first three power sums c force every eigenvalue to one.
out["trace_test_identity"] = "sum y (y-1)^2 = p3 - 2 p2 + p1 = 0 when p1 = p2 = p3"
json.dump(out, open("host_check.json", "w"), indent=1)
print(json.dumps(out, indent=1))
