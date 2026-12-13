"""Independent check of the flat-refinement test of a vertex factor. 13 December 2026.
Flat double pyramid: regular spatial tetrahedron (edge 1) with apices at +-h on its axis, h^2 = 7 - 3/8.
Refine the spatial tetrahedron, cone to both apices, and record added vertices, added (4,1) simplices and
added interior hinge area in units of the spatial triangle. Also check every interior hinge is flat."""
import itertools, json, math
import numpy as np

def reg_tet():
    v = np.array([[1, 1, 1], [1, -1, -1], [-1, 1, -1], [-1, -1, 1]], float)
    return v / np.linalg.norm(v[0] - v[1])

def area(P):
    a, b, c = P
    u, w = b - a, c - a
    return 0.5 * math.sqrt(max(u @ u * (w @ w) - (u @ w) ** 2, 0.0))

def dihedral(X, tri, others):
    a = X[tri[0]]; U = np.array([X[tri[1]] - a, X[tri[2]] - a]).T
    proj = lambda v: v - U @ np.linalg.solve(U.T @ U, U.T @ v)
    p, q = proj(X[others[0]] - a), proj(X[others[1]] - a)
    return math.acos(max(-1, min(1, p @ q / math.sqrt((p @ p) * (q @ q)))))

def stats(X, tets, apex):
    simp = [tuple(sorted(t + (a,))) for t in tets for a in apex]
    facets = {}
    for s in simp:
        for f in itertools.combinations(s, 4):
            facets[f] = facets.get(f, 0) + 1
    btri = {t for f, n in facets.items() if n == 1 for t in itertools.combinations(f, 3)}
    tris = {t for s in simp for t in itertools.combinations(s, 3)}
    inner = sorted(tris - btri)
    unit = math.sqrt(3) / 4
    A = sum(area([X[i] for i in t]) for t in inner) / unit
    worst = 0.0
    for t in inner:
        tot = sum(dihedral(X, t, [v for v in s if v not in t]) for s in simp if set(t) <= set(s))
        worst = max(worst, abs(tot - 2 * math.pi))
    vol = sum(abs(np.linalg.det(np.array([X[i] - X[s[0]] for i in s[1:]]))) / 24 for s in simp)
    return {"vertices": len({i for s in simp for i in s}), "simplices": len(simp), "interior_area": A,
            "max_interior_deficit": worst, "volume": vol}

h = math.sqrt(7 - 3 / 8)
T3 = reg_tet()
base = [np.append(p, 0.0) for p in T3]
X0 = base + [np.array([0, 0, 0, h]), np.array([0, 0, 0, -h])]
apex = (4, 5)
s0 = stats(X0, [(0, 1, 2, 3)], apex)

def insert_point(bary):
    p = sum(w * b for w, b in zip(bary, base))
    X = X0 + [p]
    tets = [tuple(sorted((set(range(4)) - {k}) | {6})) for k in range(4)]
    return X, tets

rows = {}
Xc, tc = insert_point([0.25] * 4); s1 = stats(Xc, tc, apex)
Xg, tg = insert_point([0.1, 0.2, 0.3, 0.4]); s2 = stats(Xg, tg, apex)
# after the centroid insertion, split the internal spatial triangle (centroid, v0, v1) at its own centroid
p = (Xc[6] + Xc[0] + Xc[1]) / 3; X3 = Xc + [p]
t3 = []
for t in tc:
    if {6, 0, 1} <= set(t):
        o = (set(t) - {6, 0, 1}).pop()
        for a, b in ((6, 0), (6, 1), (0, 1)):
            t3.append(tuple(sorted((a, b, o, 7))))
    else:
        t3.append(t)
s3 = stats(X3, t3, apex)
d = lambda a, b: (a["vertices"] - b["vertices"], a["simplices"] - b["simplices"], a["interior_area"] - b["interior_area"])
M = np.array([d(s1, s0), d(s2, s0), d(s3, s1)], float)
out = {"before": s0, "centroid": s1, "generic_point": s2, "triangle_split": s3,
       "rows_dV_dP_dA": M.tolist(), "determinant": float(np.linalg.det(M)),
       "volume_changes": [s1["volume"] - s0["volume"], s2["volume"] - s0["volume"], s3["volume"] - s1["volume"]],
       "max_interior_deficit": max(s1["max_interior_deficit"], s2["max_interior_deficit"], s3["max_interior_deficit"])}
json.dump(out, open("vertex_check.json", "w"), indent=1)
print(json.dumps({k: out[k] for k in ("rows_dV_dP_dA", "determinant", "volume_changes", "max_interior_deficit")}, indent=1))
