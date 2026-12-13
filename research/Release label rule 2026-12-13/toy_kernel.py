"""Toy checks for the release-label note. 13 December 2026.
(1) K = 0 at the reading time whenever the label is a function of the record at that time.
(2) Information-ratio kernel for an entry cohort made of a relaxed pool (mass fraction p, one source) and distinct
    material (1 - p) that relaxes into the pool as m(tau) = 1 - exp(-tau / t_relax):
    (a) distinct material is one source; (b) it is n equal sources, n large.
(3) Refining the labels of one component changes the ratio: chain rule check."""
import json, math
import numpy as np
from scipy.optimize import brentq

def H(p):
    p = np.asarray(p, float); p = p[p > 0]
    return float(-(p * np.log(p)).sum())

def K_one_source(p, m):
    if m <= 0: return 0.0
    w = p + m * (1 - p); x = m * (1 - p) / w
    return w * H([x, 1 - x]) / H([p, 1 - p])

def K_n_sources(p, m, n):
    # pool region: source M weight p, n sources each m(1-p)/n ; unmixed remainder keeps its own label
    w = p + m * (1 - p)
    comp = [p / w] + [m * (1 - p) / n / w] * n
    HA = H([p] + [(1 - p) / n] * n)
    return w * H(comp) / HA

out = {"check_1_labels_read_from_the_record": {}, "kernel_time_to_63_percent_over_t_relax": {}, "K_at_mixed_fraction": {}}
# (1) random joint law; A = g(Y0)  =>  I(A;Y0) = H(A)
rng = np.random.default_rng(3)
py = rng.dirichlet(np.ones(12)); g = rng.integers(0, 4, 12)
pa = np.array([py[g == a].sum() for a in range(4)])
I = sum(py[y] * math.log(1.0 / pa[g[y]]) for y in range(12))
out["check_1_labels_read_from_the_record"] = {"H(A)": H(pa), "I(A;Y0)": I, "K at reading time": 1 - I / H(pa)}
for p in (0.5, 0.7, 0.9):
    row = {}
    te = brentq(lambda t: K_one_source(p, 1 - math.exp(-t)) - (1 - math.exp(-1)), 1e-6, 50)
    row["one source"] = te
    for n in (8, 64, 4096):
        row[f"{n} sources"] = brentq(lambda t: K_n_sources(p, 1 - math.exp(-t), n) - (1 - math.exp(-1)), 1e-6, 50)
    out["kernel_time_to_63_percent_over_t_relax"][str(p)] = row
    out["K_at_mixed_fraction"][str(p)] = {str(m): {"one source": K_one_source(p, m), "64 sources": K_n_sources(p, m, 64)} for m in (0.1, 0.3, 0.5, 0.8, 1.0)}
# (3) chain rule: refine labels of the distinct component, half of the fine labels already lost before the reading
#     time (read one step early): nonzero loss at the reading of the record
p, n = 0.7, 8
HA = H([p] + [(1 - p) / n] * n)
lost_before = 0.5 * (1 - p) * math.log(n)            # half of the fine distinctions gone before entry
out["labels_read_early"] = {"H(A)": HA, "share already absent at entry (K_0)": lost_before / HA}
json.dump(out, open("toy_kernel.json", "w"), indent=1); print(json.dumps(out, indent=1))
