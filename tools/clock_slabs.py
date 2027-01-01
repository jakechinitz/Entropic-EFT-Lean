"""Finite check of the Q.11b two-boundary diagnostic.
Rebuild the marked staircase family, then saturate under the actual
boundary automorphisms to separate the 1/C prescription. No simulation.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from fractions import Fraction
from math import exp, log, acos, sqrt, pi, fsum
from itertools import combinations as choose, permutations, product


def seed(order):
    return frozenset(tuple(sorted(f[:k+1] + tuple(i+6 for i in f[k:])))
                     for f in choose(order, 4) for k in range(4))


def refine(h, offset):
    f = tuple(range(offset, offset+4))
    owner, = [s for s in h if set(f) <= set(s)]
    apex, = set(owner) - set(f)
    return (h - {owner}) | {tuple(sorted(t+(offset+5, apex))) for t in choose(f, 3)}


def moves(h):
    stars = defaultdict(list)
    for s in h:
        for f in choose(s, 4):
            stars[f].append(s)
    edges = {e for s in h for e in choose(s, 2)}
    for f, pair in stars.items():
        if len(pair) != 2:
            continue
        edge = tuple(sorted((set(pair[0]) | set(pair[1])) - set(f)))
        if edge in edges:
            continue
        new = {tuple(sorted(t+edge)) for t in choose(f, 3)}
        if all(s[0] < 6 <= s[-1] for s in new):
            yield (h - set(pair)) | new


@lru_cache(None)
def recover(s):
    # Form the data, then use only the unit triangles in the decoder.
    unit = {t for t in choose(s, 3) if t[-1] < 6 or t[0] >= 6}
    a, b, _ = min(unit)
    side = {a, b} | {i for i in s if tuple(sorted((i,a,b))) in unit}
    assert unit == {t for t in choose(s, 3) if set(t) <= side or not set(t) & side}
    assert side == {i for i in s if (i < 6) == (a < 6)}
    return side


def audit(h):
    faces = defaultdict(list)
    hinges = set()
    n41 = 0
    signs = {}
    for s in h:
        cut = recover(s)
        n41 += len(cut) == 4
        for i, j in choose(s, 2):
            different = (i in cut) != (j in cut)
            assert signs.setdefault((i,j), different) == different
        for f in choose(s, 4):
            faces[f].append(s)
        hinges.update(choose(s, 3))
    graph = defaultdict(set)
    for f, cells in faces.items():
        if len(cells) == 1:
            assert f[-1] < 6 or f[0] >= 6
        else:
            a, b = cells
            assert f[0] < 6 <= f[-1]
            graph[a].add(b)
            graph[b].add(a)
    seen, stack = set(), [min(h)]
    while stack:
        v = stack.pop()
        if v not in seen:
            seen.add(v)
            stack.extend(graph[v] - seen)
    assert seen == h
    # Glue using decoded bits alone, up to reversal. A disagreement on
    # any cycle is an error. Compare with the original labels only afterwards.
    color = {min(min(s) for s in h): False}
    while True:
        size = len(color)
        for (i,j), flip in signs.items():
            if j in color:
                assert color.setdefault(i, color[j] ^ flip) == (color[j] ^ flip)
            if i in color:
                assert color.setdefault(j, color[i] ^ flip) == (color[i] ^ flip)
        if size == len(color):
            break
    assert color == {v: v >= 6 for s in h for v in s}
    boundary = {t for f, owners in faces.items() if len(owners) == 1 for t in choose(f,3)}
    assert boundary == {t for t in hinges if t[-1] < 6 or t[0] >= 6}
    mixed = sum(t[0] < 6 <= t[-1] for t in hinges)
    return n41, len(h)-n41, len(hinges)-mixed, mixed


def group(refined, off):
    if refined:
        return [tuple(x+off for x in p+q)
                for p in permutations(range(4)) for q in [(4,5),(5,4)]]
    return [tuple(x+off for x in p+(5,)) for p in permutations(range(5))]


def quotient(family, l, u):
    # Every vertex occurs on a boundary. A refined boundary is a
    # suspension of a tetrahedral sphere with two nonadjacent apices.
    maps = [bytes(a+b)+bytes(range(12,256)) for a,b in product(group(l,0), group(u,6))]
    order = len(maps)
    remaining = {frozenset(bytes(s) for s in h) for h in family}
    orbits = Counter()
    while remaining:
        h = next(iter(remaining))
        sizes = Counter(frozenset(bytes(sorted(s.translate(m))) for s in h) for m in maps)
        stab = sizes[h]
        assert len(sizes)*stab == order
        orbits[len(h), stab] += 1
        remaining.difference_update(sizes)
    counts = Counter()
    for (n, a), k in orbits.items():
        counts[n] += Fraction(k, a)
    return sorted(orbits.items()), sorted(counts.items())


def angular(n):
    # Exact inverse Gram via rational row reduction, then numerical angles.
    def distance(i, j):
        return 0 if i == j else 1 if (i<n) == (j<n) else 7
    rows = [[Fraction(distance(0,i)+distance(0,j)-distance(i,j),2) for j in range(1,5)]
            + [Fraction(int(i==j)) for j in range(1,5)] for i in range(1,5)]
    for i in range(4):
        assert rows[i][i] > 0
        rows[i] = [a/rows[i][i] for a in rows[i]]
        for j in range(4):
            if i != j:
                rows[j] = [a-rows[j][i]*b for a,b in zip(rows[j], rows[i])]
    h = [[Fraction(0)]*5] + [[Fraction(0)]+row[4:] for row in rows]
    for j in range(1,5):
        h[0][j] = h[j][0] = -sum(h[j])
    h[0][0] = -sum(h[0])
    def contribution(i,j):
        triangle = set(range(5)) - {i,j}
        channels = 1 if len({v<n for v in triangle}) == 1 else 3
        return channels * acos(-h[i][j]/sqrt(h[i][i]*h[j][j]))
    return fsum(contribution(i,j) for i,j in choose(range(5),2))


def numeric(label, counts, boundary):
    # Q.11b zero cosmological cost and unit fugacities.
    a41, a32 = angular(4), angular(3)
    b = log(2)/(2*pi)
    def entry(r):
        x,y = counts[r]
        def term(m):
            return b*((20+6*r)*pi + (40+4*r+4*m)*6*pi - (10+3*r)*a41 - (10+2*m)*a32)
        return log(float(x)*exp(term(0))+float(y)*exp(term(1))) + (
            (2-r)*log(boundary[0])+r*log(boundary[1]))/2
    logs = [entry(r) for r in range(3)]
    if label == 'marked':
        recorded = [24.625835644528088, 25.699486699946682, 26.771837323716486]
        assert max(abs(a-b) for a,b in zip(logs, recorded)) < 1e-10
    a,bx,d = [exp(x-max(logs)) for x in logs]
    top = (a+d+sqrt((a-d)**2+4*bx*bx))/2
    ratio = (a*d-bx*bx)/top**2
    p = (top-a)**2/(bx*bx+(top-a)**2)
    assert -1 < ratio < 0
    print(label, 'log entries', logs, 'mean', p, 'variance', p*(1-p),
          'one-step ratio', ratio, 'two-step ratio', ratio**2, 'gap per pair', -log(ratio**2))


def main():
    if not __debug__:
        raise RuntimeError('Run with Python assertions enabled')
    marked, classes, families = {}, {}, {}
    for l, u in product(range(2), repeat=2):
        seeds = {seed(order) for order in permutations(range(5))}
        for on, offset in [(l, 0), (u, 6)]:
            if on:
                seeds = {refine(h, offset) for h in seeds}
        family = seeds | {t for h in seeds for t in moves(h)}
        families[l,u] = family
        r = l+u
        inventory = Counter(map(audit, family))
        assert inventory == {(10+3*r, 10, 20+6*r, 40+4*r):120,
                             (10+3*r, 12, 20+6*r, 44+4*r):1800+72*r}
        marked[r] = (120,1800+72*r)
        orbits, q = quotient(family, l, u)
        classes[r] = tuple(v for _,v in q)
        assert classes[r] == [(1,Fraction(27,2)),(Fraction(9,2),Fraction(125,2)),(5,78)][r]
        print(l, u, sorted(inventory.items()), orbits, q, flush=True)
    for (l,u), family in families.items():
        mirror = {frozenset(tuple(sorted((v+6)%12 for v in s)) for s in h) for h in family}
        assert mirror == families[u,l]
    print('All 7968 marked histories passed decoding, connectivity, counts and reflection checks.')
    numeric('marked', marked, (1,1))
    numeric('quotient', classes, (120,48))


if __name__ == "__main__":
    main()
