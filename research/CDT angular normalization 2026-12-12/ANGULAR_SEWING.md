# How much of the geometric measure does a finite cut fix?

13 December 2026 · [Lean theorem](AngularSewing.lean) · [Lean log](checks/angular_sew_20261213_090541_591424/lean.txt) · [Numerical checks](angular_sewing.py) · [Run log](checks/angular_sewing_20261213_090350_952077.txt)

## Result

A finite angular interface rules out the [128:1 counterexample](VERTEX_PROBE.md) as a correction carried through that interface. The proof allows arbitrarily many extra states, provided their number has a fixed finite bound. It applies to any correction depending on the total angle at fixed area that vanishes on a whole open interval around flat space. It uses neither a positive transfer nor a specified eight-state spectrum.

The open condition is whether **all** geometric factors are transmitted across such a cut when its intrinsic data are fixed. The [capacity factorization theorem in H.10](../../01%20Current%20Papers/Full/Entropic%20Scalar%20EFT.tex#L8800) leaves the geometric tensor free. [Q.11](../../01%20Current%20Papers/Full/Entropic%20Scalar%20EFT.tex#L19724) specifies the angular sector. [Q.11b](../../01%20Current%20Papers/Full/Entropic%20Scalar%20EFT.tex#L20062) selects the whole count measure. It supplies sewing across spatial time slices. The two sewing conditions have different content.

## Finite angular sewing theorem

Fix an area, a channel sector and all other cut data. Write W(t) for a total local weight at total positive wedge angle t after separating factors assigned independently to the two sides. Assume the following.

1. W(t) agrees with the reference exponential W₀(t) = C exp(−bt), C > 0, throughout an open interval about a positive angle such as 2π.
2. Across an angular split of total angle s+t the complete W can be written as a fixed finite sum of products of functions of s and functions of t. The functions need not be equal, continuous, positive, or exponential. This holds for a contraction over any fixed finite set of cut indices whose two halves only use their own data. Complex contractions giving a real answer can be expanded into real products.

**Conclusion.** W = W₀ at every positive angle. In particular, no independent H.10 correction that is exactly switched off near flat space can appear *as such a local angular factor*. This conclusion leaves the reference slope and constant at their input values.

### Proof

Set F = W/W₀ − 1. Division by W₀ rescales the two sides separately and subtraction costs at most one extra product. Suppose F(s+t) is the sum of d products. For every positive grid of summed angles, a matrix with entries F(sᵢ+tⱼ) has rank at most d.

Take d consecutive grid zeros and form a square matrix of order d+1. Index from 0 and set its i,j entry to grid value n+d−i+j. Below the diagonal all values are among the preceding d zeros. The diagonal consists of copies of the next value. The matrix has determinant zero by the rank bound, so the next value must vanish. Iterate. Either sign of the grid spacing works. For any positive target take sufficiently many steps from the centre of the flat interval so the initial d values are inside that interval and the extra d samples beyond the target remain positive. This proves equality at the target. The proof only needs local grids within an open connected interval if the allowed angle range is restricted.

Lean 4.35 verifies the real finite sum statement as `AngularSewing.finite_seam`, including the matrix factorization, propagation on the grid and choice of grid to reach any positive target. The proof uses propext, Classical.choice and Quot.sound. The interpretation of the cut, the exponential rescaling and the geometric inputs are separate.

### Concrete test on the proposed correction

The previous extra factor on a mixed triangle is exp[(X/2) φ(2π−t)], with φ zero up to 0.005 radians and one from 0.020 radians. On the regular branch X = ln 2 doubles the relative weight of the [matched pair](LOCAL_RATIOS.md).

For any N ≥ 2 put h = 0.005/N, c = 0.005 + h/2. Use two half angles π+c−ih and π+jh. For i > j the residual vanishes exactly. For i = j it is strictly nonzero whenever X ≠ 0. Thus this residual has rank at least N for every N. This statement uses the exact support of the smooth function. It avoids ill-conditioned numerical determinants at large N. The script checks rational inequalities through N = 4098.

An auxiliary Euclidean fan realizes the angles. Six simplices surround one fixed triangle with squared edges 1,7,7. The second and fifth sectors carry the two small angular offsets in the perpendicular plane. All shared tetrahedra have the same intrinsic distances. There is only one interior triangle. The angle variations require variable edge lengths, as in the broader Q.11 subdivision construction. They are not extra legal fixed-length CDT moves. The test isolates the interior correction with the exterior factors held separate.

A second test asks for positivity of the angular reflection matrix of the complete weight. Reference normalization is a positive diagonal congruence. For half-angle offsets 0, 0.0024 and 0.005, the normalized matrix has rows (1,1,a), (1,1,b), (a,b,c). Its determinant is −(a−b)². At X = ln 2 it is −4.79068 × 10⁻⁶. The opposite sign also fails. This test uses only three offsets, with no dimension bound. Lean checks the scalar minor implication.

## What the archived transfer cannot determine

For a spatial slice g write V(g) for its number of vertices and T(g) for its number of tetrahedra. Consider a diagonal change on the space of spatial geometries,

    D(g) = exp{ X [3V(g) − T(g) − 10] / 6 },
    A′ = D A D.

For a strip the two T counts sum to its (4,1) count including reversals. This change combines a vertex factor with a compensating simplex fugacity and common normalization per time step. They are free in this comparison. If those quantities are fixed independently the example must be reconsidered. Every interior slice contributes D² when two strips are joined. The change preserves temporal sewing with the same intermediate-state measure and keeps the two-step product A′† A′ positive. It generally changes the dynamics.

| Spatial geometry | V | T | 3V − T − 10 |
|---|---:|---:|---:|
| Original boundary 0 | 5 | 5 | 0 |
| Original boundary 1 | 6 | 8 | 0 |
| Middle slice A of the matched pair | 11 | 27 | −4 |
| Middle slice B of the matched pair | 10 | 27 | −7 |

The code enumerated all 7,968 labelled slabs across the four original boundary families. On every one D is one at both ends. Their individual weights, every fixed-path insertion on these slabs and the corresponding two-state transfer powers are identical. The matched two-step histories have the same outer data. Their relative factor changes by exp(X), taking 64 to 128 for X = ln 2. This is a separate time-slice countermodel on the regular regulator. No claim is made that it satisfies the continuous angular condition. Positivity of the time transfer alone cannot supply that condition.

## Boundaries of the result

* The finite cut must include any information needed to join the two angular pieces. A free continuous tag carrying the partial angle, a global function applied after joining, or an unbounded sum across the cut evades the rank argument. Finite local capacity at one cell alone does not settle this.
* Exact agreement on an interval is stronger than agreement of a value and two derivatives. The positive function 1 + (exp(−x)−1)⁴ for x = t−2π matches one through third order, has at most five separable terms, and differs away from flat space. It fails angular reflection positivity. The finite-rank result alone does not exclude such smooth corrections.
* A boundary weight independent of the tested hinge can survive. A single independently normalized comparison involving the two middle slices with 27 tetrahedra would fix X in the displayed time-slice model because the other factors cancel. Calculating that comparison from the selected count measure would be circular. The two original slices and the (11,27) slice also yield three independent rows (1,V,T), with determinant 4.

**Premise status.** The need to assume a particular finite number of hidden angular states is removed for the interval theorem. The whole measure remains conditional on the physical sewing rule and on the absence or independent normalization of separate geometric factors. This is a mathematical restriction on a class of completions, with no new empirical evidence.

Run `python -B angular_sewing.py` and `python -B verify_angular_sewing.py` in this directory. Neither command uses production trajectories.
