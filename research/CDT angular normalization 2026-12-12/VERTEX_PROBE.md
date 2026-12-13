# Can an extra vertex weight survive the microscopic checks?

13 December 2026. Follow-up to [the fixed-boundary comparison](LOCAL_RATIOS.md). [Calculation](vertex_probe.py) and [passing numerical log](checks/vertex_probe_20261213_085335_008162.txt).

**Decision.** A constant per added vertex is excluded in a common flat-subdivision extension with only the other count and area terms specified below. A curvature correction can imitate that vertex weight on the regular Euclidean regulator. The correction fails a three-size trace test if it must be carried by the same eight-dimensional positive transfer. Its placement outside that transfer remains an independent possibility under weaker assumptions. The 64:1 ratio is conditional on the selected microscopic measure.

## 1. An independent test of a constant vertex multiplier

Use the [Q.11 flat-subdivision rule](../../01%20Current%20Papers/Full/Entropic%20Scalar%20EFT.tex#L19751). Two regular (4,1) simplices with opposite time orientations, joined at their spatial tetrahedron, form a flat double pyramid. Subdivide the spatial tetrahedron and cone the pieces to the same two apices. The external boundary and physical volume stay fixed. The calculation reconstructs the new distances from barycentric coordinates and checks the interior angles and the curvature sum including the exterior angles.

Assume the log change beyond unchanged terms has the form X ΔV + u ΔP + z ΔA. Here V counts vertices, P counts both orientations of (4,1), and A is the total interior hinge area in spatial channel units. There are no changes in the (3,2) count. A common residual full-turn cost per area is allowed. This assumes the same vertex factor applies to auxiliary subdivision vertices and to the regular regulator.

| Change in the flat region | ΔV | ΔP | ΔA |
|---|---:|---:|---:|
| Insert the spatial tetrahedron centroid | 1 | 6 | 17.009710 |
| Insert the point with barycentric coordinates (0.1, 0.2, 0.3, 0.4) | 1 | 6 | 17.434264 |
| Subdivide an internal spatial triangle after the centroid insertion | 1 | 8 | 18.813307 |

The last row compares against the already subdivided geometry. The first two rows give z = 0 by subtraction. The first and third then give u = X = 0. The numerical determinant is −0.849109. Equivalently, with z fixed to zero, four copies of the first change and three of the third each add 24 simplices and differ by one vertex.

The new lengths vary continuously. The test does not assign fractional Hilbert-space dimensions to auxiliary triangles. The strictly fixed α = 7 regulator alone does not contain the flat refinements. A general shape-dependent simplex factor need not have the displayed three-parameter form.

## 2. A counterexample to extending this conclusion to all measures

Define φ(d) to be zero for |d| ≤ 0.005 radians, one for |d| ≥ 0.020 radians, and smoothly interpolated in between. The program uses the smooth step built from exp(−1/x) on positive x. Add to the log weight

    (X/6) Σᵢ (areaᵢ / spatial channel area) φ(deficitᵢ)

over interior triangles. On a fixed external boundary the same boundary convention is used throughout. A flat interior triangle contributes nothing. On metric-preserving subdivision of a curved hinge the old deficit is inherited and the areas add. The script also verified this across midpoint splits of spatial edges at six valences, with the exterior fixed.

The [regular angle bounds](NOTE.md) keep all regular interior deficits away from zero. Directly on the earlier pair the two sums before multiplication by X/6 are 1062 and 1056. Their difference therefore shifts the log ratio by X. At X = ln 2 the ratio changes from 64 to 128. On a closed regular history the extra term is X times the vertex count plus simplex-count terms. This is a constructed competing geometric measure. It violates the requirement that the complete hinge weight be supplied by the single scalar angular tensor. It leaves the fixed-geometry capacity state untouched when applied externally.

## 3. Can that correction be encoded inside the original mixed hinge?

The [three binary rails of Q.11b](../../01%20Current%20Papers/Full/Entropic%20Scalar%20EFT.tex#L19939) give eight states. Construct spatial slices as joins of a four-cycle and an m-cycle. Order the last two vertices on the four-cycle last in the staircase. The mixed triangle consisting of those two vertices and the upper copy of the last vertex has the m-cycle as its link. Each incident simplex contributes the same wedge of angle arccos(13/40). The code checks the links and Gram-matrix angles. At m = 3, 6, 9 the deficits are 2.563832, −1.155522 and −4.874876 radians. The extra multiplier on that triangle is exp(X/2) in all three cases.

Assume these local weights are ordinary traces of the first three powers of one positive definite eight-state three-wedge transfer. The identification concerns the isolated hinge after removing the rest of each history. Let s > 0 be the common per-block scalar including any change in slope. The required traces are c s, c s² and c s³ with c = 8 exp(X/2). Dividing the eight eigenvalues by s gives positive numbers yᵢ with

    Σ yᵢ = Σ yᵢ² = Σ yᵢ³ = c.
    Σ yᵢ (yᵢ − 1)² = 0.

Every yᵢ is one. Hence c = 8 and X = 0. This excludes even a nonscalar positive definite block in this representation. It does not use a target amplitude ratio. Rank deficiency, extra degrees of freedom, nonpositive transfer or an external factor can break the inference.

## Scope

[Lean 4.35 passed both theorems](checks/vertex_20261213_085616_299936/lean.txt) with propext, Classical.choice and Quot.sound. Run `python -B vertex_probe.py` for the numerical check. The earlier Python log with a misplaced test block and Lean log with a missing sum lemma are retained.

[Lean source](VertexProbe.lean) covers the three linear equations with unequal area inputs and the finite spectral moment inference. The geometric constructions, numerical areas, spectral reduction and physical identification of the total measure are separate inputs. The remaining question is whether the whole geometric measure must be generated by the traced microscopic transfer. [Q.11b](../../01%20Current%20Papers/Full/Entropic%20Scalar%20EFT.tex#L20062) selects that prescription. Repeating fixed-geometry clock or trace calculations cannot establish its uniqueness.
