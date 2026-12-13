# Relative weights from primitive transitions at fixed boundaries

12 December 2026 · Euclidean α = 7 branch · Mathematical research check

## Result

The selected primitive contractions in [Q.11b](../../01%20Current%20Papers/Full/Entropic%20Scalar%20EFT.tex#L20007) give a **1 to 1** pair and a **64 to 1** pair, each with identical labelled initial and final geometry. Neither calculation evaluates the Regge action, the angular coefficient, the clock response or an aggregate transfer target. The second comparison measures the effect of changing the number of interior vertices by exactly one. This is an open-boundary version of the counting mechanism in [the earlier closed example](MATCHED_HISTORIES.md).

A stronger result concerns what could change these ratios. Under the local substitution conditions below, positive factors depending on mixed edge and triangle orders reduce to a vertex term and simplex-count terms. This removes the nonlinear ambiguity in [the seven-factor audit](MEASURE_AUDIT.md) within the stated model class. A scalar per interior vertex remains possible. The capacity state alone therefore gives no unconditional odds between the two geometries.

These are ratios of individual Euclidean contributions with boundary labels fixed. They become conditional odds upon adopting the corresponding positive counting law and conditioning on the pair. No squaring is involved. No individual real-time paths have been measured. The signed canonical count operator of N.14 has no supplied map to these histories. This calculation uses the covariant primitive tensors.

## Microscopic inputs

Use the paper's paired spin-three patch encodings, shared adjoint packets in common ordering, one binary channel on a spatial triangle and three on a mixed triangle, ordinary trace on each closed channel, and scalar wedge propagation. Leave the nonzero simplex scalars and all wedge factors by local type arbitrary. A simplex of given time split has a fixed list of wedge types. With the same oriented simplex inventory on the two sides, all such factors cancel before any angular law is chosen. Identical exterior data remove the open packet and channel normalizations. Each interior tetrahedron contributes the overlap of its encoded packet with itself.

[The contraction script](primitive_ratios.py) evaluates the original encoded vectors of dimensions 7, 169, 2197 and 169. Their squared norms differ from one by at most 1.2 × 10⁻¹⁵. Even a common norm by tetrahedron type cancels in these examples. The code follows the link of each triangle, checking that interior links are single cycles and boundary links are paths. Each residual interior binary index contracts to Tr I₂ = 2. Six extra independent closures give 2⁶. This counts channel sums in the selected geometry tensor. A discarded normalized renewal state would give trace one. Substituting the renewal trace would change the microscopic rule.

## Two explicit comparisons

| Pair | Vertices A / B | Simplex counts by lower vertices 1,2,3,4 on either side | Interior spatial triangles A / B | Mixed triangles A / B | Binary closures A / B | Primitive A/B |
|---|---:|---|---:|---:|---:|---:|
| One slab | 10 / 10 | 5, 6, 6, 5 | 0 / 0 | 44 / 44 | 132 / 132 | 1 |
| Two slabs | 31 / 30 | 51, 48, 48, 51 | 54 / 54 | 336 / 334 | 1062 / 1056 | 64 |

**One slab.** Take the identity staircase on the boundary of a four-simplex, with lower labels 0 through 4 and upper labels 6 through 10. Insert the same missing edge (2,7) by the legal 2→4 replacement at (0,1,8,10) or (0,1,8,9). The degree histograms differ, ruling out a mere relabelling. The two added log weights in the earlier seven-factor family differ by t₄ − 2t₅ + t₆ + t_edge10. On the previous exact solution curve the derivative of this difference at zero is 420/793. Thus requiring the primitive ratio for this one pair, in addition to the earlier six fixed class sums, removes that curve locally. The more general result below dispenses with all six targets for the shape dependence.

**Two slabs.** Start with three equal spatial slices triangulated by the join of a six-cycle and a four-cycle. Use the staircase order 0,…,9 with cycles (1,…,6) and (0,7,8,9). In A make one 2→8 subdivision of the middle tetrahedron (0,1,2,7). In B make three 4→6 moves at middle triangles (0,i,7) for i = 1,3,5. Each adds the absent spatial edge joining the two neighbours of i on the six-cycle. In all cases the past and future apices are 0 and 7 respectively. Both paths add six four-simplices. The program verifies each old star, the missing complementary face, and equality of the replacement boundaries. Each interior vertex is distinguished by its adjacency to the fixed external vertices, excluding a relative boundary-fixing symmetry factor. The number of ways to order the moves plays no role.

The primitive ratio 64 is independent of the unknown common simplex factors. In a pure Regge comparison the channel deficit difference is six turns, since the wedge totals cancel. Equating exp(12πβ) to 64 gives β = ln 2/(2π) **if there is no relative vertex term**. If the geometric side has an extra log weight X per vertex, the equation becomes 12πβ + X = 6 ln 2. Conversely adding an independent factor 2 per vertex to the primitive sum itself changes 64 to 128. Both possibilities illustrate why this ratio cannot alone prove the physical measure.

## Order-dependent corrections

Let q be the number of incident four-simplices on a mixed triangle and k the corresponding number on a mixed edge. In a simplicial manifold their links are a circle and a triangulated two-sphere, respectively. Thus q ≥ 3 and k is even with k ≥ 4. Consider the additional, strictly positive multiplier with logarithm

    D = Σ_mixed triangles f(q) + Σ_mixed edges g(k).

The functions are common across histories and time orientations. The proof assumes the tested complexes are admitted. It uses two restrictions on the **complete** measure.

1. Equal-type legal 2→4 replacements on the same seed give the same weight ratio to that seed.
2. For two distinct middle tetrahedra with disjoint modified four-simplex interiors, subdividing one has the same weight ratio whether the other has been subdivided or not. With the four possible histories this says D₁₂ − D₁ − D₂ + D₀ = 0. The tetrahedra may share a vertex or edge.

These restrictions follow for the normalized packet and scalar channel product because the common exterior contracts against identical boundary factors up to a scalar, and the increments of the simplex and loop counts are local. They also hold for independent vertex and simplex fugacities. Generic locality, renewal, unitarity or equality of unmarked boundary sums alone does not imply them. For example a separate multiplier 1 + 2⁻ᑫ per mixed triangle changes the one-slab ratio by 1105/1089. Such a scalar can be generated by tracing powers of diag(1,1/2) around each star. It retains order information across cuts and violates restriction 1. It is outside the selected scalar binary propagation rule.

### Why all higher orders are covered

For any m ≥ 4 take the triangular boundary of a bipyramid on an m-gon and suspend it once more to obtain a triangulated three-sphere. Call the last suspension apex x and the two bipyramid poles y,z. Use the ordering with the polygon first, the two poles next, and x last. Evolve the middle slice to an identical upper slice by the staircase, and reflect about the middle to form the lower slab. Each middle tetrahedron containing x has apex x in each neighbouring slice.

Make the two 2→8 subdivisions at T = (x,y,0,1) and U = (x,z,2,3). In each half of the complex the edge from middle x to the adjacent copy of x has degree 2m, one simplex for each face in its spatial link. A subdivision adds two to the degree of each old mixed edge at the affected tetrahedron and one to each old mixed triangle's degree. Newly created faces contain separate fresh vertices. Only that x-edge on each side is affected twice. Write Δ²_d f(n) = f(n+2d) − 2f(n+d) + f(n). Restriction 2 gives

    2 Δ²₂ g(2m) = 0.

Replace z by y in U. The two affected tetrahedra now share x and y. In each half the additional shared mixed edge from y to the outer x has degree 2m since y is penultimate in each of the m tetrahedra containing both. The shared mixed triangle has order m. The second equality is

    2 Δ²₁ f(m) + 4 Δ²₂ g(2m) = 0.

Thus g is affine on even orders from 8 upwards and f is affine from 4 upwards. The construction supplies the general argument in m. The script checked m = 4 through 16 and 24, 32, 48, 64, 97 directly.

### Low orders and the remaining measure

Subtract the two affine continuations. Only the residual values f(3), g(4), g(6) remain. Three pairs of type-matched replacements give the respective coefficient rows (0,0,1), (0,1,−2), (1,0,0), forcing all three residuals to vanish. The [enumeration log](checks/order_rigidity_20261212_210803_546508.txt) lists the seeds, faces and full rows used in Lean. Across 480 seeds and 7,488 legal insertions, the exact rational rank is 9 on the 13 observed orders, with the four affine coefficients free.

Write f(q) = a+bq, g(k) = c+dk. In one slab let P,Q count (4,1) and (3,2) simplices including reversals, S = P + 3Q/2, E the mixed edges and F the mixed triangles. The closed three-dimensional midsection has E vertices, F edges, 2P+5Q/2 faces and P+Q cells. Euler gives F = E+S. The two incidence sums are 6S and 4S. Consequently

    D = (a+c) E + (a+6b+4d) S.

All slab vertices lie on its two spatial slices. Write N for their count. The slice three-manifolds together have P tetrahedra, 2P triangles and N+P edges. Summing Euler characteristics of the three-ball vertex links gives

    2(N+P+E) − 3(2P+F) + 4(3P+5Q/2) − 5(P+Q) = N,
    E = N + Q/2.

On concatenation each interior spatial vertex enters twice. With external boundaries and P,Q fixed, only the interior vertex count matters in this family. In the 64:1 example ΔE = 2. Even a constant factor per mixed edge can therefore imitate a vertex weight. If the two original absolute 00 class sums are imposed at fixed simplex factors, the remaining coefficients u,v satisfy 15u+25v = 16u+28v = 0, hence vanish. This last step is conditional on two supplied normalizations. No independent measurement of them is claimed.

## Scope and reproducibility

* Run `python -B primitive_ratios.py` for the [packet and loop log](checks/primitive_ratios_20261212_210508_411507.txt) and `python -B order_rigidity.py` for [the incidence checks](order_rigidity.py).
* Run `python -B verify_ratios.py` for [LocalRatios.lean](LocalRatios.lean). [Lean 4.35 passed](checks/ratios_20261212_210919_073840/lean.txt). Lean checks the recurrence implication for all orders, low-order algebra, count reduction, vertex-link implication and two-target algebra. The topology, enumeration, packet contraction, and the physical choice of local replacement conditions remain outside Lean.
* The result concerns independent order factors. Coupled neighbourhood terms, non-scalar propagation, different state sums and dependence on the whole history are outside this classification. The next discriminating input would have to fix the normalization for adding one interior vertex. More clock fits or same-vertex comparisons cannot determine that scalar.
