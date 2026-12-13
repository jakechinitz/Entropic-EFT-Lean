# What the binary count determines on the α = 7 host

Research note, 12 December 2026. Exploratory mathematical check. No production data enter it. Run `python -B check.py` with SymPy. The derivations below are independent of the December preprints except where marked conditional. They have not been formalized in Lean.

## Question

The full paper (J.12 and the paragraph “Flat subdivision fixes the angular rule”) and the 19 November note “The Einstein weight as a count” use two different operations. A binary trace fixes a coefficient on the causal host. A refinement with freely variable edge lengths fixes the angular normalization. Can we state a condition that only involves allowed α = 7 triangulations?

Write N, P, Q for N₀, N₄₁, N₃₂, including reversed orientations. Use the closed, Euclidean, periodic S¹ × S³ host, one channel per spatial triangle and three per mixed triangle. Strip all cosmological, volume, symmetry, source and matter factors. Write U and V for the sums of channel-weighted interior dihedral angles in turns per (4,1) and (3,2) simplex. Put x = 4 − U and y = 6 − V. The integrated channel-weighted deficit in turns is

    R = Σ_h N_h δ_h/(2π) = 6N + xP + yQ.
    U = 4.501339464190723, V = 6.030821315692526.

Here 6N + 4P + 6Q is the hinge channel count. The logarithm of the proposed curvature weight is (ln 2)R. The sign convention is log W = −S_E, hence Δ = (y − x) ln 2.

## A finite obstruction

Every interior hinge has |δ| > 0.020 radians at these edge lengths. This applies even if one relaxes the incidence constraints and allows any nonnegative integer combinations of the angles of the right hinge type. The two spatial angles in radians are approximately 0.389761 and 1.491657. The three mixed angles are 1.069265, 1.239785 and 1.548868. Even 17 copies of the smallest angle exceed a full turn by more than 0.020. The script checks counts 0 through 16 in each slot using rational cosine bounds, obtaining relaxed minima near 0.047014 and 0.022345. These minima need not be attained by legal stars.

Consequently the paper's flat subdivision argument uses a broader geometry class. It remains available if that extension of the regulator is allowed. A vanishing average deficit can still result from cancellation. Such cancellation says little about local curvature fluctuations.

## A uniqueness criterion entirely within the host

**Assumptions.** The binary hinge trace is retained and all remaining curvature factors multiply by simplex type. Thus log W = 6(ln 2)N + aP + bQ with two unknown real coefficients. Impose the following extra normalization. On growing closed histories for which R/(P+Q) tends to zero, log W/(P+Q) also tends to zero. Only the two sequences below are needed. This is a physical choice about the curvature term. A volume term left in the weight would generally violate it. It is stronger than requiring a locally flat patch to have unit weight.

**Claim.** Under these assumptions a = x ln 2 and b = y ln 2. This fixes the two bulk simplex coefficients without assuming the exponential form of each individual wedge. It gives Δ = 0.326138328034 and κ₀ = 6 ln 2 − 6Δ = 2.20205311516. There is no conclusion about individual wedge values, continuum gravity, the tuned volume coupling or the distribution of typical histories.

**Construction.** For m = 12 or 16 take a spatial three-sphere given by the join of two m-gons (cycles). The join of circles is S³, as seen by mapping (u,v,t) to (cos t · u, sin t · v) on the unit sphere in C² for 0 ≤ t ≤ π/2 with the endpoint identifications. Each pair of edges gives a tetrahedron. Connect n copies in a chain by removing one tetrahedron on each side of a join and gluing their boundaries. Use disjoint left and right tetrahedra in each middle copy. Connected sum with S³ preserves S³. Counts are

    v = n(2m−4)+4,    t = n(m²−2)+2.

Use a staircase triangulation of each tetrahedral prism around a periodic time circle of T ≥ 4 slices, with the same spatial ordering on neighboring prisms. Each prism gives two simplices of each type. Assign the host edge lengths to the resulting abstract triangulation. Then (N,P,Q) = (Tv,2Tt,2Tt). A (2,8) move inserts a fresh vertex inside a spatial tetrahedron, replacing each of its two incident cones by four. The boundary is unchanged. This adds (1,6,0), so R increases by d = 6 + 6x > 0. The operation is combinatorial with the new lengths prescribed by CDT. It need not preserve a flat metric.

Choose the nearest integer to −R_initial/d as the number of moves. For large n it is between zero and Tt, so each selected original tetrahedron needs only one move. The absolute final R is bounded by d/2. The limiting move fraction is

    λ_m = [2(U+V−10) − 6(2m−4)/(m²−2)]/d.

For m = 12 and 16 it is 0.0732800 and 0.1346622. These limits are in (0,1) and distinct, directly from the angle brackets in the script. The limiting Q/P values 1/(1+3λ_m) are 0.819780 and 0.712258.

**Proof.** Subtract (ln 2)R from log W and divide by P. The normalization requires (a − x ln 2) + (b − y ln 2) lim Q/P = 0 for both limits. Subtract the two equations. Both coefficient differences vanish. Conversely the indicated weight satisfies the normalization on every such sequence.

**Scope.** The criterion uses the geometric Regge deficit as input. It is a way of specifying the bulk normalization inside the fixed alphabet. It gives no independent microscopic reason that vanishing mean signed curvature should imply zero log weight density. Terms sensitive to curvature variance could survive on both sequences. The most useful next theoretical question is whether the bond dynamics independently impose this normalization.

**Check.** For n = 3 and T = 4 the script builds both complexes, checks two incidences per tetrahedral face and evaluates every hinge separately. Counts are (352,4000,3424) and (733,8398,6112). Direct and count sums differ by less than 4 × 10⁻¹² turns. Larger n entries use count formulas only. These are designed checks, independent of Rule 31 and its decision criteria.

## Number theory behind the question

Let u = 2πi, v = ln 2, A = uU and B = uV. Exact Gram calculations in the script show exp(2A) and exp(2B) are nonreal elements of the distinct imaginary quadratic fields Q(√−159) and Q(√−231). Each doubled dihedral phase equals (2c²−1) + 2ic√(1−c²) for its algebraic cosine c. Multiplying these phases with the channel multiplicities gives the two stated elements. Neither is a root of unity, since the only roots of unity in either field are ±1. Indeed the only possible orders of degree at most two are 1, 2, 3, 4 and 6, and orders 3, 4 and 6 require other fields.

A multiplicative relation would put powers of both phases in the intersection Q, where a rational unit-modulus number is ±1. Therefore 1,U,V are rationally independent. No nonempty finite closed history has R exactly zero. Moreover D = Δ/ln 2 = 2 + U − V is irrational with exp(2πiD) algebraic. By [Gelfond–Schneider](https://mathworld.wolfram.com/GelfondsTheorem.html) applied to (−1)^(2D), D must be transcendental.

For the angular factors w₄₁ = 2^(−U), w₃₂ = 2^(−V), the classical [six exponentials theorem](https://mathworld.wolfram.com/SixExponentialsTheorem.html) applied to (u,−v) and (1,U,V) shows at least one is transcendental. The other four exponentials are algebraic. Thus a scheme using only finitely many algebraic entries and algebraic operations cannot produce both absolute angular factors exactly. This excludes a literal ratio of integer multiplicities for both simultaneously. The present construction explicitly permits real angular evolution.

**Conditional on Schanuel.** Since u,v,A,B are rationally independent and all their exponentials are algebraic, Schanuel implies these four arguments are algebraically independent. Adjoin −vA/u and −vB/u. The six arguments are rationally independent by clearing u and using the independence just established. Applying Schanuel again forces u,v,A,B,w₄₁,w₃₂ to be algebraically independent. In particular exp(Δ) = 4w₃₂/w₄₁ is transcendental. Even an exact relative factor between the two simplex types cannot then be obtained as a finite ratio of integer counts. This concerns exact representation, with no lower bound on approximation errors and no inference about the phase.

See the [December 12 release](https://github.com/openai/math/blob/main/history.md#december-12-2026), [Schanuel manuscript](https://github.com/openai/math/blob/main/preprints/Schanuels-conjecture-December-11-2026/paper.pdf) and [verification notice](https://github.com/openai/math#readme). The preprint and its dependencies have not been independently verified here.
