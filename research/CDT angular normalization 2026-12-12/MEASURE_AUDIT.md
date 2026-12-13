# Which history weights does renewal determine?

12 December 2026. Finite α = 7 measure audit. The calculations use the existing marked slabs and the saved clock paths. They do not use Monte Carlo runs.

## Finding

The current renewal and record rules do not derive the choice of geometric measure. H.10 of the full paper explicitly leaves room for alternative geometric factors. The result below makes that freedom concrete inside the very small examples used to build the joint operator. There is also a restricted uniqueness result, with a sharp dependence on the factors allowed.

| Assumptions imposed on top of renewal | Result near the paper’s weights |
|---|---|
| Fix six boundary sums resolved by simplex counts. Extra weights are products of one positive factor per mixed triangle, depending on its order 3 through 8. | Only the original factors work locally. A first-order test alone misses this. |
| Also allow one factor per mixed edge of order 10. | A continuous one-parameter family gives all six sums exactly. |
| In that seven-parameter family, also fix the covariance of the two saved clock lengths in the 22-simplex class. | The original factors are locally unique for the saved lengths. |

The six sums and the seventh clock target are outputs of the selected model. No experiment or earlier postulate supplies those target values independently. These statements concern identification from specified observables. They do not upgrade the measure to a derived premise.

## Why the renewal argument stops

1. G.7–G.8 and H.11 distinguish the stationary replaceable register from the retained geometry and marks. At fixed marginal the memoryless replacement kernel is determined. In a positive conditional example, replacing W(g,r) by t(g) W(g,r) leaves W(g,r)/Σᵣ W(g,r) unchanged for any positive t(g). Summing a normalized conditional register gives one. It cannot choose t(g).
2. In the coherent model this is a statement about different candidate dynamics. A unitary on the retained graph can be embedded by the Q.11a frame isometry while the reference capacity renewal is unchanged. Born probabilities then follow from the chosen state and dynamics. It would be incorrect to reweight decohered outcomes while keeping the whole instrument fixed, or assign positive Born probabilities to unresolved paths.
3. O.1 and Q.11b distinguish the event process within a geometry from the weights of geometries. Fixed event placement or a term depending only on volume cannot separate the histories in a class below. No independent entropy multiplier is assigned to the same recorded state twice.
4. In particular, a relative log weight X per vertex still escapes these conditional arguments. The matched-pair result 6(ln 2 − 2πβ) = X in MATCHED_HISTORIES.md needs a separate reason to set X=0. The new examples keep the angular coefficient and vertex term fixed throughout. Even fixing those two numbers leaves another question about the measure.

## The finite experiment

Rebuild the marked staircase and legal 2→4 families from the Microstructure CDT replication bundle. Label the boundary of a four-simplex 0 and the slice with one stellar subdivision 1. P and Q count simplices of type (4,1) and (3,2), with their reversals. All four boundary entries were explicitly enumerated. Reflection identifies the 10 and 01 histograms. There are 7,968 entries counting both orientations, with six independent classes in the larger test.

| Boundary | P | Q | Number of slabs |
|---|---:|---:|---:|
| 00 | 10 | 10 | 120 |
| 00 | 10 | 12 | 1,800 |
| 01 and 10, each | 13 | 10 | 120 |
| 01 and 10, each | 13 | 12 | 1,872 |
| 11 | 16 | 10 | 120 |
| 11 | 16 | 12 | 1,944 |

Within a class, the bare curvature weights coincide. All vertices sit on the prescribed slices. The boundary data, total hinge counts and simplex angle sums are fixed. Direct log-weight evaluation checked this to within 2×10⁻¹⁰. Define the order of a triangle or edge as the number of incident four-simplices. Count only mixed triangles and edges that span two adjacent slices. Their order is entirely determined within one slab.

Let x(h) consist of the six numbers of mixed triangles of orders 3,…,8 followed by the number of mixed edges of order 10. Multiply the original weight by exp(x(h)·t), with the same vector t on every slab. All factors are positive, invariant under relabelling and time reflection, and multiply under time slicing because no counted face lies in a spatial boundary. This is an additional local geometric interaction. It lies outside the published plain measure. It is allowed by the weaker renewal assumptions under examination. Nothing here implies it is present in nature or permitted by the fully specified Q.11b prescription.

For each class j impose

    Fⱼ(t) = Σ_{h in j} [exp(x(h)·t) − 1] = 0.

This formulation preserves the absolute vacuum transfer sums even after common simplex fugacities are applied. Boundary vertices remain labelled throughout. It preserves the two-state matrix A, its positive two-step product A†A and all further vacuum powers on that restricted boundary space. It does not fix source insertions inside a slab or arbitrary other boundaries.

## Proof of the two results

The exact integer Jacobian J=DF(0) is tabulated in [the computation log](checks/measure_test_20261212_200628557.txt). Its minor omitting the order-8 triangle column has determinant −2,182,243,103,539,200. The [implicit function theorem](https://math.mit.edu/~larsh/teaching/F2007/handouts/implicit.pdf) gives an exact smooth curve of solutions through zero with the order-8 log factor s=t₈ as its coordinate. Its tangent is

    d/793,   d = (18, 26, −146, 102, −70, 793, 0).

Slabs in the 00, Q=12 class have integer scores x·d from −720 to 180, so the curve changes relative weights. The edge coordinate has zero derivative but is available at second order. Neither parameter counting alone nor a small numerical residual would prove this freedom.

**Remove the edge factor.** The six triangle columns now have rank five. The only possible nonzero limiting direction is proportional to the first six coordinates of d. For the three staircase seed classes the exact triangle histograms have the following structure. The common base vector is (20,12,6,2,0,0). Its exponential multiplier is one from class 00. Define a,b,c as the exponentials of the dot products of the six parameters with

    (1,1,1,1,0,0),  (1,1,2,−1,1,0),  (1,3,−2,1,1,0).

The 01 seeds give 72,24,24 copies of the corresponding profiles. The 11 seeds give 48,24,48 copies of the profiles for a²,b²,ac. Hence

    3a+b+c = 5,     2a²+b²+2ac = 5,
    (b−a)² = 5(a−1)².

If arbitrarily small nonzero solutions existed, normalize them by their Euclidean lengths and take a convergent subsequence. Differentiability puts the limiting unit vector in the linear kernel. Divide the last equality by those squared lengths and take the limit. The derivatives of a,b,c along d are 0,−420,420, so the equality fails along every nonzero multiple. This excludes all sufficiently near alternatives in the triangle-only family, without a global uniqueness assertion. The script checks the multiplicities, ranks, direction and dot products exactly.

## A clock observable that resolves the remaining direction

Reuse the 1,920 saved Euclidean length pairs in the original lexicographic slab order. For s=t₈ the derivative of their covariance along the solution curve, conditional on the 1,800 histories in class 00 with Q=12, is

    E[(L₁−μ₁)(L₂−μ₂) (x·d)/793] = −0.0000807253313501288.

The score has zero mean in that class. The script evaluates this derivative using rational arithmetic on the saved decimal inputs. It is nonzero, so adding this single observable gives a full-rank seven-variable test and local uniqueness by the inverse function theorem. The inputs are finite-precision lengths. This claim applies to the saved fixture and does not certify transport error for an underlying continuum geometry.

Over all 1,920 paths, the corresponding derivative is −0.0000755406007. A central difference gives −0.0000755406044. The following deliberately chosen examples use the full path set.

| Order-8 log factor | Clock covariance in squared tick units | Change in magnitude |
|---:|---:|---:|
| −0.1 | −0.00170837289 | −0.399% |
| 0 | −0.00171521593 | baseline |
| +0.1 | −0.00172481619 | +0.560% |

The largest absolute residual in the six log sums was below 10⁻¹⁵. These are sensitivity examples, with no statistical significance or claim about the sign of a long-range force. The clock readings were never used in solving the six constraints.

## Interpretation for the program

The original selected measure remains a coherent candidate. Its empirical phase tests are unchanged. Matching the vacuum transfer, event counts and angular normalization still leaves local interactions that a marked probe can see. Even a seventh target resolves only this finite seven-parameter class. The promising independent target is an interior clock or source response derived from a separately fixed microscopic evolution before using the geometric weights. Feeding the stored baseline response back as that target would be circular.

## Reproduction

Run python -B measure_test.py from this directory. It uses slab_classes.py and slab_freedom.py to call the original replication routines without executing their drivers. The numerical requirements are NumPy, SciPy and SymPy. The log records the digest of marked_clock_histories.json. The boundary matrix is checked against causal_boundary_transfer_results.json. No production trajectory is used.

[SlabMeasure.lean](SlabMeasure.lean) verifies three algebraic steps. They are cancellation in a conditional ratio, the exact quadratic relation for the seed classes and exclusion of a nonzero linear direction satisfying the limiting relation. Run python -B verify_measure.py with the local toolchain. The [successful Lean 4.35 log](checks/measure_20261212_200753_644489/lean.txt) reports only propext, Classical.choice and Quot.sound. The enumeration, compactness and implicit-function arguments, program assumptions and clock data are outside this formalization. An earlier failed log is retained separately.
