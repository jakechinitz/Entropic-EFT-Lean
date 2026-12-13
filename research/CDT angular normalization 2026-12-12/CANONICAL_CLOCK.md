# Can the one-cell count Hamiltonian supply the marked slab clock?

12 December 2026. Finite research check at α = 7 and the archived m₄ = 2.35 reference scale. Run `python -B canonical_clock.py` here. [Script](canonical_clock.py) · [Passing log and input hashes](checks/canonical_clock_20261212_204118_446496.txt) · [Earlier measure audit](MEASURE_AUDIT.md).

## Finding

A direct substitution of the N.15 auxiliary lapse clock for the H.14 geodesic clock fails a second-derivative check even after fitting the mean. The comparison is conditional. N.15 has one local cell with six count coordinates. It supplies neither a map from the five-tetrahedron boundary into that cell nor a projection onto 22 simplices nor the marked starting position and its subsequent path. This test can exclude a proposed shortcut. The full theory does not require that shortcut.

The most useful diagnostic is the separation of clock placement from the change of slab. At the original weights, the placement contribution accounts for 96.38% of the first line's variance and sets the negative sign of the two-line covariance. After averaging placements, the covariance across groups is positive. Even the smaller remaining first-line variance exceeds the fitted one-cell response by a factor of 1,444. Neither a physical lapse nor a unique geometric measure follows from the mean.

## Comparison specified

The canonical side uses the research implementation of the 729-state metric-Weyl kinetic matrix H from N.14 and Q.11a, without an added curvature potential, physical constraint projection, rotation of the conformal mode or new energy offset before lapse multiplication. Its 4,096-pattern lift has relative residual 6.4 × 10⁻¹⁷. The unit is 129436.25415 inverse ticks. This H already uses the bare coupling determined by the selected angular rule. Even agreement would be a test of consistency at that coupling, with no independent determination of the angular coefficient.

For a positive lapse N, use the N.15 ordering K = √N H √N and propose the direct Euclidean continuation

    Zψ(s) = ⟨ψ|exp[−T(K + sN)]|ψ⟩ / ⟨ψ|exp(−TK)|ψ⟩.
    M = −(log Zψ)'(0),   C = (log Zψ)''(0).

The auxiliary momentum is here treated as a real Euclidean length source. This is an additional matching hypothesis. The paper defines a real-time integrated operator. A signed Euclidean sum need not define a probability distribution, so C is a response coefficient. Under the proposed identification it would have to equal a variance. No Born measurement of the integrated operator is presumed.

Take the same state on both ends. The central count is (1,1,1,1,1,1), index 364, the undistorted metric. We also tested every individual count as a return boundary. Choose T = 6.97423306487 ticks, half the H.15 reference interval. A second interval, 8.08548381395, uses the Euclidean volume dictionary with N₃₂/N₄₁ = 12/10. Neither interval was equated to the moving path's elapsed time.

The H.14 comparison uses the first saved Euclidean geodesic length X, fixed preparation, and Z(s) = E exp(−sX). All 1,800 labelled 22-simplex slabs of the 00 family have the same original vacuum weight. This restricts the target without inserting their weights into H. The unfiltered 1,920-slab target has M = 6.72557455 and C = 0.00718246. There is no canonical 22-simplex filter in this experiment.

| Source or test | M in ticks | C in squared ticks |
|---|---:|---:|
| H.14, 22 simplices | 6.72577815 | 0.007260781 |
| Unit lapse at reference T | 6.97423306 | 0 |
| N.15 sample lapse, central count | 5.60483325 | 0.00000888333 |
| Same lapse, volume interval | 6.49788879 | 0.00001029878 |
| Constant lapse fitted to M | 6.72577815 | 0 |
| Nonconstant lapse fitted to M | 6.72577815 | 0.000000181876 |

The N.15 fixture N₀ = √(0.95 − 0.35 n₀) was supplied for a noncommutation test. Its 729 return means range from 5.60459 to 5.60485 at reference T. A deliberately fitted control uses N = I − x(I − N₀) in both terms of the generator, with x = 0.1468612373. Its second derivative is smaller than the original target by a factor of 39,922. This ratio pertains to a particular control. The following bounds cover a wider family.

## Which fluctuations matter?

Partition the 1,800 labelled histories into 15 orbits of 120 simultaneous vertex permutations. The boundary preparation stays fixed, so this changes the physical placement relative to a representative slab. These orbits need not be distinct under a larger isomorphism group. Write U = E[X | orbit], W = E[Y | orbit] for the two lines. With the original weights the exact decomposition on the saved decimal inputs gives

| Contribution | First-line variance | Two-line covariance |
|---|---:|---:|
| Average within orbits | 0.006998165 | −0.001889088 |
| Between orbit means | 0.000262616 | +0.000213569 |
| Total | 0.007260781 | −0.001675520 |

The sign of the full covariance alone does not diagnose anticorrelation between orbit means. The between-orbit calculation inserts the mean length before exponentiating. It is a different, coarser observable and serves as a sensitivity test.

For any nonnegative relabelling-invariant weights, total variance is at least the smallest within-orbit variance, 0.005103262. This also holds with all 1,920 histories. For the coarser observable, suppose the 22-simplex mean is m. The nearest orbit means bracketing the published m are l = 6.72433013155 and r = 6.75479047365. Every possible U obeys (U−l)(U−r) ≥ 0, so

    Var(U) ≥ (m−l)(r−m).

At the original m this is 0.00004201045. Pooling each orbit with its time reverse before taking means gives a separate, still coarser test with floor 0.00002962181. Both floors exceed 0.000028 throughout m = 6.72577815236 ± 0.0001. This tolerance is a sensitivity window, with no claim of statistical uncertainty.

## Why the direct Euclidean response is small

The one-cell Euclidean exponential at several ticks projects overwhelmingly onto a single eigenvector. At the N.15 test lapse the first gap is 7,903 inverse ticks. The fitted control gives 8,610. With eigenvalue e(s) and normalized vector v(s) for the lowest level, log Z up to an additive constant is

    −T e(s) + 2 log |⟨ψ,v(s)⟩|

up to exponentially suppressed excited levels. The calculation differentiates both terms using the reduced resolvent. Full-spectrum finite differences with step 4 inverse ticks check the central second derivatives to within 2.2 × 10⁻¹⁰. This is a numerical check of the continuation, with no physical interpretation of a ground-state projection assumed.

### Bound for a family of lapses and states

Assume 0.9 I ≤ N ≤ I, 6 ≤ T ≤ 9, fixed unit return state ψ, source-independent normalization apart from the displayed ratio, and the same unprojected H. The lapse interval includes the fitted control and excludes the original wide-ranging fixture, which was tested separately. No diagonal assumption on N is needed. The following argument uses numerically checked spectral cuts, with no interval-certified spectrum or Lean proof.

The two lowest H eigenvalues are −66061.87069 and −57118.76631. Independent LDL inertia counts at −66061 and −57120 both give one eigenvalue below the cut. The Rayleigh quotient of K in y = √N ψ coordinates is ⟨y,Hy⟩/⟨y,N⁻¹y⟩. Testing the H ground vector gives e₀(K) ≤ −0.9 × 66061. On the codimension-one subspace where y is orthogonal to that vector the quotient is at least −57120. The spectral gap therefore exceeds g = 2334.9.

Shift K by its ground energy after forming the congruence. Let P project onto that ground state, Q = I−P, a = ‖Pψ‖, b = ‖Qψ‖, d = b/a. Center the source D = N − ⟨v,Nv⟩ I. This does not change log curvature. Then PDP = 0, ‖D‖ ≤ 0.1 and ‖QDP‖ ≤ 0.05 by subtracting the midpoint of the lapse interval. The shifted propagator splits into P and a Q term of norm at most exp(−gt).

In the ordered second derivative there are three propagator segments. The P Q P contribution integrates to at most a² T/g times 0.05². Each term with two Q segments integrates to at most its endpoint factor times 0.1²/g². Their endpoint factors sum to 2ab + b². Three Q segments contribute at most b² × 0.1² T² exp(−gT)/2. Adjacent P segments vanish. Multiply by two for the second derivative, divide by the zero-source matrix element ≥ a² and drop the nonpositive squared log-slope subtraction. Thus

    C ≤ 2(0.05² T/g + 0.1² (2d+d²)/g²) + 0.1² d² T² exp(−gT).

For a ≥ 0.025 this is below 0.00002544, already below both coarser floors when the first mean is matched to the stated tolerance. For a ≥ 0.001 even replacing 0.05 by 0.1 gives C below 0.0038, below the full variance floor. The fitted central count has a = 0.10539. Lapses outside the specified window, near-orthogonal states, different sources, projected transfers, and other discretizations are outside these bounds.

## Exact obstruction for a fixed count and diagonal lapse

There is also a direct test of equality of the entire source functions. Split K into its count-diagonal part and its jumps. Every term of the exponential expansion is an integral over nonnegative dwell times summing to T. The source couples to the sum of lapse times dwell time. If a visited count has a different lapse, this linear function is nonconstant on the dwell-time simplex. The pushforward of its integrable density is absolutely continuous. If all visited lapses agree, there is just one possible point mass at T times the initial lapse. Absolute convergence in total variation follows from the finite matrix norm bound on the jump series, even for signed jumps. Thus a fixed count return has at most one atom. The saved first line has at least 74 separated values of positive weight. Equality of Laplace transforms near zero would imply equality of these compactly supported measures by equality of all polynomial moments. It is impossible for this direct identification. A superposition of different initial lapses or a discrete sequence of marked propagation steps changes the argument.

## What the next comparison needs

A source-dependent map must carry the boundary, the relative clock placement, its transport between simplices and the simplex-count selection into the same calculation. In a spatially resolved construction one can first compare each of the 15 placement averages and then restore the within-orbit term. The existing H.15 matrix has already summed the paths. Feeding the archived lengths or slab probabilities into the canonical source would reproduce the desired response by construction. The unresolved physics is the derivation of that map and its measure.

Sources in this workspace are the [main paper, N.14–N.15](../../01%20Current%20Papers/Full/Entropic%20Scalar%20EFT.tex#L15940), [H.14–H.15](../../01%20Current%20Papers/Full/Entropic%20Scalar%20EFT.tex#L10227), the [original clock step](../Matter%20sector/chain_clock_2026-10-13/unified_micro_model/clocked_reconnection_step.py), and the [slab reconstruction](slab_freedom.py). No production trajectories or manuscript changes enter this work.
