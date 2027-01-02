# Native time and finite transfer correlations

The Q.11b one-channel and three-channel triangle data determine a local **unoriented** time split under the two-slice rule. They support a global time coordinate under compatibility assumptions. The channel counts are themselves assigned from the slices in Q.11b, so this is a recovery of stored slices and not a derivation of time from data that contain none. The restricted two-boundary transfer has computable quantum correlations and a strictly positive gap. A massless spin-two limit requires a larger family of states and independent measurements.

Names below are relative to `Entropic.Clock`. The [earlier regular-lattice proof](GRAVITON_FOUNDATIONS.md) uses a different metric.

## Time from triangle bundles

For five vertices partitioned into two nonempty slices, a spatial triangle carries one channel and a mixed triangle carries three. The data include **which** triangle has which count. A single sum over channels loses that information.

1. Some three vertices i, j, k lie in a common slice. Choose any such unit triangle. A vertex v belongs to i's slice exactly when it is i or j or the triangle (i,j,v) also has one channel. `recovery` uses only distinct triangle queries. `split_unique` proves uniqueness up to exchanging the two sides. `no_arrow` proves that the complement fits the same data.
2. `global_rigidity` compares two compatible integer clocks on a covered complex connected by suitable overlaps. A mixed overlap shares two different levels. At a spatial seam the two off-slice vertices must lie on opposite sides in both clocks. The clocks then differ by a global sign and additive constant. An origin and one oriented tick fix both by `oriented`. This is a uniqueness theorem given compatible clocks. It does not prove existence on every complex or handle a periodic time coordinate as an integer function on the quotient.
3. `Grid.infer_pair` works on translated Kuhn path simplices. It assumes a compatible two-level chart in each simplex, translation-invariant unit-axis crossing labels, a spatial hyperdiagonal at the origin and no two-step return along any active axis. The theorem infers exactly two active axes and proves T(x) = T(0) ± (xᵢ−xⱼ), with no linearity hypothesis. A third active axis would force a fold. `Grid.allowed` constructs witnesses for all six unordered pairs. Each has six simplices of each ordered split 1+4, 2+3, 3+2, 4+1. Their bulk totals cannot distinguish the pair.
4. `Grid.folded` and `Grid.fold_fails` give a sharp limitation. Reducing any clock modulo two preserves the local bundle data and folds the regular difference clock. Local counts cannot impose the no-fold condition. The finite history audit checks one-slab connectivity. It does not infer a time arrow from vacuum renewal.
5. `Grid.no_fold` and `Grid.arrow` replace two open conditions by one input. Suppose each time step carries a direction that agrees with the clock, and that direction is the same everywhere along each axis. Then no active axis can fold back and the sign is fixed: T(x) = T(0) + xᵢ−xⱼ with the direction pointing along +i. Appendix P.8 takes the orientation of renewal from the export of old records. That slices follow the export order is a premise here. It is not derived from H.8, P.8 or P.9, and the theorem covers the regular lattice only.
6. [Register export order](EXPORT_ORDER.md) gives a return through distinct sites with fresh, recoverable history slots. A test on possible old and new labels characterizes when one register follows the layers. It supplies the agreement field given edge coverage. Uniformity of the export direction remains a separate input.

## The native geometry

In units of spatial squared length one, Heron's formula gives the mixed Euclidean squared length 7 from the area ratio 1 to 3. For a barycentric displacement v with zero sum, dt is the sum of coefficients on the decoded side. With signed mixed squared length a the squared interval is

    Qₐ(v) = ½ ∑ᵢ vᵢ² + (a−1) dt(v)².

`Metric.observable` and `Metric.time_form` recover dt² directly from any unit triangle. Hence Q₇ − Q₋₇ = 14 dt². The spatial kernel of dt is positive for nonzero displacements. The unique minimum at dt = 1 is the displacement between the two slice barycenters. Its squared interval at a = −7 is −59/8 for 4+1 and −91/12 for 3+2. These facts isolate one timelike normal. `Metric.sign_choice` shows that demanding a negative direction with |a| = 7 forces a = −7. Existence of a negative direction is an extra causal requirement.

`Grid.unequal_metrics` rules out a uniform conversion of the flat Kuhn squared lengths to these native lengths even on the unit axes. The regular Einstein-symbol calculation therefore does not directly supply the native transfer spectrum.

## Exact finite transfer test

[The enumerator](../tools/clock_slabs.py) rebuilds the marked two-boundary experiment using the staircase and single legal 2-to-4 moves from the project's causal boundary transfer. A boundary is either the boundary of a 4-simplex or its single stellar refinement. The four ordered boundary pairs have 1,920, 1,992, 1,992 and 2,064 marked histories. Each passes channel decoding, connected mixed-face gluing and a check against the original slicing. Reflection swaps the boundary families.

The separate quotient calculation takes all relabeling classes **represented** by the marked family. It does not divide the marked sum by a constant. Every vertex is on a boundary. Independent boundary permutations of orders 120 or 48 act on the simplex sets, with the two time sides distinguished. In each represented orbit we sum the reciprocal automorphism order once. The refined boundary is a suspension with a unique nonadjacent pair of apices. Boundary normalization includes the square roots of the two boundary orders.

For r refined boundaries and m equal to zero for seeds or one for moves, the counts of spatial hinges, mixed hinges, 4+1 simplices and 3+2 simplices are

    (20+6r, 40+4r+4m, 10+3r, 10+2m).

`Angular.weight_eq` and `Angular.from_packets` reduce the normalized scalar hinge products to the exponent for this inventory given the two local costs. The script checks the inventory externally. The signs, correlation formulas and gap bounds are Lean results for those inputs. They allow arbitrary finite coefficients on the four counts and arbitrary positive diagonal boundary factors.

After removing a positive common scale and factoring out the boundary tilt, write u > 0 for the relative move weight.

| Convention | 00 | 01 and 10 | 11 |
|---|---:|---:|---:|
| Marked | 120 + 1800u | 120 + 1872u | 120 + 1944u |
| Reciprocal stabilizer | 1 + 27u/2 | (9 + 125u)/2 | 5 + 78u |

The reduced determinants are −(72u)² and −(61 + 1668u + 11413u²)/4. Both one-step kernels have a negative eigenvalue. Both two-step kernels are strictly positive. Site reflection gives a positive form for arbitrary complex superpositions of ordered insertions, also with the factorized marks. A positive one-step kernel would be a stronger condition.

## Quantum observable

The measured variable is the indicator of a refined boundary, centered in the leading transfer eigenstate. Let p be its mean, V = p(1−p), and ρ the ratio of the smaller to larger eigenvalue. For n single steps the connected correlator is Vρⁿ. For n pairs of steps it is V exp(−En), with E = −log(ρ²). The corresponding spectral continuation gives V exp(−iEt) in real time, measured in paired steps. `Slab.reconstruct` matches every ordered even-step moment. `Slab.unitary` and `Slab.group` check the real-time evolution. The positive two-step spectral interpolation is a choice. Arbitrary analytic interpolations are not fixed by integer samples.

For the Q.11b angle coefficient log(2)/(2π), zero cosmological cost and unit fugacities, the script gives the following floating-point diagnostics.

| Convention | p | Variance | ρ | ρ² | Gap per pair |
|---|---:|---:|---:|---:|---:|
| Marked | 0.895198 | 0.093818 | −0.000121955 | 1.48730 × 10⁻⁸ | 18.0237 |
| Reciprocal stabilizer | 0.861071 | 0.119628 | −0.107377 | 0.0115297 | 4.46282 |

The exact ceilings on ρ² are 1/2001² and (11/31)², respectively. `Slab.gap_bound` excludes a vanishing gap in paired-step units under tuning within either restricted family. The third and fourth equal-time centered moments cannot both obey Wick's rule. This observable is scalar and binary. The bound has no exclusion power for spin-two modes on enlarging triangulations. The negative one-step eigenvalue is likewise a property of this two-state family. It says that neighbouring boundaries of unequal size are favoured here. Two saved 32k causal webs show the opposite sign for neighbouring layers (correlation +0.28 and +0.29, a simulation reading and not a Lean result).

## Test on growing cutoffs

For a self-adjoint contractive normalized transfer T and source y, define Cₙ = ⟨y,Tⁿy⟩ and r = exp(−Ea), with a the duration per transfer. `Test.residual` proves

    D = C₂ − 2r C₁ + r² C₀ = ‖Ty − r y‖².

For a second source x, `Test.three_lags` bounds the error in ⟨x,Tⁿy⟩ relative to rⁿ⟨x,y⟩ by ‖x‖ n √D. `Test.tt_limit` recovers the earlier free vacuum two-point function if the equal-time matrix converges to the required polarization weights, the bound tends to zero and na tends to the physical separation. `Test.tt_moments` additionally requires a vanishing pairing-recursion defect at higher orders. `Test.gaussian_limit` covers finite-dimensional Gaussian characteristic functions under covariance convergence. These are sufficient tests. No estimates on a growing native TT ensemble are assumed to have passed.

## Verification

Run `lake build Entropic.Clock`, then `lake env lean scripts/ClockAudit.lean`, `lake env lean scripts/ClockReplay.lean`, `python tools/scan_sources.py` and `python tools/clock_slabs.py` with the pinned dependencies. The [local check record](../verification/native_clock_2027-01-01.log) identifies the checks run and the separate enumeration.
