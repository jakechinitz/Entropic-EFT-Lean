# Does the electron independently select the geometry weights?

Research check, 12 December 2026. This follows [the finite measure audit](MEASURE_AUDIT.md). All numbers use the saved α = 7 demonstration at its original reference scale m₄ = 2.35. This work tests a finite mathematical construction. No astronomical data or production CDT trajectories enter.

## Verdict

There is a prediction independent of the detailed weights for the **sign** of the original finite two-clock response under label symmetry. Its **magnitude** still depends on the geometry weights. The same sign holds everywhere along the surviving local family in the measure audit, so the sign cannot select a member. A single independently fixed mean path length would suffice locally in that family. The electron and renewal equations supply no such mean.

## Where an independent prediction would have to enter

1. Full paper H.9 and H.14 give a dimensionless electron gap ε = 4.18545879558 × 10⁻²³ per proper tick. At specified duration s, the occupied branch has Euclidean factor exp(−εs) or Lorentzian phase exp(−iεs). Segment composition fixes the response along a chosen curve. The attachment of s to geometric proper duration is itself selected. With length measured in ticks the first and mixed derivatives of log Z at zero source are −E[X] and Cov(X,Y). Here Z(u,v) = Σ pₕ exp(−u Xₕ − v Yₕ). The electron supplies u=v=ε. The expectations still need pₕ.
2. The replacement map on background registers leaves the retained state alone after tracing the background. The coherent frame and history construction does not measure the clock path. A reset tied to each branch's elapsed proper time would change the model. The specified unequal-SWAP example in H.14 loses almost all coherence after one unmatched reset. There is no equal-duration equation from the chosen background reset.
3. In H.15 and the replication file joint_orbital_clock.py, the geometry matrix is built from the common summed boundary transfer. Harmonic transport and the unit reference lapse give the rest gap. The measure audit leaves this boundary transfer and the prescribed boundary operators unchanged. Hence this particular joint Hamiltonian and its mass derivative are unchanged too. The two interior prescribed paths are a separate observable. The code supplies no equality between their mixed covariance and a matrix element of this Hamiltonian.
4. The reference interval per slab in that Hamiltonian is 6.97423306487 ticks. Among all weights respecting simultaneous relabelling, the largest possible mean of each archived Euclidean length is 6.75648 or 6.76188 ticks. The corresponding Lorentzian mean maxima under positive geometric averaging are 6.87862 and 6.87792. Equating either mean to the reference interval would reject every such measure. The manuscript explicitly distinguishes those durations. This is a failed shortcut, consistent with the intended clock definitions.

The requirement that an averaged duration obey the same scalar composition rule also fails. For one random duration X, set U=exp(−mX). Then E[U²]−E[U]²=Var(U)>0 for any nonconstant path length at m>0 under positive weights with full support. This tests repeated scaling of a single history's duration. Actual path sewing retains the relevant boundary state. It does not imply this scalar identity. At the electron gap the original example gives log E[U²]−2 log E[U] ≈ 1.25823 × 10⁻⁴⁷, evaluated at high precision.

## How much can be predicted before choosing the weights?

The 1,920 marked histories use two fixed initial tetrahedra indexed 0 and 2, with two fixed profiles of barycentric coordinates. Hold the preparation fixed while summing geometries. Assume the vacuum weight is nonnegative and invariant under applying the same permutation of five vertex labels to both boundaries. The family partitions into 16 groups of 120. Also requiring equality under reversal of the slab leaves nine groups. The source paths themselves need not be reflection symmetric. These assumptions concern the vacuum sum before inserting the sources. An arbitrary labelled, source-dependent or complex path amplitude need not obey them.

Let xᵢ, yᵢ, zᵢ be group means of X, Y and XY. For probabilities pᵢ the covariance equals the sum over ordered i,j of

    pᵢ pⱼ (zᵢ + zⱼ − xᵢ yⱼ − xⱼ yᵢ)/2.

For the archived Euclidean data all pair coefficients are strictly negative, including between groups. This additional check matters because the sign within each group alone cannot control the sign after mixing. To compute sharp bounds, hold the first mean fixed. The objective becomes linear with two equality constraints (total mass and first mean). An extremum is attained on at most two groups. Enumerating every pair, checking the endpoints and the interior stationary point of the quadratic, gives the following outward-rounded enclosures in squared ticks.

| Reading under positive vacuum averaging | Symmetry | Lower | Upper |
|---|---|---:|---:|
| Published Euclidean paths | Relabelling | −0.00287950 | −0.00005411 |
| Published Euclidean paths | Relabelling and reversal | −0.00257987 | −0.00114678 |
| Lorentzian durations | Relabelling | −0.00291314 | +0.00062541 |
| Lorentzian durations | Relabelling and reversal | −0.00264444 | −0.00079138 |

The bounds are sharp before rounding over arbitrary mixtures of the indicated groups, including zero probabilities. Locality and the six transfer requirements could restrict the range further. The archived decimal inputs were processed as exact fractions. Precision of the underlying path construction is a separate issue. For positive weights with no symmetry restriction, the equal mixture of histories 0 and 171 already gives positive Euclidean covariance. The Lorentzian rows are statistics of the two proper durations under the same positive weights, not real-time quantum amplitudes.

**Native finite gap.** The Euclidean zero-source sign also controls the connected log at the actual electron gap. The derivatives of the tilted covariance with respect to u and v are negative third centered moments of types XXY and XYY. Each has absolute value below one because both archived length ranges are below one tick. Across the source square [0,ε]² the covariance changes by at most 2ε, far below the margin 0.00005. Integrating the mixed derivative over the square therefore gives a strictly negative connected logarithm throughout the relabelling-symmetric family for this preparation.

## Moving just one clock

Keep the second profile and start 2 unchanged. Move the first profile from tetrahedron 0 to tetrahedron 4 using the same ordered barycentric coordinates. Under the paper's baseline weights the Euclidean covariance changes from −0.001715216 to +0.00133795. Under relabelling and reversal the alternate Euclidean covariance lies between +0.00085195 and +0.00161185. These starts were explored after seeing the original result. Changing which tetrahedron carries a profile changes the relative physical preparation. A simultaneous relabelling of the entire setup would preserve it.

The original propagation routines reproduced the archived lengths and proper durations to 3.56 × 10⁻¹⁵ ticks. The test traced 3,840 distinct seeds using symmetry, evaluated all 25 start pairs and spot-checked direct transport on five slabs. It also randomized the assignments of the barycentric coordinates to corners independently. The sign depends on preparation. Neither sign identifies an attractive or repulsive static force. The trajectories are free normal rays with unobserved endpoints.

## What a seventh condition could look like

Use the same measure family and parameter s as MEASURE_AUDIT.md. The following choices preserve all six vacuum sums. No marked reading was used to solve for the weights.

| s | Original Euclidean covariance | Native connected log |
|---:|---:|---:|
| −0.1 | −0.001708373 | −2.99274 × 10⁻⁴⁸ |
| 0 | −0.001715216 | −3.00473 × 10⁻⁴⁸ |
| +0.1 | −0.001724816 | −3.02154 × 10⁻⁴⁸ |

Within the 1,800 histories with 22 simplices, either single Euclidean mean has nonzero derivative along the exact remaining direction. These derivatives are +0.00122272627 and +0.00159906226 ticks per unit s. The corresponding proper-duration derivatives are −0.00133509741 and −0.00180048765. The same six vacuum constraints plus any one of those independently supplied means therefore select a unique nearby solution in the seven-factor model. This follows by a one-dimensional inverse along the curve, with derivative evaluated using the saved decimals.

The missing target can now be stated narrowly. It is the first moment for one specified starting profile in a specified fixed-volume boundary family. Deriving it would require an interior geometric evolution or transport rule independent of the same slab weights. Feeding back the mean computed from those weights would assume the result. The finite uniqueness result cannot establish global uniqueness, the infinite-volume phase or the physical Newton coefficient.

## Reproduction

Run from this directory with the existing local dependencies. The scripts import the replication bundle without executing its drivers.

* [clock_bounds.py](clock_bounds.py) checks the symmetry partition and exact-on-input bounds.
* [clock_preparation.py](clock_preparation.py) reuses the intrinsic propagator, varies the starts and checks the archived lengths.
* [clock_independence.py](clock_independence.py) recomputes the local measure alternatives and their native source responses with 85-digit arithmetic for the small differences. Extra digits prevent cancellation and do not improve path accuracy.
* [ClockMixture.lean](ClockMixture.lean) and [verify_clock.py](verify_clock.py) cover the finite pair bound from supplied coefficient inequalities, the two-duration composition gap, and cancellation of a nonzero squared electron factor. Lean 4.35 checked these with propext, Classical.choice and Quot.sound. Geometry, numerical bounds, symmetries, preparation and physical interpretation are outside that proof.

The exact inputs are identified in [the saved logs](checks/clock_20261212_202704_565982). The main manuscript references are H.14–H.15 and the neutral mass-clock identity. See also the standalone CDT paper, chapter 05, and the replication files marked_clock.py, intrinsic_probe.py and joint_orbital_clock.py.
