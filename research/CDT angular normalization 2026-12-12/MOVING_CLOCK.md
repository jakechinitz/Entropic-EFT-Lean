# What changes when the clock moves?

12 December 2026. Follow-up to [the one-cell check](CANONICAL_CLOCK.md). Both tests use the original reference scale m₄ = 2.35. No phase runs or astronomical observations enter.

**Decision.** Stop trying to select geometric weights by changing prescribed routes through the three-cell lapse fixture. It cannot reproduce the marked response in the tested trial state. On the actual causal slabs, canonical momentum transport reproduces the two clock readings per geometry. This establishes a useful common observable for fixed geometries. It leaves the probabilities assigned to those geometries undetermined.

## 1. Move the source in the existing interacting model

[Calculation](moving_cells.py) · [Passing log](checks/moving_cells_20261212_205147_983431.txt) · [Original interacting code](../Matter%20sector/chain_clock_2026-10-13/unified_micro_model/interacting_clock_source.py)

The existing code computes static susceptibilities. Here we reconstructed the same interacting ground state on 64³ = 262,144 states at both archived switch widths, verified the static matrix and integrated the finite-time response for a moving insertion. The three-site regulator has one binary switch per area and a supplied lapse assignment. Its local regulator differs from the earlier 729-state cell, so a change of response cannot be attributed solely to spatial coupling.

Take the original trial ground state g at both boundaries. With A = H − E₀, let bᵢ = (Nᵢ − ⟨Nᵢ⟩)g. For a predetermined clock sampling site i at time t, the mixed log derivative is the double time integral of

    Kᵢⱼ(|t−u|) = ⟨bᵢ, exp(−|t−u| A) bⱼ⟩.

This is the Euclidean time-ordered derivative for a linear lapse insertion. For weights at each time that are nonnegative and sum to one, average the kernel over both site indices. Translation symmetry makes the mean independent of the route. At each time difference K is a Gram matrix with equal diagonal elements. Cauchy–Schwarz therefore bounds the response from above by staying at one site for the entire interval. The conclusion includes any source-independent probability mixture of such routes since the means agree. It excludes a dynamical matter state coupled to the fluctuating metric.

| First-line second log derivative in squared ticks | Step 0.02 | Step 0.04 |
|---|---:|---:|
| Fixed site, T = 6.97423 | 0.00408036 | 0.00407775 |
| One circuit in three equal blocks | 0.00403646 | 0.00403510 |
| Equally spread over three sites | 0.00136012 | 0.00135925 |
| Fixed site, volume interval T = 8.08548 | 0.00473401 | 0.00473088 |
| Minimum first-line variance across label-symmetric slab weights | 0.00510326 | 0.00510326 |

At T = 6.97423 the mean lies between 4.7727 and 4.8031 ticks across the two regulators. Even a diagonal insertion choosing the largest instantaneous lapse for every count configuration gives at most 6.07355 ticks. That last mean argument depends on T and does not exclude the longer interval. The reference and volume intervals are illustrative synchronizations. No boundary map equates a three-site ring to an S³ slab.

For reproduction use the reduced inverse R of A, χᵢⱼ = 2⟨bᵢ,Rbⱼ⟩, Bᵢⱼ = ⟨Rbᵢ,Rbⱼ⟩. A time block of length u contributes uχ − 2B plus the exponential remainder. Two adjacent blocks contribute B per ordered pair up to that remainder. Other block pairs are exponentially suppressed. With three equal blocks the omitted contribution is below 10⁻²⁴ squared ticks using the checked gap and lapse range. This bounds the truncation alone.

### Why varying the speed also fails the two-line test

A second bound avoids choosing either reference interval. Let Δ be the product gap, w the norm of the centered interaction, G = Δ − 2w > 0 and η = w/(Δ−w), all energies in inverse ticks. Projecting the perturbed ground equation onto the excited product space bounds the distance between the two ground projectors by η. Choose common phase so the vector distance is at most √2 η. For b equal to half the lapse range the corresponding centered source vectors have norm ≤ b and differ by at most b(1+√2)η, by applying the excited projectors to midpoint-centered lapses.

Lift the zero eigenvalue of each shifted generator to G by adding G times its own ground projector. These lifts leave the centered correlation functions unchanged and the lifted generators differ by at most 2w + Gη. The exponential difference at separation r is bounded by r exp(−Gr)(2w + Gη) by integrating the product of the two semigroups. The product model has zero cross-site kernel and nonnegative same-site kernel. Integration therefore bounds the interacting mixed response from below by

    −(2 T b²/G) [2(1+√2)η + 2w/G + η].

For T ≤ 10 ticks the response is at least −0.00000180 in either regulator. The original two marked Euclidean paths have covariance at most −0.00005411 under any nonnegative, simultaneous-relabelling-invariant vacuum weights on the archived family, using the [earlier orbit bounds](CLOCK_INDEPENDENCE.md). This excludes even an external route and common time interval chosen to repair the first mean. The comparison holds the source normalization fixed. It does not constrain general state-dependent transport or different physical vacua.

## 2. Transport momentum through the original simplices

[Canonical ray calculation](facet_clock.py) · [Passing log](checks/facet_clock_20261212_205216_460676.txt) · [Main paper H.14–H.15](../../01%20Current%20Papers/Full/Entropic%20Scalar%20EFT.tex#L10227)

We used the existing combinatorial slab enumerator and the original two barycentric seeds. The new solver propagates covectors and solves a scalar mass-shell equation at each crossing. It never calls the original tangent-vector transporter. The file containing the clock readings and weights is opened only after completing the new rays.

In units of the spatial edge, a simplex with r lower and k = 5−r upper vertices has normal vector n with entries −1/r and +1/k on the two groups. Put ρ = (r−1)/(2r) + (k−1)/(2k), L² = 7+ρ and E² = 7−ρ. These follow from subtracting the squared radii of the two regular faces from the squared Euclidean cross edge and continuing the time signature. The inverse spatial form S is twice the blockwise projector removing the two group means. Barycentric deviations inside a regular unit-edge face have squared length one half their Euclidean component norm squared.

With canonical momentum z per unit mass, retain the shared face covector up to a constant. Solve zᵀ(S−nnᵀ/L²)z = −1 for the one new component using the inward root. Check the future branch nᵀz = −Lγ where γ = √(1+zᵀSz). Initial spatial momentum vanishes. The local Hamiltonian is L√(m²+pᵀSp) in normal coordinates. Its derivatives give spatial velocity v = LSz/γ and proper-time rate L/γ. The barycentric velocity is n+v. On that same curve the Euclidean length rate is √(E²+vᵀv/2). The squares of the two rates sum to 14. We did not solve a second geodesic in Euclidean signature.

All 3,840 rays across 1,920 slabs matched the archived segment counts, totalling 26,796 segments. Maximum absolute differences were 4.36 × 10⁻¹⁴ ticks for Lorentzian time and 3.56 × 10⁻¹⁴ ticks for Euclidean length. This is an independent implementation of equivalent classical dynamics with common inputs. It does not establish a quantum continuum limit or derive the slab weights.

For the first Euclidean line in the 1,800 equal-weight 22-simplex cases, keep the path and face crossing times fixed and remove the spatial speed from the clock integrand as a diagnostic.

| Reading | Mean | Variance | Covariance with corresponding second line |
|---|---:|---:|---:|
| Normal rate alone | 6.577814 | 0.00016809 | −0.00008389 |
| Motion increment alone | 0.147964 | 0.00756707 | −0.00088488 |
| Complete ray | 6.725778 | 0.00726078 | −0.00167552 |

Variance includes a cross term of −0.00047437. The placement decomposition in the previous note and this decomposition overlap. Moving the start changes the momentum acquired during face crossings.

**Changing time units cannot restore the missing variation.** Even with arbitrary routes, the normal Euclidean rate integrated over one slab lies in [l,h] = [6.505343, 6.610105] ticks up to displayed rounding. For any positive random variable X in this interval, E[(X−l)(h−X)] ≥ 0 implies sd(X)/E[X] ≤ (h−l)/(2√(lh)) = 0.007988. For the first full ray every relabelling-symmetric mixture has sd/E at least 0.010573, using the smallest within-orbit variance and largest orbit mean. A common multiplier leaves these ratios unchanged. All 1,920 first lines and 1,640 second lines exceed the unscaled normal ceiling. The stronger claim for every second line fails.

## Implication for normalization

For each specified history h the calculation supplies X(h) and Y(h). Reweighting the same histories still changes the derivatives of log Σₕ w(h) exp[−sX(h)−tY(h)]. The [measure ambiguity](MEASURE_AUDIT.md) therefore survives. A genuinely new test would need an independently specified transition amplitude or a source-dependent boundary reduction that predicts relative weights for histories sharing both endpoints and simplex counts. No further lapse fits or route scans are indicated.

The two scripts run with Python, NumPy and SciPy from this directory using the original workspace sources. Earlier diagnostic failures are preserved. One tested the normal ceiling against both preparations before separating them. Another incorrectly applied a lower bound to the absolute cross response, even though positive overlap across adjacent blocks is allowed. Both passing logs above use the stated one-sided tests.
