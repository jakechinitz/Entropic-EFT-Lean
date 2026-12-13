# Does bounded entanglement force finite angular sewing?

13 December 2026 · [Lean proof](CapacityFilter.lean) · [Lean log](checks/capacity_20261213_091135_910010/lean.txt) · [Numerical example](capacity_filter.py) · [Run log](checks/capacity_filter_20261213_091236_045445.txt)

## Finding

The [angular sewing result](ANGULAR_SEWING.md) can be obtained without assuming a finite-dimensional angular interface. A sufficient physical input is a bound on the entanglement of **each conditional output** of a coherent, fixed-cut experiment, including rare outcomes of local filters. The algebra works for any finite bound.

The paper supplies a bound on local entanglement, a finite capacity alphabet, and quantum instruments for retained systems. I could not derive the required coherent angular experiment from these statements. In particular, evaluating a positive Euclidean weight separately for each geometry does not prepare a quantum superposition of those weights. The distinction can be tested using two preparations with the same diagonal readings.

This narrows one possible derivation of the complete hinge law. It does not fix an independent weight on entire slices or select the full gravitational measure.

## Sufficient conditions and proof

Fix the cut and its area. Let F(t) = W(t)/W₀(t) − 1, where W₀ is the reference exponential. Assume F vanishes throughout an open interval about a positive angle. This covers the specific [curvature correction](VERTEX_PROBE.md) that doubled the matched ratio. A value and finitely many derivatives at flat space would be weaker.

The following conditions concern one use of the same physical interface, with no initial entanglement between the two control registers.

1. For any finite positive angle grid required below, the two sides can coherently control their half angles. The resulting pure branch has coefficient matrix W(sᵢ+tⱼ), up to nonzero row and column factors. No discarded register retains the labels. Local diagonal filters can remove the reference exponential and any such factors up to a common nonzero scale.
2. Each side can apply finite local contractions and condition on their joint success. The entanglement bound across this same partition applies to every branch with nonzero probability, independent of how many local control settings are used. External control registers must count toward the bound if they receive entanglement through the cut.
3. The permitted grids include arbitrarily fine steps connecting the flat interval to the target angles. The fixed-length α = 7 examples alone do not supply that interpolation.

Choose an integer d with log₂ d larger than the putative bound in bits. The [grid construction](AngularSewing.lean) gives a (d+1)-square matrix M of samples of F. If F departs from zero, there is a grid with det M ≠ 0. This follows by contraposition of the propagation theorem. The sum of the two positive half angles at each entry is the sample point. One can take the two halves to be half the corresponding diagonal angles.

After removing the reference, the coefficient matrix is J+M, where J has every entry equal to one. Let L subtract the last row from each preceding row. Let B consist of the first d columns of the identity of size d+1. Then

    L J = 0,      L B = I,
    L (J+M) (M⁻¹ B) = I.

Use L on the left and the transpose of M⁻¹ B on the right. Divide each map by a finite positive upper bound on its operator norm. It is then a physical contraction with a complementary failure outcome. The common scale affects the probability of success but leaves the normalized successful state unchanged. The identity coefficient matrix normalizes to d equal Schmidt coefficients 1/√d. Its entanglement is log₂ d bits, contradicting the branch bound. Hence F vanishes at every accessible positive target. This reasoning requires no minimum success probability and makes no claim about resource efficiency.

**Formal status.** Lean 4.35 verifies cancellation, extraction and propagation from the condition that an unnormalized identity branch of one fixed size is impossible. The two physical identifications, preparation and a uniform branch bound, are inputs. The conversion from contractions to physical filters, the entropy interpretation and the analytic estimate below are outside Lean. The log lists only propext, Classical.choice and Quot.sound.

## A finite check with the previous 128:1 correction

Use the same six-simplex fan and fixed central triangle. Take 17 offsets xᵢ spaced by 0.025 radians about zero on the left and their negatives on the right. All 289 pairs have the same seam distances. The correction is one on the diagonal and √2 elsewhere. Its residual amplitude matrix including the constant reference is

    W = √2 J + (1−√2) I.

Treat W as a pure coefficient matrix after normalization. The single local projection P = I − J/17 removes the uniform component. The surviving matrix (1−√2)P has 16 equal nonzero singular values. The script checks both outcomes of this instrument and verifies that forgetting the result preserves the remote marginal.

| Reading | Value |
|---|---:|
| Entanglement before projection | 0.064172 bits |
| Success probability | 0.489334% |
| Conditional entanglement on success | 4 bits |
| Entanglement averaged over outcomes | 0.019573 bits |
| Separate two-filter algebra check | 4 bits on success |

No average entanglement increase occurs. Four bits here illustrates the distinction. The entire geometric cut has no established three-bit ceiling just because one mixed hinge carries three binary rails.

For comparison replace the pure preparation by a diagonal mixture with the same probabilities |Wᵢⱼ|²/‖W‖²_F. This preparation is separable. It remains separable on either branch of the local projection. The same projection succeeds with probability 16/17. Thus the fixed-setting readings alone leave the coherent response undetermined. These are mathematical preparations, with no reported observation of a gravitational state.

## Why a bound before filtering is insufficient

There is a stronger control than the single 17-setting example. For the specific smooth correction W(x) = exp[(ln 2/2) φ(x)], x the deviation from a flat turn, the entanglement before filtering is below 2.457 bits for **every finite selection of offsets with product input amplitudes**, despite unbounded matrix rank. This bound concerns one use with diagonal control amplitudes. It is not a bound for arbitrary input protocols.

Write c = √2, k = W−c. This smooth function has support of length at most 0.04. The smooth step used in the code has derivative at most 4 in its unit coordinate. Indeed each bump derivative is at most 4/e² and the sum of the two bumps is at least 1/e² throughout the transition. Thus

    ‖k‖₂ ≤ √0.04 (c−1),
    ‖k′‖∞ ≤ c (ln 2/2) 4/0.015,
    ‖k′‖₁ = 2(c−1),     ‖k′‖₂ ≤ √(‖k′‖∞ ‖k′‖₁).

With Fourier transform ∫ k(x) exp(−iωx) dx, Cauchy–Schwarz with weight a²+ω² and Parseval give

    ‖k̂‖₁/(2π) ≤ √[(a²‖k‖₂²+‖k′‖₂²)/(2a)].

Minimizing over a > 0 gives √(‖k‖₂ ‖k′‖₂). For unit product inputs u,v the weighted sampled matrix uᵢ W(sᵢ+tⱼ) vⱼ is an integral of rank-one phase matrices with unit trace norm plus a rank-one constant term. Its trace norm is at most c + √(‖k‖₂ ‖k′‖₂) ≤ 2.342668, and its Frobenius norm is at least one since W ≥ 1. After normalization the sum of Schmidt coefficients is at most 2.342668. Jensen's inequality bounds the entropy by twice the base-two log of this sum. The numerical script checks the constants. The arbitrarily large rank follows from the previous triangular-minor argument.

## Assessment against the main paper

* [Foundational commitments](../../01%20Current%20Papers/Full/Entropic%20Scalar%20EFT.tex#L224) bound local entanglement. [Section 23](../../01%20Current%20Papers/Full/Entropic%20Scalar%20EFT.tex#L2358) separates geometric and capacity factors. The size of the second factor alone does not bound the output dimension of all geometric control experiments.
* [H.11](../../01%20Current%20Papers/Full/Entropic%20Scalar%20EFT.tex#L9867) supplies the local instrument machinery once the relevant states are retained. [Q.11](../../01%20Current%20Papers/Full/Entropic%20Scalar%20EFT.tex#L19712) explicitly leaves coherence across different geometric event records open. A family of external settings is insufficient to invoke the extraction theorem.
* [Section 22](../../01%20Current%20Papers/Full/Entropic%20Scalar%20EFT.tex#L2270) assigns Born weights to decoherent records. [Q.11b](../../01%20Current%20Papers/Full/Entropic%20Scalar%20EFT.tex#L20062) selects a Euclidean geometric sum. An identification between the complete angular response and a coherent control amplitude needs a construction. No probabilities were obtained by squaring the published CDT weight in the physics model.
* [H.10](../../01%20Current%20Papers/Full/Entropic%20Scalar%20EFT.tex#L8800) leaves the geometric operator undetermined by the closed capacity invariants. An independent slice weight can survive even if the hinge theorem applies. A comparison sensitive to a relative vertex term still requires information beyond the two original slice types.

**Stopping point.** The useful target is a physical preparation or gluing map giving the off-diagonal control amplitudes and a bound on the entanglement reachable through the fixed cut. A proof that assumes this map by declaring the full weight to be the existing angular tensor would be circular.

Run `python -B capacity_filter.py` and `python -B verify_capacity.py`. The verifier combines the earlier angular proof and the new filter proof in a fresh checks folder.
