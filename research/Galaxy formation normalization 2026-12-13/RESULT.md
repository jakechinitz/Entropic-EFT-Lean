# Does one microscopic coefficient fix galaxy acceleration and primordial abundance?

13 December 2026 · [Priority question 1](../Premise%20closure%20audit%202026-12-13/PRIORITIES.md) · [Lean proof](SourceCount.lean) · [Compiler output](checks/20261213_094958_900759/lean.txt) · [Finite calculation](source_count.py) · [Results](source_count.json)

**Result.** A universal formation budget equal to the largest amount supportable on every admissible weak-field shell gives an exact reciprocal relation, conditional on one counted unit per displaced nat and the response law's density normalization. The finite-field crossing used in §20 answers a different question. I found no derivation of one counted unit from the existing source states. The states admit distinct counting operations even when all their quantum overlaps and no-count probabilities are fixed. One attractive derivation by independent subdivision fails for the full coherent source family.

**Scope.** The algebra below tests independence of premises. No astronomical data were fitted, no simulation was run and no manuscript was changed. The new counting operations are diagnostic examples. They are not proposed microscopic completions of the four papers.

## 1. Extract the reciprocal relation without inserting ε twice

Let a = a₀/(cH) remain unknown. Let r be the committed mass per unit source mass before release, in the bare mass convention. Compare one source's own allocation only. Reassigned material in present galaxies cannot be counted against that source. Use H and a₀ at the same epoch, or the stipulated common scaling to translate epochs.

Appendix O.3 gives the number of effective ladders per displaced baryonic nat. With x² = gᵦ/a₀, n = 1/(exp x − 1), horizon temperature in energy units Θ = ℏH/(2π), and the paper's susceptibility matching,

    ladder density × Θ = gᵦ² n(1+n)/(4πG)
    displaced nat density = gᵦ c/(2Gℏ)
    d(x) = ladder density / displaced nat density
         = a C_E(x),    C_E(x) = [x/(2 sinh(x/2))]².

Here the density counts ladders in the paper's equivalent single-ladder convention. Two polarizations sharing the response require the corresponding density convention. The derivation uses the field normalization, thermal gap and susceptibility postulates. It does not require a = g/(4π²).

**A sharp alternative to the local crossing.** Suppose the same primordial mass ratio r is represented on every eligible shell by mean occupation r, as for co-distributed source and stock under the spherical field identification. Suppose the available allowance is b units per displaced nat, pooled for that source. The feasibility condition is

    r d(x) ≤ b   on every eligible shell.

This extends the shell dictionary to formation. It is an extra physical assumption. A shell reads the same enclosed mass at a new radius. Summing these readings as distinct parcels would double count. No cap on each individual Bose oscillator is imposed.

Since sinh(t) ≥ t for t ≥ 0 and sinh(t)/t → 1 at zero, C_E ≤ 1 with supremum 1 if arbitrarily weak positive fields are accessible. Therefore all shell constraints together are equivalent to r a ≤ b. If formation realizes the **largest feasible universal ratio**, then

    (a₀ / cH) (Ωc / Ωb)bare = b.

Lean checks this statement for any family with the given upper bound and supremum, including families where no individual shell reaches it. With b = 1 the product is exactly one. Inserting the selected a only afterward gives r = 5.320684854. An independent smaller formation limit or incomplete filling leaves an inequality. If only a fraction s is filled, the product is s b. Rescaling the density by an unfixed factor λ changes the saturated product to b/λ. Thus this route isolates the required normalization. It cannot select both factors on its own.

The distinction matters. The postulate that a specified cap fills rapidly does not establish that its size is the largest permitted by these shell constraints. The equilibrium Bose occupation fixes the density coefficient in this calculation. The pinned population has occupation r, which can differ from that equilibrium value. Applying the same density to the pinned phase requires a physical identification.

### Why the November answer differed by 0.246%

The November calculation locates one field where the equilibrium demand n(x) first equals the available count 1/d(x). The calculation above asks for one budget valid throughout a family of fields. For b = 1 and the paper's g, the two results are as follows.

| Constraint | Bare ratio | Excess over 1/a |
| --- | ---: | ---: |
| Local equilibrium crossing at x = 0.171836735 | 5.333790118 | 0.24631% |
| Uniform budget if the smallest allowed x were 0.05 | 5.321793422 | 0.02083% |
| Uniform budget if the smallest allowed x were 0.000047 | 5.320684855 | 1.84 × 10⁻⁸ % |
| Weak-field supremum | 5.320684854 | 0 |

These finite examples use C_E decreasing for x > 0, since the derivative of t cosh(t) − sinh(t) is t sinh(t) > 0. An upper bound on x alone does not prove access to x → 0. The tiny finite value illustrates sensitivity. It does not establish a physical shell family in the homogeneous early universe. The independent free-nucleon/helium conversion gives roughly 5.333 from the bare 5.32068. Its numerical proximity to 5.33379 is incidental. Present depleted stock is a third quantity.

[Full paper §§3.2, 15 and 20, C.5, N.8, O.3, O.15 and P.3](../../01%20Current%20Papers/Full/Entropic%20Scalar%20EFT.tex) · [Original crossing](../UV%20origin%20of%20carrier%20and%20thermal%20matching%202026-11-19/DENSITY_AND_ABUNDANCE_2026-11-19.txt) · [Early-universe estimate](../UV%20origin%20of%20carrier%20and%20thermal%20matching%202026-11-19/FRW_SLICE_AND_THE_CAP_2026-11-20.txt) · [Earlier radial counting test](../Grain%20independent%20audit%202026-11-19/GRAIN_STOCK_TRANSFER_2026-11-20.txt)

## 2. Does the microscopic source supply the unit b = 1?

For a single canonical exclusion i, P.3 gives vacuum |v⟩, allowed probability qᵢ, conditioned state |dᵢ⟩ and source cost Dᵢ = −ln qᵢ. The probability of projecting the defect back onto the vacuum is qᵢ. A counter that reads the orthogonal complement once has mean 1 − qᵢ, which is below Dᵢ. Across the seven face labels, the ratio is 0.92492–0.92892. A logarithmic distinguishability cost and the number of outcomes give different answers.

### A sufficient condition that would fix the unit

Consider the following hypothesis for a source of cost D > 0 and total mean count μ. For every positive integer n there are n equivalent parts, each of which has mean μ/n, no-count probability exp(−D/n), and expected counts beyond its first hit bounded by K(D/n)² with a single finite K. This last condition excludes a finite rate of multi-unit batches in an arbitrarily small part. Linearity of expectation suffices once these marginal conditions hold.

    1 − exp(−D/n) ≤ μ/n ≤ 1 − exp(−D/n) + K(D/n)²
    −D²/n ≤ μ − D ≤ K D²/n.

Hence μ = D. This argument recovers the natural logarithm's unit from a condition on small events. It does not require a Poisson law in advance. The first silent probability is suggested by P.3. The subdivision, its scale consistency and the small-batch bound are new conditions. With a single source and binary fragments, the computed aggregate count/cost ratios are 0.92670 at one fragment, 0.99233 at ten, and 0.999992 at 10,000. These are mathematical controls.

**Two distinct counts still have to be identified.** A P.3 nat measures the source's distinguishability. A gradient nat measures the displaced field on a given scale. For illustration, using the C.5 dictionary M = ℏ ΔS/(c L* ln 2), a compact source seen out to radius R in the point-source convention displaces 2π McR/ℏ = [2π R/(L* ln 2)] ΔS nats. An extended source instead uses the radial integral of enclosed mass. A physical map must carry the counted units with the same scale conversion, preserve their per-source ownership and make their mean density the actual formation allowance. A fluctuation mean alone gives no hard capacity. The C.8 Poisson model concerns geometric events in four-volume. It does not specify the counts of source commitments per cost increment.

### A common coherent split into identical halves fails

For a fixed face, define wᵢ = dᵢ/√qᵢ. Each microscopic configuration permits exactly six of the seven exclusions. Consequently

    ⟨v,wᵢ⟩ = 1,     Σᵢ qᵢ = 6,     Σᵢ qᵢ wᵢ = 6 v.

Suppose one isometry sends v to u ⊗ u and every wᵢ to zᵢ ⊗ zᵢ. Normalize the phase of each half relative to the vacuum so ⟨u,zᵢ⟩ = 1. Even for complex states, hᵢ = ⟨zⱼ,zᵢ⟩ is real, since its square is the strictly positive real overlap ⟨wⱼ,wᵢ⟩. Projecting the same linear identity onto u ⊗ zⱼ and zⱼ ⊗ zⱼ gives

    Σᵢ qᵢ hᵢ = 6,     Σᵢ qᵢ hᵢ² = 6.

Then Σᵢ qᵢ(hᵢ − 1)² = 0, yet hⱼ = 1/√qⱼ > 1. This contradiction is exact for any full-support face distribution. The numerical positive entrywise square root of the eight-state Gram matrix has smallest eigenvalue −0.00047031. The proof also excludes other real sign choices.

This rules out a common pure identical-product subdivision of the seven exclusions and their vacuum. It leaves type-conditioned, correlated, mixed and classical counting procedures open. Independent renewal ticks in H.8 provide new whole records. They do not split one existing record into lower-cost pieces.

## 3. A direct test of whether the source data determine the count

I used all 840 injective label assignments with the two orientations equally weighted. The vacuum uses η = 0.0298668443935. The calculated entropy is 7.41980002357 nats. I constructed all four faces × seven exclusions at once. The vacuum and those 28 vectors span 25 dimensions. The following alternatives each use one common map for every state.

Let P = I − |v⟩⟨v|. Choose a positive operator T with 0 ≤ T ≤ P. A counting isometry sends any state ψ to the direct sum

    (I−P)ψ ⊕ √(P−T)ψ ⊕ √T ψ

tagged by counts 0, 1 and 2. The effects sum to I. Every T preserves every input overlap globally and the entire binary measurement {I−P,P}. On defect i the mean count is pᵢ + ⟨dᵢ,Tdᵢ⟩, where pᵢ = 1−qᵢ. The silent probability stays qᵢ.

For a constructive simultaneous test set uᵢ = P dᵢ/√pᵢ and T = Σⱼ tⱼ |uⱼ⟩⟨uⱼ|. Solve the 28 equations Σⱼ |⟨uᵢ,uⱼ⟩|² tⱼ = b Dᵢ/pᵢ − 1. The rate b is deliberately varied to test uniqueness. The calculation found positive solutions with eigenvalues below one. The trivial T = 0 gives a control.

| Operation | Total mean / total source cost | Largest eigenvalue of T |
| --- | ---: | ---: |
| Single click | 0.92670 | 0 |
| Lower count | 0.98 | 0.06433 |
| One per nat | 1.00 | 0.08760 |
| Higher count | 1.05 | 0.14578 |

The three proportional solutions match their requested rates separately for every exclusion. The largest numerical residual across the isometry, overlap, normalization, silence and mean checks was below 5 × 10⁻¹⁵. The nonuniqueness of a simple family T = tP is also immediate analytically for 0 ≤ t ≤ 1. No fit to observed abundance was used.

**What is held fixed.** The source vectors, all input and joint output overlaps, binary probabilities and unit accounting are shared. A count k can use the first k of two distinct unit slots of a source with 2−k units left in its supply. This conserves a fixed total of two equal energy units in every branch and avoids assigning either slot twice. That check is an accounting identity. The nine equal O.15 marks could be tensored on a separate eligible input without selecting T.

**What varies.** The fine counting operation changes. I have not exhibited two realizations of an identical, completely specified formation interaction. The two-unit supply is a diagnostic ancilla. It does not derive a plasma coupling, threshold, persistent stock, or a hard cap from the actual Hamiltonian. If the original pure source state must itself survive unchanged on the original subsystem, an isometric product export would have to satisfy ⟨v,dᵢ⟩ = ⟨v,dᵢ⟩⟨e₀,eᵢ⟩. Nonzero overlap then forbids distinguishable exported states. The example preserves joint overlaps, with no claim of an undisturbed local output. The missing physical interaction is consequential.

## 4. Decision and audit trail

**Keep the microscopic normalization open.** The exact product follows under the stated weak-field, counting, conversion and maximality assumptions. The November work already obtained the deep-field count and distinguished it from the single crossing. The new tests make the extremal condition precise, identify an event law sufficient for the unit, exclude a common coherent realization of that law and demonstrate count freedom across the full exclusion family.

**Stop this route at the physical counting operation.** A genuinely different result would specify how the source couples to a stock-number observable during formation, including its dependence on the measurement scale. Test its probabilities for zero, one and multiple units against the source cost, and test whether the maximum available allocation is actually reached. The O.15 mark normalization alone cannot distinguish the examples. No further variation of artificial counters can choose the physical one.

- [SourceCount.lean](SourceCount.lean) checks the scalar count bounds, the two-moment contradiction, the unchanged-source overlap constraint, the sharp budget lemma and their conditional combination. The reduction from physical states and the shell interpretation are given here. The numerical operator constructions are checked by Python.
- [check_lean.py](check_lean.py) runs the pinned Lean 4.35 compiler with one thread. [The successful log](checks/20261213_094958_900759/lean.txt) includes the source hash and printed dependencies for all nine results.
- [source_count.py](source_count.py) recomputes the independent numerical checks with NumPy. Run `python -B source_count.py` for JSON on standard output. [Saved output](source_count.json).
- Prior controls include the [exclusive-slot obstruction](../Grain%20independent%20audit%202026-11-19/ACTION_RESULT.txt), [formation and exchange distinction](../Grain%20independent%20audit%202026-11-19/FORMATION_OR_EXCHANGE_2026-11-20.txt), and [pooled versus local ceiling](../UV%20origin%20of%20carrier%20and%20thermal%20matching%202026-11-19/EXCHANGE_EVENT_IN_NATIVE_UNITS_2026-11-20.txt).
