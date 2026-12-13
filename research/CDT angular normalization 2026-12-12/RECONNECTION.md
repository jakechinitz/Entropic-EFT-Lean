# Angular normalization from a four-port reconnection

Research follow-up, 12 December 2026. This argument uses the four-port state of Q.11a, the scalar semigroup of Q.11 and the channel trace of J.12. It needs no number-theory conjecture, large-volume limit, simulation output or measured Newton coefficient.

## Result and status

If an unobserved cut uses the same unmarked angular transfer as a physical hinge, the binary state fixes the angular rate by comparing **two normalized probabilities**. The common normalization of the state is immaterial. This gives the pointwise curvature weight, hence the zero-density condition of NOTE.md, under a local identification of the angular dynamics. The conclusion is conditional. The passive cut identity follows from the state. Its extension to the geometric transfer remains physical input.

This replaces a premise about cancellation across many curved simplices with a condition one can inspect on four modes. It retains a continuous angular semigroup, including a virtual full turn. A full turn need not be a star of allowed α = 7 simplices. The earlier two-family theorem has different assumptions and still applies without an angular semigroup.

## 1. What is fixed by the existing microscopic construction

Take the two matchings of four ports in graph_frame.py and place a retained graph label on each. In the indicated mode ordering they are

| Graph | Pairing | Cut C₀ = 01 versus 23 | Cut C₁ = 02 versus 13 |
|---|---|---:|---:|
| G₀ | (01)(23) | 0 | 2 |
| G₁ | (02)(13) | 2 | 0 |

The entries count crossing bonds. Each pair holds the normalized state (|10⟩+|01⟩)/√2 with fermionic ordering. Group the four occupation indices according to the chosen cut into a matrix M. The squared singular values for either matching are {1} when the two bonds are internal, and {1/4,1/4,1/4,1/4} when both cross. A consistent fermionic ordering is essential.

At fixed graph, Tr(M M†)=1 regardless of the grouping. Thus changing the cut with no measurement or source leaves the probability of the retained graph label unchanged. This is an identity for the diagonal graph probabilities. It requires neither orthogonality of the two untagged capacity vectors nor a claim that exporting a graph-dependent environment preserves off-diagonal coherence. The switch test compares two descriptions of **one** state before any physical evolution.

The Python calculation uses the actual Fock lift from graph_frame.py, with the original two occupied reference modes. It also checks the third pairing and cut. Maximum trace error across all nine cases was 4.45 × 10⁻¹⁶ or less.

## 2. The bridge to the angular dynamics

Let k(θ) be the positive continuous scalar per channel, multiplicative when angles add. Write z = Tr K(2π) = 2 k(2π). Keep z unknown. The extra identification is as follows.

* Closing a passive cut can be evaluated by one ordinary angular turn per crossing using the **same** transfer as a physical curvature wedge.
* All other weights in this experiment factor into a graph-only factor times a cut-only factor. In particular there is no independent weight for marking the crossing of graph G with cut C. No cut is a physical detector.

Under this identification the two rows of the graph-by-cut weight matrix, up to common column factors, are (a, a z²) and (b z², b) for any positive branch weights a,b. These include all graph-only factors. A single normalized reading per cut suffices. The passive identity becomes

    a/(a + b z²) = a z²/(a z² + b).

Multiplication gives ab(1−z⁴)=0. Positivity forces z=1. Equivalently the cross ratio W₀₁ W₁₀/(W₀₀ W₁₁) measures z⁴ and cancels arbitrary independent row and column normalizations. With just one populated graph, or just a fixed-area sector, this comparison is unavailable.

The exact conclusion is 2k(2π)=1. The existing November semigroup theorem now gives k(θ)=exp(−βθ) with β=ln 2/(2π)=0.1103178000763258. The new probability condition and the old unit-turn condition are equivalent **in this ansatz**. The advance is a microscopic interpretation of the condition and a way to expose its assumptions. The algebra alone does not remove the ansatz.

## 3. Consequences for the host

With N=N₀, P=N₄₁, Q=N₃₂, U=S₄₁, V=S₃₂, and all noncurvature terms set aside,

    log W = (6N + 4P + 6Q) ln 2 − 2πβ (UP + VQ)
          = ln 2 [6N + (4−U)P + (6−V)Q] = (ln 2) R.

Thus the earlier average condition follows for every sequence with R/(P+Q) → 0. The pointwise identity gives Δ = ln 2 (2+U−V) = 0.326138328034 and κ₀ = 6 ln 2 − 6Δ = 2.20205311516 with the manuscript angles. This argument supplies no value for the tuned volume coupling or additional matter weights. It gives no evidence about the phase of a sampled history.

For the illustrative branch probabilities 0.37 and 0.63 from graph_frame.py, the following is a sensitivity exercise. The central row reproduces the state preparation. The other rows show the effect of deliberately altering the angular rule in the cut calculation.

| β relative to the selected value | P(G₀) with C₀ | P(G₀) with C₁ | Absolute difference |
|---:|---:|---:|---:|
| 0.90 | 0.338307 | 0.402854 | 0.064547 |
| 1.00 | 0.370000 | 0.370000 | 0 |
| 1.10 | 0.402854 | 0.338307 | 0.064547 |

There is no experimental error bar here. The Fock trace contains no free angular rate. The inference of β uses the bridge in section 2.

## 4. What could defeat the inference?

**A countermodel with ordinary sewing.** Pick any positive β′. Keep every prepared state, graph gate, renewal map and binary trace. Use K′(θ)=exp(−β′θ) I₂ on geometric wedges. Then K′(2π)/Tr K′(2π)=I₂/2. All normalized replica traces are 2^(1−n). With the ordinary cut metric ρ=I₂/2 and B′(θ)=√2 K′(θ), the sewing relation Tr[ρ B′(θ)B′(φ)]=Tr K′(θ+φ) holds identically. Geometry-independent isometries and normalized state data therefore leave the scalar free. This alternative violates the unnormalized full-turn postulate and flat-subdivision principle away from the selected value. It is a counterexample only to derivation from the weaker premises.

**A correction per seam.** With the same nonzero K and fixed metric, inserting a scalar c at every extra split changes K(θ+φ) to c K(θ+φ). Subdivision forces c=1. A consistent change of basis and its inverse cancels and cannot change a closed contraction.

**A correction once per physical loop.** A factor c per binary channel on every closed physical hinge contributes (6N+4P+6Q) ln c. This shifts the vertex coefficient by 6 ln c. Keeping the stipulated binary count and excluding an independent vertex counterterm forces c=1.

**A correction confined to the reference cut.** If geometric transport uses β′ and a bookkeeping cut multiplies each crossing by 1/z, the passive graph probabilities agree for every β′. Such an adjustment may be divided into factors 1/√z on the two sides. This does not affect the physical hinge count. Normalizing separately in each graph sector achieves the same cancellation. The adjustment is a joint function of graph and cut, outside the factorization in section 2. The independent countermodel can also be expressed as separate reference and geometric transfers.

Hence even a correct, isometric implementation of the four-port state cannot, by itself, prove the common unmarked angular dynamics. Q.11b and corner_model.py already insert the selected rate in the geometric scalar. Reusing that input would make a numerical confirmation circular. A genuinely independent microscopic closure would construct the geometric corner evolution before choosing β, then identify its open tensor with the reshaped bond in a common boundary metric. For one bond the reshaped coefficient matrix has both singular values 1/√2. If it is the physical half-turn up to unitary frame choices with no independent scalar, its positive square fixes the full turn. This is the specific remaining identification.

## Reproduction and scope

Run in this folder with the workspace layout intact.

* python -B switch_check.py rebuilds the state matrices, tests the passive identity and the shifted and compensated controls. It imports only the existing frame routine from 02 Research/Matter sector/chain_clock_2026-10-13/unified_micro_model/graph_frame.py.
* python -B sewing_check.py checks the arbitrary-rate counterexample and vertex shift symbolically.
* python -B check.py reproduces the earlier geometry and count checks.
* python -B run_lean.py uses the local Lean 4.35 toolchain and pinned mathlib. It inlines the original November AngularRule.lean into a fresh verification directory to avoid duplicating or shadowing the installed Entropic package. The source file matches the repository's Git blob ac0685361aa6ddba079a8be83b965995aecf9b92. Reconnection.lean gives the scalar equivalence, the inference using the existing semigroup theorem, the compensating factor and the bulk algebra. The matching counts, Fock calculations, geometric interpretation and physical assumptions are outside that formalization.

Lean 4.35.0 verified all four statements using only propext, Classical.choice and Quot.sound. The verification log is [Combined.txt](checks/20261212_134152_147637/Combined.txt). The earlier run in checks/20261212_134107_976197 stopped at a module search path error before elaboration.

Local manuscript references are the full paper Q.11, Q.11a, Q.11b and J.12 and Microstructure CDT chapters 02 and 04. This is a research addendum, separate from the publication set and any registered simulations.
