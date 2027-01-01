# Graviton foundations on the regular lattice

**What changed and what did not.** The table of simplex derivatives used in the
[propagation calculation](REGGE_PROPAGATION.md) is no longer an outside input. It now follows from the Regge action of one
flat simplex. The Regge action itself, the regular lattice, the choice of time direction and the free bosonic quantization
remain inputs. The six difference clocks come from the symmetry of this lattice under exchanging two axes. The sampled
webs are irregular and carry their own layering, so these clocks do not apply to them directly.

The checked results separate three constructions. A real Regge action supplies the quadratic kernel. A reflection of the triangulation supplies a possible time slice. A choice of free bosonic quantization supplies the state space. The proofs match their continuum quadratic coefficients. Deriving the free model as a limit of the full marked microscopic ensemble remains open.

The names below are relative to `Entropic.Foundations`. See also [the propagation calculation](REGGE_PROPAGATION.md) for sign, normalization, gauge quotient and analytic continuation.

## From the simplex action to the gauge modes

* `Kuhn.Shape` states the symmetry, border, determinant and normal-minor conditions on the bordered squared-distance matrix. `Kuhn.complementary` and `Kuhn.area_normal` relate the determinant of a complementary face to the Heron area and the inverse-matrix normals. `Regge.schlafli` cancels the area-weighted angle derivatives. `Kuhn.simplex_variation` differentiates a simplex contribution along any allowed length-squared direction.
* `ComplexAction.variation` differentiates a finite sum of hinge areas times deficits. The incidence map identifies local triangles with shared hinges. The inputs include differentiable shared areas agreeing with each incident simplex near the deformation point. The angle budget is fixed. The result is the sum of area derivatives times the original deficits. It permits interior and boundary budgets and makes no mesh-refinement assertion.
* At the flat Kuhn cell, each local angle is subtracted from its own reference value. `Kuhn.action_hessian` proves that 48 times each mixed derivative of this action equals the stored integer, for all ten by ten edge pairs. The rational checks use the Lean kernel. No Python evaluation enters the proof. `Kuhn.assembled` identifies the assembled derivative symbol with the existing reduced symbol. `geometric_equation` gives the continued metric equation under the [specified continuation](REGGE_PROPAGATION.md).
* `Ward.bloch_gauge` acts before eliminating the body diagonals. For every Fourier momentum q and displacement amplitude a, the full fifteen-edge Hessian kills the field with entries 2(v·a)(exp(iq·v)−1). The integer certificate sums coefficients separately at each relative displacement. This is a null-vector identity. It leaves room for additional degeneracies at exceptional lattice momenta.

## What lattice reflection permits

The regular cell admits cyclic relabeling of the axes. `Clock.no_cell_axis` rules out an equivariant single coordinate choice from this cell and relabeling-invariant auxiliary data. `Clock.no_invariant_line` applies separately to the continuum Euclidean norm with independent sign flips and cycles. Neither proof constrains data that break those symmetries.

Consider the plus tensor with h₁₁ = 1 and h₂₂ = −1 at q± = (±2π/3,0,0,2π/3). The table gives exact quadratic contractions in the raw Euclidean convention, before multiplication by −4. Put u = sinc(π/3).

| Test | q+ | q− | Proof |
|---|---:|---:|---|
| Midpoint metric block before body elimination | −4 | −4 | `FiniteCell.same_before_reduction` |
| Reduced midpoint contraction | −3 | −15/4 | `FiniteCell.forward`, `backward` |
| Reduced straight-edge averages | −3 | −3 − 3(u−1/2)² | `FiniteCell.finite_averages`, `averaged_asymmetry` |

The leading rescaled differences vanish along these rays by `FiniteCell.parity_restored` and `averaged_ir`. This test concerns a particular projection of the quadratic kernel. It does not determine positivity of the full inverse or establish a negative-norm state.

For the next test, restrict to nonzero **integer linear** clocks. Require a step of at most one layer on every lattice edge and an orthogonal reflection preserving the unoriented edge catalogue. `Slicing.classification` gives exactly xᵢ−xⱼ for i ≠ j. There are six choices up to sign. `Slicing.reflected_simplex` and `no_crossing` verify the path simplices, including translations. No simplex has vertices strictly on opposite sides of the zero slice.

For x₀−x₁, reflection exchanges the two coordinates. `Exchange.exact_reflection` proves covariance of all entries of the reduced symbol under the corresponding tensor permutation at every momentum. `Exchange.adapted` uses (q₀−q₁)/√2 as time momentum. The continued norm is ∑ᵢ qᵢ² − (q₀−q₁)². The choice of a representative clock, kinetic sign and continuation remains explicit.

`Exchange.difference_equation` evaluates the actual straight-edge action in the original lattice axes, pulling back both the sampled momentum and both indices of the metric. The limit follows from `Exchange.covariant` for the leading Euclidean form. Stationarity for all test tensors is equivalent to the linearized Einstein equation in the adapted frame. The existing gauge count then gives two physical modes on the nonzero null cone and zero off it. This calculation does not assume invariance of the finite cell under a 45-degree rotation.

## Reflection positivity and what the marks fix

`Slicing.paired_positive` works with finite paired regions, arbitrary complex local amplitudes, reflected conjugate weights and a finite sum over shared boundary fields. The proof evaluates the glued edge data on both halves and factors the quadratic form into absolute squares. `Slicing.marked_regge` specializes the amplitudes to exponentials of the angle-subtracted simplex action with a factorized 21-component boundary metric. Admissibility restrictions can be placed in the local amplitudes. Positivity here concerns site reflection. A physical one-step transfer on the full sum over histories requires additional information.

For 8η < 49 the factor ζ = 9 exp(−g)(√(1−8η/49))²¹ is positive. `Transfer.marked_criterion` proves equivalence of positivity before and after the factorized lift for arbitrary finite tests. `Transfer.undecided_by_marks` exhibits two completions with the same diagonal data and different positivity. The mixed amplitudes of any independent geometric gluing tensor matter. `Transfer.trace_formula` sums nine identical scalar contributions. `residue_iff` compares the punctured-limit conditions for the simple-pole residue under this constant scaling. `host_independence` covers finite product weights with nonzero partition sums. These results do not establish factorization for coupled weights.

## What is quantized

Choose distinct positive-energy nonzero null momenta indexed by a discrete type K. The two helicity labels give modes K × Bool. The Fock Hilbert space is ℓ² on finitely supported occupation numbers with no occupation cutoff. Creation and annihilation act on finite linear combinations. The canonical commutators and adjoint identities hold there. Occupation energy is additive and nonnegative. The time group is onto, isometric and strongly continuous on the Hilbert space, with its derivative computed on the core. `Bose.intertwines` relates rotations of the two tensor amplitudes to one-particle phases exp(±2iθ).

For a fixed nonzero TT amplitude with squared norm Z and energy E, `geometric_vacuum` identifies the limit of the reciprocal of its normalized restricted coefficient with the Fourier transform of the vacuum two-point function exp(−E|τ|)/(2EZ). This takes the reciprocal after projection onto one polarization. It leaves the finite-spacing matrix inverse and continuum momentum measure open.

`Bose.wick_recursion` reduces time-ordered moments to two-point contractions. `Bose.reflection_moment` identifies the reflected kernel with an inner product. For Z > 0, polynomials at a single negative time already generate the finite occupation core by `Bose.cyclic`. The reflected null space is exactly the kernel of this map. `Bose.polynomial_quotient`, `polynomial_inner` and `complete_domain` identify its quotient and dense embedding. This reconstructs the chosen free correlations. The microscopic measure has yet to supply those correlations or the canonical quantization.

## Verification

With the pinned toolchain and Mathlib cache, run

```sh
lake build Entropic.Foundations
lake env lean -DwarningAsError=true scripts/FoundationsAudit.lean
lake env lean -DwarningAsError=true scripts/FoundationsReplay.lean
python tools/scan_sources.py
```

The [local verification log](../verification/foundations_2027-01-01.log) records the scope of the checks. The [claim ledger](LEDGER.md) distinguishes the regular branch from the separate centrally subdivided symbol in C08-59.
