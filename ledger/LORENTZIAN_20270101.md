# Lorentzian gravity proofs, 1 January 2027

The [entry point](../Entropic/Lorentzian.lean) is part of `Entropic`. It uses the existing Lean 4.35.0 toolchain and the project's pinned Mathlib. The [verification log](../verification/lorentzian_2027-01-01.log) covers this entry point and its six source modules.

## Three previously unformalized mathematical statements

| Claim | Lean result | Scope |
|---|---|---|
| C09-63 | [Symbol](../Entropic/Lorentzian/Symbol.lean) · `metric_count`, `metric_off_shell`, `physical_dimension` | For every nonzero real four-momentum the kernel dimension is four off the null cone and six on it. The quotient by the four gauge directions has dimension zero and two respectively. |
| C11-46 | [Geometry](../Entropic/Lorentzian/Geometry.lean) · `FixedLambda.conserved` and [Conservation](../Entropic/Lorentzian/Conservation.lean) · `EFT.matter_conservation` | Covariant conservation follows from the sourced Einstein equation for differentiable stress, constant Λ and a nonzero constant coupling on a smooth connected Lorentzian chart. |
| C12-30, linear part | [Ward](../Entropic/Lorentzian/Ward.lean) · `differential_ward`, `fourier_response` and [Symbol](../Entropic/Lorentzian/Symbol.lean) · `metric_ward` | The response of a C³ trace-reversed field on flat spacetime has zero divergence. Substituting the momentum for each derivative with the Fourier sign yields the same symbol used in C09-63. |

C09-62 supplies the continuum operator. Its emergence from the lattice remains a separate question. At zero momentum the symbol vanishes and the gauge map loses rank. The count explicitly excludes this point. The operator uses the real conventions of the manuscript, with signature (−,+,+,+). Trace reversal is a linear involution. `metricGauge_apply` gives the original perturbation as pᵢaⱼ + pⱼaᵢ. The nonlinear covariance condition on the carrier maps in [C12-30](extraction/C12.md) remains open.

## Additional consequences

* **C13-03.** `EFT.unimodular` uses the trace-free equation and conservation to derive a constant Λ on the entire connected chart and the full Einstein equation. The proof allows a nonzero trace. The fixed-measure variational restriction remains a premise.
* **C13-11 and Appendix O.3.** `EFT.capacity_exchange` uses G + (Λ + κV)I = κ(M+C) in mixed components. Separate conservation of M implies ∇ᵢCⁱⱼ = ∂ⱼV. This checks the exchange sign and cancels the constant coupling. Choosing the potential, deriving the clock action and allocating the drain remain independent steps.
* **C03-07 and C06-11.** [Static](../Entropic/Lorentzian/Static.lean) derives the radial equation and a constant lapse offset from the vacuum equation in the given static areal-radius curvature form. `schwarzschild` proves uniqueness of the mass and offset for a given exterior on a nonempty connected interval. The geometrical mass is GM/c². A proof from general spherical symmetry, the derivation of the curvature ansatz and a global exterior construction remain outside this reduction.
* **Tidal data.** [Tidal](../Entropic/Lorentzian/Tidal.lean) reconstructs the algebraic curvature from Ricci and ten scalar readings. `TidalSample.single` gives injectivity for five rest readings and five transverse readings at a common nonzero rapidity, with Ricci fixed. `TidalSample.patch` applies the rest and slope decoder to chart curvature. No microscopic detector, temporal sampling guarantee or bound on an accumulated tidal impulse is assumed to follow.

## Reproduction

From the repository root with the pinned toolchain and Mathlib cache available, run

```sh
lake build Entropic.Lorentzian
lake env lean -DwarningAsError=true scripts/LorentzianAudit.lean
python tools/scan_sources.py
```

The focused audit collects axioms transitively with the same allowlist as the library audit and reads Lorentzian names from the ledger. The library-wide check remains `bash verify.sh`.

## Provenance

The adapted material comes from [Emad Mostaque, physics, b073039](https://github.com/emad-ii/physics/tree/b073039c750e2f1dab7c817eacd229f091495a7a), under the [MIT license](../third_party/emad-physics/LICENSE). The code lives under `Entropic.Lorentzian`. No dependency on the upstream solution, inference system or physical selection rules is required.

* Geometry adapts the frame and curvature definitions in `Physics/Cartan/Curvature`, `Physics/Frame/Planes` and the geometry modules, and sections of `Derivations/{TraceResponse,PatchConnection,ConnectionIdentity,CurvatureJet,CurvatureTransport,BianchiEvolution,HiddenConnection,CurvatureDynamics,Gravity,ExpandingCylinder,MetricTime,FixedLambda}`. The proof computes curvature from the connection and proves the differential identity before imposing an Einstein equation.
* Static adapts `Derivations/Gravity` and specializes the integration argument to the exterior. Tidal adapts `Derivations/{PatchConnection,TidalSample,TidalObservers}` with explicit transverse screen formulas.
* The EFT source normalizations, traceful integration argument, arbitrary-momentum rank and quotient proofs, and position-space Ward calculation are local developments. The rank proof uses the longitudinal decomposition in `Derivations/Gravity.linearized_ricci` as motivation.
