# Entropic Scalar EFT: Lean formalization

[![build](https://github.com/jakechinitz/Entropic-EFT-Lean/actions/workflows/build.yml/badge.svg)](https://github.com/jakechinitz/Entropic-EFT-Lean/actions/workflows/build.yml)
[![compatibility](https://github.com/jakechinitz/Entropic-EFT-Lean/actions/workflows/compatibility.yml/badge.svg)](https://github.com/jakechinitz/Entropic-EFT-Lean/actions/workflows/compatibility.yml)

This project formalizes the mathematical statements of Jacob Chinitz's
*Entropic Scalar EFT: From Entanglement Microstructure to Gravity and Cosmic
Structure* in **Lean 4.35.0 with mathlib**. The source record and the SHA-256
hash of the PDF used are in `provenance.json`. CI builds the library, runs the axiom audit
and the ledger citation check on every push.

## Start here

| You want | Go to |
|---|---|
| **The Lean proofs** | [`Entropic/`](Entropic) (one library, built by `lake build`); claim-by-claim map in [`ledger/LEDGER.md`](ledger/LEDGER.md) |
| **The papers** (PDF and LaTeX source) | [`papers/`](papers): full theory, compact derivation, empirical results, microstructure CDT |
| **Data behind the empirical results** | [`data/`](data) and the registered predictions in [`registered/`](registered) |
| **CDT simulation code and runs** | separate repository: [jakechinitz/cdt-microstructure](https://github.com/jakechinitz/cdt-microstructure) |
| **What changed and when** | [`docs/CHANGELOG.md`](docs/CHANGELOG.md) |

Build and audit the Lean in two commands (details under [Reproduce the check](#reproduce-the-check)):

```sh
lake exe cache get
bash verify.sh
```

The Lean project stays at the repository root; `papers/`, `data/` and `docs/` hold no Lean code and are ignored by the build.

## Lorentzian gravity proofs (2027-01-01)

The [proof map](ledger/LORENTZIAN_20270101.md) covers the gravity and conservation claims, the scope of the static reduction, and the focused axiom audit. [Emad Mostaque’s geometric proofs](third_party/emad-physics/LICENSE) are integrated under the MIT license. The table below records the earlier release.

## Status (2026-12-13)

| Item | Value |
|---|---|
| Library | one Lean library, `Entropic`: 250 modules, 5,349 theorems (the v0.8 library is its submodule `Entropic.EFT`, 727 theorems) |
| Axioms | every theorem depends only on `propext`, `Classical.choice`, `Quot.sound` (`scripts/AxiomAudit.lean`; log of the CI run on `main` at 2bbf25f in `verification/axiom_audit_2026-12-13.log`) |
| Proof hygiene | no `sorry`, no custom axioms, no `native_decide`; finite enumerations and integer matrix identities are checked by kernel `decide` |
| Claim ledger | `ledger/LEDGER.md`: 1,473 statements of the manuscript with kind and status |
| Ledger totals | proved 911, proved in part 89, numerical enclosures 61, data comparisons 64, physical premises 151, not formalized 136, simulation outputs 19, other 42 (interpretive, definitions, corrections, cited results, withdrawn) |
| Citation check | `scripts/CiteCheck.lean`: 1,151 Lean names cited in the ledger, 0 unresolved (`verification/citecheck_2026-12-13.log`) |

The ledger totals group each row by the first word of its status; the per-row wording is in `ledger/LEDGER.md`.

Supporting files:

- [`ledger/README.md`](ledger/README.md): the ledger, its dated maps from manuscript updates to modules, and the archived planning files.
- `ledger/extraction/`: the per-section claim extraction (C01 to C15) from which the ledger was built.
- `tools/`: an independent Python re-derivation of the finite ensemble and closure numbers of `Entropic.EFT` (not the Lean kernel), run in CI.
- `verification/`: axiom-audit and citation-check logs. Version 0.8 (Lean 4.33, library `EntropicEFT`) is in the git history of `main` before the 4.35 release.

## Read this distinction first

A Lean theorem says that its conclusion follows from its **explicit
mathematical assumptions**. It does not establish that those assumptions
describe nature, that the transcription captures every qualification in the
paper, or that a prediction is observationally accurate.

There are three different evidential claims:

1. **An identity is correct.** For example, the three exchange currents sum to
   zero. This is proved.
2. **A consistency check is incomplete, or a specified combination of
   assumptions is incompatible.** For example, the reduced continuity
   equation alone does not preserve positive stock for every positive initial
   stock and positive prescribed drain. This is proved for that reduced
   equation. Whether the full model permits those inputs is a separate question.
3. **The model is excluded by observations.** This would require a definite
   physical prediction and a comparison with measurements, including relevant
   uncertainties. No theorem in this project makes this claim.

Ledger kinds follow the same separation: A (exact mathematics) and B (numerical
values) are proved outright where formalized; C (premise-conditional) records the
physical premise and proves what follows from it; D (data) records the comparison
with the cited data; E (interpretive) is not formalized.

## Layout

| Path | Content |
|---|---|
| `Entropic/FiniteModel.lean`, `ClosureRoot.lean`, `Spine.lean`, ... | finite boundary ensemble, closure root with certified decimals, spine constants |
| `Entropic/AppB` to `Entropic/AppQ` | one module group per appendix (B, C to E, F and G, H.1 to H.9a, H.10, H.11 to H.15, I and J, K to N, O, P, Q) |
| `Entropic/Main` | main-text Parts IV to VIII (galactic, core, cosmological statements) |
| `Entropic/Sweep` | final sweep: spin-3/2 pair projectors and transfer semigroup, Gaussian and Fourier integrals, S₇ orbit count, staggered constraint complex, Dirac frame flips, fused-label information cap, Hermite Gram matrix, v0.8 certificate instances |
| `Entropic/RAR/` | the response-cell gap as a horizon-thermal tilt mode and the pendulum length; the redshift dependence of a₀ (Section 15, N.8) |
| `Entropic/DiamondGreen/` | the source-side lattice constant of C.5: diamond-lattice walks, Fourier and series forms, transience, certified value (C.5, C11) |
| `Entropic/ReggeGraviton/` | the graviton step of H.10: linearized Einstein–Hilbert kernel, Regge symbol and its moments, Schur reduction, two-helicity continuum limit |
| `Entropic/Electromagnetism/` | the electromagnetic extension of Appendix S: gauge algebra, spectrum, coupling trials, stiffness and native selection |
| `Entropic/Compatibility/`, `Entropic/Completion/` | existence of effective models that share the native closure parameter, positive stock budgets and release fields (built separately as the `Compatibility` target) |
| `Entropic/FourItems/` | underdetermination certificates for omitted selection data; the selected multistream exchange of O.3 |
| `Entropic/InversionGluing/` | the diamond graph as the cell complex developed by point inversions through face centres (H.9a, C.5, I.5) |
| `Entropic/Extensions20261023/` | empirical certificates, MUSE projection, connected closure, effective contact, merger contact and cluster outliers (Sections 16 to 18, 27) |
| `Entropic/Extensions20261115/` | direction records and the Wilson operator, clock attachment and the strong-coupling comparison (I.8, I.9), scale-chain coefficient fits and forward tests (13.5, 27), chain-constant calibration (C.8), labels on the inversion complex (J.4) |
| `Entropic/Extensions20261119/` | angular rule from flat-subdivision invariance (Q.11), count content of the host couplings (J.12), cavity ensemble and boundary weight (F.5), response-cell density, the tilt polarizations, equipartition over them and the response ladders (O.3, N.8, Section 20) |
| `Entropic/Extensions20261120/` | the O.3 cell count as a register state count and one-cell means at fixed marginals (O.3, N.8) |
| `Entropic/Extensions20261126/` | the Q.11 angular rule as the per-channel corner boost weight of quantized GR; replica saturation of each area level and its unit contribution to the corner trace (Q.11) |
| `Entropic/Extensions20261213/` | one weight per history (second commitment), finite angular sewing, vertex and slice factors, count form of the host normalization (1.1, H.10, Q.11, Q.11b, J.12); the count of the galactic response in native units and the export test; algebra of the research notes of 12 and 13 December ([map](ledger/SINGLE_WEIGHT_SEWING_EXPORT_20261213.md)) |
| `Entropic/Extensions20261214/` | CP⁸ product mean field (S.9), the full diamond scalar determinant (S.7), direction records and the diamond spinor response (I.9, S.7), ring curvature, separation and the fourteen-slot match (I.7a) ([map](ledger/NATIVE_RESPONSE_RING_20261214.md)) |
| `Entropic/Extensions20270101/` | predictability of a layered finite web: no Cauchy horizon, one law on histories, no pile-up of steps; what the largest scale remembers of the smallest; bounds on a collapse with a shortest length (research note) ([map](ledger/FINITE_WEB_PREDICTABILITY_20270101.md)) |
| `Entropic/Lorentzian/` | Bianchi identity and matter conservation on a Lorentzian chart (C11-46), two graviton polarizations (C09-63), linear Ward identity (C12-30), capacity exchange and the constant Λ (O.3, C13-03, C13-11), static vacuum reduction (C03-07, C06-11), tidal reconstruction ([map](ledger/LORENTZIAN_20270101.md)) |
| `Entropic/Propagation/` | given the Regge weight on a regular lattice and a chosen time continuation: linearized Einstein equation, two helicities ±2, massless dispersion, positive norm, retarded response (C09-61, C09-62 partial) ([map](ledger/REGGE_PROPAGATION.md)) |
| `Entropic/Foundations/` | the 100 simplex derivatives from the Regge action, exact lattice gauge invariance, difference clocks and reflection positivity for paired regions, a free graviton Fock space (C09-59, C09-60) ([map](ledger/GRAVITON_FOUNDATIONS.md)) |
| `Entropic/RecordLaw.lean`, `WebHistory.lean`, `SeedLimits.lean`, `ScaleMemory.lean` | one law on infinite record histories, limits of a finite random seed, when a bit survives across scales (research notes) ([map](ledger/RECORDS_AND_EXPANDING_WAVE_20270101.md)) |
| `Entropic/ExpandingWave.lean`, `AngleTransfer.lean`, `WaveWords.lean`, `TipPrecision.lean`, `TipReadout.lean` | solvable expanding wave with noise at the tip (research note) |
| `Entropic/RenewalThreshold.lean` and related, `Entropic/SlabDilation.lean` and related, `Entropic/Lindemann/` | how much exact randomness a closure record supplies; what renewal does to coherence between the two geometries of H.15 (research notes) ([map](ledger/RENEWAL_AND_GEOMETRY_20270101.md)) |
| `Entropic/RetainedRelaxation.lean` | retained angular-marginal update of O.3 |
| `Entropic/Pass2` | second pass on the open claims: ladder Schur lemma and commutants (frame lock up to phase, block phases, V₀⊕V₁⊕V₂ commutant, spin-3/2 pair commutant via an integer coupled basis, H_mark → Q intertwiner and its uniqueness, SU(3) invariant form, real forms); first variation on ℝⁿ (integration by parts, fundamental lemma, Euler–Lagrange theorem) and the field equations of the two-potential, Newton, scalar and carrier actions; weak maximum principle and vanishing of decaying harmonic functions; curvature of conformally flat 3-metrics and the static weak-field expansion; tensor-product Lie generation (𝔰𝔩(mn)), 𝔰𝔩(16) from the spin-3/2 bilinears, 𝔰𝔩(64) and the 𝔰𝔩(81) bridge closure (complex forms) |
| `Entropic/EFT/` | v0.8 library, ported to Lean 4.35.0 (namespace `Entropic.EFT`) |
| `papers/` | current PDF and LaTeX source of the four papers, with hashes ([papers/README.md](papers/README.md)) |
| `data/` | reproduction package and cited research outputs of the empirical paper ([data/README.md](data/README.md)) |
| `research/` | theory research notes behind changes to the full paper that the empirical paper does not cite ([research/README.md](research/README.md)) |
| `registered/` | registered predictions with SHA-256 files |
| `docs/CHANGELOG.md` | dated release notes for the Lean library |

The `Extensions` folders are named by the date of the manuscript update they formalize. Each has a dated map in [`ledger/`](ledger/README.md) that links its modules to the paper's sections and ledger rows.

## Reproduce the check

Install the Lean toolchain manager (elan), then from this directory:

```sh
lake exe cache get
bash verify.sh
```

`verify.sh` builds the project, runs the axiom audit, and checks the audit
output. The `lean-toolchain` and `lake-manifest.json` files pin the compiler and
dependency revisions; do not run `lake update` if you want those exact pins.
The first setup needs internet access and several GB of disk space.

## Verification and trust

All theorems have proof terms checked by the Lean kernel. Physical premises are
theorem hypotheses or explicit definitions of the model. Statements over the reals
use mathlib's standard foundations (`propext`, `Classical.choice`, `Quot.sound`);
the audit log gives the count for the whole library and for `Entropic.EFT`.

The hosted verification environment needed an executable-path compatibility
shim for `/proc/<pid>/exe` discovery. Its source and explanation are under
`verification/`; it does not modify Lean's proof checker.

## Not formalized

The ledger gives a reason for each of the 143 statements marked not formalized.
The main groups are:

- pseudo-Riemannian curvature and variational calculus on manifolds (warped-product
  reductions, Bianchi identities, Euler–Lagrange equations of the field actions);
- unbounded operators and functional calculus (strong-resolvent limits, rigging maps,
  spectral measures);
- general SU(2) representation theory beyond the explicit j = 1, 3/2 and weight-count
  cases (Clebsch–Gordan for all spins, Schur uniqueness, coherent-state integrals);
- Haar integrals, Lie-closure computations (su(81), su(9^N)), Joyce's closed form for
  the diamond Green function, and simulation outputs.

No theorem asserts that the paper is physically correct or physically inconsistent.

Dated release notes for each module group are in [docs/CHANGELOG.md](docs/CHANGELOG.md).
