# Ledger

| File | Content |
|---|---|
| [`LEDGER.md`](LEDGER.md) | The master ledger: every statement of the full manuscript with its kind, difficulty and status, and the Lean names that prove it. CI checks that every cited name exists (`scripts/CiteCheck.lean`). |
| [`extraction/`](extraction) | The per-section claim extraction (C01 to C15) from which the ledger was built, with each statement and its location. New rows are added here and in `LEDGER.md` together. |

Kinds: A exact mathematics, B numerical value, C premise-conditional, D data comparison, E interpretive.

## Maps from manuscript updates to modules

Each manuscript update that added Lean has a map from the changed passages to the modules and ledger rows, with the
inputs the Lean takes as given.

| Date | Map | Modules | Topic |
|---|---|---|---|
| 2026-10-24 | [`ELECTROMAGNETISM_20261024.txt`](ELECTROMAGNETISM_20261024.txt) | `Electromagnetism/` | Appendix S, electromagnetic extension |
| 2026-10-24 | [`EM_STIFFNESS_20261024.txt`](EM_STIFFNESS_20261024.txt) | `Electromagnetism/Stiffness` | S.9 and S.10, phases of the native gluing and electroweak stiffness |
| 2026-10-25 | [`READABLE_LINK_20261025.txt`](READABLE_LINK_20261025.txt) | `Electromagnetism/ReadableLink` | S.10, the qutrit-qubit link |
| 2026-11-14 | [`INVERSION_GLUING_20261114.md`](INVERSION_GLUING_20261114.md) | `InversionGluing/` | the diamond complex from point inversions (H.9a, C.5, I.5) |
| 2026-11-15 | [`CLOCK_AND_SCALE_CHAIN_20261115.md`](CLOCK_AND_SCALE_CHAIN_20261115.md) | `Extensions20261115/` | clock attachment, direction records, scale-chain tests |
| 2026-11-19 | [`ANGULAR_RULE_HOST_CAVITY_20261119.md`](ANGULAR_RULE_HOST_CAVITY_20261119.md) | `Extensions20261119/` | angular rule, host couplings, cavity ensemble, response cells |
| 2026-11-20 | [`GALACTIC_TRANSPORT_20261120.md`](GALACTIC_TRANSPORT_20261120.md) | `Extensions20261120/` | cell count, one-cell means, stock transport |
| 2026-11-26 | [`CORNER_BOOST_FINITE_CAPACITY_20261126.md`](CORNER_BOOST_FINITE_CAPACITY_20261126.md) | `Extensions20261126/` | corner boost and the finite-capacity premise |
| 2026-12-13 | [`SINGLE_WEIGHT_SEWING_EXPORT_20261213.md`](SINGLE_WEIGHT_SEWING_EXPORT_20261213.md) | `Extensions20261213/` | one weight per history, angular sewing, export test |
| 2026-12-14 | [`NATIVE_RESPONSE_RING_20261214.md`](NATIVE_RESPONSE_RING_20261214.md) | `Extensions20261214/` | CP⁸ mean field, diamond photon speed, direction records, ring matching (S.7, S.9, I.7a, I.9) |
| 2027-01-01 | [`FINITE_WEB_PREDICTABILITY_20270101.md`](FINITE_WEB_PREDICTABILITY_20270101.md) | `Extensions20270101/` | predictability of a layered finite web, what survives a collapse (research note) |
| 2027-01-01 | [`LORENTZIAN_20270101.md`](LORENTZIAN_20270101.md) | `Lorentzian/` | Gravity, matter conservation, Ward identity, polarizations and tidal reconstruction |
| 2027-01-01 | [`REGGE_PROPAGATION.md`](REGGE_PROPAGATION.md) | `Propagation/` | regular Regge lattice to the free Lorentzian graviton sector |
| 2027-01-01 | [`GRAVITON_FOUNDATIONS.md`](GRAVITON_FOUNDATIONS.md) | `Foundations/` | simplex action, gauge invariance, lattice reflections, free quantization |
| 2027-01-01 | [`RENEWAL_AND_GEOMETRY_20270101.md`](RENEWAL_AND_GEOMETRY_20270101.md) | `RenewalThreshold`, `SlabDilation` and others | exact renewal randomness, coherence between geometries (research notes) |
| 2027-01-01 | [`RECORDS_AND_EXPANDING_WAVE_20270101.md`](RECORDS_AND_EXPANDING_WAVE_20270101.md) | `RecordLaw`, `SeedLimits`, `ExpandingWave` and six others | record laws, finite seeds, a solvable expanding wave (research notes) |

## Archive

[`archive/`](archive) holds the planning and summary files of the October 2026 port to Lean 4.35. Their totals are
not maintained. Current totals are in the README status table.
