# Theory research notes

Research folders behind the theory changes of the full paper that are not sources of the empirical-results paper.
Each folder is a copy of the author's workspace folder `02 Research/<name>`, kept as written so the record can be
audited: notes, scripts, their outputs and check logs. Lean files are left out; the formalized versions live under
[`../Entropic/`](../Entropic).

**Reading them.** Start with the note named in the table. Links and paths inside the notes refer to the author's
workspace: `01 Current Papers/Full/...` is [`papers/full/source/`](../papers/full/source) here, and
`02 Research/<name>` is this folder or, for sources of the empirical paper, `data/empirical/sources/<name>`. Scripts
named `apply_*`, `verify_*`, `check_*` and `run_*`, and the `checks/` folders, are the edit and verification record
and are not needed to follow the argument.

| Folder | Start with | Content | Lean |
|---|---|---|---|
| [`CDT angular normalization 2026-12-12`](CDT%20angular%20normalization%202026-12-12) | NOTE.md, ANGULAR_SEWING.md | The angular normalization on the α = 7 host: binary count, matched histories, measure audit, clocks, vertex probe, finite angular sewing, capacity filter (Astra) | `Entropic/Extensions20261213` |
| [`Galaxy formation normalization 2026-12-13`](Galaxy%20formation%20normalization%202026-12-13) | RESULT.md | Whether one microscopic coefficient fixes the galaxy scale and the formation budget; the unit of the source count (Astra) | `Extensions20261213.SourceCount` |
| [`Premise closure audit 2026-12-13`](Premise%20closure%20audit%202026-12-13) | PRIORITIES.md, AUDIT.md | Four-paper audit of the open premises and the priorities memo (Astra); the generated crosswalk page and source copies are left out | none |
| [`Galactic response premise 2026-12-13`](Galactic%20response%20premise%202026-12-13) | NOTE.md, EXPORT_TEST.md | Cold check of the rigidity requirement, the galactic count in native units, and the export test with readings fixed beforehand (result: fail) | `Extensions20261213.ExportCount` |
| [`Angular rule commitment 2026-12-13`](Angular%20rule%20commitment%202026-12-13) | NOTE.md | The angular rule as part of the second commitment: draft, applied edit script and change record, host and vertex checks | `Extensions20261213.SingleWeight` |
| [`Release label rule 2026-12-13`](Release%20label%20rule%202026-12-13) | NOTE.md (Status section first) | When the progenitor label of the release integral is read: the two timing rules, their consequences for H0 and the other claims that use the six measured kernels. Reviewed and not adopted; kept as a sensitivity analysis. `qualifier/` holds the edit that carried the label-definition uncertainty (±5.3) to the full paper | none |
| [`CP8 mean field 2026-12-14`](CP8%20mean%20field%202026-12-14) | Result.md | Product mean field of the native CP⁸ gluing: one complex line, coexistence at κ = 4.90691 (S.9) (Astra) | `Extensions20261214.CP8MeanField` |
| [`Diamond photon speed 2026-12-14`](Diamond%20photon%20speed%202026-12-14) | Result.md | The full diamond scalar determinant: c² < 0.9 at every common hopping, c = 0.242757 at t/m = 0.14 (S.7) (Astra) | `Extensions20261214.DiamondPhoton` |
| [`Diamond fermion response 2026-12-14`](Diamond%20fermion%20response%202026-12-14) | Result.md, then Record bound.md | Long-wavelength response of the filled diamond spinor; Wilson-coefficient speed match; the shared-renewal bound s ≤ 2/g; free marks; the filled sea (S.7, I.9) (Astra) | `Extensions20261214.FermionRecord` |
| [`Ring curvature matching 2026-12-14`](Ring%20curvature%20matching%202026-12-14) | Result.md, Coupling and slot count.md | Curvature-matched ring scale, separation at every pinning, ordinary electric energy at strong pinning, quartic matching and fourteen slots (I.7a) (Astra) | `Extensions20261214.RingMatching` |
| [`Finite web predictability 2027-01-01`](Finite%20web%20predictability%202027-01-01) | NOTE.md | What a layered finite web does where OpenAI's vacuum-collapse preprint loses predictability, and where that collapse stops when there is a shortest length. Not in the paper (Claude) | `Extensions20270101` |
| [`Expanding wave 2027-01-01`](Expanding%20wave%202027-01-01) | README.md, MARKS.md | A solvable wave in an expanding region with noise only at the tip: when the large scale settles, remembers, forgets or oscillates, and why a finite seed cannot supply endless randomness. Reflection laws are imposed. Not in the paper (GPT) | `ExpandingWave`, `SeedLimits`, `RecordLaw` |
| [`Exact renewal 2027-01-01`](Exact%20renewal%202027-01-01) | README.md | How many perfectly fair outcomes a closure record can supply, and what a limited detector can still extract. Not in the paper (GPT) | `RenewalThreshold`, `DyadicCoin`, `QuietRenewal` |
| [`Geometry coupling 2027-01-01`](Geometry%20coupling%202027-01-01) | README.md | Renewal applied to the two geometries of H.15: coherent memory or loss of coherence, depending on how registers of different geometries are identified. Not in the paper (GPT) | `SlabDilation`, `SlabChoice`, `VolumeCut` |
