# Angular rule commitment: manuscript update, 13 December 2026

Applied with `apply_angular_commitment.py` (exact-match replacements; originals saved first; `change_record.json`
lists every change with hashes). Approved by Jake on 13 December ("sure please with the commitment").
Abstracts untouched; page 1 of the full paper is identical to the previous build.
Three PDFs rebuilt with `.organization/build_pdfs.py` with no warnings; `publication_set.py check` prints OK.

## The commitment

Full paper, Section 1.1, second commitment, added sentence: "A history of the substrate has one weight, the trace of
the angular transfer carried by its entanglement bonds, and one full turn of that transfer is the state of the bond
(Appendix Q.11)." The count of commitments stays at five.

## Full paper (19 replacements, 447 pages)

- Section 23 and 23.1: the capacity premises taken alone leave the gluing tensor and measure free; the second
  commitment fixes the Euclidean weight; the full-turn rule is the commitment for one bond; the volume prescription
  remains an explicit choice.
- Section 26 table: the two rows on the connected history weight and the microstructure Hamiltonian.
- H.9a closure status; H.10 (native measure, end of the underdetermination theorem, host status before
  "Candidate selection principle"). The theorem is kept for the capacity factor taken alone.
- Appendix Q: opening, Q.10, Q.11 "Absolute angular transfer", Q.11 "Flat subdivision and the fixed-length host"
  (retitled; flat subdivision stated for free edge lengths; no flat hinge in the alpha = 7 host; vertex factor
  excluded; finite sewing theorem with proof; three-power trace test; slice factor), Q.11b "Causal history sum",
  Q.12 completion data, Q.13 ledger entry.
- J.12: no flat hinge in the host and the count form of the normalization.

## Compact paper (7 replacements, 49 pages)

Second input gains the same sentence; Section 1 list of what the spatial completion adds; Section 14 statements on
the gluing tensor, the angular transfer, the full-turn normalization and the host sum; status-table row.

## Microstructure CDT paper (4 replacements in three chapters, 48 pages)

Chapter 1 inherited commitments and supplied data; Chapter 2 "Absolute angular transfer"; Chapter 7 comparison row
for H.10.

## Two changes made after the first build

Found on reading the rendered pages, applied by rerunning the script with `--from-backups`:
"units A_SL" in Q.11 became "spatial-triangle units" (A_SL is defined only in Q.11b), and the free coefficients in
J.12 became c_41 and c_32 (b is the angular amplitude there).

## Lean (added later on 13 December)

Eleven modules for `Entropic/Extensions20261213/` are in `lean/Extensions20261213/`, with the ledger map
`lean/SINGLE_WEIGHT_SEWING_EXPORT_20261213.md` and the check record `lean/VERIFICATION.txt`. Nine are ports of the
standalone Lean files of the 12 and 13 December notes; `SingleWeight` and `ExportCount` are new. Each builds under
Lean 4.35.0 with the pinned Mathlib; the axiom audit on the new namespace reports 73 theorems, none with a
nonstandard axiom. The full paper cites the kernel checks in Q.11 (AngularSewing, VertexProbe, SingleWeight) and
J.12 (SingleWeight), applied by a third run of the script with `--from-backups`.

The library itself lives in the GitHub repository. The workspace copy at
`02 Research/Unified closure 2026-10-21/formalization` stops at 14 November and was left untouched. The modules,
imports, ledger rows (C15-80 to C15-83, C10-117), citation-check names, README row and changelog entry are prepared
on a local branch of the repository clone and have not been pushed.

## Backups

- `01 Current Papers/Full/Previous Versions/Entropic Scalar EFT_20261213_pre_angular_commitment.tex`
- `01 Current Papers/Compact/Previous Versions/Entropic Scalar EFT Compact_20261213_pre_angular_commitment.tex`
- `01 Current Papers/Microstructure CDT/Previous PDFs/20261213_pre_angular_commitment_sources/chapters/`
- Previous PDFs are in each paper's `Previous PDFs` folder under the build stamps of 13 December. The full paper has
  two from today: the 8 December PDF and the first build of this update.
- An interrupted CDT build left an incomplete folder at `05 Build Files/PDF builds/cdt/20261213_181722_984432`.
  It changed no paper file.

## Sources for the new statements

`host_check.py`, `vertex_check.py` (recomputed here) and Astra's files in
`02 Research/CDT angular normalization 2026-12-12` (sewing theorem, trace test, slice factor, in-host sequences).

## Left as they were

- The wedge depending on its angle alone (lattice Bisognano-Wichmann property) remains a requirement on the bond
  vacuum. The volume treatment, the regulator branch and the Lorentzian continuation remain host data.
- Empirical results paper: no change needed.
- Not pushed to GitHub. The full library build and the complete audits run in CI after a push.
