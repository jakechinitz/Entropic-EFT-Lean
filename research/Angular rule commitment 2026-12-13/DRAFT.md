# Angular rule as part of the second commitment: draft wording

13 December 2026. Claude, for Jake's approval. Approved and applied the same day; see `NOTE.md` for what was applied.
The text below is the proposal as it stood before approval.
Proposed LaTeX: `draft_passages.tex` (compiles; scanned against the writing guide).
Checks: `host_check.py`, `vertex_check.py` and their outputs.

## The change in one sentence

The second commitment gains one sentence. The count stays at five.

> Second, spacetime geometry and that capacity structure are the same substrate seen at different scales, so that in
> the weak field gravity is the fractional deficit of locally available capacity. **A history of the substrate has one
> weight, the trace of the angular transfer carried by its entanglement bonds, and one full turn of that transfer is
> the state of the bond (Appendix Q.11).**

## What this closes

- The full-turn normalization K_h(2 pi) = rho_h. Q.11 now says "Specify". It becomes the commitment applied to one bond.
- Every separate geometric weight that H.10 allows: a curvature factor exp[lambda sum f], a factor per vertex, a
  factor per triangle order, a factor on spatial slices. Each is a second weight and is set to one.
- The Q.11b measure. "Specify the geometric counting measure ... no additional geometric weight" becomes a
  consequence of the commitment.

## What it does not close

- H.10's theorem stays true and stays in the paper: the capacity premises taken alone do not fix the geometric
  factor. The commitment is the added principle. It is a commitment, with no derivation claimed.
- The dependence of the wedge factor on its angle alone (the lattice Bisognano-Wichmann property) stays a
  requirement on the bond vacuum, as Q.11 already states.
- The volume treatment stays declared host data. It matters: a multiplier on four-volume in place of the simplex
  count moves the effective Delta by lambda (V_41 - V_32).
- The regulator branch (integer bundles, alpha = 7), the Lorentzian continuation and the phase are untouched.

## What it costs

- The selected Euclidean weight of Q.11b becomes the theory's weight. The EPRL/Regge construction of H.10 stays as
  an existence witness.
- No measure freedom is left to absorb a mismatch. G_0/G_* = 0.9975 +- 0.0010 against the matched value one, and the
  alpha = 7 phase tests, become tests with nothing to adjust.
- Astra's stopping point of 13 December applies as written: declaring the weight to be the angular tensor proves
  nothing. This draft declares it and labels it a commitment.

## Passages (text in `draft_passages.tex`)

| Block | Place in the full paper | Change |
|---|---|---|
| P1 | Section 1.1, second commitment, line 228 | The added sentence above. |
| P2a | Section 23.1, line 2513 | "The full-turn rule follows from invariance ... under subdivision of flat regions" becomes: the rule is the commitment for one bond, and flat-subdivision invariance is its equivalent in a free-length regulator. |
| P2b | Section 23.1, line 2528 | "The host measure, relabeling quotient, and volume prescription remain explicit choices" becomes: the weight is fixed by the commitment; the volume prescription remains a choice. |
| P3 | H.10, end of the underdetermination theorem, lines 8874 to 8883 | Theorem kept "for the finite capacity factor taken alone"; the commitment supplies the selection; pointer to the sewing result; Lorentzian continuation listed as still required. |
| P4 | Q.11, "Absolute angular transfer", line 19725 | "Specify a positive continuous angular semigroup whose ... full-turn transfer equals this state" becomes "By the second commitment the ... transfer through a full turn equals this state. For a positive continuous angular semigroup,". |
| P5 | Q.11, "Flat subdivision fixes the angular rule", lines 19750 to 19768 | Retitled "Flat subdivision and the fixed-length host". Flat subdivision is stated for free edge lengths. New: no hinge of the alpha = 7 host is flat; the exclusion of a vertex factor; the finite sewing theorem with its proof in four lines; the three-power trace test; the slice factor that sewing and positivity leave free and the commitment sets to one. |
| P6 | Q.11b, "Causal history sum", line 20062 | "Specify the geometric counting measure ..." becomes "By the second commitment W(T) is the whole weight of a history, and the sum ... counts each relabeling class once:". |
| P7 | J.12, after line 13637 | Two sentences: no flat hinge in the host; the count form of the normalization (optional, see below). |

## Lines that have to agree with the change (one-line edits, not drafted in full)

Full paper: 2414 to 2417 (Section 23 summary), 3154 and 3266 (closure-status table), 8005 to 8009 (H.9a closure
status), 8696 to 8698 and 9122 to 9131 (H.10, including the first sentence of "Candidate selection principle"),
18873 (Appendix Q opening), 19599 to 19603 (Q.10), 20112 (end of Q.12), and the Q.13 ledger entry "Unique geometric
host from capacity premises".
Compact paper: lines 1309 and 2134. Microstructure CDT paper: `chapters/02_bonds_scale.tex` line 146 and
`chapters/07_comparison.tex` line 55. The abstract is unchanged.

## What was checked today

Recomputed independently of the 12 and 13 December notes (`host_check.py`, `vertex_check.py`):

- The five wedge angles of the alpha = 7 host: 0.389761, 1.491657 (spatial); 1.069265, 1.239785, 1.548868 (mixed).
- S_41 = 4.501339464190723, S_32 = 6.030821315692526, Delta = 0.326138328034, kappa_0 = 2.20205311516,
  kappa_0 + 6 Delta = 6 ln 2, d Delta / d ln b = -1.060. All agree with J.12.
- No flat hinge: the nearest approach to a full turn is 0.0470 rad for spatial and 0.0223 rad for mixed triangles,
  over up to 17 wedges of each kind.
- Vertex test on the flat double pyramid: rows (1, 6, 17.009710), (1, 6, 17.434264), (1, 8, 18.813307),
  determinant -0.849109, every interior hinge flat to 1e-15, volume unchanged.
- Sewing theorem and trace test: proofs reproduced by hand; the rank bound checked numerically.
- Slice factor: 3V - N_3 - 10 = 0, 0, -4, -7 on the four slices; relative factor e^X.

Taken from Astra's files without rerunning: the enumeration of 7,968 labelled slabs, the existence of the matched
pair with middle slices (11, 27) and (10, 27), the Lean logs, and the 12-gon and 16-gon complexes behind P7 (their
count formulas and limits were checked; the complexes were not rebuilt). P7's second sentence can be dropped if you
prefer only re-derived numbers in the paper.

## If approved

Apply P1 to P7 and the dependent lines to the three papers by exact-match script with backups, add Astra's Lean
modules to the verification list where the paper cites kernel checks, rebuild, run `publication_set.py check`.
