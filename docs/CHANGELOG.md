# Changelog

Dated notes for the Lean library, newest first. They were the opening sections of the README until 2026-11-08.

## Record order does not fix layer order (2027-01-01)

`Entropic/Clock/ExportOrder.lean` (map: `ledger/EXPORT_ORDER.md`). Under the record rules of H.8, P.8 and P.9 alone, one
register can visit layers 0, 1, 0 while its history keeps growing. So those rules do not supply the premise of `Arrow.lean`.
Also proved: layers follow record order exactly when no value drawn in a later layer appears as the old value recorded in
an earlier one. That condition is an input. C08-71 is updated. Developed by GPT, checked by Claude. No manuscript text changed.

## Time slices from triangle channels, and a finite transfer test (2027-01-01)

`Entropic/Clock/` (map: `ledger/NATIVE_CLOCK.md`). The one-channel and three-channel triangles of Q.11b store which
vertices share a slice: given compatible charts the slices are recovered up to direction, and on the regular lattice the
clock is a difference of two coordinates. The channels are assigned from the slices, so this is recovery of stored
information. `Arrow.lean` adds that one uniform record direction removes both the no-fold condition and the free sign;
that slices follow the record order is its premise. For the smallest two-boundary transfer, the correlations, reflection
positivity and a positive gap at all weights are proved from the counted histories. That model has one yes/no observable
and does not bear on gravitons. A three-time test for a spin-two limit is stated and proved; no native ensemble has been
put through it. C03-46, C08-69 to C08-71 and C15-68 are updated.

Developed by GPT. Checked by Claude, who recounted the 7,968 histories with separate code and added `Arrow.lean`. No
manuscript text changed.

## Graviton foundations on the regular lattice (2027-01-01)

`Entropic/Foundations/` (map: `ledger/GRAVITON_FOUNDATIONS.md`). Two hard mathematical gaps are closed. C09-59: all 100
second derivatives of the flat simplex follow from the Regge action, so the integer table behind the graviton result is no
longer an outside input. C09-60: the lattice Hessian is exactly gauge invariant at every momentum. Also proved: the first
variation of the nonlinear finite Regge action, a classification of one-layer lattice clocks, reflection positivity for
paired finite regions, and a free graviton Fock space for discrete modes. C07-115, C08-61, C08-63, C08-66 to C08-69, C08-71,
C08-72, C08-79 and C09-62 are updated.

The Regge action, the regular lattice, the time direction and the free quantization remain inputs. Nonlinear convergence
and positivity of the full transfer are open. Developed by GPT, checked by Claude, who also recomputed the table
numerically from the action. No manuscript text changed.

## Regge lattice gravitons, exact renewal and geometry coupling (2027-01-01)

`Entropic/Propagation/` (map: `ledger/REGGE_PROPAGATION.md`): given the Regge weight on the regular lattice and a chosen
time direction and continuation, the continuum modes obey the linearized Einstein equation, with two helicities ±2,
massless dispersion, positive norm and a retarded response. C09-61 is proved, C09-62 is partial, and C08-61, C08-63,
C08-67, C08-68 and C09-63 are updated. The Regge weight itself, the tabulated simplex Hessian and the time direction are
inputs.

Two research notes with Lean (map: `ledger/RENEWAL_AND_GEOMETRY_20270101.md`). `Exact renewal`: the closure record supplies
exactly fair outcomes in numbers dividing 48^n, and the Gibbs entropy is the best rate when skipping is allowed.
`Geometry coupling`: for the two geometries of H.15, renewing only the active registers removes almost all coherence in
one interval, while three spectator registers can keep it. The theory does not yet select between these. Developed by
GPT, checked by Claude. No manuscript text changed.

## Lorentzian gravity proofs (2027-01-01)

New folder `Entropic/Lorentzian/` with six modules (map: `ledger/LORENTZIAN_20270101.md`). Three statements that were
not formalized are now proved: matter conservation from the contracted Bianchi identity (C11-46), the kernel count with
two physical polarizations on the light cone (C09-63), and the linear Ward identity on flat spacetime (C12-30, linear
part). C13-03 and C13-11 are strengthened: a trace-free equation with conservation gives one constant Λ, and separately
conserved ordinary matter fixes the exchange between capacity and vacuum. C03-07 and C06-11 gain uniqueness of the
static vacuum solution for a given curvature form, and general Birkhoff stays open. Also included: reconstruction of
curvature from tidal readings.

These results take the Lorentzian Einstein equation or its linearized operator as given. Its emergence from the
microscopic network, its quantization and a universal coupling to matter are open. Geometry, the static reduction and
the tidal readings are adapted from Emad Mostaque's `physics` repository under its MIT license
(`third_party/emad-physics/LICENSE`). Verified by compiling the six modules with warnings as errors, the axiom audit
(118 theorems, standard axioms only) and the citation check of the 15 new names. Developed by GPT, checked by Claude.

## Record laws, finite seeds and an expanding wave (2027-01-01; research note and Lean)

Nine modules (map: `ledger/RECORDS_AND_EXPANDING_WAVE_20270101.md`). Complete quantum instruments give exactly one law on
infinite record histories. A random seed with M values and a fixed readout stays at distance at least 1 − M/2^k from k
fair bits, so endless fair randomness needs new input. A solvable wave in an expanding region settles, remembers,
forgets or oscillates according to the reflection law imposed on it, which is not derived from the theory. Developed by
GPT, checked by Claude. No paper or ledger row changed.

## Predictability of a layered finite web (2027-01-01; research note and Lean)

New folder `Entropic/Extensions20270101/` with two modules (map: `ledger/FINITE_WEB_PREDICTABILITY_20270101.md`).
`Predictability`: in a layered web every causal past reaches the first layer, so there is no Cauchy horizon; a
normalized rule gives exactly one law on complete histories; steps at least τ apart cannot pile up; and the echo,
setting and memory bounds for a collapse with a shortest length. `AfterCollapse`: completeness of quantum record
weights, and conditions for three outcomes (not exhaustive) at the largest scale.

The collapse bounds take their constants from OpenAI's preprint of 30 December 2026, which is neither formalized nor
checked. Verified by compiling both modules, the source scan and an axiom audit of the two modules (standard axioms
only). Not formalized: which outcome applies to gravity, and the large-scale limit of the layering.
No paper or ledger row changed. New research folder `research/Finite web predictability 2027-01-01`.

## Native response, direction records and ring matching (2026-12-14)

New folder `Entropic/Extensions20261214/` with four modules (map: `ledger/NATIVE_RESPONSE_RING_20261214.md`).
`RingMatching` (I.7a): the separation `max(ϑ/6, ϑ − 2)` at every positive pinning from the plane-wave and path
bounds, the curvature function and its second derivative, the adjoint phase moments, the ring and count actions to
fourth order, `η(2) = 35/36`, the slot condition `M > 54β/35` and the minimum of fourteen slots, and the clock
normalization `4(dκ_E)(dκ_M) = 1`, `g² = 2√6 h`. `CP8MeanField` (S.9): the algebra of the one-line minimizer, the
unimodal series coefficients and the coexistence value. `DiamondPhoton` (S.7): the tetrahedral covariance identities
and the order-by-order bound `B < 0.9E`. `FermionRecord` (I.9, S.7): the shared two-mode deficit, the shared-renewal
rate bound `s ≤ 2/g` and its sharpness, the extra-branch phases with `W = 8`, the rank-one and variance lemmas, the
filled-sea arithmetic, the zone-center share and the shell averages.

Ledger: new rows C10-118 to C10-123 (I.7a); C10-109 updated with the proved two-mode deficit. The S.7 and S.9
statements are mapped in the dated file, as for the October electromagnetic modules. Verified by `lake build`, the
axiom audit (standard axioms only) and CiteCheck. Not formalized: spectral interlacing, the band and walk
numerics, the strong-pinning resolvent estimate, and the decimal values of the matched ring.

Papers: the full paper of 14 December (S.7, S.9, I.9, I.7a revised by Astra). Research folders added for the four
notes of the day.

## Label-definition uncertainty in the full paper (2026-12-13; papers and research only)

The full paper now carries the label-definition uncertainty of the empirical paper (Section 5, H0 = 69.3 ± 5.3)
wherever it quotes 69.3 ± 2.1: Introduction, Section 27 and Appendix O.12 (with ±0.10 × 10⁻¹⁰ m s⁻² on a₀ in the
Introduction). Prediction, falsifiers and all other numbers are unchanged. New research folder
`research/Release label rule 2026-12-13`: the timing of the progenitor label as a sensitivity analysis, reviewed and
not adopted. No Lean module or ledger row changed.

## Repository tidy (2026-12-13; documentation only)

README status table refreshed from the CI run on `main` at 2bbf25f: 250 modules, 5,349 theorems (727 in
`Entropic.EFT`), none with a nonstandard axiom; 1,473 ledger statements; 1,151 cited Lean names, 0 unresolved. The
audit logs are saved as `verification/axiom_audit_2026-12-13.log` and `verification/citecheck_2026-12-13.log`. The
layout table now lists every module folder. New `ledger/README.md` indexes the ledger and its dated maps. The
October planning files `CLAIMS.md`, `OPEN_TRIAGE.md`, `PLAN.md` and `RETIREMENT.md` moved unchanged to
`ledger/archive/`, with a note that their totals are not maintained. `research/README.md` gains a reading guide. No
Lean source, ledger row or paper changed.

## The angular rule as part of the second commitment; finite angular sewing; export test (2026-12-13)

Manuscript. The second commitment of the full paper gains one sentence: a history of the substrate has one weight,
the trace of the angular transfer carried by its entanglement bonds, and one full turn of that transfer is the state
of the bond. The count of commitments stays at five. H.10 keeps its underdetermination theorem for the capacity
premises taken alone and names the commitment as the selection of the Euclidean weight. Q.11 states the full-turn
equality as the commitment for one bond and gains the paragraph "Flat subdivision and the fixed-length host": flat
subdivision is a statement about regulators with free edge lengths; no hinge of the alpha = 7 host is flat; a factor
per vertex is excluded by three flat refinements; a correction to the hinge weight that passes through a cut of
bounded dimension and vanishes near the flat turn vanishes at every angle; a constant factor on a mixed hinge is
excluded by the first three trace powers of a positive transfer; a factor on spatial slices is left free by sewing
and positivity and is set to one by the commitment. Q.11b, Q.12, Q.13, Section 23, the status table, H.9a and J.12
agree with this. The compact paper (second input) and the Microstructure CDT paper carry the matching statements. No
abstract changed. The wedge depending on its angle alone, the volume treatment, the configuration space and the
Lorentzian continuation remain requirements or host data.

Lean. `Entropic/Extensions20261213/` adds eleven modules. `SingleWeight`, `AngularSewing`, `VertexProbe` and
`Reconnection` prove the statements of the manuscript (ledger rows C15-80 to C15-83 and C10-117; C15-50 extended;
twenty names added to the citation check). `CapacityFilter`, `SlabMeasure`, `MatchedHistories`, `LocalRatios`,
`ClockMixture` and `SourceCount` hold the algebra of the research notes of 12 and 13 December, ported from the
standalone files that accompany those notes. `ExportCount` proves the count of the galactic response in native units
and the outcome of the export test: the renewal the paper specifies writes ln 2 nats of source record per radian of
Compton phase, between 0.586 and 0.588 of the g/(2 pi) the response needs, and one whole register per update, 2 pi
times the count for a one-bit cell. The galactic response stays the postulate of N.8. Map:
`ledger/SINGLE_WEIGHT_SEWING_EXPORT_20261213.md`.

Verification: Lean 4.35.0 with the pinned Mathlib; each new module built; axiom audit on the new namespace, 73
theorems, none with a nonstandard axiom; source scan and delimiter check passed; cited names resolve. Not formalized:
the host geometry (wedge angles, the 0.022 rad bound, refinement areas), the slab enumeration, the two sequences of
closed histories, and every physical identification named in the module headers. Status totals in the README are
unchanged.

Papers: full, compact and Microstructure CDT replaced by the 13 December versions; the empirical-results paper and
`data/` are unchanged. Research notes: new folder `research/` with the five research folders of 12 and 13 December
(Lean copies left out).

## Hubble constant and dark-energy evolution stated against current data (2026-12-08; paper text and data only)

Empirical-results paper: new Sections 8.11 (Hubble constant, sound horizon, distance ladder) and 8.13 (the one-signed
release law against the DESI preference for an evolving density); two rows in Table 1 and two sentences under "Where
the stock model trails"; the acceleration-scale section; open items (nine); evidence register S01 and S07; source keys
C9 and C10; seven references. Full paper: Section 27 and Appendix O, the statement on conserved-matter w0, wa fits.
No abstract changed.

Hubble constant. Three values are separated by status: the retention-gate chain 69.3 +- 2.1 (+- 5.3 once the
label-definition range of the archived run is included); the release model fitted to Planck 2018, DESI DR2 and
DES-Dovekie, 68.46 +- 0.11 (LCDM on the same likelihood 68.34 +- 0.28); and 69.4 +- 0.6 with the fitted early mode,
which the tied abundance caps near 71. Against the Distance Network value 73.50 +- 0.81 the fits stand at 6.2 and
4.1 sigma (LCDM 6.0); they agree with the Chicago red-giant-branch ladder (1.0 and 0.5 sigma) and with TDCOSMO time
delays (1.1 and 0.7). DESI BAO alone give h r_d = 101.56 +- 0.68 Mpc, so 73.5 needs r_d = 138.2 +- 0.9 Mpc against
the model's 147.3 (146.4 with the mode). The H0 rule in the October registrations ("local H0 >= 73 with 1 km/s/Mpc
uncertainty") was already met by published values when it was written and is not a forward test; the registered
files are unchanged.

Dark energy. With the CMB anchoring the matter density, the density a conserved-matter fit assigns to dark energy
never decreases under the release law, so the w0, wa sign test applies to it. The best never-decreasing history is
worse than the best free history by 12.1 in chi-squared with DES-Dovekie as released (11.4 with a five-node density
model), 7.0 with no supernovae, 8.5 with Pantheon+, and 2.3 when the 201 supernovae below z = 0.1 carry a free
offset, which takes the value 0.033 +- 0.012 mag. The release model is within 1.2 of LCDM in every combination; LCDM
sits at the same constant-density corner. The harness has no CMB lensing reconstruction, ACT or SPT data.

Data: `data/empirical/sources/New tests 2026-12-08` (plan fixed before the runs; also the wide-binary sample to
300 pc, alpha_grav = 0.174 +- 0.096 on 12,715 pairs, which no paper cites yet) and
`data/empirical/sources/Cosmology review 2026-12-08`. No Lean file, ledger row or status total changed.

## Gaia DR4: wide binaries and the Antlia 2 orbit (2026-12-07; paper text and data only)

Full paper (Section 16, the status table, Section 27) and the empirical-results paper (abstract, Table 1, Sections 5.8
and 10.7, open items, interpretation, evidence register S10 and S14, source keys G14 to G17).

Wide binaries. The Newtonian outcome at 10 to 30 kAU and its one percent rejection threshold have been in the full
paper in this repository since commit `a90b8191ef` (pull request 23, opened 8 November 2026); the decision rule was
registered on 9 November 2026 (`data/empirical/sources/Forward tests 2026-11-09`). Gaia DR4 appeared on 2 December
2026. A first DR4 likelihood by this project (5,897 pairs within 200 pc, selection and likelihood fixed on DR3 and
simulated pairs before any DR4 pair velocity was computed, one hidden-companion family) gives alpha_grav = 0.09 +- 0.11
on a scale where 0 is Newtonian and 1 is MOND with the Galactic external field: a velocity change of (1.8 +- 2.2)% at
10 to 30 kAU against about 19% for the comparator. The registered decision rests on published DR4 analyses that model
undetected companions; the papers say so. The 10 to 30 kAU bins alone give (4.9 +- 3.7)% over the Newtonian forward
model, so most of the constraint comes from 2.5 to 10 kAU.

Antlia 2. The preregistered satellite comparison used the Gaia DR2 proper motion. Gaia DR4 gives
(-0.091 +- 0.004, +0.097 +- 0.004) mas/yr (DR3 agrees with three times the error), which moves the last pericentre
with the LMC from 26-28 kpc to 36-39 kpc. Rerun on that orbit, the stock/NFW evidence ratio is 0.56 to 2.1 (it was
0.007 to 0.019, an NFW preference of 50 to 140). The best stock remnant has 3.73 km/s against the measured 6.0 km/s,
so Antlia 2 stays an open item. Crater II was not rerun; its DR4 motion agrees with the adopted one.

Also in this sync: the naming and readability fixes of 2026-11-29 to all four papers (no number changed), including
the compact source renamed to `Entropic Scalar EFT Compact.tex`. No Lean file, ledger row or status total changed.
Not synced: the Gaia DR4 vertical-force first look and the Euclid stream pilot, which no paper cites.

## Q.11 corner boost and the finite-capacity premise (2026-11-26)

Full paper Q.11, new paragraph "Corner boosts of quantized general relativity". In Chandrasekaran's Lorentzian
quantization of vacuum GR on null cones (arXiv:2611.34924, eqs. 4.12, 5.22, 5.23, 5.39, 5.50), corner boosts are
generated by A/(8 pi G). Continued to a Euclidean angle theta, one channel of area 4 ln2 hbar G_0 gets the weight
exp(-b theta) = K_h(theta) at every angle, so the angular rule is the per-channel form of that generator (the same
equation as hbar G_0 = A_ch/(8 pi b); no new number). The replica weight matches Tr rho_h^n exactly when an N-channel
area sector holds 2^N states: the flat spectrum saturates the Bekenstein-Hawking count level by level, and each level
contributes one to his finite corner trace. His corner state is proportional to exp(-A/4G hbar), so its modular flow
is the boost (an inference; he does not use the term); the lattice Bisognano-Wichmann requirement becomes the
identification of the coarse bond vacuum with that state. Not checked by a fresh session.

Also (same date): Section 1.1 and the Appendix Q finite-capacity evidence paragraph of the full paper, and input 1 of
the compact account, state that finite local capacity holds for vacuum causal diamonds in that quantization (finite-
dimensional Hilbert space, discrete area spectrum, finite corner trace); vacuum only, per-channel area left to the
cell; abstracts unchanged. Lean: new module `Entropic/Extensions20261126/CornerBoost.lean` (channel_boost_eq_rule,
channel_full_turn, sector_replica_iff, level_contributes_one; built locally against Lean 4.35.0 and the pinned
Mathlib, standard axioms only); docstring on `TheoryInputs.finiteCapacity` records the external support and that it
stays a premise; ledger rows C03-44, C15-50, C06-01; addendum `ledger/CORNER_BOOST_FINITE_CAPACITY_20261126.md`.

## Black-hole logarithmic correction; R reproduced from raw profiles (2026-11-26; paper text only)

Full (444 pages), compact and CDT papers synced. No Lean change.
- Full paper F.6, new paragraph "Logarithmic correction": at fixed channel count each sector has degeneracy exactly
  2^N, so the channel count adds no ln A_H term. If the host's long-wavelength sector is Einstein gravity with the
  photon, the one-loop correction is Sen's (arXiv:1205.0971): C = 199/90 with J summed, 77/45 at fixed M and J_z
  (pure gravity 106/45 and 167/90). Chandrasekaran (arXiv:2611.34924) obtains 106/45 from a Lorentzian quantization
  of vacuum GR on null cones. The registered ratio G_vol/G_0 bounds a graviton shift of the area coefficient; a
  separate exterior entanglement term with the cell as cutoff would lower it by about 15%, which the window scatter
  (0.11 to 0.21 in ln R) does not yet resolve. The logarithm rests on the superposition of channel sectors (Q.11a)
  and the host's tensor-sector test.
- Compact: the same conditional statement, with both citations.
- CDT paper, chapter 4: the registered analysis code, rerun on the raw per-sweep profiles of A2c, A5c and B128,
  reproduces R = 0.858, 1.001 and 1.045 to the quoted digits; the area-coefficient bound and the conditional log.
- Also carried from the author's workspace (edits of 23 Nov by another session): the 64k and 128k runs described as
  descending from one state with one parity sign (full J.14, compact, CDT chapter 4), the CDT paper's date, and a
  sentence of F.5 citing the angular rule of Q.11 for the Dorau-Much area input (22 Nov).
- Full paper, Newton coupling stated plainly: abstract (one clause, approved by the author), overview, Section 24.10
  opening, status-table row. The simulated geometry's Newton coupling matches the coupling fixed by the cell count.
- Not verified by a fresh session. The photon coefficient is arithmetic on Sen's eq. (1.2) with n_V = 1; the 15% is
  a lattice estimate (Srednicki method, kappa = 0.295).

## CDT host phase at 128k: registered reading no growth (2026-11-22; paper text only)

Full paper synced (442 pages). The logged continuation of the alpha = 7 runs (RULE_15, fixed before the runs)
extends the 16k and 64k runs by 200,000 sweeps and grows the 64k state to N_41 = 128,000, beyond the crossing the
fitted bifurcation line places near 1.1e5 at the host coupling. Mean central-window alternation of the largest vertex
order: 0.061 +- 0.008, 0.082 +- 0.008, 0.075 +- 0.006 at 16k, 64k, 128k; largest order as a fraction of N_4: 0.0493,
0.0303, 0.0205, growing as N_4^0.59. Registered reading NO GROWTH (1.9 combined errors against the threshold 2;
block errors at 64k and 128k are lower bounds). No condensation at 128k. Reported-only Newton ratios 1.00 (64k,
stationary) and 1.04 (128k, not stationary), inside the J.14 band. Section 24.10, Appendix J.14 and the status row
updated. The abstract loses one sentence, "These tests are small and do not yet measure Newton's constant.", which
could be read as covering the registered connected-host normalization. No ledger row or Lean source changed.

Third pass, same day (full, compact and CDT papers; 442, 48 and 47 pages). The published line is refitted with its
finite-size form: at 128k it lies at 0.337 +- 0.006, above the host coupling by 0.011, a margin comparable to the 0.01
uncertainty of the published points. The full paper now states that margin, gives all three continuation ratios
(0.858, 1.001, 1.045; the 128k window fails stationarity and the width gate), and leaves the phase at 2e5 and above
open; its earlier wording placed 128k plainly beyond the crossing. The compact paper (Section 15.3) and the CDT paper
(new paragraph "Logged continuation and the bifurcation boundary", two tables, two references) carry the same result.

## Transport numbers verified and corrected (2026-11-21; paper text and ledger only)

Full, compact and empirical-results papers synced (442, 48 and 59 pages). The transport numbers of the sixth entry
of 2026-11-20 were checked under a rule written before the check (RULE_56). The driver reproduces a stored run of the
original selection code exactly and all seeds rerun identically. Three statements were wrong and are replaced in the
O.3 paragraph "Transport rate and the lag bound", Section 15, Section 27.1 and the status table of the full paper, and
in the compact and empirical-results papers, which had received the first-pass numbers.
Step times against a paired fixed-scale branch (eight seeds): 0.25, 0.38, 0.49, 0.89, 1.6, 3.1, 4.2 Gyr at 5 to
200 kpc at one proposal per orbit and 0.12 to 2.2 Gyr at three (the first-pass outer values were short by factors of
1.5 to 3.5). The Section 15 bound is `a_fit = εcH(t − 0.66 Gyr)`, an 11% excess of the fitted scale, and a step time
is not that `τ`: with `a₀ = εcH(t)` followed from a settled state the fitted scale at `z = 0.97` equals its
fixed-scale value within 1% from 10 to 50 kpc and exceeds it by 9% and 30% at 100 and 200 kpc (the first pass had
11, 24, 44% at 50, 100, 200 kpc). The statement that inner kinematics bound the contact amplitude at about one
proposal per orbit is withdrawn. N.8: the gap is within 0.7%, and the paramagnet occupation is that of two-level
registers. Ledger row C05-92 and its extraction entry rewritten; correction table added to
`ledger/GALACTIC_TRANSPORT_20261120.md`. No Lean file changed. The compact and empirical-results sources also carry
a cross-paper sweep made by another agent on the same day. Not checked by a fresh instance.

## Stock transport and the lag bound; the cell count as a state count (2026-11-20, sixth entry)

Full paper synced (441 pages). Section 15: the conclusion that a weak bath cannot track and that the rate is free is
replaced. Renewal sets the weights on each slice (new H.4 paragraph: maximum path entropy with slice-dependent
marginals redraws per slice), so the measured lag bounds the transport of stock. New O.3 paragraph "Transport rate and
the lag bound": the contact dynamics run with `a₀(t)` follows a step in `a₀` within 0.29, 0.59, 0.59 Gyr at 5, 10,
20 kpc at one proposal per orbital period, meeting the bound 0.66 Gyr at `z = 0.97` inside 20 kpc, and inside 100 kpc
at three; with `a₀ = εcH(t)` the outer fitted scale at `z = 0.97` exceeds `εcH` by 11, 24, 44% at 50, 100, 200 kpc.
The contact amplitude is bounded from below by the lag bound (O.3 premises, status row Stock selection); Section 27.1
gains a fifth stock-selection test, the outward rise of the fitted scale at `z ≃ 1`. O.3 states the count as the
orientation count of one headless register times the field energy in units of `k_BT_U`. New N.8 paragraph "The
capacity factor and the identity of registers": at fixed one-cell state no one-cell field term on the residual
factor responds; a correlation-only ladder needs supplied terms; the rigid frame requires identical registers.

New module `Entropic/Extensions20261120/CellCount.lean`: `register_state_count`, `field_energy_count`,
`cell_density_count`, `one_cell_mean` (classical finite form). Ledger rows C05-91 (proved) and C05-92 (numerical),
addendum `ledger/GALACTIC_TRANSPORT_20261120.md`, four names added to `scripts/CiteCheck.lean`. The module was written
without a local Lean toolchain and is checked by CI only. Not formalized: the trace form, the H.4 entropy bound,
the exact diagonalizations and every transport number. No result of 20 November has been checked by a fresh instance.

## The response cell stated once as a postulate (2026-11-20, fifth entry; paper text only)

Full paper synced (441 pages). N.8 has a new paragraph, "The response cell as postulated": one postulated object, a
locked group of registers whose tilt is a harmonic ladder of gap `x_P k_B T_H`, and four properties (unbounded
occupation by quanta without identity; Gibbons-Hawking weights on each time slice; one quantum per baryonic field unit
at the O.3 cell density; total occupation on a spherical surface equal to the enclosed stock). The exponential law,
`a_0 = eps c H`, the cap and the direction of stock exchange follow from them, and the specified transfer supplies none
of the four. The three counting rules and two sign cases for the rigidity requirement are merged into one range,
summed grip 3.1 to 8.5 at formation (600 to 1620 registers). The Section 15 growth clause is qualified: first order in
the lag, with a finite-delay branch only for growth by two orders of magnitude. No ledger row or Lean source changed.

## Consolidation of Section 15 and O.3 (2026-11-20, fourth entry; paper text only)

Full paper synced (441 pages). Section 15 states that the effective theory applies the Gibbons-Hawking weights to the
response cell on each time slice, and that a state re-established by relaxation would appear as a lag of `a_0(z)`
behind `H(z)`. The growth clause now says the fit is two-sided and the bound on the lag lapses only where the growth
term cancels the Hubble term, in windows of growth rate narrower than 3% at different rates for different fields.
The O.3 paragraph on the direction of exchange is shortened: the lattice numbers and the separate accounts of
alternatives are reduced to three sentences. N.8 was not consolidated in this pass. No ledger row or Lean source changed.

## Direction of stock exchange as a conditional result; required relaxation rate (2026-11-20, third entry; paper text only)

Full paper synced (441 pages). Appendix O.3 has a new paragraph, "Direction of a single exchange". The effective theory
postulates a constraint at each spherical surface: the enclosed stock equals the total tilt occupation assigned to the
surface. Given that and the bath rates of the ladder, the outward affinity of a prepared state is `x - ln(1+1/n)` for
every configuration of the cells: `-0.205` and `+0.018` at enclosed stock 2 and 5 for `x = 0.2`, zero at `4.517`.
Conserved positive stock on a radial lattice relaxes to the capped law from both sides. The result needs unbounded
occupation by units without identity. A packet-carried oscillator and the director stiffness do not supply the sign,
and the specified transfer supplies neither the tilt number operator nor the constraint. The status row "Stock
selection" reads "stock occupation postulated". Section 15 states that the three bath-temperature epochs hold under
that identification, and that the lag bounds for a static baryonic field require relaxation faster than the mode
frequency by `26` (`x = 3`) and `390` (`x = 0.2`) at `z = 0.97` and by `7` and `110` today, so the ladder rates fix the
direction of exchange and leave its rate open. No ledger row or Lean source changed.

## Appendix T: the matter excess and the formation charge (2026-11-20, second entry; paper text only)

Full paper synced (440 pages). New Appendix T states what produces the conserved baryonic charge on which the formation
map of O.15 acts. T.1: the specified transfer has no reaction that changes baryon or lepton number, and its closure
weights, gluing characters and renewal channel carry no CP-odd bias. T.2: a conditional completion with an added
pseudoscalar and scalar triplet gives the lepton-number-violating coefficient
`κ_W(F) = κ_ν R(F)[1 + iς a_CP (1 − F)]`, whose interference invariant is proportional to `ς a_CP (F₁ − F₂)`. T.3: two
coupling sets reach `η_B = 6.1e-10` at fitted `a_CP = 2.17` and `3.27`; the yield is zero at `a_CP = 0`, reverses with
`ς`, and runs from `1.60` to `−2.26` of the reference as the starting temperature goes from `1.0` to `2.0 T_c`, so the
excess is a fit in the coupling and the thermal history. T.4: the handedness operator `q = J₁·(J₂×J₃)` of the spin-3
cell gives the exact response `−(C_j/3)⟨q⟩ d(1−r)³/dt` with `C_3 = 45/16807`; its sign depends on the record kernel.
T.5: the ratio of committed stock to baryonic mass holds for any value of the excess. O.15, Section 20 and the status
table point to the appendix; six references added. The ledger does not yet extract Appendix T. No Lean source changed.

## Cell specification, third epoch of the bath temperature, exact lag bounds (2026-11-20; paper and ledger text only)

Full paper synced (436 pages). N.8 states the specification of the response cell: the sign of the dipole is a thermal
variable, so the finite-frame numbers are those of a signed axis on the whole sphere; the grip required by the Planck
ratio is `3.1`, `3.6`, `4.3` under three counts of the density of a finite frame (600, 680, 810 registers) and `6.1`,
`7.9`, `8.5` for a dipole held at the down-field end; the ladder condition is a condition on participation,
`N_p = 1/ΣP_i²` in the place of `N`; the terms of the register action between registers do not supply the coordinate.
Appendix L, Appendix O.3 and the status row of the RAR law point to it. Section 15 adds a third epoch,
`f = 1.007 (+0.027, −0.023)` at `z = 0.97` from the MOND-based fit of the MUSE sample (`1.08` and `1.10` from the
dark-halo decompositions of the same galaxies), and states the lag exactly: `τ < 4.1 Gyr` at `z = 0` (the earlier
`6.7 Gyr` was first order in the lag) and `τ < 0.66 Gyr` at `z = 0.97`, both for a static baryonic field. Section 27.3
cites the bounds. The source also carries two wording changes in the colour sector made in the author's workspace on
19 November. Ledger C05-90 notes the numbers. No Lean source changed.

## Bath temperature and the tightened rigidity requirement (2026-11-19, fifth entry; paper and ledger text only)

Full paper synced. Section 15 states the horizon-bath temperature as a measured quantity, `k_BT = f ħH/2π` with
`f = 0.997 ± 0.012` at formation (abundance) and `f = 0.99 (+0.07, −0.08)` today (44 SPARC galaxies with ladder
distances), the exclusion of the surface-gravity temperature of the apparent horizon, and the lag bound `τ < 6.7 Gyr`;
Section 27.3 cites the bound. N.8 states the abundance-tightened rigidity requirement (`κ = Nεx² ≥ 3.1` at formation)
and the tested frames (UV-size frames, horizon registers resident in a cell). Ledger C05-90 notes the numbers. No Lean
source changed.

## Response ladders and bulk equipartition (2026-11-19, fourth entry)

`Entropic/Extensions20261119/Ladders` (2 theorems): `T_U/T_H = εx²` (`unruh_ratio`), so the harmonic requirement on
a locked group reads as its summed Unruh grip exceeding about `2.5 k_BT_H`; bulk-equipartition counts, `E/(½k_BT)`, of
the mutual field at `T_H` and of the baryonic field at `T_U` give `n(1+n)εx²` ladders per displaced nat, the O.3
density (`ladders_per_nat`). Ledger: new row C05-90. The full paper is synced to the version in which N.8 states the
measured rigidity requirement and identifies the equipartition premise with bulk equipartition (Padmanabhan 2012),
and Section 20 restricts single occupancy to each source's own commitment (38 SPARC points exceed 1 + 1/ε). J.14 now
reports the vertex-order alternation at the registered 32k and 64k volumes and that the published bifurcation line runs
nearly parallel to the α = 7 count line.

## Equipartition over the tilt polarizations (2026-11-19, third entry)

`Entropic/Extensions20261119/Equipartition` (5 theorems). For `m` tilt polarizations, `q` field units per quantum and
O.3 matching coefficient `λ`, the mean mutual field energy per cell is `Θ(1+qmn)/(2qλ(1+n))` (`cell_energy`); it is
`mΘ/2` for every occupation if and only if `λ = 1` and `qm = 1` (`equipartition_iff`), and the mean response is then
`1 + n` (`mean_response`), the exponential law, from the two tilt polarizations of N.8 with half a field unit each.
A mass with `2πMcR/ħ` displaced nats has `ħ/(2πcR)` per nat, the N.8 horizon nat (`displaced_nat_mass`), and
`n_nat k_BT_U = g²/(4πG)` (`holographic_equipartition`). Ledger: new rows C05-88 and C05-89; C05-87 note updated. The
full paper is synced to the version in which N.8 derives the half unit from the O.3 half-Θ rule read per
polarization, with the abundance and SPARC measurements, and Section 20 reads single occupancy through the horizon
nats of N.8 and the per-defect exclusivity of Section 3.2. A consistency sweep then updated the O.3 field-unit sentence,
the premise of the Section 15 RAR derivation and the per-ladder counting of Section 20, and the premise sentences of
the compact paper (with one sentence on the cap) and of the empirical-results paper (sections 1 and 2). Built with `lake env lean` against the Mathlib cache. The equipartition identification, single occupancy and
the numerical measurements `λqm = 0.997 ± 0.012` and `qm = 0.991 ± 0.029` are inputs or data.

## Response-cell density and the single thermal ladder (2026-11-19, second entry)

`Entropic/Extensions20261119/CellDensity` and `Polarizations` (12 theorems) formalize the statements added to O.3 and
N.8 of the full paper on 19 November 2026. `CellDensity`: the O.3 equipartition density gives half a `k_BT_H` per cell
equal to the mutual field energy (`half_theta_mutual`); with the lever and the register grip, the grip of one cell is
`(4π/g) ħc/L_* / C_E(x)`, so in the deep regime every cell grips the baryonic field with `1.694 ħc/L_*` (`cell_grip`);
the density over the bulk density of horizon nats is `(2/3)ε²x⁴n(1+n)` (`horizon_fraction`), and `x⁴n(1+n) ≤ 24`
(`x4_einstein_le`) keeps it below one for `ε ≤ 1/5` (`horizon_bound`, `eps_le`); the two-polarization thermal tilt
spread is `(1 + 2n)/(εx)` (`tilt_spread`). `Polarizations`: the three rigid-frame responses `1/(1 − e^{−x})`,
`coth(x/2)` and `coth x` (`one_ladder`, `two_ladders`, `two_ladders_coth`, `zero_m`) and the factor four in the deep
scale (`deep_scale`). Ledger: new rows C05-86 and C05-87. Built with the pinned Lean 4.35.0 against the Mathlib cache;
the 12 names depend only on `propext`, `Classical.choice` and `Quot.sound`. The equipartition matching of O.3, the
single ladder per cell and the SPARC comparison are inputs.

## Angular rule, host couplings and cavity ensemble (2026-11-19)

`Entropic/Extensions20261119/` (three modules, 17 theorems) formalizes statements added to the full paper on 18 and
19 November 2026. `AngularRule`: a positive, continuous, multiplicative wedge factor with `2k(2π) = 1` is
`e^{−θ ln 2/(2π)}` (`flat_subdivision_fixes_rule`, through the Cauchy step of `BlackHole.lapse_is_power`); any other
amplitude leaves a flat hinge with log-weight `ln 2 − 2πb'` (`wrong_amplitude_weight`); the hinge weight is exactly
linear in the deficit (`hinge_linear`); the amplitude is `AppQ.bH` (`bFlat_eq_bH`). `HostCount`: with the counting
identities of causal triangulations, the hinge traces give `κ₀ + 6Δ = 2r ln 2` whatever the per-simplex factors
(`logW_counts`, `einstein_coefficient`, `six_ln_two`), the angular amplitude sets `Δ` (`delta_from_amplitude`), and a
centring term moves the couplings along `κ₀ + 6Δ = const` (`centring_shift`). `Cavity`: the reduced weight
`τ(1 − √(1−x)) − x²` has its coexistence point at `τ = 32/27`, `x = 8/9` (`F_critical_nonneg`, `F_critical_zero`,
`gas_wins`, `cap_wins`, `coexistence`), stationary caps need `τ ≤ 8√3/9` (`stationary_bound`), and a boundary weight
leaves the equilibrium temperature at `T_H` only when it vanishes (`unbiased_boundary`). Ledger: C03-44 and C15-50
updated; new rows C05-84, C05-85, C10-115, C10-116; notes in `ledger/ANGULAR_RULE_HOST_CAVITY_20261119.md`. Each
module was built with the pinned Lean 4.35.0 on Linux against the Mathlib cache and the modules it imports; the 17
cited names resolve and depend only on `propext`, `Classical.choice` and `Quot.sound`. The angle-locality of the
wedge factor, the counting identities and the reduced cavity weight are inputs.

## Direction records, clock attachment and scale-chain tests (2026-11-15)

`Entropic/Extensions20261115/` (five modules, 56 theorems) formalizes the statements added to the full paper on
15 November 2026. `DirectionRecord`: for the four port phases of a Bloch wave on the diamond bonds, the Wilson
function is the direction record, `W = (3/2)|V|² = 8(1 − |f|²/16)` (`wilson_identity`), `W/8` is the weight of the
port vector outside the symmetric state (`direction_weight`), the hop is `−it σ·V` (`hop_eq_sigma_dot`, `hop_det`),
`W ≤ (8/3)|k|²` (`wilson_le_sq`), and the sum of cell projectors `Σ_b (I − P_b)` acts on a Bloch wave as `W/2`
(`record_symbol`), which gives the renewal decay generator and `γ_W = (d/4L_*) s` (`decay_symbol`, `gammaW_eq`).
`ClockCoupling`: `d/L_* = 1.07306…` and `γ_W = 0.26826…` from the C.8 volume identification (`bond_length_value`,
`gammaW_value`); a change of background by an admissible field leaves the relaxed total field and its minimum
unchanged (`relaxed_field_invariance`); the offsets of the four clock-attachment rows against the references
(`independent_row_offsets`, `renewal_triangle_offsets`, `reference_between`); one-loop running through fixed
thresholds carries a shift of `α⁻¹(μ_*)` unchanged, so `Δ ln Λ₃ = −(2π/9)Δα⁻¹` (`runChain_shift`,
`scale_sensitivity`) with ratios `0.51` and `4.1` (`scale_ratios`). `ScaleChainTests`, on the certified brackets
of `Spine` and `AppCDE`: the measured `G` selects a return coefficient in `(7.02, 7.04)` with one-σ ends near
`6.60` and `7.46` (`return_coefficient_fit`), seven is the only integer `n ≥ −200` within two σ
(`return_integer_unique`); the tau mass selects a second-shell coefficient in `(0.286, 0.288)` with ends near
`0.277` and `0.297` (`second_shell_fit`), and `2/7` is the only rational with denominator at most eleven within
one σ (`second_shell_rational_unique`); the muon offset at tenfold precision is `5.34…5.37σ` (`muon_forward`).
`ChainConstant`: the C.8 calibration at `m₄ = 2.3219` and at the fixed-exponent fits (`calibration_23219`,
`calibration_fixed_exponent`). `LabelRing`: `Tr (NT)^q = Tr T^q` for even `q` (`orientation_even`) and
`½ ln(27/8)` (`tree_density`). Ledger: C01-04, C01-05 and C01-17 updated; new rows C01-64, C03-175, C03-176,
C05-83, C10-105 to C10-114; notes in `ledger/CLOCK_AND_SCALE_CHAIN_20261115.md`. Each module was compiled with
the pinned Lean 4.35.0 on Linux against the Mathlib cache and the modules it imports; the namespace audit reports
zero nonstandard axioms and all 44 cited names resolve. The matched couplings, the chain constants and the
measured values are inputs; the clock attachment, the Wilson-mass identification and the Section 27 forecast
probabilities are not formalized. This entry also adds `ledger/INVERSION_GLUING_20261114.md`, which the entry
below cites.

## Inversion gluing (2026-11-14)

`Entropic/InversionGluing/` (two modules, 57 theorems) identifies the diamond graph with the cell complex
developed by point inversions through face centres. `Core` has no imports: the development (`develop`), the
closure rule (`closed_iff_balanced`: a word closes exactly when every port is used equally often from the two
orientation classes), the classification of closed six-words as three-port hexagons (`six_ring_iff`), and the
integer form of the statement that regular mirror-glued cells close no ring (`cheb_ne_pow`). `Bridge` proves
that `DiamondGreen.dNbr` is that neighbour rule (`embed_nbr`, `embed_injective`, `embed_walk`), keeps the
half-turn frame transport of `AppP.Num.mirror` (the plane reflection is its negative), and gives
`inversion_vacuum_compatible` and `joint_with_effective_model`. Ledger: C07-101 (girth), C07-128 to C07-133,
C03-157 and C07-107 rescoped; notes in `ledger/INVERSION_GLUING_20261114.md`. Both files were compiled with
the pinned Lean 4.35.0 on Windows against the existing build; the selection of the inversion vacuum by the
host dynamics is not formalized.

## Contact ledger, release ledger and redshift law (2026-10-29)

Three modules port the general parts of the 2026-10-26 held-out-test formalization, restated on the existing library. `Entropic/ContactLedger.lean`: for any sequence of proposed stock contacts under the acceptance rule and work register of Appendix O.3, kinetic energy plus register changes only by credits, the register never goes negative, heating is bounded by the initial register plus credits, and once both are spent the stock cannot end hotter (`run_heating_bounded`, `spent_register_no_heating`); the mismatch never rises. `Entropic/ReleaseLedger.lean`: committed plus released stock is conserved, the vacuum density is nonnegative and one-signed, `I_rel ≥ F(1)`, and some release happens at `a³ ≤ F(1)/I_rel`; for the paper's reference history (`F(1) = 0.6633922061`, `I_rel = 94.2116`) some release precedes redshift 4.2 (`reference_history_releases_early`), and for the standard-configuration fit (`I_rel = 92.327`) redshift 4.18 (`fitted_history_releases_early`). `Entropic/RAR/Redshift.lean`: with `a₀(z) = ε c H(z)` in `GalacticLaw.gObs`, the boost at fixed baryonic acceleration rises with `H(z)`, `cH/a₀ = 1/ε` at every redshift, and the deep-regime Tully–Fisher zero point moves as `M(z)/M(0) = H(0)/H(z)` (`btfr_redshift`). The held-out record itself, with its 2026-10-26 numbers and the two flags checked on 2026-10-29, is archived in [held-out record](verification/heldout_bestfit_2026-10-26.md).

## Regge graviton (2026-10-28)

`Entropic/ReggeGraviton/` (sixteen modules) proves the graviton step of Appendix H.10 at quadratic
order for a regular metric-Regge lattice, with the lattice symbol computed rather than cited. On the
Freudenthal–Kuhn triangulation of `ℤ⁴` (24 simplices per hypercube; the length-Regge lattice of
Dittrich et al., arXiv:2105.10808, not the centrally subdivided lattice of the cited symbol), the
quadratic Regge action reduces, after the four body diagonals are integrated out (`KC_eq`,
`Kred_schur`), to a Hermitian symbol on metric perturbations with `ε⁻² Kred(εk) → KEH(k)`
(`symbol_limit`), the Fourier kernel of `(√g R)⁽²⁾` (`KEH_quad`). So `∑_t A_t ε_t = ½∫√g R` at quadratic
order with coefficient exactly 1. In Frobenius-normalized coordinates the transverse-traceless
polarizations are an eigenspace with eigenvalue `−¼|k|²` (`KEHg_TT`), and the lattice operators converge
to the linearized Einstein operator in the strong-resolvent sense (`regge_strong_resolvent_normalized`).
The one input not derived in Lean is the exact flat Hessian of one Kuhn simplex (`hzL`). Record, the
independent review and the scope: [Regge graviton](verification/regge_graviton_2026-10-28.md).

## Effective dynamics and cluster extensions (2026-10-23)

Six modules under `Entropic/Extensions20261023` add 119 explicit theorem declarations to the import graph. The status table below counts them. The normal pinned Lean 4.35 build and module-based axiom audit include all six modules. Their earlier standalone checks used Lean/mathlib 4.19. See [extension scope and provenance](verification/extensions_2026-10-23.md) for the distinction between conditional mathematics and empirical calculations.

## Stock settling and finite renewal (2026-10-23)

Two modules address open points from an external review. See [scope and reading](verification/settling_renewal_2026-10-23.md).

- `Entropic/FiniteRenewal.lean`: Kac's return-time identity for any finite reversible dynamics, and a finite shift register whose readings have the product law on every window up to its length (ensemble over register states). The charged-lepton shell load 720^N holds exactly without memorylessness. The G_* chain does not transfer as derived: every finite reversible renewal is periodic with entropy rate zero, which the maximum-entropy-rate selection of App. H.4 rejects.
- `Entropic/StockSettling.lean`: any schedule of central pair contacts conserves linear and angular momentum; reversible maps preserve fine-grained Casimirs; on a signed work ledger the population at supply exhaustion does not depend on the contact rate; and with work proportional to σ² the settled fraction is min(1, σ_c²/σ²). The σ² scaling and the fixed supply per unit stock are stated hypotheses.

## Diamond-lattice Green function (2026-10-27)

`Entropic/DiamondGreen/` (six modules) closes the source-side lattice constant of Appendix C.5. Proved
unconditionally: the manuscript's Brillouin-zone integral `(2π)⁻³ ∫ 4/(16 − |1 + e^{ik₁} + e^{ik₂} + e^{ik₃}|²)`
equals the walk series of `[(4 − A)⁻¹]₀₀` (`greenDiamond_eq_integral`); on one sublattice two diamond steps
are `4 + (fcc step)`, so closed diamond walks of length `2n` number `∑ₖ C(n,k) 4^(n−k)` closed fcc walks of
length `k` (`dWalks_even`) and `G_tet(0) = P_fcc/3` (`greenDiamond_eq`); `G_tet(0) < ∞` (`greenDiamond_lt_top`);
the fcc integral representation of `P_fcc` (`returnFCC_eq_integral`); and the enclosure
`0.44822039438838 < √3/(4 agm(1, cos 15°)²) < 0.44822039438839` (`watsonAGM_bounds`). One classical result
is cited as a hypothesis, `WatsonFCC`: Watson's 1939 evaluation of the fcc integral, in Gauss's AGM form.
Given it, `G_tet(0)`, `S₀ = 3 ln 2/(32π G_tet(0))` and the source amplitude `ln(7/6)/(π G_tet(0))` are
bracketed (`manuscript_Gtet`, `SInfCell_bounds`, `source_amplitude_bounds`). Scope and independent
checks: [diamond Green function](verification/diamond_green_2026-10-27.md).

## Assumption compatibility (2026-10-23)

**Standalone build.** The compatibility result is its own Lake target and CI job:

```sh
lake exe cache get
lake build Compatibility
lake env lean scripts/CompatibilityAudit.lean
```

`Compatibility.lean` imports `Entropic.Compatibility.All` and `Entropic.Completion.All`, so the target builds 33 of the library's modules and nothing else. The audit checks every theorem in `Entropic.Compatibility` (147) and `Entropic.Completion` (228): none depends on an axiom beyond `propext`, `Classical.choice` and `Quot.sound`. It also prints the axioms of the three existence theorems, `effective_assumptions_compatible`, `spatial_history_assumptions_compatible` and `global_effective_assumptions_compatible`. Log: `verification/compatibility_audit_2026-10-28.log`. The `compatibility` badge above tracks this job.

`Entropic/Compatibility` proves `Nonempty EffectiveModel` (`Entropic.Compatibility.effective_assumptions_compatible`): one structure carrying the native closure root η and ε, the 1680-state Gibbs histories, the 720-state shell cycle, a finite positive stock shared by reconstruction, redistribution and nonzero reciprocal Newton forces, and an explicit expanding homogeneous Einstein solution with positive energy transfer, tied to the finite model through the same mass budget. It also proves that a fixed finite faithful archive and an exact dense-core RAR profile are each impossible. This is an effective subsystem, not a consistency proof of the full theory: the finite force system is not embedded in the expanding metric. `Entropic/Completion/InfiniteHistory.lean` gives one probability space for all integer times with the native Gibbs marginal and a measure-preserving reversible shift. Provenance and scope: [compatibility record](verification/compatibility_2026-10-23.md).

The completion modules extend this to `Nonempty GlobalModel` (`Entropic.Completion.global_effective_assumptions_compatible`): the exact native rooted history measure with the unique native η, and a global inhomogeneous clock/stock family with positive baryons, donor and retained stock, active release, radial contrast at every epoch and unbounded future proper time. The local pressure equations, density and volume evolution and component positivity are kernel checked; the coordinate Einstein-tensor reduction is checked separately in SymPy (`tools/completion_metric_check.py`). `Obstructions`, with `Compatibility.exact_dense_core_isEmpty`, records four incompatibilities (fixed finite archive against recoverable IID history, positive stock against the exact raw dense-core profile, one exchange vector against distinct streams, and bare against physical G without matching). `GlobalFloor.current_floor_fails_global_domain` proves that its first floor constant leaves the depletion-action domain; the selected-action certificate is local in time. This is not a microscopic or full-theory compatibility proof. Provenance, the 27 obligations and the global-floor candidate: [completion record](verification/completion_2026-10-23.md).

`Entropic/FourItems` adds two follow-up modules. `Streams`: a covariant 1+1 source/force decomposition for multistream exchange with energy conservation, positive internal allocation, an explicit two-stream witness and Bianchi-I constraint propagation (the Bianchi-I metric reduction is checked in SymPy, `tools/fouritems_bianchi_tensor.py`). `Selection`: matching underdetermination when the selected C.5 premise is omitted, affine kernel-normalization degeneracy, reversible energy-preserving swaps, and finite compensating-register bounds for an energy-conserving reset. These are not physical-selection proofs and contain no bound galaxy or native gravitational state. Record: [four open items](verification/fouritems_2026-10-23.md).

## Halo envelope premises (2026-10-24)

`Entropic/MicroEnvelope3D.lean` (GPT, ported) gives the pressure and depletion-floor identities, a weighted Schur bound and the matched-family stability margins of the isentropic envelope. `Entropic/EnvelopePremises.lean` separates its premises: the exponent γ = 2 is the stiffest member of the warm family that stays causal at every density (`causal_iff`, `stiff_limit`); a universal pair kernel has bounded range across compositions (`pair_coefficient_bounds`), so the matched coefficient ζ ∝ M_b must be a state label; matching gives `g(a) = 2η(1+η)a₀` and a closed-form envelope solution and stock (`envelope_mass_matched`); a stock reaching radius L needs a stock-to-baryon ratio of at least (L/r_M − 1)/2 (`stock_ratio_lower_bound`); and the retained and detected baryon fractions `k/S` and `(1+k)/(1+S)` are distinguished (`retained_fraction`, `detected_fraction_formula`). Scope and the weak-lensing comparison: [envelope premises](verification/envelope_premises_2026-10-24.md).

## Electromagnetic extension (2026-10-24)

`Entropic/Electromagnetism/` holds the algebra behind Appendix S of the manuscript, in seven modules with 105 theorems. `Gauge` and `Spectrum` cover the charged hopping and Gauss-law algebra, closed-graph neutrality, the rotor shift identity on sequences, and the lattice Maxwell symbol with exactly two transverse directions at nonzero momentum. `Mechanisms` covers projective phase freedom, the finite-matrix rotor obstruction, Gaussian square completion, the composite Berry connection's vanishing linear term and the leading loop coefficient. `NativeSelection` covers the native bridge traces and its common-average coefficients, the aligned exchange spectrum and the empty fermion vacuum. `Coupling` covers the commutants, central-transfer freedom, response algebra, the diamond matching condition and the unified-normalization scale bound. `Stiffness` covers the algebra of S.9 and S.10: the cubic invariant and mean-field coupling of the native gluing, the bound keeping its induced stiffness below the compact $U(1)$ deconfinement value, the lepton bound $\alpha^{-1}<33$, the $SU(2)_L$ coefficient and the positivity of an asymptotically free inverse coupling, and the Haar-averaged transfer eigenvalue $1-2(1-k)/(d+1)$ with its color instance $13/14$. `ReadableLink` covers the qutrit-qubit link as the candidate electroweak record: its central charge acts on the link as $3-2=1$, giving hypercharge $1/6$; a cube root of unity on the qutrit has determinant one, acts on the link as $\omega$ and is invisible to every conjugation channel (triality); the isotropic channel compressed to a two-dimensional support keeps its traceless multiplier, so a qubit record carried through the color channel gets $13/14$, a pinned record gets $1$, and the required $SU(2)_L$ multiplier $0.94915$ lies strictly between; the read cap $d_1d_2\le6$ enters as a named hypothesis citing Størmer, Woronowicz and Choi. The operator relations are hypotheses: the modules do not derive electromagnetism from the native vertex, fix the electric charge, or select a Coulomb phase. Scope: `ledger/ELECTROMAGNETISM_20261024.txt`, `ledger/EM_STIFFNESS_20261024.txt` and `ledger/READABLE_LINK_20261025.txt`.

## Contact selection (2026-10-24)

`Entropic/ContactSelection.lean` gives the statistical and mechanical identities behind a stock-contact selection rule. It does not give a microscopic exchange operator, a rate, a cluster gate or halo formation. The Section 15 gap function is the relative entropy of geometric distributions: it is nonnegative and vanishes at the Bose occupation (`boseGap_eq_relEnt`, `relEnt_nonneg`, `boseGap_at_nStar`), with curvature `1/(n(1+n))` (`boseGap_second_derivative`). The quadratic field mismatch `(δg)²/8πG` is its Gaussian limit exactly under the equipartition condition `𝒩Θ = g_b² n(1+n)/4πG` (`equipartition_matching`). Local detailed balance suppresses uphill transitions as the bath temperature goes to zero (`uphill_rate_vanishes`). A symmetric mobility on orbit populations never raises the functional (`symmetric_flow_dissipates`), and pair impulses along the separation conserve momentum and angular momentum (`pair_impulse_conserves_angular_momentum`). The module also holds the algebra of the stiff-coupling amplification (`stiff_coupling_amplification`), the Vlasov–Poisson acceleration scaling (`vp_acceleration_scaling`) and the counterexample to clip-and-renormalise (`clip_renormalise_not_minimal`). Thirteen statements are ported from GPT's contact-bridge note. Section 3 adds eight identities used by the cluster and galaxy sections of the manuscripts: the enclosed stock-to-baryon ratio equals the occupation (`occupation_is_enclosed_ratio`), the budget clip is optimal and monotone (`clip_optimal`, `clip_monotone`), the weak-lensing stock bound (`lensing_stock_bound`), arithmetic checks on the X-COP comparison (`field_response_misses_clusters`, `cohort_between_xcop`) and on the redshift test (`redshift_ratio_precision`), and the bookkeeping statement `no_cells_no_bias`. Section 4 adds the response-cell energy reservoir: in the Rayleigh-Jeans regime the cell energy density is `g a0 (1+x)/4πG` (`cell_energy_density_RJ`), which gives `V_f²` per unit supported stock in the deep regime (`cell_reservoir_deep`), and a numerical bound on the X-COP core reservoirs (`cluster_core_reservoir_small`). Cluster protection is a premise, not a theorem: observed-cluster runs of the ungated rule rearrange cluster stock. Scope: [contact selection](verification/contact_selection_2026-10-24.md).

`Entropic/RAR/Pendular.lean` gives the algebra of the Section 15 response cell read as the horizon-thermal tilt mode of the transverse frame, with lever `ℓ = g_share,eff c/H`. A pendulum potential `M g ℓ (1 − cos θ)` has `ω² = g/ℓ` (`tilt_frequency_sq`). With `x = 2πω/H` (a definition: `ħω/k_BT_H` at `T_H = ħH/2πk_B`), `x² = g/a₀` with `a₀ = g_share,eff cH/4π²` (`gap_sq`, `gap_eq`), `x = 1` exactly at `g = a₀` (`unit_gap_iff`), the projected-field gap is `x√cos δ` (`gap_tilt`), and the excess `g·n_B(x)` lies between `√(g a₀) − g/2` and `√(g a₀)` (`excess_bounds`). A local relativistic director tilt, `ω = c/ξ`, has a horizon gap above one for every `ξ < 2πc/H` (`local_mode_frozen`), and it matches the cell gap only when `ξ² = c²ℓ/g` (`coherence_length`). The Unruh form is `x² = (2π)²(g/c)/(κH)` (`gap_unruh`). The tilt-mode identification, its horizon thermalization and the lever are physical premises (ledger C02-04) and are not derived here. The thermodynamic lever gives the algebra of the lever coefficient: a static frame holding an oriented record of entropy `s` at the Unruh temperature of the projected field has free energy `−s T_U cos δ` and pull `s T_U (1 − cos δ)` (`grip_free_energy`, `grip_stiffness`); with the register enthalpy `S k_B T_H` as inertia at the arm `c/H`, `ω² = g/((S/s)c/H)`, so `κ = S/s` (`thermo_lever`, `thermo_gap_sq`). The RAR window excludes `s = ln 2` and `s = 3/2` and contains one nat (`one_bit_excluded`, `three_halves_excluded`, `one_nat_allowed`), and `S = βU + ln Z` with `βU = 3/2` gives the transverse pair exactly one nat (`closure_split`). The Unruh reading and the one-nat record are premises.
