# The release label: what the paper fixes, and the one rule it does not

13 December 2026. Claude, at Jake's request ("try deriving the label rule from the carrier definition and the O.15
ledger"). Research note. No manuscript, registration or simulation was touched. Criteria were written first
(`READINGS.md`). Scripts: `consequences.py`, `toy_kernel.py`; outputs beside them.

## Status (13 December 2026, evening)

**Reviewed, not adopted.** After Astra's review, Jake decided to keep the papers' existing treatment: the prediction,
the falsifiers and all numbers stand, and Rule A is not adopted. This note is kept as a sensitivity analysis and an
alternative reading of the label. The one manuscript change was to carry the label-definition uncertainty already in
the empirical paper (05_cosmology.tex, lines 705-708: H0 = 69.3 +- 5.3) to the three places in the full paper that
quote 69.3 +- 2.1 (Introduction, Section 27, Appendix O.12). Script and record: `qualifier/`. Open for later
simulation: O.14 names substantial pre-gate identity loss as a falsifier while O.12 reports about half the label
information gone at entry; a feedback-resolved run with an independent mixing history has to settle it.

## Verdict

1. Two of the three open choices follow from statements already in the full paper. The retained observable is the
   matter record, which for relaxed gas is the well it sits in, so no spatial grid enters. The label cannot be
   finer than that record at the time it is read, so octants of smooth gas are not labels.
2. The third choice does not follow: **when the label is read**. Gas that has already mixed in a well before that
   well can retain gas either (A) has merged its sources into one, with nothing owed later, or (B) has lost its
   identity, with the release owed and paid when the gas is first retained. The paper has sentences on both sides.
   Grade by `READINGS.md`: NEEDS AN ADDED RULE. Rule A is the closer fit and is my recommendation.
3. Consequence, computed after the reading was fixed: the existing measurement reads labels one dynamical time
   before entry, which lies between A and B, and the agreement of the independent chain with the data
   (I_rel = 95.5 against 94.2, H0 = 69.3) depends on that lookback. Sliding the entry loss from zero to one moves
   H0 from 61.9 to 74.5 at a fixed tail. Under rule A the chain reproduces the data only if distinct material relaxes
   into the common pool in about one dynamical time. Under rule B it overshoots.

## 1. What is open

Section 20 and O.10 to O.12 price released stock by eps_mix = 1 - I(A;Y)/H(A), "with A the Lagrangian progenitor
label and Y_t the retained coarse baryonic carrier". O.14: "the label definition must be fixed independently".
The measurement in `02 Research/Release zoom/kmix.py` uses stand-ins:

| Object | Stand-in in the measurement |
|---|---|
| A, structured gas | friends-of-friends group `LOOKBACK` (1.0) dynamical times before the host first exceeds the gate |
| A, unstructured gas | octant of position about the progenitor at that time |
| Y | shells times octants, cubes of R_vir/2, cubes of R_vir/4, scaled with the host |
| reading time | one dynamical time before entry; two in the `lb2` variant |

In the saved runs 25 to 60 percent of each cohort is unstructured gas labelled by octant (41 to 65 percent with
the two-dynamical-time lookback), and cohorts hold 223 to 2,358 gas particles.

## 2. What the paper's statements fix

**2.1 The retained observable is the record, and relaxed gas records only its well.**
Section 18 (also listed in O.3 as a premise that "serves both sectors"): a carrier's records are its condensed
baryons; "shock-heated gas whose cooling time exceeds its dynamical time relaxes to the Gibbs state of its potential
and holds no record independent of that potential". Baryons are identical particles, so a tracer label on a gas
particle is a record only while a macroscopic difference carries it. Hence Y_t has these classes: the relaxed pool
of the well (one class), each gas clump still bound to a potential of its own, each condensed object, and gas not
yet relaxed. Position inside the relaxed pool is not a record. O.10's "resolved regions" is the stand-in for this.
Grade: follows from an existing premise; O.10's operational sentence needs rewording.

**2.2 The label cannot be finer than the record when it is read.**
O.10: the pin "is supported while matter records continue to distinguish that progenitor". A distinction that no
matter record holds supports no separate pin, so A is a function of the record at the reading time. Then
I(A;Y) = H(A) at that time and the kernel starts at zero (`toy_kernel.json`, check 1). Octants of unstructured gas
are finer than the record of 2.1 and are not labels. Grade: follows.

**2.3 Unstructured gas is one class.**
Any finer division needs a length or a mass. As that scale goes to zero the information ratio is governed by the
unstructured gas alone, whatever its mass share, which is discontinuous in that share. One class is the only choice
without a scale. Grade: selected, not deduced. Sensitivity: the time for the kernel to reach 63 percent is 0.56 to
0.76 of the relaxation time with one class and 0.83 to 0.94 with many (`toy_kernel.json`).

## 3. What they do not fix: when the label is read

Below the gate, wells merge and their gas relaxes together. By 2.1 the matter record then no longer separates the
sources. The gate forbids release there (O.8 bound, O.9, O.10). Two completions:

**Rule A, merge.** Sources that matter records no longer distinguish are one source. Nothing is owed. Labels are
read when gas enters a retained well, and release prices only what is lost after that. K(0) = 0.

**Rule B, owed.** The identity is lost when the gas relaxes, and the stock is released when that gas is first held
by a retained well. Relaxed gas is released on entry. The information ratio is replaced by the relaxed mass
fraction. Any variant that counts distinctions lost before entry needs a start time, and the only start time that is
not a chosen scale is formation, which gives rule B.

A fixed lookback is a chosen scale and fails `READINGS.md`.

| Sentence of the paper | Rule A | Rule B |
|---|---|---|
| O.10: "First assembly starts the common-well mixing clock; it is not itself the carrier-failure event." | holds | fails for gas already relaxed |
| Section 20: "First eligible assembly starts the mixing clock rather than causing instantaneous release." | holds | fails |
| O.9, O.15: labels may be preserved, released or merged; blocks have two states (a = 1 or 0) | uses merge | uses none of the three until entry |
| O.12: "coverage is not the observable used in the release law" | holds | the observable becomes the relaxed fraction |
| O.10: the condition "fails when gas from several sources is irreversibly mixed into one retained bound object and the baryonic record no longer resolves progenitor membership" | holds if "several sources" means sources distinct at entry | holds literally |
| O.10: the stock "is orphaned when its clock carrier ceases to exist as a distinguishable matter subsystem" | the merged system is the carrier | holds literally |
| O.14: "Substantial pre-gate identity loss ... falsifies this extension" | must be reworded: such loss merges labels | must be reworded: such loss is paid at entry |

No reading satisfies every sentence, so the choice is an added rule. Rule A contradicts one sentence, the O.14
falsifier, which the paper's own measurement already strains: with labels read one dynamical time early, about half
of the label information is gone by entry, and that loss is before the gate by construction. Rule B contradicts
three or four. Rule A uses only operations the ledger already has.

Proposed sentence for rule A (for approval, not applied): "Sources that matter records no longer distinguish are
one source. The label of a baryon is read when it enters a retained well, and gas bound to no structure is one
source."

## 4. Consequences (computed after section 3 was written)

`consequences.py` reruns the saved chain of `02 Research/Retention gate from feedback simulations 2026-10-31`
(same code, seed and trajectory count; the six stored kernel values are reproduced with zero difference) at the
Renaissance occupation gate. The likelihood requires I_rel = 94.2 (h = 0.689).

| Kernel at the occupation gate | I_rel | h |
|---|---|---|
| Six measured kernels (entry loss 0.53 to 0.70, tails 2.2 to 4.9 t_dyn) | 92.3 to 97.4 | 0.685 to 0.698 |
| Entry loss 0, tail 2.7 | 68.1 | 0.619 |
| Entry loss 0.25, tail 2.7 | 80.2 | 0.653 |
| Entry loss 0.5, tail 2.7 | 92.3 | 0.685 |
| Entry loss 0.65, tail 2.7 | 99.6 | 0.704 |
| Entry loss 1 | 116.5 | 0.745 |
| Rule A with the six measured tails | 52.7 to 72.8 | 0.573 to 0.632 |
| Rule A, single rise with time 0.5 / 0.75 / 1 / 1.5 / 2 t_dyn | 101.1 / 95.3 / 90.3 / 82.1 / 75.5 | 0.707 / 0.693 / 0.680 / 0.658 / 0.640 |
| Rule B, rise time 0 / 0.1 / 0.2 / 0.3 t_dyn | 116.1 / 112.7 / 109.5 / 106.5 | 0.744 / 0.736 / 0.728 / 0.721 |

- The entry loss is set by how early the labels are read. At a fixed tail it moves H0 from 61.9 to 74.5. The value
  that reproduces 94.2 is 0.54; the stand-in with a one-dynamical-time lookback gave 0.53 to 0.70. The paper varied
  the lookback from one to two dynamical times and reported +9 percent.
- Rule A needs an equivalent single rise time of 0.81 t_dyn (0.46 to 1.25 for I_rel within 8 of the target). With
  2.3 this is a relaxation time of the distinct material of about 0.9 to 1.4 t_dyn. The measured tails are 2 to 6
  t_dyn, but they come from tracer positions on a grid with labels read early, which 2.1 and 2.2 replace. With those
  tails unchanged rule A gives H0 of 57 to 63.
- Rule B stays above 102 unless the rise time exceeds 0.46 t_dyn. With relaxed gas released on entry it gives H0
  near 73 to 74 at this gate, against the 68.9 its own CMB fit requires. At a sharp gate of 10^8 solar masses it
  gives 94.7 at a rise time of 0.2 t_dyn.
- The gate and the kernel are degenerate: each rule can meet the target at some gate. The occupation gate was fixed
  from published simulations, so under that gate the test falls on the kernel.

## 4a. Claims in the papers that use the six measured kernels (added after a full-source search, same day)

The six kernels, with their entry loss of 0.53 to 0.70, enter more than the chain value of H0. A search of the
full source for every use gives:

| Claim | Where |
|---|---|
| Omega_Lambda = 0.709 +- 0.02 against 0.707, "with no input adjusted to the vacuum density" | Full: Introduction, Section 20, Section 26 table, O.12 |
| H0 = 69.3 +- 2.1 from the baryon density alone | Full: Introduction, Section 27.3, O.12. Empirical: Section 8.11 |
| a_0 = (1.27 +- 0.04)e-10 "with no fitted dark-sector parameter" (a_0 = eps c H0 with that H0) | Full: Introduction, Section 15, O.12 |
| The frozen history: four cosmological parameters against six, Delta chi^2 = +1.07 and -0.28, Delta AIC = -2.9 and -4.3, H0 = 68.42, a_0 = 1.249e-10 | Full: Introduction, Section 15, Section 20, Section 26 table, O.12. Empirical: lead of the cosmology section and its table; the SPARC and NGC 628 comparisons use this cosmology |

Under rule A, or under any rule other than the one-dynamical-time lookback, each of these is conditional on the
kernel that the rule defines. Not affected: the five-parameter fit with the mixing time fitted (f = 0.28,
Delta chi^2 = +0.85, H0 = 68.46), the gate from published simulations, and the galaxy comparisons to within the
0.8 percent by which a_0 changes between 68.42 and nearby values of H0.

The same search found no sentence that fixes the reading time. The paper states the gap itself in O.12
("finer regions retain more progenitor information, and the theory has not yet fixed that scale"), in O.14 ("the
label definition must be fixed independently") and in Section 26 ("progenitor geometry and retention rules fixed
before the final direct-perturbation likelihood").

## 5. What a measurement has to deliver

- Host and cohort as now: the baryons of a host when its main progenitor first meets the gate.
- A, read at entry: relaxed pool; each gas clump bound to its own potential; gas in neither (one class).
- Y, at later times: the same classification. No grid.
- Pool membership needs one operational criterion (bound to the host and relaxed), fixed before the run and varied.
- Report K(tau), its 63 percent time in t_dyn, and the same with unstructured gas split by Lagrangian octant as the
  sensitivity of 2.3.
- Rule A passes at the occupation gate if the equivalent rise time is 0.46 to 1.25 t_dyn. Rule B needs no kernel
  beyond the relaxed fraction.
- The existing run cannot do this: three to sixteen hosts with 223 to 2,358 gas particles each, no feedback,
  and its particle snapshots are not in the workspace (only the 48 group catalogues).

## 6. Weak points of this note

- 2.1 rests on the record identification of Section 18, which is itself a premise of the paper.
- 2.3 is a selection by absence of scale.
- The consequences were looked at before this note was finished. The argument of sections 2 and 3 cites only the
  paper's sentences, and rule A is the rule that gives up the present agreement.
- The rise time of 0.81 t_dyn is an equivalent for a single exponential. The kernel under rule A has another shape
  (section 2.3), so the requirement on the physical relaxation time is the range 0.9 to 1.4 t_dyn from the toy, and
  the frozen-history likelihood was not rerun with any rule A kernel.
- The pricing law with one dominant source: when a small foreign share mixes into a large pool the ratio prices the
  whole cohort as released. This is a property of the paper's law and was not examined.

## Not done

No new simulation. No rerun of the kernel measurement. No Lean. No change to any paper. No cold check of this note
by a fresh session.
