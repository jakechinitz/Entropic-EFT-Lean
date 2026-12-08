# Review of the H0 and dark-energy analysis, 8 December 2026

Scope: the two results of `New tests 2026-12-08` that went against the theory. The question was whether the
analysis is wrong. Sources read: the three October registrations and the 9 November registration, Sections 19, 20
and 27 and Appendix O of the full paper, `05_cosmology.tex` of the empirical paper, the harness and `release.py`.
New computations are in this folder. The papers and registrations have not been changed.

## Verdict

The pipeline is right. The framing was wrong in five places, listed below. After correcting them:

- H0. The theory without the homogeneous mode stands exactly where LCDM stands against the distance ladder
  (6.2 sigma against 6.0 sigma on the same likelihood). With the mode it stands at 4.1 sigma. This is the known
  Hubble tension. It is a statement about the sound horizon, and nothing in the late universe can change it.
- Dark energy. The theory shares the DESI anomaly with LCDM and sits within 1 in chi-squared of LCDM in every data
  combination. The part of the signal that conflicts with the one-signed law is a density about 9 percent higher at
  z of 0.2 to 0.5 than today, and it equals a 0.033 +- 0.012 mag step between the 201 low-redshift supernovae
  and the DES supernovae. The part at z above 1 has the sign of the release law.
- The two cannot be repaired together by late-time physics: every fit that prefers evolving dark energy lowers H0.

## What was checked and holds

| Check | Result |
|-------|--------|
| DESI DR2 table in the harness | Matches the published table. BAO alone give h r_d = 101.56 +- 0.68 Mpc (published 101.54 +- 0.73). |
| Supernova matrix | The released file is an inverse covariance and the harness uses it as one (median diagonal 36.7 against 1/MUERR^2 = 36.9). 1820 supernovae, 201 below z = 0.1. |
| Free w0 wa fit | w0 = -0.801, wa = -0.713 against the published -0.803 +- 0.054, -0.72 +- 0.21 for the same three data sets. 3.1 sigma against the published 3.2. |
| Release model in CAMB | Effective fluid density is non-negative at all epochs; stored chi-squared values reproduce (2239.876, 603.902, 2230.793). |
| Restarts | Monotone node fits return the same minimum from two starting points to 0.005. |

Limits of the harness: Planck 2018 plik_lite only. No CMB lensing reconstruction, no ACT DR6 or SPT-3G, no
low-ell polarisation likelihood (a prior on the optical depth stands in for it).

## What was wrong in our handling

### 1. The registered H0 rule was already met when it was written

The 30 October registration reads "local H0 >= 73 with 1 km/s/Mpc uncertainty excludes the mode with the
abundance tie at 3 sigma" (29 October: ">= 72 with total uncertainty <= 1"). The Distance Network value
73.50 +- 0.81 was posted in October 2025 and published in April 2026. The Cepheid value 73.04 +- 1.04 is quoted
in the empirical paper itself. The full paper states that the theory places H0 "below the Cepheid-calibrated
value and near the tip-of-the-red-giant-branch value". The rule therefore could not act as a forward test, and
reporting it on 8 December as newly met was a mistake of mine. As written the rule is either already triggered or
undefined, depending on what "established" means.

Proposed replacement (for Jake to decide): state the exposure in terms the theory controls.
(a) The tie caps the sound-horizon reduction: f_EDE = 0.05 costs 13.5 and gives 71.2; 0.07 costs 34.
(b) Falsifier: the TRGB and JAGB ladders converging on 73 or above with total error 1.5 or below, or any
sound-horizon-independent H0 (time delays, sirens, masers) above 72 at 3 sigma.

### 2. Three different numbers are all called the H0 prediction

| Number | What it is | Status |
|--------|------------|--------|
| 69.3 +- 2.1 | Flatness sum from the baryon density and the astrophysical release integral | A prior-data-free chain. Its error omits the label-definition term the registration lists (about 20 percent of the integral). With it the error is +- 5.3; with the lookback change alone, +- 3.0. The registered range for the vacuum fraction (0.67 to 0.74) corresponds to h = 0.65 to 0.73. |
| 68.46 +- 0.11 | Release model fitted to Planck, DESI, Dovekie (curvature-matrix error) | A fit. Very tight because the tie removes the freedom in the matter density. Massless neutrinos move it to 68.9, so the neutrino mass is the dominant systematic. LCDM on the same likelihood: 68.34 +- 0.28. |
| 69.4 +- 0.6 | The same with one fitted early-energy amplitude, f_EDE = 0.018 +- 0.010 | A fit with an added parameter preferred at 1.8 sigma (chi-squared lower by 1.9). |

Against 73.50 +- 0.81: 0.8 sigma (first row with the fuller error), 6.2, 4.1. Against the Chicago TRGB value
70.39 +- 1.93: 1.0 sigma and 0.5 sigma for the two fits. Comparing the ladder with the first row and calling the
second and third "predictions" both understate the exposure; the fitted values are what the ladder tests.

### 3. The H0 conflict is a sound-horizon conflict

`inverse_ladder.py` uses no CMB. BAO alone fix h r_d. For H0 = 73.5 the sound horizon must be:

| Data | Late-time model | h r_d (Mpc) | r_d needed for 73.5 | H0 at the theory's r_d = 147.3 / 146.4 |
|------|-----------------|-------------|---------------------|-----------------------------------------|
| BAO | LCDM | 101.56 +- 0.68 | 138.2 +- 0.9 | 68.95 / 69.37 (+- 0.46) |
| BAO + Dovekie | LCDM | 100.90 +- 0.61 | 137.3 +- 0.8 | 68.50 / 68.92 |
| BAO + Dovekie | w0 wa | 99.43 +- 0.79 | 135.3 +- 1.1 | 67.50 / 67.92 |
| BAO + Dovekie, low-z offset | w0 wa | 101.01 +- 1.61 | 137.4 +- 2.2 | 68.57 / 69.00 |

The theory has 147.3 Mpc (release only) and 146.4 Mpc (with the mode). A local value of 73.5 needs 135 to 138.
Evolving dark energy moves the requirement the wrong way. The difference between 73.5 and 68.46 is 0.154 mag in
the supernova absolute magnitude.

### 4. The dark-energy result was labelled "against the theory"; it is the DESI anomaly, shared with LCDM

| Data | LCDM | Release minus LCDM | w0 wa minus LCDM | Sign test C, w0 wa | Sign test C, five nodes |
|------|------|--------------------|------------------|--------------------|--------------------------|
| Planck + DESI | 603.741 | +0.16 | -9.28 (2.6 sigma) | 7.0 | at least 4.4 (not converged) |
| + Dovekie as released | 2239.026 | +0.85 | -12.29 (3.1) | 12.1 | 11.4 |
| + Dovekie, low-z offset free | 2230.636 | +0.16 | -4.16 (1.5) | 2.3 | 3.6 |
| + Pantheon+ | 2009.660 | +0.64 | -8.85 (2.5) | 8.5 | not run |
| + Dovekie, massless neutrinos | 2235.576 | +1.15 | -10.60 (2.8) | 10.6 | not run |

C is the chi-squared of the best history whose density never decreases minus that of the free history. The node
model (`harness_rev.py`, models WNP and WNPM) puts the logarithm of the density at z = 0.2, 0.4, 0.7, 1.1, 1.8
and is free of the w0 wa shape. Both forms agree.

Where the signal sits (free nodes, Dovekie as released; density relative to today):
1.093 +- 0.043 at z = 0.2, 1.007 at 0.4, 1.239 +- 0.10 at 0.7, 0.873 at 1.1, 0.712 at 1.8.
With the low-redshift offset free: 0.925 +- 0.10 at z = 0.2. The offset itself is +0.033 +- 0.012 mag (2.8 sigma)
in LCDM and +0.002 at the w0 wa best fit. BAO and supernovae without the CMB, offset free: w0 wa improves on LCDM
by 0.5.

Monotone nodes (the one-signed law with full freedom) improve on LCDM by 6.2, 5.9 and 4.4 in the first three
rows with five parameters, by lowering the density at z above 1: 0.93 at z = 1.1 and 0.55 +- 0.2 at z = 1.8.
The release model has 0.95 and 0.89 there. The data lean the same way as the release law at high redshift, with
a larger amplitude and at low significance (1.1 sigma for five parameters).

### 5. The paper's conserved-matter caveat is weaker than written

The paper says a w0 wa fit assuming conserved matter "is a different inference" and that its crossing of -1 does
not by itself reject the one-signed law. With the CMB in the fit the matter density is anchored at its early
value, and against that anchor the release model's effective dark-energy density is
V - eta omega_c F / a^3, whose logarithmic derivative is 3 eta omega_c F / a^3 > 0 at every epoch. For the best
fit it is 0.995, 0.988, 0.975, 0.951, 0.893 of today's value at z = 0.2, 0.4, 0.7, 1.1, 1.8 (w from -1.007 today
to -1.14 at z = 2.3). A density that never decreases in a CMB-anchored fit is therefore exactly what the law
predicts, and the sign test above is a fair test of it. Anchored on today's matter density instead (no CMB), the
same history reads w = -0.997 at z = 0.5 and -0.985 at z = 1: the sign flips, the size stays below 1.5 percent,
and the data-preferred excursion is 9 percent. The caveat changes the sign convention of a one-percent effect.
Published non-parametric reconstructions of vacuum energy exchanging with matter, the test the paper names,
find transfer from matter to vacuum at early times and the reverse at low redshift.

## What follows

1. Neither result is a new failure. Both are the standing anomalies of every model whose expansion history is
   close to LCDM after recombination, and the release model is such a model by construction (vacuum 96.8 percent
   in place by z = 2, stock drained by 2 percent).
2. The theory's distinctive exposure is real and sharper than LCDM's in two places. The tie makes the fitted H0
   rigid (+- 0.11) and caps what an early component can do (about 71). The one-signed law forbids a low-redshift
   decline that LCDM merely lacks. If the ladder holds at 73.5 or the low-redshift decline survives a new
   low-redshift supernova sample, the cosmological sector fails in its present form.
3. What decides each: for H0, agreement or not between the Cepheid and TRGB/JAGB ladders and the
   sound-horizon-independent probes; for dark energy, a homogeneous low-redshift supernova sample (the 0.033 mag
   step) and DESI DR3.
4. CMB and BAO alone do not fix H0 once the dark-energy history is free: the node fits run from 66 to 76 with a
   curvature error of 8. The supernova shape is what pins it at 67 to 70.

## Proposed changes (not made)

- Registration: an erratum note recording that the H0 rule was met at the time of writing, with the replacement
  of item 1.
- Full paper Section 19 and empirical paper Section 5: separate the three H0 numbers by status; give the fitted
  release value with its error (68.46 +- 0.11) and the neutrino-mass systematic; widen or qualify the 69.3 +- 2.1.
- Section 27 and Appendix O caveat on w0 wa: replace by the anchored statement of item 5 and report C with and
  without the low-redshift offset.
- `New tests 2026-12-08/NOTE.md`: readings of items 1 and 2 are superseded by this review (addendum added).

## Not done

- The homogeneous-mode fit (69.4 +- 0.6) was not rerun; its numbers are taken from the registration.
- No ACT DR6, SPT-3G or CMB lensing. Published fits with them give the same w0 wa values.
- The free node fit without supernovae stopped at 594.954 when a CAMB evaluation returned NaN; the w0 wa fit
  reaches 594.463 on the same data.
- Union3 was not run.

## Files

`harness_rev.py` (harness with node models, Pantheon+ and saved curvature matrices), `inverse_ladder.py`,
`inverse_ladder.json`, `lowz_offset_and_h0_budget.json`, `sign_test_nodes.json`, `density_histories.json`,
`fits.zip`, `logs.zip`, `queue1.txt`, `queue2.txt`, `start_cpl_nosn.json`.
