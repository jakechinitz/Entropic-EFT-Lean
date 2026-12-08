# New tests of 8 December 2026: plan

Written before the computations below were run. Rules for registered items come from the registration of
9 November 2026 and the papers; rules for the others are fixed here. Where a published value had already been seen
when this was written, that is stated.

## 1. Sign of the dark-energy evolution in the matched likelihood (not yet run)

Harness of `Highest-leverage tensions 2026-10-28/cosmology` (Planck 2018 plik_lite with two low-ell bins, DESI DR2
BAO, DES-Dovekie supernovae with only M marginalised, one massive neutrino of 0.06 eV, tau prior 0.0506 +- 0.0086,
calibration free, nonlinear lensing). The harness reproduces the stored LCDM (2239.026) and fitted-mixing-time
release (2239.876) values on this machine. New models, same data:
- CPL: w(a) = w0 + wa (1 - a), free, PPF.
- CPL restricted to a density that never decreases: w(a) <= -1 at every epoch, i.e. w0 <= -1 and w0 + wa <= -1.
  Fitted on the two edges (w0 = -1 with wa <= 0; w0 + wa = -1 with w0 <= -1); the lower chi-squared is taken, with
  LCDM as the corner.
The same five fits are repeated with no supernovae.
Readings fixed now, for C = chi2(restricted CPL) - chi2(free CPL):
- C below 4: these data do not ask for a decreasing density.
- 4 to 9: tension with the one-signed law under conserved-matter assumptions.
- above 9: strong preference for a decreasing density under those assumptions.
Also reported: chi2 of the release model minus chi2 of free CPL, with the parameter counts (release 4 or 5, LCDM 6,
CPL 8, plus calibration), and AIC. The paper's stated caveat applies: a CPL fit assumes separately conserved matter.
Known before running: the October test with compressed CMB priors gave C = 6.3 without supernovae, 10.4 with the
original DES sample and no offset, 1.7 with DES and the low-redshift offset.

## 2. Hubble constant (published values seen: H0DN 73.50 +- 0.81)

Registered rule: with the homogeneous mode the prediction is 69.4 +- 0.6; "a local value of 73 or above with an
uncertainty of 1 km/s/Mpc excludes the mode together with the abundance tie at three standard deviations".
The baryon-density prediction without the mode is 69.3 +- 2.1 and the frozen fit gives 68.42.
Test: apply the rule to the current community local value and report the difference in combined standard
deviations for each of the three predictions.

## 3. Tau mass, muon ratio, Newton constant (values seen: PDG 1776.93 +- 0.09, HFLAV 1776.94 +- 0.09)

Registered rule for the tau mass: |D| <= 2s agreement, 2s to 3s tension, beyond 3s failure. Applied to current
world values; the BESIII scan is unpublished.

## 4. Lensing-velocity statistic E_G (values seen: ACT+Planck with BOSS 0.34 +- 0.05 and 0.43 +0.11 -0.09)

Predictions 0.3862 at z = 0.555 and 0.4375 at z = 0.316. Agreement within two standard deviations is a pass.
DESI DR1 measurements are compared at their redshifts if the prediction code can be run for them.

## 5. Optical depth (value seen: 0.0552 +0.0075 -0.0049 from the reionization history)

The frozen history has tau = 0.0587 at z_re = 8.12. Agreement within two standard deviations is a pass.

## 6. Acceleration scale at low and intermediate redshift

- Low-redshift slope: the law gives da0/dz = a0 (3/2) Omega_m at z = 0. Compared with the MIGHTEE-HI slope
  (4.47 +- 1.88 in units of 1e-10 m/s^2, seen).
- Independent amplitude from binned MUSE-DARK values (Alcock 2026: A = 1.40 +- 0.03 for a0 = A E(z), seen)
  against epsilon c H0 for H0 = 67.4 and 68.42. The stellar-mass calibration floor of 20 percent applies.
- Any resolved kinematic sample at 0.3 < z < 3 published since 29 October 2026: the registered line-coefficient
  rule.

## 7. Tidal dwarfs outside NGC 5291

Prediction in the paper: tidal dwarfs inside their parent's record stay nearly Newtonian, with dynamical-to-
baryonic mass ratios of 1.5 to 2.0 from the locked-director virial estimate; separate isolated carriers give
3.6 to 4.9. New objects: the NGC 7252 and VCC 2062 tidal dwarfs of Lelli et al. (2015). Rule: chi-squared of
the observed ratios against the inherited value (taken as 1.75 +- 0.25 for all, since the locked estimate for
these parents has not been computed), against the separate-carrier value (4.25 +- 0.65) and against 1.0.

## 8. Wide binaries beyond 200 pc

Run under the frozen plan of 7 December if the archive fetch for the 200 to 300 pc shell is affordable in this
session. If not, the cost is recorded.

## Not rerun

Vertical force, stream shapes, satellite orbits, Antlia 2 and Crater II (done 6 to 8 December).
