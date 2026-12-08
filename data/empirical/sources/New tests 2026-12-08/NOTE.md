# New tests of 8 December 2026: outcomes

Plan: `PLAN.md` (hash in `PLAN.sha256`), written before the computations. Every item of the plan was evaluated.
Rules for registered items come from `REGISTRATION_2026-11-09_v2.txt`; the others were fixed in the plan.
The papers have not been changed.

## Summary

| # | Test | Rule fixed beforehand | Outcome | Reading |
|---|------|-----------------------|---------|---------|
| 1 | Sign of dark-energy evolution, matched likelihood | C = chi2(never-decreasing CPL) minus chi2(free CPL): below 4 none, 4 to 9 tension, above 9 strong | C = 12.1 with DES-Dovekie as released; 7.0 with no supernovae; 2.3 with a free low-redshift supernova offset | Strong preference for a decreasing density with the supernovae as released, under conserved-matter assumptions. The preference rests on the low-redshift supernova calibration. |
| 2 | Hubble constant | Registered: a local value of 73 or above with error 1 or below excludes the homogeneous mode with the abundance tie at 3 sigma | H0DN 73.50 +- 0.81: 4.1 sigma from 69.4 +- 0.6 | The registered exclusion condition is met by this value. Without the mode: 1.9 sigma from 69.3 +- 2.1. |
| 3 | Tau mass, muon ratio, G | Registered: within 2 sigma agreement | +0.12 sigma (PDG), +0.24 sigma (HFLAV); muon ratio +0.5 sigma; G +0.07 sigma (CODATA 2022), -1.1 sigma against the 6.67387(38) value quoted in the registration | Agreement. No new measurement since registration. |
| 4 | E_G | within 2 sigma | BOSS: -0.1 and -1.0 sigma. DESI DR1: chi2 13.4 for 18 points | Pass. The release model and LCDM differ by 0.5 percent in this statistic, so it does not separate them. |
| 5 | Optical depth | within 2 sigma | 0.0587 against 0.0552 +0.0075 -0.0049: +0.5 sigma | Pass. |
| 6 | Acceleration scale with redshift | registered line rule for resolved samples; comparisons otherwise | Low-redshift slope 2.1 sigma above the law; binned amplitude 14 percent above, inside the 20 percent mass floor; no new resolved sample | Not decided. Both low-redshift numbers sit on the high side. |
| 7 | Tidal dwarfs outside NGC 5291 | chi2 against 1.75 +- 0.25, 4.25 +- 0.65 and 1.0 | New three: 3.7, 36.4, 0.03. All six: 5.0, 67.8, 1.0 | Separate carriers excluded. Inherited value passes. Plain Newtonian fits best. |
| 8 | Wide binaries to 300 pc | Frozen plan of 7 December | alpha_grav = 0.174 +- 0.096 on 12,715 pairs; every variant below 0.5; alpha = 1 excluded at 8.6 sigma | Newton-like under the frozen reading. The central value rose from 0.09 and sits 1.8 sigma above zero. |

## 1. Dark-energy sign

Harness: `dark_energy/harness_de.py` (copy of `harness_v2.py` of 28 October with CPL models added).
Configuration `mnu=0.06 tau=fp cal=free`, Planck 2018 plik_lite with two low-ell bins, DESI DR2 BAO, DES-Dovekie.
The harness reproduces the stored values on this machine (LCDM 2239.026, fitted-mixing release 2239.876).

| Data | LCDM | Free CPL (w0, wa) | Never-decreasing CPL | C | Release, fitted mixing | Release minus CPL |
|------|------|-------------------|----------------------|---|------------------------|-------------------|
| Planck + DESI | 603.741 | 594.463 (-0.29, -2.09) | 601.427 (w0 = -1, wa = -0.133) | 6.96 | 603.902 | +9.44 |
| + Dovekie | 2239.026 | 2226.732 (-0.80, -0.71) | 2238.863 (w0 = -1, wa = -0.022) | 12.13 | 2239.876 | +13.14 |
| + Dovekie, low-z offset free | 2230.636 | 2226.481 (-0.82, -0.65) | 2228.777 (w0 = -1, wa = -0.106) | 2.30 | 2230.793 | +4.31 |

- The second edge of the allowed region (w0 + wa = -1, w0 below -1) is worse everywhere: 2243.430 at w0 = -1.03 with
  supernovae, 603.458 at -1.03 and 604.714 at -1.10 without. The restricted optimum is on the w0 = -1 edge.
- Free CPL over LCDM: 3.1 sigma with Dovekie as released, 2.6 sigma with no supernovae, 1.5 sigma with the offset.
- Information criteria with Dovekie as released, against LCDM (7 parameters with calibration, N = 2448):
  free CPL (9) AIC -8.3, BIC +3.3; release with fitted mixing (6) AIC -1.2, BIC -7.0; frozen release
  (5, chi2 2240.100 from the paper) AIC -2.9, BIC -14.5. Release against free CPL: AIC +7.1 (fitted), +5.4 (frozen);
  BIC -10.3 (fitted).
- Compared with the October test on compressed CMB priors (6.3, 10.4, 1.7): the full CMB likelihood and the
  recalibrated supernovae leave the picture unchanged.

Limits. A CPL fit assumes separately conserved matter; the release model moves stock into vacuum energy, so its
effective equation of state in a conserved-matter fit is not its w. The matched comparison is the direct one: the
release model is 13.1 worse than free CPL with three fewer parameters, and 0.85 worse than LCDM with one fewer.
The whole preference for a decreasing density beyond C = 2.3 comes from the supernovae below z of about 0.1.

## 2. Hubble constant

Local value: H0 Distance Network consensus 73.50 +- 0.81 (A&A 708, A166, 2026).

| Prediction | Value | Difference | Sigma |
|------------|-------|------------|-------|
| Homogeneous mode with abundance tie (registered) | 69.4 +- 0.6 | 4.1 | 4.1 |
| Baryon density, no fitted dark-sector parameter | 69.3 +- 2.1 | 4.2 | 1.9 |
| Frozen release fit | 68.42 | 5.1 | 6.3 of the local error |
| Planck LCDM (reference) | 67.4 +- 0.5 | 6.1 | 6.4 |

The registered sentence reads "a local value of 73 or above with an uncertainty of 1 km/s/Mpc excludes the mode
together with the abundance tie at three standard deviations". H0DN meets both conditions. Other 2026 values seen:
a ladder average of 72.73 +- 0.39 and the CCHP JWST tip-of-the-red-giant-branch value 68.81 +- 1.79 +- 1.32, which
agrees with the prediction. Whether H0DN is "the" local value is the open point; the registered rule did not
name a compilation.

## 3. Constants

Tau mass 1776.9188 MeV predicted; PDG 1776.93 +- 0.09, HFLAV 1776.94 +- 0.09. The BESIII scan aimed at 50 keV is
unpublished. Muon to electron mass ratio and G as in `literature_tests.json`. No muonium result (MuSEUM, Mu-MASS)
has been published since the registration.

## 4. E_G

`eg_desi.py` computes the statistic with the definition of `cosmology_final.py` (23 October) for the matched
best fits. Release model: 0.5006, 0.4619, 0.4323, 0.3998, 0.3708, 0.3482 at z = 0.15, 0.25, 0.35, 0.5, 0.7, 0.95,
and 0.4415, 0.3905 at the BOSS redshifts (the paper's 0.4375 and 0.3862 came from the October fit with massless
neutrinos). LCDM in the same likelihood is higher by 0.4 to 0.5 percent at every redshift.

- ACT+Planck lensing with BOSS: 0.43 +0.11 -0.09 at 0.316 (-0.1 sigma), 0.34 +- 0.05 at 0.555 (-1.0 sigma).
- DESI DR1 with KiDS-1000, DES-Y3, HSC-Y3 (Rauhut et al. 2025, diagonal errors): chi2 3.2, 9.2, 1.0 for six
  points each; LCDM 3.4, 9.4, 1.1. The three share the DESI lenses and are not independent.

`literature_tests.json` also holds a first estimate that scaled a Planck LCDM curve by 0.957; the direct
computation above replaces it.

## 5. Optical depth

Frozen history 0.0587 (z_re = 8.12). Reionization-history value 0.0552 +0.0075 -0.0049 (Kageura et al. 2026):
+0.5 sigma. Planck low-ell polarisation 0.0544 +- 0.0073: +0.6 sigma.

## 6. Acceleration scale with redshift

- Low-redshift slope: law gives 0.58 (units 1e-10 m/s^2 per unit redshift); MIGHTEE-HI 4.47 +- 1.88.
  The measurement is 2.1 sigma above the law and 2.4 sigma above no evolution.
- Binned MUSE-DARK amplitude (Alcock 2026) A = 1.40 +- 0.03 against 1.23 to 1.25: 5 to 6 statistical sigma,
  0.6 to 0.7 sigma once the 20 percent stellar-mass floor is included. Free exponent 0.78 +- 0.15 against 1.10
  for Hubble tracking: -2.1 sigma.
- No resolved kinematic sample at 0.3 < z < 3 with public rotation curves has appeared since 29 October.
  MUSE-DARK IV is not public. The registered line test waits.

## 7. Tidal dwarfs

Lelli et al. (2015) dynamical-to-baryonic ratios: NGC 5291N 1.5 +- 0.7, 5291S 1.3 +- 0.5, 5291SW 1.2 +- 0.7,
NGC 7252E 0.9 +- 0.6, NGC 7252NW 1.0 +- 0.6, VCC 2062 1.0 +- 0.9. Weighted mean of the new three 0.96 +- 0.38,
of all six 1.16 +- 0.26.

Limit: the inherited value 1.75 +- 0.25 was taken from the NGC 5291 estimate. The locked-director estimate for
NGC 7252 and NGC 4694 has not been computed, and the data prefer a value near 1 over 1.75 at about 1.6 sigma.
These are the same six objects that MOND fits; the test separates the separate-carrier reading, not MOND.

## 8. Wide binaries to 300 pc

Folder `wide_binaries_300pc`. `ADDENDUM_300pc.md` was written after the catalogue download and before pairs were
built. `plan.json`, `wb.py`, `run_pairs.py`, `analyze.py` are those of the 7 December analysis with unchanged
hashes (`ADDENDUM.sha256`).

Data. The ESA archive aborted every parallax-range query at the 60 s anonymous limit on 8 December. Queries in
source-identifier ranges complete in seconds (`pixfetch.py`). Shell 3.3333 < parallax <= 5 mas: 1,608,580 stars
with G < 17 and parallax S/N > 20; 5,327,365 faint stars for the third-object search; non-single-star tables
fetched whole and matched by identifier (the 7 December flag lists are recovered exactly). The Heidelberg mirror
jobs submitted earlier never left the queue and were withdrawn.

Pairs. 2,887,705 stars, 1,446,651 pass the star cuts, 19,998 candidate pairs, 18,188 clean, 12,715 in the fit
(5,905 within 200 pc, 6,810 in the shell; the 7 December run had 5,897, of which 5,883 are in common).
Shifted-sky chance pairs: 17 pass the analysis cuts, 10 of them in the widest bin of 542.

| Fit | Pairs | alpha_grav (common f) | From 0 | alpha = 1 excluded | Per-bin f |
|-----|-------|-----------------------|--------|--------------------|-----------|
| Primary, 300 pc | 12,715 | 0.174 +- 0.096 | 1.8 sigma | 8.6 sigma | 0.153 +- 0.093 |
| Shell 200 to 300 pc alone | 6,810 | 0.196 +- 0.117 | 1.7 | 6.9 | 0.195 +- 0.123 |
| 7 December, 200 pc | 5,897 | 0.090 +- 0.107 | 0.8 | 8.5 | 0.076 +- 0.116 |
| wide only (above 2.5 kAU) | 6,108 | 0.096 +- 0.074 | 1.3 | 12.2 | 0.062 +- 0.083 |
| all masses | 17,159 | 0.186 +- 0.086 | 2.2 | 9.5 | 0.173 +- 0.092 |
| separation slope 1.3 | 12,715 | -0.016 +- 0.072 | -0.2 | 14.1 | -0.043 +- 0.069 |
| separation slope 1.9 | 12,715 | 0.042 +- 0.113 | 0.4 | 8.5 | 0.164 +- 0.074 |
| low noise | 11,772 | 0.176 +- 0.124 | 1.4 | 6.6 | -0.023 +- 0.112 |
| within 150 pc | 2,962 | 0.009 +- 0.186 | 0.0 | 5.3 | 0.045 +- 0.202 |
| no radial-velocity requirement | 12,722 | 0.179 +- 0.102 | 1.8 | 8.1 | 0.157 +- 0.105 |
| scaled velocity below 2 | 12,715 | 0.173 +- 0.094 | 1.8 | 8.8 | 0.034 +- 0.085 |

Velocity change at 10 to 30 kAU: (3.5 +- 1.9) percent; the MOND comparator with the external field gives 18.7
percent. Likelihood difference of the primary fit: 151.7 against the comparator, 6.7 against exact Newton with
the common contamination fraction, 1.3 with a fraction per bin.

Frozen reading: Newton-like (within 2 sigma of 0, alpha = 1 excluded at more than 3 sigma, every variant below
0.5).

Weak points.
- The central value doubled with the shell and the all-masses variant is 2.2 sigma above zero.
- Forty simulated Newtonian data sets on the same pair list return -0.009 with scatter 0.057, smaller than the
  bootstrap error of 0.096. Against that scatter the primary value is 3 sigma. The bootstrap intervals are
  lopsided (68 percent from -0.018 to +0.185), which points to the fit switching between nuisance settings.
- The excess does not follow the pattern of a gravity change. Median scaled velocities are 1.00 to 1.03 of the
  Newtonian expectation in every separation bin including those below 2.5 kAU, the wide-only fit gives 0.10, and
  the value moves to -0.02, 0.04 and 0.03 when the separation slope or the contamination treatment changes. The
  shell pairs have three times the velocity noise of the near sample (median 0.023 against 0.008 of the circular
  speed) and a lower completeness for faint companions.
- One mixture term stands in for undetected companions. The error of 1.9 percent cannot test the registered one
  percent threshold. No DR4 wide-binary analysis with forward-modelled companions has been published as of
  8 December.
- Carried over from 7 December: the DR4 faint list above 11 mas was cut at the archive row limit of 3,000,000.
  The DR3 faint list covers that range.

The shell catalogue (1.1 GB) is not stored in the workspace; `pixfetch.py` and `fetch_flags_shell.sh` refetch it.

## Could not be run

- Registered a0(z) line test: no public resolved sample.
- Tau mass at 50 keV: BESIII unpublished.
- Published DR4 wide-binary test with modelled companions: none yet.

## Files

- `PLAN.md`, `PLAN.sha256`
- `literature_tests.py`, `literature_tests.json` (items 2, 3, 5, 6, 7 and the first E_G estimate)
- `eg_desi.py`, `eg_desi.json`
- `dark_energy/harness_de.py`, `dark_energy/summary.json`, `dark_energy/fits.zip`
- `wide_binaries_300pc/` (addendum, fetch scripts, pair tables, `summary_300pc.json`, `fit_outputs.zip`)

## Addendum, 8 December 2026: review of items 1 and 2

`02 Research/Cosmology review 2026-12-08/REVIEW.md` supersedes the readings of items 1 and 2 above.
- Item 2: the registered H0 rule was already met by published values when it was written in October 2026, so it is
  not a forward test and its being "met" on 8 December carries no new information. The comparison that matters is
  the fitted release value 68.46 +- 0.11 (6.2 sigma from 73.50 +- 0.81; LCDM on the same likelihood 6.0 sigma)
  and the mode value 69.4 +- 0.6 (4.1 sigma).
- Item 1: the release model is within 1 in chi-squared of LCDM in every data combination; the anomaly is shared.
  A node model free of the w0 wa shape gives C = 11.4 with Dovekie as released and 3.6 with the low-redshift
  offset free. The offset is 0.033 +- 0.012 mag.
- Item 4: unchanged.
