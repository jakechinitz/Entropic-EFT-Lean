# Gaia DR4 wide binaries: first look (6 December 2026)

Status: exploratory first look by this project. It is not the registered decision.
The registered rule (`Forward tests 2026-11-09/REGISTRATION_2026-11-09_v2.txt`, section 2) is decided by
published DR4 analyses that model undetected companions and are reproduced independently.

## Question

Registered prediction: binaries of 1 to 2 solar masses at 10 to 30 kAU in the solar neighbourhood are Newtonian
(alpha_grav = 0; tidal departure at most 6e-4 in velocity). MOND with the Galactic external field predicts
about +19 percent in orbital velocity at these separations, with the rise starting near 3 kAU.

## Result (frozen plan, DR4 run once)

alpha_grav is 0 for Newton and 1 for the MOND comparator.

| Fit | Pairs | alpha_grav | Velocity change at 10 to 30 kAU |
|---|---|---|---|
| DR4 primary | 5,897 (570 at 10 to 30 kAU) | +0.09 +- 0.11 | +1.8% +- 2.2% (95%: -3.1% to +4.8%) |
| DR4, nine variants | 2,428 to 9,038 | -0.11 to +0.11 | -2.3% to +2.2% |
| DR3, same code (development set) | 5,891 (411) | +0.07 +- 0.11 | +1.4% +- 2.2% |
| MOND comparator | | 1 | +18.8% |

- Newton sits 0.8 sigma from the primary value. The MOND comparator is 8.5 sigma away by bootstrap,
  6.3 sigma using the scatter of the simulation study, and worse by 82 in -2 ln L after refitting its nuisances.
- Every pre-declared variant gives alpha below 0.5 and within about one sigma of zero.
- Reading under the frozen rule: Newton-like.

## What carries the result, and what does not

Median scaled velocity relative to the 0.6 to 2.5 kAU bins (DR4, primary selection):

| Range | Observed | Newton, ideal | Newton with noise, depth, companions | MOND with the same effects |
|---|---|---|---|---|
| 2.5 to 10 kAU | 1.020 +- 0.022 | 1.001 | 1.013 | 1.111 |
| 10 to 30 kAU | 1.093 +- 0.039 | 1.005 | 1.042 | 1.194 |

- The 2.5 to 10 kAU range does most of the work: MOND with a rotation-curve interpolating function predicts
  +10 percent there and the data show +2 +- 2 percent (4 sigma).
- The registered 10 to 30 kAU range alone is weaker: the raw rise is 9 percent, the Newtonian model with
  measurement noise, line-of-sight depth and the fitted companion fraction accounts for 4 percent, and the
  remainder is +4.9% +- 3.7%. That is 1.3 sigma above Newton and 2.6 sigma below the MOND comparator.
- An independent agent analysis posted 4 December (sciscape, Claire Wang) reports +4.3% (68%: -1.2% to +8.6%)
  for a low versus high acceleration ratio with 533 low-acceleration pairs and no companion model.
  The two outer-range numbers agree.

## Method

1. Stars: parallax above 5 mas, G below 17, parallax S/N above 20 (1.279 million in DR4, 1.273 million in DR3).
2. Quality: main-sequence band (BP-RP 0.5 to 3.0, no more than 0.4 mag above the ridge), RUWE below 1.2,
   not in any non-single-star table, image-shape cuts, DR4 spectroscopic-binary flags. 628,792 DR4 stars pass.
3. Pairs: projected separation 0.6 to 30 kAU, angular separation above 4 arcsec, parallaxes consistent within
   3 sigma plus a depth allowance of four projected separations. 10,611 DR4 candidates.
4. Vetoes: a star in two pairs (266), a third comoving star within 100 kAU in the bright or faint lists (914),
   a component with another partner in the DR4 resolved-pair table (437). 9,526 clean pairs.
5. Velocities: relative proper motion converted with the mean parallax, perspective corrected with the
   system radial velocity, scaled by sqrt(G M / s). Masses from M_G with the Pecaut and Mamajek sequence.
6. Fit selection: total mass 1 to 2 solar masses, radial velocity available, velocity error below 0.1 of
   the circular speed. 5,897 DR4 pairs.
7. Forward model per pair: Keplerian orbits with f(e) ~ e^beta, separation prior a^-1.6, random orientation,
   gravity boost sqrt(1 + alpha (eta - 1)) with eta the QUMOND external-field fitting form (simple interpolating
   function, external field 1.18 a0), line-of-sight depth term, measurement noise, the parallax cut, and a
   hidden-companion mixture (fraction f, log-normal kick with median k0, 25 percent extra mass).
8. Likelihood: multinomial over 25 velocity bins in each of 8 separation bins, profiled over beta, k0 and f.
   Errors from 200 bootstrap resamples.
9. Simulation study on the DR4 pair list (24 realisations each): alpha_true 0 returns -0.01 +- 0.10,
   alpha_true 1 returns +0.99 +- 0.15.

Fitted nuisances: DR4 f = 0.10, k0 = 0.3 km/s; DR3 f = 0.18, k0 = 0.5 km/s. Shifted-sky chance pairs: 29 in DR4
before the mass, velocity and noise cuts.

## Freeze

`plan.json` and the three scripts were fixed at 2026-12-07T01:50:17Z after development on DR3 and simulations
(hashes in `FROZEN.txt`). DR4 single-star flag distributions were inspected before the freeze to set the
DR4 image-shape threshold (the statistic is about five times larger in DR4); no DR4 pair velocity existed
before the freeze. The freeze was made in the same session as the run and has no external timestamp.

## Limits

- Volume: 200 pc. The error is set by the number of pairs, so DR4 does not shrink it. A 300 pc sample
  would roughly triple the pairs.
- Hidden companions: one mixture family. The simulation study validates the fit only inside that family.
- MOND comparator: velocities are scaled by the boost at the instantaneous separation; orbits are not
  integrated in the modified potential.
- Separation prior: alpha moves by about 0.08 between slopes 1.3 and 1.9. The sample's own separation
  distribution has slope 1.6.
- Mass scale: absorbed by the eccentricity nuisance, which lands at beta = 1.6 (literature 1.3).
- DR4 faint list for the third-star veto is complete for parallax up to 11 mas; above that the DR3 list is used.
- The ESA archive limits anonymous jobs to 60 s, so DR4 was fetched in column groups (`scripts/`).

## Files

- `plan.json`, `FROZEN.txt`, `ms_relation.txt`
- `scripts/`: `wb.py` (library), `run_pairs.py`, `analyze.py`, `decompose.py`, download helpers
- `results/`: `pairs_dr4.csv`, `pairs_dr3.csv`, `result_dr4_*.json`, `o_dr4_*.txt`, `decompose_dr*.json`
- `dev_dr3/`: development fits on DR3 and the DR3 simulation study

Raw Gaia tables (about 1.5 GB) were not copied; the download scripts regenerate them.
