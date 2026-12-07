# Antlia 2 rerun on the Gaia DR4 orbit, with the LMC (7 December 2026)

Status: post hoc update of the 27 September comparison. Inputs fixed and hashed before the runs
(`INPUTS_DR4_rerun.md`, `INPUTS_DR4_rerun.sha256`).

## What changed

Only the Antlia 2 proper motion: (-0.091, +0.097) mas/yr from Gaia DR4 (`Gaia DR4 satellite orbits 2026-12-07`)
in place of (-0.095, +0.059). Code, grid, priors, likelihood, particle number, LMC and Milky Way models are those
of `Crater II and Antlia 2 vs LCDM/RESULTS_with_LMC.md`. The old orbit was reproduced first (27.8 and 25.9 kpc).

| Last pericentre with LMC | Old orbit | DR4 orbit |
|---|---|---|
| Stock Milky Way | 27.8 kpc | 38.6 kpc |
| LCDM Milky Way | 25.9 kpc | 36.3 kpc |

## Result (135 runs: 27 stock, 108 LCDM)

| | Old orbit | DR4 orbit |
|---|---|---|
| Stock: surviving states | 5 of 27 | 7 of 27 |
| Stock: best state | sigma 3.48, R_h 2.41 | sigma 3.73, R_h 2.76, M* 6.5e5 |
| Stock: Z | 1.8e-11 | 1.66e-10 |
| LCDM: best states (at -0.9 dex) | sigma 6.8 to 8.0, R_h 2.4 to 2.7 | sigma 7.2 to 8.7, R_h 2.0 to 2.3 |
| Bayes factor stock/LCDM, sigma 6.0 +- 0.4, halo scatter 0.3 / 0.5 dex | 0.019 / 0.007 | 2.1 / 0.56 |
| Bayes factor, sigma 5.71 +- 1.08 | 22 to 37 | 122 / 57 |

Observed: sigma 6.0 +- 0.4 km/s, R_h 2.92 kpc, M* 8.8e5.

## Reading

- The loss on Antlia 2 (LCDM favoured by 50 to 140) came from the outdated proper motion. On the DR4 orbit
  the comparison is a draw: between 2 to 1 for the stock and 1.8 to 1 for LCDM, depending on halo scatter.
- Neither model fits. The stock is too cold (at most 3.9 km/s in any surviving state). Cuspy LCDM is too hot
  and too compact, and its best states sit at the light edge of the halo grid.
- On best-fit likelihood alone LCDM's best state is 30 times better than the stock's; the Bayes factor is even
  because the LCDM states that fit lie 0.9 dex below abundance matching.
- With Crater II unchanged (2.0e8 and 2.6e5), the combined factor would be 4e8 and 1.4e5. Crater II was not
  rerun; its DR4 pericentre with the LMC is 27.9 and 27.5 kpc against 25.3 and 24.9.

## Limits

- One nominal orbit; proper-motion and distance errors are not marginalised. D = 132 kpc kept (an RR Lyrae
  distance of 124 kpc exists).
- LCDM halo grid stops at -0.9 dex, where its best states lie; lighter halos could raise its evidence.
- 40k particles, one seed, cuspy halos only, both Milky Way models heavier at 50 kpc than Brooks et al. measure.
- The run was interrupted once by a machine restart and resumed; completed states were not recomputed.

## Files

`analysis_dr4_output.txt`, `lmcrun_dr4_results.zip` (135 run outputs), `jobs_dr4_*.txt`, `runall.py`.
The N-body code is the unchanged code in `Crater II and Antlia 2 vs LCDM` plus `Crater II tides/ics.py`.
