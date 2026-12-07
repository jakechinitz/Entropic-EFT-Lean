Antlia 2 rerun on the Gaia DR4 orbit, with the LMC. Written 2026-12-07 before any N-body run on this orbit.
Status: post hoc update of the 2026-09-27 preregistered comparison; same code, grid, priors and likelihood as RESULTS_with_LMC.md.
Changed input: Antlia 2 proper motion (-0.0912, +0.0973) mas/yr from Gaia DR4 (this project, 2026-12-07), replacing (-0.095, +0.059).
Unchanged: RA 143.8868, Dec -36.7673, D 132 kpc, v_los 290.7 km/s; LMC inputs; Milky Way models mw.py and mw_lcdm.py; 40k + 10k particles.
Orbit with LMC: last pericentre 38.6 kpc (stock Milky Way) and 36.3 kpc (LCDM), against 27.8 and 25.9 before.
Start times (apocentres 1, 2, 3 back): stock -1.98, -4.23, -6.21 Gyr; LCDM -1.91, -4.25, -6.80 Gyr.
Runs: 27 stock states; 108 LCDM states (halo offsets 0, -0.3, -0.6, -0.9 dex), as in jobs_lmc_*.txt.
Data: sigma 6.0 +- 0.4 (Ji et al. 2021) with sensitivity 5.71 +- 1.08; R_h 2.92 +- 0.31 kpc; M* 8.8e5 +- 2.6e5.
Report: Z for each model, Bayes factor stock/LCDM at halo scatter 0.3 and 0.5 dex, best states, whatever the comparison gives.
Crater II is not rerun: its DR4 orbit differs little (last pericentre 27.9 and 27.5 kpc against 25.3 and 24.9).
