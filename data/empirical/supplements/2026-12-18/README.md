# GWTC-6 standard sirens

18 December 2026. This [exploratory comparison](sirens/RESULT.md) uses the linear release fit with a neutrino mass of 0.06 eV and its matched ΛCDM reference. Both expansion histories were fitted before this comparison. The study supplements the [empirical paper](../../../../papers/empirical-results/) and has no registered pass criterion.

The predicted luminosity distances differ by at most 0.18% through redshift 2. The public GWTC-6 posterior samples show no stable preference between the two fitted curves. The calculation compares nearby points in the collaboration’s cosmological models. An exact comparison requires a new population and selection likelihood.

## Reproduce the comparison offline

Use Python 3.11 or later with NumPy 2 and SciPy 1.12 or later. The checked environment used Python 3.13.2, NumPy 2.4.6 and SciPy 1.17.1. From this directory run

```sh
python -B verify.py
```

The script checks [SHA-256 hashes](SHA256SUMS), runs the calculations in a fresh temporary directory, prints that directory and compares both CSV files with the saved results. It leaves the new files available for inspection. The numerical tolerances are 2 × 10⁻⁶ relative and 2 × 10⁻⁹ absolute. This check reproduces the calculations starting from saved fits and posterior samples.

## Inputs and provenance

- [Siren fits](inputs/siren_fits.json) contains the values used from the two December 8 fit records. The original fit code is [harness_rev.py](../../sources/Cosmology%20review%202026-12-08/harness_rev.py).
- `inputs/release.npy` contains rows 0 through 8 of Frel_table.npy. The mixing fraction increases by 0.05 per row. The 3,001 columns span redshift 30 down to 0 in steps of 0.01. The [source hashes](inputs/source_sha256.json) identify the original table, fit archive and packaged siren columns.
- [Siren samples](sirens/columns.npz) are a numerical subset of the LIGO Scientific Collaboration, Virgo Collaboration and KAGRA Collaboration, [Data release for GWTC-6.0: Constraints on the Cosmic Expansion Rate and Modified Gravitational-Wave Propagation](https://doi.org/10.5281/zenodo.24369472), 2026, licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The same license applies to these extracted columns. The collaborators supplied the observations and original posteriors. The model comparisons here are independent of the collaborations.

## Rebuild the siren subset from the public archive

The included [extractor](sirens/samples.py) retains H₀ and, where sampled, Ωₘ and w from five Bilby results, uniform-prior bounds and the separate GW170817 bright-siren curve. The stored arrays preserve the sampled values in their original order. The comparison uses the equal-pipeline subsampling procedure in the LVK plotting tutorial for the DES check. See the [LVK paper](https://arxiv.org/abs/2612.23218).

For a fresh extraction, copy `sirens/histories.py`, `sirens/metadata.json` and `sirens/samples.py` into a new directory and run `python -B samples.py` there. The extractor downloads the 431 MB Zenodo archive if needed, checks its size and published MD5, and reads selected members without unpacking the archive to disk. It leaves an existing columns.npz in place.
