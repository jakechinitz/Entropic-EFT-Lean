# GWTC-6 sirens and the fitted release history

18 December 2026. Exploratory comparison of two existing expansion histories. The public siren samples give no useful separation. Both models have standard tensor propagation in this test.

## Distance predictions

I used the December 8 cosmology review's matched Dovekie fits with no low-redshift offset and 0.06 eV neutrino mass. The predictors already use other cosmological data, including supernovae. The sirens supply a separate check. They do not turn these into predictions calibrated solely by gravitational waves.

The linear release history from the actual retained-well table gives H₀ = 68.45837 km/s/Mpc and the matched flat ΛCDM history gives 68.33799. The reconstruction uses the late-time neutrino approximation in the local harness for both histories. The stored GEO fit uses its derived info.H0_geo in place of the placeholder params.H0. The reconstructed value agrees with info.H0_geo to better than 0.000001 km/s/Mpc. I used the standard release solution only. The optional early mode is outside this comparison.

| Redshift | ΛCDM luminosity distance (Mpc) | Release (Mpc) | Relative shift |
|---|---:|---:|---:|
| 0.1 | 471.43 | 470.72 | −0.151% |
| 0.5 | 2899.93 | 2897.97 | −0.068% |
| 1.0 | 6760.68 | 6760.37 | −0.0046% |
| 1.5 | 11158.74 | 11161.54 | +0.025% |
| 2.0 | 15890.97 | 15896.72 | +0.036% |

The maximum absolute relative difference on the grid 0.0005 through 2 is 0.176%. The higher present expansion rate of the release solution reduces nearby distances. Its slightly lower expansion rate over part of the path to higher redshift cancels most of that difference in the integrated distance. This explains why the two predictions nearly coincide near redshift one.

## Siren check

The [LVK cosmology study](https://arxiv.org/html/2612.23218v1) combines 302 dark sirens with GW170817. I checked the [released posterior samples](https://doi.org/10.5281/zenodo.24369472) against the paper. Equal mixing of the two DES luminosity-weighted FullPop-4.0 pipelines followed by bright-siren weighting gives 71.93 with a central 68.3% interval of 65.48 to 80.62 km/s/Mpc. LVK quotes 71.9 and 65.6 to 80.7. Small differences arise from finite samples and the use of weighted quantiles here. This H₀-only cross-check uses the collaboration's fixed cosmology.

To allow the distance curve to change, I used the separate spectral-siren analyses that sample the matter density, with or without a constant free w. These analyses omit galaxy-catalog information. I held each model's H₀ fixed and selected the closest proxy by minimizing squared fractional distance errors on a uniform redshift grid through z = 2. This step uses only the two predicted curves. For the release history the free-w proxy has Ωₘ = 0.30007 and w = −1.00299. Its maximum discrepancies through z = 2 are 0.0064% in luminosity distance, 0.075% in H and 0.088% in differential comoving volume. These proxy parameters have no interpretation as independently measured theory parameters.

For each spectral run I estimated the ratio of sampled posterior densities at the two fixed proxy points with a Gaussian kernel and Scott bandwidth. The sampled cosmological priors are uniform within each run. Marginalized population assumptions are shared within that run. I evaluated the public GW170817 H₀ curve separately following LVK's combination prescription. The ratios below put the release solution in the numerator. A ratio of one is a tie.

| LVK spectral-siren analysis | Spectral only | With GW170817 |
|---|---:|---:|
| Flat ΛCDM proxy, FullPop-4.0 | 0.9945 | 0.9967 |
| Free w proxy, FullPop-4.0 | 0.9946 | 0.9968 |
| Free w proxy, FullPop 3 Peaks | 0.9982 | 1.0004 |

These rows reuse the same observations. They cannot be multiplied together or combined with the DES check. With the same bandwidth, changing the redshift limit to 1, 2, 3 or 5 and matching either distances or both distances and H gives combined ratios of 0.9960 to 1.0007. Including bandwidths from half to 1.5 times Scott gives 0.9824 to 1.0057. Even the sign of the small preference is unstable. The range is a sensitivity check, not a credible interval.

The released results contain posteriors for LVK's cosmologies. This approximation evaluates two nearby points inside each such family. It gives neither a model Bayes factor nor an exact release-model likelihood. An exact analysis would recompute the population likelihood, source redshifts, merger-rate and volume terms and detection selection under the release model. The approximation error in that likelihood has no rigorous bound here. Given the distance overlap and present precision, I would not prioritize that refit to distinguish these two fixed histories.

## Reproduction

Run from this directory with Python 3.11 or later, NumPy and SciPy.

    python -B histories.py
    python -B samples.py
    python -B compare.py

The [distance table](distances.csv) contains the two curves and the [sensitivity table](ratios.csv) contains the projected parameters and all 120 evaluations. The latter's final column is a fixed-bandwidth, independent-sample numerical diagnostic only. Each projection uses the full released samples. Changing the grid limit does not filter events by redshift.

See the [input notes](../README.md) for data attribution, checksums and regeneration instructions.
