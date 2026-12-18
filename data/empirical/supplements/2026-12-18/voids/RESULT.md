# How empty must a void be?

18 December 2026. Exploratory calculation for the fitted exponential allocation in Appendix O.12 and the selected low-density completion. The calculation stops at first contact with the pressure branch.

## Main result

The pressure threshold lies far below the fitted central density of a representative stack of large voids. This makes large void stacks a low priority as a test of this particular pressure mechanism. A smaller, earlier difference remains between the distributions of baryons and gravitating matter.

All densities Δ below are **fractions of the cosmic mean of the same component at the same epoch**. A density contrast of −0.60 means Δ = 0.40. Total matter here includes baryons and cold capacity, excluding radiation and vacuum. A galaxy count is a different observable.

| Redshift | Capacity Δ at first contact | Baryon Δ in the spherical calculation | Total matter Δ in the spherical calculation | Upper bound on total Δ at contact through that epoch |
|---|---:|---:|---:|---:|
| 0 | 3.00% | 3.69% | 3.11% | 3.31% |
| 0.25 | 1.80% | 2.50% | 1.91% | 2.09% |
| 0.50 | 1.34% | 2.03% | 1.45% | 1.61% |
| 1 | 1.09% | 1.76% | 1.19% | 1.32% |
| 2 | 1.11% | 1.67% | 1.20% | 1.28% |

The spherical columns describe different histories selected to reach the threshold at the indicated time. They do not describe one evolving void. The last column uses an analytic inequality and a numerical maximum over the fitted history. The 3% capacity threshold at z = 0 was already in the paper. The translation to total matter, its redshift dependence and the following sensitivity comparisons are the additions here.

## A bound before pressure begins

Take the common, single-stream baryon and capacity flow, homogeneous clock release, conserved baryons, equal initial contrasts before release, and a monotonically emptying underdensity. Write b = Δ_b, S = exp(−η F), B for the would-be cold density today, and ω_b for the baryon density today in the same units. For any given time t the stock equation gives

    I(t) = ∫ [b(t)/b(t')] (−dS(t'))
    Δ_C = (b − I)/S
    Δ_m = [ω_b b + B(b − I)] / (ω_b + B S).

Since b(t) ≤ b(t') ≤ 1 during release, b(1−S) ≤ I ≤ 1−S. Two consequences follow without a choice of spherical expansion rate.

1. At first contact Δ_C = ℓ = 3(K−V) a³/(B S). Thus b ≤ 1−S+Sℓ and Δ_m ≤ ℓ + ω_b(1−S)(1−ℓ)/(ω_b+B S). The limiting case assumes maximal local depletion. The bound applies at first contact, with no assumption about how matter moves afterwards.
2. While cold, 0 ≤ (b−Δ_m)/(1−b) ≤ B(1−S)/(ω_b+B S). At z = 0 the right side is 1.68%. This bounds the relative increase in the **normalized matter deficit at fixed normalized baryon density** against a common-flow dust reference. Projected shear, the baryon fraction itself and differences in initial conditions have separate sensitivities.

The selected floor is K = 0.33699638. Within this same law, even changing K has a limit. The homogeneous universe must still be cold today, so K ≤ V(1)+B S(1)/3 = 0.37483. At z = 0.57 this extreme value bounds first contact through that epoch to at most 26.5% of mean matter density, versus 1.54% or less for the chosen K. This bound concerns a constant K and the specified transition law only. Nonmonotone flow, shell crossing, relative baryon motion or inhomogeneous transfer can invalidate the argument.

## Comparison with the matched ΛCDM fit

The two parameter sets come from the same archived massless-neutrino comparison in `Unified empirical program 2026-10-23/results/cosmology_final.json`. This is the exponential fit for which the pressure law was evaluated. The [siren comparison](../sirens/RESULT.md) used a separate linear-depletion fit. Neither model has been fitted to void data here.

At z = 0.5, for identical enclosed **matter** fractions, a common proper radius of 20 Mpc and no galaxy bias, the spherical interior gives the following results.

| Matter fraction | Release baryon density / mean | Baryon fraction enhancement relative to its own cosmic value | Peculiar outflow, release | Peculiar outflow, ΛCDM |
|---|---:|---:|---:|---:|
| 40% | 40.42% | 1.04% | 309.5 km/s | 311.6 km/s |
| 20% | 20.53% | 2.64% | 447.1 km/s | 450.5 km/s |
| 10% | 10.57% | 5.72% | 532.8 km/s | 537.4 km/s |
| 5% | 5.58% | 11.69% | 585.1 km/s | 590.9 km/s |

The fractional enhancement grows as the density drops, but the actual difference in baryon density stays below 0.006 times the cosmic baryon mean in these examples. These conditional predictions compare different initial seeds at fixed final matter density. Ordinary baryon physics, feedback and tracer selection were omitted. A comparison with observed voids needs mocks with those effects in both theories.

## Observational scale

[Sánchez et al., DES-SV, Figure 13](https://arxiv.org/abs/1605.03982) fit a central matter contrast of −0.60 for a stack of 87 voids with mean redshift 0.57. The spherical threshold at that redshift is about 0.0138 of the mean. A stacked profile does not exclude much emptier subregions. The reported central fit has a profile model and fixed slopes.

[Baryons in the Darkest Sites of the Universe, section VI](https://arxiv.org/html/2605.01994v1) find a mean electron density fraction 0.42 ± 0.30 in a uniform interior model from CHIME/FRB sightlines. The statistical uncertainty alone is about 70 times the 0.0042 baryon-density separation for the 40% example above if electrons trace baryons. The catalogs, projection and radial weight differ. These measurements cannot be combined into a claim for a detected baryon excess.

As a projection check, I used the DES-SV best-fit shape as an illustrative common **baryon** template, with central contrast −0.60, scale 1.05 void radii and slopes 2.1 and 9.1. This is a deliberate modeling assumption. DES measured lensing. For each enclosed sphere, convert b to Δ_m = g(b), then recover the local total density as g(b) + g'(b)(b_local−b). Assume nested noncrossing spheres and homogeneous radiation. Project the excess mass along the line of sight through 30 void radii and form ΔΣ = mean interior Σ − local Σ. At fixed proper radius the maximum absolute profile difference over 0.2 to 2 void radii is about 0.020% of the ΛCDM peak. The larger normalized contrast is largely offset by the smaller background matter density. This cancellation depends on the matched fits, profile and conditioning. These are projected mass densities in common units, before source geometry, miscentering, selection and covariance. No likelihood was evaluated.

## Are large coherent patches this empty plausible?

An illustrative 20 Mpc/h **comoving** sphere reaching first contact today needs initial contrast −0.130 at a = 0.01 in this prescription. Its baryon Lagrangian radius is about 6.66 Mpc/h. The saved linear spectrum gives an estimated rms of 0.0122 on that scale at the initial time. Changing the start to a = 0.005 or 0.02 gives initial amplitudes about 11 or 10 times the corresponding rms. This is an order-of-magnitude check on a coherent spherical patch. It is neither a detection significance nor an abundance calculation for real voids. Small local minima within larger voids are a separate question.

I converted the z = 30 saved [CAMB Weyl spectrum](https://camb.readthedocs.io/en/latest/transfer_variables.html) to matter power using the subhorizon Poisson relation, negligible slip and the growing solution proportional to a + 2a_eq/3 before release. The spherical top-hat window uses R_L = R Δ_b^(1/3). The input ends at k = 1 h/Mpc. Truncating there, extending flat dimensionless power or increasing it linearly to k = 100 h/Mpc changes the rms for the 20 Mpc/h case by less than 0.2%. The much smaller-scale tail and multistream dynamics are unconstrained by this exercise.

## Numerical checks and files

The code advances the relative scale y, its logarithmic derivative and the integrated loss D = ∫ y³ (−dS). The radial acceleration follows the local Raychaudhuri equation. Radiation follows the local scale for the archived-patch check and the main table. The homogeneous-radiation variant checks the sensitivity. The first crossing is obtained by interpolation across neighboring seeds on the cold equations. Any colder-equation continuation beyond first contact serves only as a root bracket. No pressure-phase profile is inferred.

The archived −0.1 seed's baryon and capacity ratios were reproduced within 0.0000001. Doubling integration and seed resolution changed the present total matter threshold by less than 0.000001. Treating radiation as homogeneous shifted it by about 0.0000015. The projected difference converged to within 0.000001 of the reference peak under doubled radial and increased quadrature resolution. Systematic uncertainties dominate.

Run with Python, NumPy and SciPy in this directory. The scripts use one numerical thread at idle priority on Windows.

| Script | Results |
|---|---|
| `python -B voids.py` | [Thresholds](onset.csv), [matched comparisons](predictions.csv) |
| `python -B bounds.py` | [Necessary limits](bounds.csv) |
| `python -B check.py` | [Stability](checks.csv), [initial fluctuation scales](seed_scale.csv) |
| `python -B lens.py` | [Projected mass contrast](projected_profile.csv) |
