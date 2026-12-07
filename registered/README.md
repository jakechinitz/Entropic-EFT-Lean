# Registered predictions

Files here are forward predictions fixed before comparison with the data they name. The git commit is their public
timestamp; the SHA-256 file records the exact bytes. Calculations and status: the research folders named in each file.

| File | Date | Content |
|---|---|---|
| `registered_predictions_highz_2026-10-29.json` | 2026-10-29 | P1: M_dyn/M_bar = ν(g_bar/a0(z)), a0(z) = εcH(z), tabulated for z = 0–14 with a falsifier; P2: XLSSC 122 inner 20 kpc projected mass 20–35 % below a matched NFW; P3: halo-abundance ratios to ΛCDM at z = 1.98 and 14.44. Records the existing RC100 tension at z ≈ 2 and that the UV luminosity function does not separate the theories. |
| `registered_predictions_homogeneous_mode_2026-10-29.json` | 2026-10-29 | Trace-coupled homogeneous mode (EDE proxy at z_eq, ω_c tied): R1 H0 = 69.5 ± 0.8; R2 a0 = 1.27e-10 m s⁻²; R3 early energy 2–5 % at z ≈ 3400, n_s = 0.976; R4 high-z halo and UV-LF ratios to ΛCDM. Falsifiers and caveats inside. |
| `registered_predictions_homogeneous_mode_joint_2026-10-30.json` | 2026-10-30 | Same mode fitted jointly with the direct geodesic release: J1 H0 = 69.4 ± 0.6; J2 a0 = 1.27e-10 m s⁻²; J3 r_drag = 146.4 Mpc; J4 halos at z = 14.5 1.33–1.41× ΛCDM, UV LF +0.07 dex; J5 z = 1.98 cluster abundance 1.22× ΛCDM, unchanged by the mode. f_EDE = 0.018 ± 0.010; χ² 1.0 below ΛCDM at equal parameter count. |
| `registered_predictions_vacuum_density_2026-10-30.json` | 2026-10-30 | Release normalization from the atomic-hydrogen cooling threshold: V1 Ω_Λ = 0.67–0.74 for retention gates 12–17 km/s (required 0.707), falsified by a converged feedback-resolved I_rel outside 85–105; V2 halos below about 5×10⁷ M☉ at z ≈ 10 retain no mixed, record-carrying gas. |

## Registered elsewhere in this repository

The forward tests of 9 November 2026 (`REGISTRATION_2026-11-09_v2.txt`, SHA-256 `30aff1907e40b03e…`, hash file dated
2026-11-09T20:46:07Z) are in [`../data/empirical/sources/Forward tests 2026-11-09`](../data/empirical/sources/Forward%20tests%202026-11-09).
Section 2 registers the Gaia DR4 wide-binary outcome: Newtonian internal dynamics at 10 to 30 kAU, rejected by a
velocity enhancement of one percent or more at three standard deviations in DR4 analyses that model undetected
companions and are reproduced independently. That file was first committed here on 2026-12-07, after Gaia DR4
(2 December 2026), so its commit is not its public timestamp. The public record that predates the release is the
full paper in commit `a90b8191ef` (pull request 23, opened 2026-11-08, merged 2026-11-14), which states the
Newtonian prediction and the one percent threshold at 10 to 30 kAU.
