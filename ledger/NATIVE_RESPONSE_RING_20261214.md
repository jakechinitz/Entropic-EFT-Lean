# Native response, direction records and ring matching: manuscript and formalization map

The full manuscript of 14 December 2026 revises four passages:

- **S.9** gains the product mean field of the native CP⁸ gluing: every ordered minimizer selects one complex line,
  and the coexistence coupling is κ = 4.90691 with an order-parameter jump of 0.41476.
- **S.7** replaces the finite-box response table with the long-wavelength response of the filled diamond spinor and
  its leading logarithms. It also adds the full diamond scalar determinant, which gives c_γ² < 0.9 at every common
  hopping.
- **I.9** states the shared two-mode deficit of the direction record.
- **I.7a** gains a separation bound at every positive pinning, curvature-matched ring scales, the ordinary electric
  energy at strong pinning, and the quartic matching to the finite-count action with a minimum of fourteen slots.

`Entropic/Extensions20261214/` formalizes the algebra. The research folders are under `research/`.

## Statements of the manuscript

| Passage | Module | What is proved | Ledger |
|---|---|---|---|
| I.7a separation | `RingMatching` | `2 − 2cos(π/6) = 2 − √3` (`path_lowest`); every total phase has a plane wave below `2 − √3` (`cycle_plane_wave`); with the sector bounds as hypotheses, separation `≥ max(ϑ/6, ϑ − 2) > 0` (`separation`) | C10-118 |
| I.7a curvature | `RingMatching` | `F(s) = sD₅(ϑ+s) − 2D₄(ϑ+s)`, its first and second derivatives (`hasDerivAt_F`, `hasDerivAt_F'`), and `F'' > 0` for `ϑ ≥ 4` (`F''_pos`) | C10-119 |
| I.7a clock | `RingMatching` | `r² = 32/9`, `3r²/16 = 2/3` (`clock_square`); `4(dκ_E)(dκ_M) = 1` and `g² = 2√6 h` (`common_cone`) | C10-121 |
| I.7a slot count | `RingMatching` | `Σφ² = 6T`, `Σφ⁴ = 9T²` (`adjoint_moments`); the ring and count actions to fourth order (`ring_quartic`, `count_quartic`); `ϑ(2) = 0`, `η(2) = 35/36` (`vartheta_at_two`, `eta_at_two`); `3β/(2M) < 35/36 ↔ M > 54β/35` (`slot_condition`); fourteen is the least admissible count (`fourteen_slots`) | C10-122 |
| I.9 | `FermionRecord` | `1 − (1 − s)² = 2s − s²`, the deficit `λs²` (`shared_two`, `pair_return`) | C10-109 |
| S.9 | `CP8MeanField` | completed-square bond energy (`bond_square`); uniform-split moments `c²/3` (`split_moments`); three distinct eigenvalues excluded (`no_three_distinct`); a repeated upper eigenvalue unstable (`repeated_unstable`); `Tr H² = t²(N−1)/N` and the order parameter `s²` (`rank_one_trace`, `order_parameter`); `F'(t) = ((N−1)/N)(t/K − s)` and the coexistence form (`stationary_form`, `coexistence_form`); the series coefficients rise to `n = N − 2` and fall after, so the positive ones form one block (`coeff_step`, `coeff_mono`, `coeff_anti`, `coeff_unimodal`, `coeff_block`, `coeff_peak`); `κ < 45/4` stability (`origin_stable`); `κ ∈ (4.90690, 4.90692)`, `s² ∈ (0.41475, 0.41477)` from the decimal root (`coexistence_value`) | EM map (S.9) |
| S.7 scalar | `DiamondPhoton` | `V = (8/3)e₂`, `D = (32/3)e₃` for the tetrahedral steps (`variance_eq`, `defect_eq`); `b_p ≤ p³/(9(p−1))` (`magnetic_per_count`); `V̄_p ≥ 4/7` (`variance_lower`); `e_p ≥ (128/189)(p+1)` (`electric_lower`); the two cases `≤ 189/512` and `≤ 441/880` (`large_q_ratio`, `large_q_constant`, `small_q_ratio`, `finite_cases`); `189/512 + 441/880 < 9/10` and assembly (`total_bound`, `assemble`); `0.2427569 < c < 0.2427570` from the certified square (`speed_bracket`) | EM map (S.7) |
| S.7 spinor | `FermionRecord` | the zone-center term `2/(3m³N³)` and its shares of `0.94478`, `0.42975` (`zone_center`, `zone_center_shares`); the shell averages `1/(3vk³)`, `v/(3k³)` (`electric_average`, `current_average`, `current_integrand`); `Z_B/Z_E → v²` from the leading logarithms (`log_ratio`) | EM map (S.7) |

Inputs that the Lean takes as given:

- the spectral facts of the six-site ring: interlacing with the five-site path and the anchor-probability comparison
  (I.7a), the Schur-complement identity, and the monotonicity of `ϑ(x)` and `η(x)` on `x > 2` (an exact symbolic
  check in `coupling.py`);
- the value `β_M = 8.7736610450` from the character moments of I.4 and I.5, and the return bound `M ≥ 13.8693` of I.6;
- the simplex integration by parts, the two-root bound and the decimal root `t = 25.28111182894` of the CP⁸ series
  (`CP8 mean field 2026-12-14/check.py`);
- the walk counts `S_p`, `W_pq` and conditional area moments, the log-convexity `7 ≤ S_p/S_{p−1} ≤ 16`, and the
  exact rational sums through length 240 with their tail bound (`Diamond photon speed 2026-12-14/check.py`);
- the band integrals and quadrature of the spinor response (`Diamond fermion response 2026-12-14`).

Numerical, not formalized: the S.7 response table (Z_E, Z_B and c_ind/v at four masses), the matched values at
fourteen slots and the one-loop α⁻¹(1/d) = 47.5945 (C10-123), the ε_ϑ table, and the resolvent estimate at strong
pinning (C10-120).

## Research notes of 14 December (not cited by the manuscript)

| Module | Content | Source note |
|---|---|---|
| `FermionRecord` | rank `g = 3(2N_c)` (`mode_rank`); one shared renewal per cell gives `s ≤ 2/g`, or `1/g` for positive contractions (`rate_bound`, `rate_bound_pos`), and both are sharp (`sharp_signed`, `sharp_positive`); at `R ≤ 0.2732` the largest coefficient is below `0.0911 < 1/8 < 0.1435` (`wilson_ceiling`); at the phases `c(1, i, −1, −i)`, `Σz = Σz² = 0`, `W = 8`, `V·V = 0`, `V†V = 16/3` (`extra_phases`, `extra_wilson`, `extra_record`), and `z⁻³ = −z` (`inv_cube`) | Diamond fermion response/Record bound.md |
| `FermionRecord` | nonnegative eigenvalues with vanishing pair sum have rank at most one (`exterior_rank_one`); a fluctuating shared intensity leaves a positive variance (`intensity_variance`) | Independent records.md |
| `FermionRecord` | the cutoff condition `b ≥ (1 − m)/8 = 3991/32000` and the arithmetic of the energy exclusion (`cutoff_condition`, `threshold_value`, `sea_arithmetic`) | Filled sea.md |
| `FermionRecord` | record strengths `s ≃ 0.63`, `0.61` for the improved speed match `r_W ≃ 0.168` (`record_targets`) | Wilson comparison.md |

Consequence for I.9 (a research result; the manuscript states only the two-mode deficit): under the stated
assumptions, the complete-record values `r_W = 0.2683`, `0.2732` cannot come from one shared renewal per cell. Reaching
them needs independent per-mode clocks, a rate assumption that C.8 does not supply. The headline
`α_s⁻¹(μ_*) = 51.04` uses the dispersion value `0.2905` and does not depend on the record.
