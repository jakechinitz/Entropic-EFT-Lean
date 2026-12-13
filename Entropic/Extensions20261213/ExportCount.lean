import Mathlib

/-!
# The export test of the galactic count, and the count in native units (Section 13.2; Appendices H.6, H.8, N.8, O.3, P.3)

The galactic response has `ε = g/(4π²)` tilt ladders per displaced nat in the deep regime (O.3). Per radian of the
Compton phase of the source this is `g/(2π)` ladders. This file proves the identities behind that form and the
comparison with what the specified renewal exports.

Count in native units:

* `displaced_per_length`: a mass `M` displaces `n_nat 4πr² = 2πMc/ħ` nats per unit radius, with
  `n_nat = g_b c/(2Għ)` and `g_b = GM/r²`.
* `ladders_per_length`: with `ε` ladders per displaced nat this is `g Mc/(2πħ)` ladders per unit radius, one
  register's worth `g` per Compton wavelength `2πħ/(Mc)`.
* `per_bit_per_layer`: a committed bit of mass `ħ/(cL)` (Section 13.2) advances one radian of Compton phase per
  layer `L`, displaces `2π` nats and holds `g/(2π)` ladders.
* `eps_as_ratio`, `count_per_radian`: `ε = (g/2π)/(2π)`.
* `mutual_flux_half`: half of `Θ = ħH/(2π)` per ladder gives the mutual field energy flux `a₀Mc/2` through every
  sphere, with `a₀ = εcH`.
* `deep_product`, `simple_law`: the same matching gives `g_R g_obs = a₀ g_b` and `ν = 1/2 + √(1/4 + a₀/g_b)`.

Export test (readings fixed beforehand in `02 Research/Galactic response premise 2026-12-13/READINGS.md`):

* `record_per_radian`: a source of committed entropy `D` advances `D/ln 2` radians per update (Section 13.2) and
  its history record grows by `D` per update (P.3), so the record is `ln 2` nats per radian for every source.
* `source_record_fails`: for `7.4198 ≤ g ≤ 7.4199` this is between `0.586` and `0.588` of the count `g/(2π)`.
* `one_bit_cell_excess`, `whole_register_iff`: the whole exported register of a cell holding one committed bit is
  `2π` times the count, and equals it only for a cell holding `2π` bits.
* `recurrences_per_radian`: the electron has one marked recurrence per `(3/2)Z_e` radians.
* `ladders_per_record_nat`, `displaced_per_record_nat`: `ε/b = g/(2π ln 2)` ladders and `2π/ln 2 = 1/b` displaced
  nats per nat of source record, with `b = ln 2/(2π)` the angular coefficient.

Inputs, not formalized: the identification of the rates with the manuscript's renewal, mass map and marked
recurrence; the numerical exclusion costs on the 1680-state ensemble; the value of `g`. The count itself is the
postulate of N.8.
-/

noncomputable section
namespace Entropic.Extensions20261213.ExportCount
open Real

theorem displaced_per_length (G M c ħ r : ℝ) (hG : 0 < G) (hħ : 0 < ħ) (hr : 0 < r) :
    (G * M / r ^ 2) * c / (2 * G * ħ) * (4 * π * r ^ 2) = 2 * π * M * c / ħ := by
  field_simp
  ring

theorem ladders_per_length (g M c ħ : ℝ) (hħ : 0 < ħ) :
    g / (4 * π ^ 2) * (2 * π * M * c / ħ) = g * (M * c / (2 * π * ħ)) := by
  have hπ : 0 < π := Real.pi_pos
  field_simp
  ring

theorem per_bit_per_layer (g c ħ L : ℝ) (hc : 0 < c) (hħ : 0 < ħ) (hL : 0 < L) :
    (ħ / (c * L)) * c * L / ħ = 1 ∧
    2 * π * (ħ / (c * L)) * c / ħ * L = 2 * π ∧
    g / (4 * π ^ 2) * (2 * π * (ħ / (c * L)) * c / ħ * L) = g / (2 * π) := by
  have hπ : 0 < π := Real.pi_pos
  refine ⟨?_, ?_, ?_⟩
  · field_simp
  · field_simp
  · field_simp
    ring

theorem eps_as_ratio (g : ℝ) : (g / (2 * π)) / (2 * π) = g / (4 * π ^ 2) := by
  have hπ : 0 < π := Real.pi_pos
  field_simp
  ring

theorem count_per_radian (g : ℝ) : g / (4 * π ^ 2) * (2 * π) = g / (2 * π) := by
  have hπ : 0 < π := Real.pi_pos
  field_simp
  ring

theorem mutual_flux_half (ε G M c ħ H r : ℝ) (hG : 0 < G) (hħ : 0 < ħ) (hr : 0 < r) :
    (ε * ((G * M / r ^ 2) * c / (2 * G * ħ))) * ((ħ * H / (2 * π)) / 2) * (4 * π * r ^ 2) * c
      = (ε * c * H) * M * c / 2 := by
  have hπ : 0 < π := Real.pi_pos
  field_simp
  ring

theorem deep_product (ε G c ħ H gb p : ℝ) (hG : 0 < G) (hħ : 0 < ħ)
    (h : p / (8 * π * G) = (ε * (gb * c / (2 * G * ħ))) * ((ħ * H / (2 * π)) / 2)) :
    p = (ε * c * H) * gb := by
  have hπ : 0 < π := Real.pi_pos
  have h8 : (8 * π * G) ≠ 0 := by positivity
  rw [div_eq_iff h8] at h
  rw [h]
  field_simp
  ring

theorem simple_law (ν y : ℝ) (hν : 1 ≤ ν) (h : ν * (ν - 1) = y) :
    ν = 1 / 2 + Real.sqrt (1 / 4 + y) := by
  have hsq : (ν - 1 / 2) ^ 2 = 1 / 4 + y := by nlinarith
  have hpos : 0 ≤ ν - 1 / 2 := by linarith
  have hs : Real.sqrt (1 / 4 + y) = ν - 1 / 2 := by
    rw [← hsq]
    exact Real.sqrt_sq hpos
  rw [hs]
  ring

theorem record_per_radian (D : ℝ) (hD : D ≠ 0) : D / (D / Real.log 2) = Real.log 2 := by
  have h2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  field_simp

theorem source_record_fails (g : ℝ) (h1 : 7.4198 ≤ g) (h2 : g ≤ 7.4199) :
    0.586 < Real.log 2 / (g / (2 * π)) ∧ Real.log 2 / (g / (2 * π)) < 0.588 := by
  have hl := Real.log_two_gt_d9
  have hu := Real.log_two_lt_d9
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have hπ : 0 < π := Real.pi_pos
  have hg : 0 < g := by linarith
  have hlog : 0 < Real.log 2 := by linarith
  have e : Real.log 2 / (g / (2 * π)) = Real.log 2 * (2 * π) / g := by
    field_simp
  rw [e]
  constructor
  · rw [lt_div_iff₀ hg]
    nlinarith [mul_pos hlog hπ]
  · rw [div_lt_iff₀ hg]
    nlinarith [mul_pos hlog hπ]

theorem one_bit_cell_excess (g : ℝ) (hg : g ≠ 0) : (g / 1) / (g / (2 * π)) = 2 * π := by
  have hπ : 0 < π := Real.pi_pos
  field_simp

theorem whole_register_iff (g m : ℝ) (hg : g ≠ 0) (hm : m ≠ 0) : g / m = g / (2 * π) ↔ m = 2 * π := by
  have hπ : (2 * π) ≠ 0 := by positivity
  constructor
  · intro h
    have h' := (div_eq_div_iff hm hπ).mp h
    exact (mul_left_cancel₀ hg h').symm
  · intro h
    rw [h]

theorem recurrences_per_radian (r Z : ℝ) (hr : r ≠ 0) (hZ : Z ≠ 0) :
    r / (3 / 2 * Z * r) = 2 / (3 * Z) := by
  field_simp

theorem ladders_per_record_nat (g : ℝ) :
    (g / (4 * π ^ 2)) / (Real.log 2 / (2 * π)) = g / (2 * π * Real.log 2) := by
  have hπ : 0 < π := Real.pi_pos
  have h2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  field_simp
  ring

theorem displaced_per_record_nat : (2 * π) / Real.log 2 = 1 / (Real.log 2 / (2 * π)) := by
  have hπ : 0 < π := Real.pi_pos
  have h2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  field_simp

end Entropic.Extensions20261213.ExportCount
