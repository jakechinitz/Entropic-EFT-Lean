import Entropic.Propagation.Time

/-! The retarded boundary prescription is selected by positive time support.
The complex frequency convention here is exp(+i z t). -/
noncomputable section
namespace Entropic.Propagation
open MeasureTheory Complex

/-- Positive-time part of i times the difference of the two time orderings. -/
def retarded (E Z t : ℝ) : ℂ :=
  if 0 < t then I * weight E Z * (evolution E (I * t) - evolution E (-I * t)) else 0

theorem causal {t : ℝ} (ht : t ≤ 0) (E Z : ℝ) : retarded E Z t = 0 := by
  simp [retarded,not_lt.mpr ht]

private theorem nonzero {z : ℂ} (hz : 0 < z.im) (a : ℝ) : z - a ≠ 0 := by
  intro e; have v := congrArg Complex.im e; simp at v; exact hz.ne' v

theorem retarded_transform {E Z : ℝ} (he : 0 < E) (hz : 0 < Z) {z : ℂ} (h : 0 < z.im) :
    ∫ t in Set.Ioi (0:ℝ), retarded E Z t * exp (I * z * t) =
      (((E : ℂ)^2 - z^2) * Z)⁻¹ := by
  have hm : (I * (z - E)).re < 0 := by simp [h]
  have hp : (I * (z + E)).re < 0 := by simp [h]
  have eq : ∀ t ∈ Set.Ioi (0:ℝ), retarded E Z t * exp (I * z * t) =
      I * weight E Z * (exp (I * (z - E) * t) - exp (I * (z + E) * t)) := by
    intro t ht
    rw [retarded,ite_eq_left (show 0 < t from ht),mul_assoc,sub_mul,evolution,evolution,
      ← Complex.exp_add,← Complex.exp_add]
    ring_nf
  rw [setIntegral_congr_fun measurableSet_Ioi eq,integral_const_mul,
    integral_sub (integrableOn_exp_mul_complex_Ioi hm 0) (integrableOn_exp_mul_complex_Ioi hp 0),
    integral_exp_mul_complex_Ioi hm 0,integral_exp_mul_complex_Ioi hp 0]
  simp only [ofReal_zero,mul_zero,Complex.exp_zero,weight]
  push_cast
  have n : (E : ℂ) ≠ 0 := by exact_mod_cast he.ne'
  have m : (Z : ℂ) ≠ 0 := by exact_mod_cast hz.ne'
  have l : z - E ≠ 0 := nonzero h E
  have r : z + E ≠ 0 := by simpa using nonzero h (-E)
  rw [show (E : ℂ)^2 - z^2 = -(z-E)*(z+E) by ring]
  field_simp
  ring

theorem retarded_poles (E δ : ℝ) (z : ℂ) :
    (E : ℂ)^2 - (z + I*δ)^2 = 0 ↔ z = E - I*δ ∨ z = -E - I*δ := by
  rw [sub_eq_zero,sq_eq_sq_iff_eq_or_eq_neg]
  constructor
  · rintro (a|a)
    · left; linear_combination -a
    · right; linear_combination a
  · rintro (a|a)
    · left; linear_combination -a
    · right; linear_combination a

theorem poles_below (E : ℝ) {δ : ℝ} (hd : 0 < δ) {z : ℂ}
    (h : (E : ℂ)^2 - (z + I*δ)^2 = 0) : z.im < 0 := by
  rcases (retarded_poles E δ z).mp h with rfl|rfl <;> simp [hd]

end Entropic.Propagation
