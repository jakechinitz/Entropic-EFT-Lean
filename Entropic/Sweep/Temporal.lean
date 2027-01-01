import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

noncomputable section
namespace Entropic.Sweep.Ana
open Real MeasureTheory Complex

/-! ### C08-67: Euclidean TT covariance, temporal transform -/

/-- C08-67 (forward transform): for a > 0, ∫_ℝ e^{−a|τ|} e^{−iωτ} dτ = 2a/(a² + ω²); with a = c|k| and
prefactor c/(2Z_G|k|) this is (c²/Z_G)/(ω² + c²|k|²). -/
theorem two_sided_transform (a ω : ℝ) (ha : 0 < a) :
    ∫ τ : ℝ, (Real.exp (-a * |τ|) : ℂ) * cexp (-(ω * I * τ)) = 2 * a / (a ^ 2 + ω ^ 2) := by
  have hR : ∫ τ in Set.Ioi (0:ℝ), (Real.exp (-a * |τ|) : ℂ) * cexp (-(ω * I * τ)) = 1 / (a + ω * I) := by
    have e : ∀ τ ∈ Set.Ioi (0:ℝ), (Real.exp (-a * |τ|) : ℂ) * cexp (-(ω * I * τ)) = cexp ((-a + -ω * I) * τ) := by
      intro τ hτ; rw [abs_of_pos hτ]; push_cast; rw [← Complex.exp_add]; ring_nf
    rw [setIntegral_congr_fun measurableSet_Ioi e, integral_exp_mul_complex_Ioi (by simp [ha]) 0]
    simp only [ofReal_zero, mul_zero, Complex.exp_zero]
    rw [show (-(a:ℂ) + -ω * I) = -((a:ℂ) + ω * I) by ring, div_neg, neg_div, neg_neg]
  have eL : ∀ τ ∈ Set.Iic (0:ℝ), (Real.exp (-a * |τ|) : ℂ) * cexp (-(ω * I * τ)) = cexp (((a:ℂ) + -ω * I) * τ) := by
    intro τ hτ; rw [abs_of_nonpos hτ]; push_cast; rw [← Complex.exp_add]; ring_nf
  have hL : ∫ τ in Set.Iic (0:ℝ), (Real.exp (-a * |τ|) : ℂ) * cexp (-(ω * I * τ)) = 1 / (a - ω * I) := by
    rw [setIntegral_congr_fun measurableSet_Iic eL, integral_exp_mul_complex_Iic (by simp [ha]) 0]
    simp only [ofReal_zero, mul_zero, Complex.exp_zero]; congr 1; ring
  have intR : IntegrableOn (fun τ : ℝ => (Real.exp (-a * |τ|) : ℂ) * cexp (-(ω * I * τ))) (Set.Ioi 0) := by
    refine (integrableOn_exp_mul_complex_Ioi (a := -a + -ω * I) (by simp [ha]) 0).congr_fun (fun τ hτ => ?_)
      measurableSet_Ioi
    rw [abs_of_pos hτ]; push_cast; rw [← Complex.exp_add]; ring_nf
  have intL : IntegrableOn (fun τ : ℝ => (Real.exp (-a * |τ|) : ℂ) * cexp (-(ω * I * τ))) (Set.Iic 0) :=
    (integrableOn_exp_mul_complex_Iic (a := a + -ω * I) (by simp [ha]) 0).congr_fun
      (fun τ hτ => (eL τ hτ).symm) measurableSet_Iic
  rw [← intervalIntegral.integral_Iic_add_Ioi intL intR, hL, hR]
  have h1 : (a : ℂ) - ω * I ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
  have h2 : (a : ℂ) + ω * I ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
  have h3 : (a : ℂ) ^ 2 + ω ^ 2 ≠ 0 := by
    have : (0:ℝ) < a ^ 2 + ω ^ 2 := by positivity
    exact_mod_cast this.ne'
  field_simp
  ring_nf; rw [I_sq]; ring

end Entropic.Sweep.Ana
