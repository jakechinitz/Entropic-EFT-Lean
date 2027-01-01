import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A three-lag criterion for arbitrary cutoffs. T can be a normalized
two-step transfer. Insertions x and y may be different polarizations.
No spectral fitting or Gaussian assumption is needed. -/
noncomputable section
namespace Entropic.Clock.Test
open scoped InnerProductSpace
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def symmetric (T : H →ₗ[ℝ] H) := ∀ x y, ⟪T x,y⟫_ℝ = ⟪x,T y⟫_ℝ
def contraction (T : H →ₗ[ℝ] H) := ∀ x, ‖T x‖ ≤ ‖x‖
def C (T : H →ₗ[ℝ] H) (x y : H) (n : ℕ) := ⟪x,(T^n) y⟫_ℝ
def D (T : H →ₗ[ℝ] H) (y : H) (r : ℝ) :=
  C T y y 2 - 2*r*C T y y 1 + r^2*C T y y 0

variable {T : H →ₗ[ℝ] H}

theorem residual (s : symmetric T) (y : H) (r : ℝ) : D T y r = ‖T y - r • y‖^2 := by
  have f : C T y y 2 = ⟪T y,T y⟫_ℝ := by
    rw [s y (T y)]; rfl
  have g : C T y y 1 = ⟪T y,y⟫_ℝ := by rw [s y y]; rfl
  have e : C T y y 0 = ⟪y,y⟫_ℝ := rfl
  rw [D,f,g,e,norm_sub_sq_real,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,
    real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  ring

theorem exact_test (s : symmetric T) (y : H) (r : ℝ) :
    D T y r = 0 ↔ T y = r • y := by
  rw [residual s,sq_eq_zero_iff,norm_eq_zero,sub_eq_zero]

theorem exact_sequence (s : symmetric T) {y : H} {r : ℝ} (d : D T y r = 0) (x : H) (n : ℕ) :
    C T x y n = r^n * ⟪x,y⟫_ℝ := by
  have e : (T^n) y = (r^n) • y := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',Module.End.mul_apply,ih,map_smul,(exact_test s y r).mp d,smul_smul,pow_succ]
  rw [C,e,real_inner_smul_right]

theorem error_vector (c : contraction T) (y : H) {r : ℝ} (b : |r| ≤ 1) (n : ℕ) :
    ‖(T^n) y - r^n • y‖ ≤ n * ‖T y - r • y‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : (T^(n+1)) y - r^(n+1) • y =
        T ((T^n) y - r^n • y) + r^n • (T y - r • y) := by
      rw [pow_succ',Module.End.mul_apply,map_sub,map_smul,smul_sub,smul_smul,pow_succ]
      abel
    rw [e,Nat.cast_succ,add_mul,one_mul]
    refine (norm_add_le _ _).trans (add_le_add ((c _).trans ih) ?_)
    rw [norm_smul,Real.norm_eq_abs,abs_pow]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (abs_nonneg _) b)

theorem three_lags (s : symmetric T) (c : contraction T) (x y : H) {r : ℝ} (b : |r| ≤ 1)
    (n : ℕ) : |C T x y n - r^n * C T x y 0| ≤ ‖x‖ * (n * Real.sqrt (D T y r)) := by
  rw [residual s,Real.sqrt_sq (norm_nonneg _)]
  have e : C T x y n - r^n * C T x y 0 = ⟪x,(T^n) y - r^n • y⟫_ℝ := by
    rw [inner_sub_right,real_inner_smul_right]; rfl
  rw [e]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (error_vector c y b n) (norm_nonneg _))

end Entropic.Clock.Test
