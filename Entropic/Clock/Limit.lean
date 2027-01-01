import Entropic.Clock.ThreeLags
import Entropic.Foundations.Vacuum

/-! Observable convergence tests with varying microscopic state spaces.
Each lag counts a pair of slabs when using the positive sewn transfer. -/
noncomputable section
namespace Entropic.Clock.Test
open Filter Topology Propagation Foundations.Bose
open scoped InnerProductSpace

structure Cutoff where
  H : Type
  [ng : NormedAddCommGroup H]
  [ip : InnerProductSpace ℝ H]
  T : H →ₗ[ℝ] H
  sym : symmetric T
  short : contraction T

attribute [instance] Cutoff.ng Cutoff.ip

def stepFactor (E a : ℝ) := Real.exp (-E*a)

theorem propagation_limit (box : ℕ → Cutoff) (x y : ∀ k, (box k).H)
    {E τ : ℝ} (e : 0 ≤ E) (a : ℕ → ℝ) (ha : ∀ k, 0 ≤ a k) (n : ℕ → ℕ)
    (tn : Tendsto (fun k => a k * (n k : ℝ)) atTop (𝓝 τ))
    {A : ℝ} (equal : Tendsto (fun k => C (box k).T (x k) (y k) 0) atTop (𝓝 A))
    (small : Tendsto (fun k => ‖x k‖ * ((n k : ℝ) *
      Real.sqrt (D (box k).T (y k) (stepFactor E (a k))))) atTop (𝓝 0)) :
    Tendsto (fun k => C (box k).T (x k) (y k) (n k)) atTop (𝓝 (Real.exp (-E*τ) * A)) := by
  have ref : Tendsto (fun k => stepFactor E (a k) ^ (n k)) atTop (𝓝 (Real.exp (-E*τ))) := by
    have m := (tn.const_mul (-E)).rexp
    refine m.congr' (Eventually.of_forall fun k => ?_)
    rw [mul_comm (a k),← mul_assoc,mul_comm (-E),mul_assoc,Real.exp_nat_mul]
    rfl
  let err := fun k => C (box k).T (x k) (y k) (n k) -
    stepFactor E (a k) ^ n k * C (box k).T (x k) (y k) 0
  have lim : Tendsto err atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [Real.norm_eq_abs]
    refine squeeze_zero (fun k => abs_nonneg _) (fun k => ?_) small
    have b : |stepFactor E (a k)| ≤ 1 := by
      rw [stepFactor,abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr e) (ha k)
    exact three_lags (box k).sym (box k).short _ _ b _
  have u := lim.add (ref.mul equal)
  simpa only [err,sub_add_cancel,zero_add] using u

/-- Orthogonal equal-time polarization channels and a three-lag estimate
give the Fock two-point function at arbitrary physical separation. -/
theorem tt_limit {K : Type} [DecidableEq K] (P : Momenta K) (i j : K × Bool)
    (box : ℕ → Cutoff) (X : ∀ k, K × Bool → (box k).H)
    {Z τ : ℝ} (hz : 0 < Z) (a : ℕ → ℝ) (ha : ∀ k, 0 ≤ a k) (n : ℕ → ℕ)
    (tn : Tendsto (fun k => a k * (n k : ℝ)) atTop (𝓝 |τ|))
    (equal : Tendsto (fun k => C (box k).T (X k i) (X k j) 0) atTop
      (𝓝 (if i = j then weight ((gravitons P).freq j) Z else 0)))
    (small : Tendsto (fun k => ‖X k i‖ * ((n k : ℝ) *
      Real.sqrt (D (box k).T (X k j) (stepFactor ((gravitons P).freq j) (a k))))) atTop (𝓝 0)) :
    Tendsto (fun k => (C (box k).T (X k i) (X k j) (n k) : ℂ)) atTop
      (𝓝 (twoPoint (gravitons P) Z i j τ)) := by
  have v := propagation_limit box (fun k => X k i) (fun k => X k j)
    ((gravitons P).pos j).le a ha n tn equal small
  have w := (Complex.continuous_ofReal.tendsto _).comp v
  rw [two_point _ hz]
  by_cases f : i = j
  · subst i
    simpa only [Function.comp_def,ite_true,cov,mul_comm] using w
  simpa only [Function.comp_def,f,ite_false,mul_zero,Complex.ofReal_zero] using w

end Entropic.Clock.Test
