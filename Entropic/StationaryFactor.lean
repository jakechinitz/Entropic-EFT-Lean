import Entropic.FiniteModel
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

noncomputable section
namespace Entropic.StationaryFactor
open Entropic.FiniteModel

def base (η : ℝ) := Real.exp (-η/3)

theorem weight (η : ℝ) (j : ℤ) (hj : 0 ≤ j) :
    Real.exp (-η * j / 3) = base η ^ j.toNat := by
  rw [base, ← Real.exp_nat_mul, show (j.toNat:ℝ) = (j:ℝ) by exact_mod_cast Int.toNat_of_nonneg hj]
  congr 1
  ring

theorem alg_div {x y : ℝ} (hx : IsAlgebraic ℤ x) (hy : IsAlgebraic ℤ y) :
    IsAlgebraic ℤ (x/y) := by
  rw [div_eq_mul_inv]
  exact hx.mul hy.inv

theorem alg_sum {α : Type} (l : List α) (f : α → ℝ)
    (h : ∀ j ∈ l, IsAlgebraic ℤ (f j)) :
    IsAlgebraic ℤ (l.map f).sum := by
  induction l with
  | nil => simpa using (isAlgebraic_zero : IsAlgebraic ℤ (0:ℝ))
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons]
    exact (h a (by simp)).add (ih (fun j hj => h j (by simp [hj])))

theorem spectrum_nonneg : ∀ j ∈ FiniteModel.spectrum, 0 ≤ j.1 := by
  rw [exact_spectrum]
  decide

theorem alg_mean {η : ℝ} (h : IsAlgebraic ℤ (base η)) :
    IsAlgebraic ℤ (meanK2 η) := by
  have h3 : IsAlgebraic ℤ (3 : ℝ) := by simpa using
    (isAlgebraic_natCast 3 : IsAlgebraic ℤ ((3 : ℕ) : ℝ))
  unfold meanK2 partition
  apply alg_div
  · apply alg_sum
    intro j hj
    rw [weight _ _ (spectrum_nonneg j hj)]
    exact ((isAlgebraic_natCast _).mul (alg_div (isAlgebraic_intCast _) h3)).mul (h.pow _)
  · apply alg_sum
    intro j hj
    rw [weight _ _ (spectrum_nonneg j hj)]
    exact (isAlgebraic_natCast _).mul (h.pow _)

/-- If the Boltzmann base were algebraic, the calibrated exponent
would be a nonzero algebraic number as well. -/
theorem alg_argument {η : ℝ} (hs : ClosureStationary η) (h : IsAlgebraic ℤ (base η)) :
    IsAlgebraic ℤ (-η/3) := by
  have h2 : IsAlgebraic ℤ (2:ℝ) := by simpa using
    (isAlgebraic_natCast 2 : IsAlgebraic ℤ ((2 : ℕ) : ℝ))
  have he : -η/3 = -(2*meanK2 η)⁻¹ := by
    have hp := hs.1
    rw [hs.2]
    field_simp
  rw [he]
  exact (h2.mul (alg_mean h)).inv.neg

end Entropic.StationaryFactor
