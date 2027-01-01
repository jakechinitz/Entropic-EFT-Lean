import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Distinguishability of two close tip preparations after a common
record dilation. The input overlap is supplied by the encoding. -/
noncomputable section
namespace Entropic.TipReadout
open Real Filter Topology
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Group all recorded outcomes into yes/no. Each pair x,u and y,v
gives the unnormalised vectors in the two orthogonal record sectors. -/
theorem binary_bound {x u y v : E}
    (hx : ‖x‖^2 + ‖u‖^2 = 1) (hy : ‖y‖^2 + ‖v‖^2 = 1) :
    (‖x‖^2 - ‖y‖^2)^2 + ‖⟪x,y⟫_ℂ + ⟪u,v⟫_ℂ‖^2 ≤ 1 := by
  have h : ‖⟪x,y⟫_ℂ + ⟪u,v⟫_ℂ‖ ≤ ‖x‖*‖y‖ + ‖u‖*‖v‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))
  apply le_trans (add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) h 2) _)
  have he : (‖x‖^2 - ‖y‖^2)^2 + (‖x‖*‖y‖ + ‖u‖*‖v‖)^2 +
      (‖x‖*‖u‖ - ‖y‖*‖v‖)^2 = 1 := by
    have ha := congrArg (fun z => z * ‖x‖^2) hx
    have hb := congrArg (fun z => z * ‖y‖^2) hy
    have hc := congrArg (fun z => z * ‖v‖^2) hx
    have hd := congrArg (fun z => z * ‖x‖^2) hy
    linarith
  linarith [sq_nonneg (‖x‖*‖u‖ - ‖y‖*‖v‖)]

theorem tensor_loss (θ : ℝ) (m : ℕ) :
    1 - (|cos θ|^m)^2 ≤ (m:ℝ)*θ^2 := by
  rw [← pow_mul, Nat.mul_comm, pow_mul, sq_abs]
  have h := Real.sin_sq_le_sq (x := θ)
  have ht := sin_sq_add_cos_sq θ
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    have hu : (cos θ^2)^m ≤ 1 :=
      pow_le_one₀ (sq_nonneg _) (by linarith [sq_nonneg (sin θ)])
    have hh := mul_le_mul_of_nonneg_right hu (sq_nonneg (sin θ))
    have he := congrArg (fun z => (cos θ^2)^m * z) ht
    linarith

/-- With m copies of a real linear polarization separated by θ,
every recorded event has squared probability gap at most m θ². -/
theorem record_gap {x u y v : E} {m : ℕ} {θ : ℝ}
    (hx : ‖x‖^2 + ‖u‖^2 = 1) (hy : ‖y‖^2 + ‖v‖^2 = 1)
    (h : ‖⟪x,y⟫_ℂ + ⟪u,v⟫_ℂ‖ = |cos θ|^m) :
    (‖x‖^2 - ‖y‖^2)^2 ≤ (m:ℝ)*θ^2 := by
  have hh := binary_bound hx hy
  rw [h] at hh
  linarith [tensor_loss θ m]

/-- A macroscopic event gap d for inputs separated by π/(2*2^n)
requires at least (4/π²)d² 4^n independent polarization copies. -/
theorem copy_cost {m n : ℕ} {d : ℝ}
    (h : d^2 ≤ (m:ℝ) * (π/(2*2^n))^2) :
    4*d^2*4^n ≤ (m:ℝ)*π^2 := by
  rw [div_pow, mul_pow, ← pow_mul, Nat.mul_comm n 2, pow_mul] at h
  norm_num at h
  field_simp at h
  linarith

/-- Perfectly separated binary records would force zero
input overlap, impossible for finitely many nonorthogonal copies. -/
theorem no_perfect {x u y v : E} {m : ℕ} {θ : ℝ}
    (hx : ‖x‖^2 + ‖u‖^2 = 1) (hy : ‖y‖^2 + ‖v‖^2 = 1)
    (h : ‖⟪x,y⟫_ℂ + ⟪u,v⟫_ℂ‖ = |cos θ|^m) (hc : cos θ ≠ 0) :
    (‖x‖^2 - ‖y‖^2)^2 < 1 := by
  have hh := binary_bound hx hy
  rw [h] at hh
  have hp : 0 < (|cos θ|^m)^2 := pow_pos (pow_pos (abs_pos.mpr hc) _) _
  linarith

end Entropic.TipReadout
