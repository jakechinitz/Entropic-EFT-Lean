import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact preimage multiplicity and phase mixing for the doubling reflector. -/
noncomputable section
namespace Entropic.AngleTransfer
open Filter Topology Real

/-- Polarization doubling on the unit circle. -/
def double (p : ℝ × ℝ) := (p.1^2 - p.2^2, 2*p.1*p.2)
def direction (x : ℝ) := (cos x, sin x)

theorem angle_step (x : ℝ) : double (direction x) = direction (2*x) := by
  simp only [double, direction, sin_two_mul, cos_two_mul]
  ext <;> simp <;> nlinarith [sin_sq_add_cos_sq x]

theorem angle_after (n : ℕ) (x : ℝ) :
    (double^[n]) (direction x) = direction (2^n*x) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, angle_step, pow_succ', mul_assoc]

/-- x is the left endpoint in turns after stretching. An endpoint convention
of (x,x+w] fixes the pointwise density version on the circle. -/
def lifts (x w y : ℝ) := Finset.Ioc ⌊x-y⌋ ⌊x+w-y⌋

theorem lift_iff (x w y : ℝ) (k : ℤ) :
    k ∈ lifts x w y ↔ x < y+k ∧ y+k ≤ x+w := by
  rw [lifts, Finset.mem_Ioc, Int.floor_lt, Int.le_floor]
  constructor <;> rintro ⟨h,j⟩ <;> constructor <;> linarith

def density (x w y : ℝ) := ((lifts x w y).card : ℝ) / w

theorem count {w : ℝ} (hw : 0 ≤ w) (x y : ℝ) :
    ((lifts x w y).card : ℝ) = (⌊x+w-y⌋ : ℝ) - ⌊x-y⌋ := by
  have h := Int.card_Ioc_of_le _ _ (Int.floor_mono (show x-y ≤ x+w-y by linarith))
  unfold lifts
  exact_mod_cast h

theorem exact_uniform (x y : ℝ) {k : ℕ} (hk : 0 < k) :
    density x k y = 1 := by
  unfold density
  rw [count (by positivity), show x+(k:ℝ)-y = x-y+k by ring, Int.floor_add_natCast]
  push_cast
  field_simp
  ring

theorem discrepancy {w : ℝ} (hw : 0 < w) (x y : ℝ) :
    |density x w y - 1| ≤ 1/w := by
  rw [density, count hw.le, div_sub_one hw.ne', abs_div, abs_of_pos hw,
    div_le_div_iff_of_pos_right hw, abs_le]
  have h₁ := Int.floor_le (x-y)
  have h₂ := Int.floor_le (x+w-y)
  have h₃ := Int.lt_floor_add_one (x-y)
  have h₄ := Int.lt_floor_add_one (x+w-y)
  constructor <;> linarith

/-- Moving centers and moving detector angles are allowed. -/
theorem forget {w : ℕ → ℝ} (hp : ∀ n, 0 < w n)
    (h : Tendsto w atTop atTop) (x y : ℕ → ℝ) :
    Tendsto (fun n => density (x n) (w n) (y n)) atTop (𝓝 1) := by
  rw [tendsto_iff_dist_tendsto_zero]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_const_nhds.div_atTop h (a := (1:ℝ))) (fun _ => dist_nonneg)
  intro n
  dsimp only
  rw [Real.dist_eq]
  exact discrepancy (hp n) _ _

/-- Multiplicative noise shrinkage by q per round trip. -/
theorem width (q : ℝ) (n : ℕ) : (2:ℝ)^n*q^n = (2*q)^n := (mul_pow ..).symm

theorem slow {q : ℝ} (h : 1/2 < q) (x y : ℕ → ℝ) :
    Tendsto (fun n => density (x n) (2^n*q^n) (y n)) atTop (𝓝 1) := by
  have hq : 1 < 2*q := by linarith
  simp_rw [width]
  exact forget (fun _ => pow_pos (by linarith : 0 < 2*q) _) (tendsto_pow_atTop_atTop_of_one_lt hq) x y

theorem critical (x y : ℝ) (n : ℕ) : density x (2^n*(1/2)^n) y = 1 := by
  rw [width, show (2:ℝ)*(1/2)=1 by norm_num, one_pow]
  simpa using exact_uniform x y (k := 1) (by decide)

/-- For a zero-centered launch any choice inside a fast shrinking interval
converges to the same direction on the circle. -/
theorem fast {q : ℝ} (hq : 0 ≤ q) (h : q < 1/2)
    {u : ℕ → ℝ} (hu : ∀ n, |u n| ≤ q^n) :
    Tendsto (fun n => (double^[n]) (direction (u n))) atTop (𝓝 (direction 0)) := by
  have hz : Tendsto (fun n => (2:ℝ)^n*u n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ 2*q) (by linarith))
      (fun _ => abs_nonneg _)
    intro n
    dsimp only
    rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^n), mul_pow]
    exact mul_le_mul_of_nonneg_left (hu n) (by positivity)
  simp_rw [angle_after]
  exact (continuous_cos.continuousAt.tendsto.comp hz).prodMk_nhds
    (continuous_sin.continuousAt.tendsto.comp hz)

/-- The direction at one third of a turn does not settle. -/
def third (s : ℝ) : ℝ × ℝ := (-1/2,s)

theorem alternating {s : ℝ} (hs : s^2 = 3/4) (n : ℕ) :
    (double^[2*n]) (third s) = third s ∧
    (double^[2*n+1]) (third s) = third (-s) := by
  have flip (x : ℝ) (h : x^2 = 3/4) : double (third x) = third (-x) := by
    simp [double, third, h]
    norm_num
  have even : (double^[2*n]) (third s) = third s := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ, Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
        flip s hs, flip (-s) (by simpa using hs), neg_neg]
  exact ⟨even, by rw [Function.iterate_succ_apply',even,flip s hs]⟩

end Entropic.AngleTransfer
