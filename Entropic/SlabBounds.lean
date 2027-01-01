import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Two-boundary restriction in H.15. The numerical hypothesis encloses
both the printed entries and the archived full precision entries. -/
noncomputable section
namespace Entropic.SlabBounds
open Real

def slab (r t : ℝ) (k : ℕ) := r^k * (120+(1800+72*(k:ℝ))*t)

theorem determinant (r t : ℝ) :
    slab r t 0 * slab r t 2 - slab r t 1 ^ 2 = -(72*r*t)^2 := by
  norm_num [slab]
  ring

theorem indefinite {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    slab r t 0 * slab r t 2 < slab r t 1 ^ 2 := by
  rw [← sub_neg,determinant]
  exact neg_neg_of_pos (by positivity)

structure Box (a b : ℝ) : Prop where
  al : 0.1169508310 ≤ a
  au : a ≤ 0.1169508312
  bl : 0.3422031802 ≤ b
  bu : b ≤ 0.3422031804

theorem printed : Box 0.1169508311 0.3422031803 := by constructor <;> norm_num

theorem from_weights {r t : ℝ}
    (rl : 2.82055996209 ≤ r) (ru : r ≤ 2.82055996211)
    (tl : 0.9581725368 ≤ t) (tu : t ≤ 0.9581725369) :
    Box (slab r t 0 / slab r t 2) (slab r t 1 / slab r t 2) := by
  have hr : 0 < r := by linarith
  have ht : 0 < t := by linarith
  have h (k : ℕ) : slab 2.82055996209 0.9581725368 k ≤ slab r t k ∧
      slab r t k ≤ slab 2.82055996211 0.9581725369 k := by
    unfold slab
    constructor <;> gcongr
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h 2
  have hp : 0 < slab r t 2 := by unfold slab; positivity
  norm_num [slab] at h₀ h₁ h₂ hp ⊢
  constructor <;> first | rw [le_div_iff₀ hp]; linarith | rw [div_le_iff₀ hp]; linarith

def gap (a b : ℝ) := √((1-a)^2+4*b^2)
def swing (a b : ℝ) := 4*b^2 / gap a b ^ 2
def angle (a b : ℝ) := log ((1+a+gap a b)/(gap a b-1-a))
def change (a b τ : ℝ) := swing a b * sin (τ * angle a b)^2

theorem gap_sq (a b : ℝ) : gap a b ^ 2 = (1-a)^2+4*b^2 :=
  Real.sq_sqrt (by positivity)

variable {a b : ℝ}

theorem gap_box (h : Box a b) : 1.117223299 ≤ gap a b ∧ gap a b ≤ 1.117223301 := by
  obtain ⟨al,au,bl,bu⟩ := h
  have hl := pow_le_pow_left₀ (by norm_num) bl 2
  have hu := pow_le_pow_left₀ (by linarith) bu 2
  have gl := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1-0.1169508312)
    (sub_le_sub_left au 1) 2
  have gu := pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ 1-a) (sub_le_sub_left al 1) 2
  have hg : 0 ≤ gap a b := sqrt_nonneg _
  constructor <;> nlinarith [gap_sq a b]

theorem swing_box (h : Box a b) : 0.3752 ≤ swing a b ∧ swing a b ≤ 0.3753 := by
  obtain ⟨gl,gu⟩ := gap_box h
  have hg : 0 < gap a b := by linarith
  have hb : 0 < b := by linarith [h.bl]
  rw [swing,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor <;> nlinarith [h.bl,h.bu]

theorem angle_box (h : Box a b) : 9 < angle a b ∧ angle a b < 9.02 := by
  obtain ⟨gl,gu⟩ := gap_box h
  let x := (1+a+gap a b)/(gap a b-1-a)
  have hp : 0 < gap a b-1-a := by linarith [h.au]
  have xl : 8150 < x := by unfold x; rw [lt_div_iff₀ hp]; linarith [h.al]
  have xu : x < 8250 := by unfold x; rw [div_lt_iff₀ hp]; linarith [h.au]
  have hl : (8100:ℝ) < exp 9 ∧ exp 9 < 8150 := by
    have he : exp 9 = exp 1 ^ 9 := by rw [← Real.exp_nat_mul]; norm_num
    rw [he]
    constructor
    · apply lt_of_lt_of_le _ (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 9)
      norm_num
    · apply lt_of_le_of_lt (pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le 9)
      norm_num
  change 9 < log x ∧ log x < 9.02
  rw [lt_log_iff_exp_lt (by linarith),log_lt_iff_lt_exp (by linarith)]
  refine ⟨hl.2.trans xl,xu.trans ?_⟩
  rw [show (9.02:ℝ) = 9+0.02 by norm_num,exp_add]
  nlinarith [hl.1, Real.add_one_le_exp 0.02]

theorem transition (h : Box a b) : 0.05 < change a b 1 ∧ change a b 1 < 0.07 := by
  obtain ⟨hl,hu⟩ := angle_box h
  let x := 3*π - angle a b
  have xl : 0.404 < x := by unfold x; linarith [pi_gt_d4]
  have xu : x < 0.425 := by unfold x; linarith [pi_lt_d4]
  have hsin : sin (angle a b) = sin x := by
    unfold x
    rw [show 3*π-angle a b = π-angle a b+2*π by ring,sin_add_two_pi,sin_pi_sub]
  have low := sin_gt_sub_cube (by linarith : 0 < x)
  have hc := pow_le_pow_left₀ (by linarith : 0 ≤ x) xu.le 3
  have lo : 0.39 < sin x := by linarith
  have hi : sin x ^ 2 < 0.181 := by nlinarith [sin_sq_le_sq (x := x)]
  rw [change,one_mul,hsin]
  obtain ⟨wl,wu⟩ := swing_box h
  have hh : 0.15 < sin x ^ 2 := by nlinarith
  constructor <;> nlinarith

theorem coherent_memory (h : Box a b) (τ : ℝ) :
    0.6247 ≤ 1 - change a b τ := by
  have he := sin_sq_add_cos_sq (τ * angle a b)
  have hu := (swing_box h).2
  unfold change
  nlinarith [mul_le_mul_of_nonneg_right hu (sq_nonneg (sin (τ * angle a b))),
    sq_nonneg (cos (τ * angle a b))]

end Entropic.SlabBounds
