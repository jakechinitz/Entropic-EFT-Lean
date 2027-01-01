import Entropic.SlabBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Basic

/-! Spectral construction of the H.15 vacuum flight, with time in units
of Δt. The discarded scalar phase has no effect on the reduced density. -/
noncomputable section
namespace Entropic.SlabFlight
open SlabBounds Real
def axis (a b : ℝ) := (a-1) / gap a b
def off (a b : ℝ) := (2*b) / gap a b
def plus (a b : ℝ) := (1+a+gap a b)/2
def minus (a b : ℝ) := (1+a-gap a b)/2

variable {a b : ℝ}

theorem axes (h : Box a b) :
    axis a b ^ 2 + off a b ^ 2 = 1 ∧ off a b ^ 2 = swing a b := by
  have hg : 0 < gap a b := by linarith [(gap_box h).1]
  unfold axis off swing
  rw [div_pow,div_pow,← add_div]
  constructor
  · rw [div_eq_iff (by positivity)]
    nlinarith [gap_sq a b]
  · ring

/-- M = [[x,y],[y,-x]] with x = axis, y = off.
The two columns of (I ± M) / 2 are the spectral projections. -/
theorem projections {x y : ℝ} (h : x^2+y^2 = 1) :
    (1+x)^2+y^2 = 2*(1+x) ∧ (1-x)^2+y^2 = 2*(1-x) ∧
    (1+x)*(1-x)-y*y = 0 ∧ (1+x)*(-y)+y*(1+x) = 0 := by
  refine ⟨?_,?_,?_,?_⟩ <;> nlinarith

theorem spectral (h : Box a b) :
    (plus a b*(1+axis a b)+minus a b*(1-axis a b))/2 = a ∧
    (plus a b-minus a b)*off a b/2 = b ∧
    (plus a b*(1-axis a b)+minus a b*(1+axis a b))/2 = 1 := by
  have hg : 0 < gap a b := by linarith [(gap_box h).1]
  unfold plus minus axis off
  refine ⟨?_,?_,?_⟩ <;> field_simp <;> ring

/-- Half the difference of the logs of the two eigenvalues of A†A. -/
theorem splitting (h : Box a b) :
    (log (plus a b ^ 2) - log (minus a b ^ 2))/2 = angle a b := by
  have hp : 0 < plus a b := by unfold plus; linarith [h.al,(gap_box h).1]
  have hm : 0 < -minus a b := by unfold minus; linarith [h.au,(gap_box h).1]
  rw [← neg_sq (minus a b), log_pow,log_pow]
  have e : (1+a+gap a b)/(gap a b-1-a) = plus a b/(-minus a b) := by
    unfold plus minus
    rw [show gap a b-1-a = -(1+a-gap a b) by ring,← neg_div]
    rw [div_div_div_cancel_right₀ (by norm_num : (2:ℝ) ≠ 0)]
  rw [angle,e,Real.log_div hp.ne' hm.ne']
  push_cast
  ring

/-- Relative phase on the + and - projections is respectively +t and -t. -/
def u (x t : ℝ) : ℂ := ⟨cos t, x * sin t⟩
def v (y t : ℝ) : ℂ := ⟨0, y * sin t⟩

theorem square (r s : ℝ) : ‖(⟨r,s⟩ : ℂ)‖^2 = r^2+s^2 := by
  rw [Complex.sq_norm]
  change r*r+s*s = _
  ring

theorem flight (h : Box a b) (τ : ℝ) :
    let t := τ*angle a b
    ‖u (axis a b) t‖^2 + ‖v (off a b) t‖^2 = 1 ∧
    ‖v (off a b) t‖^2 = change a b τ := by
  intro t
  obtain ⟨he,hw⟩ := axes h
  unfold u v change
  rw [square,square,zero_pow (by decide : 2 ≠ 0),zero_add,mul_pow,mul_pow]
  constructor
  · nlinarith [sin_sq_add_cos_sq t,congrArg (fun r => r*sin t^2) he]
  · rw [hw]

/-- Coherent repetitions add the flight angles, without multiplying
classical transition probabilities. -/
theorem compose {x y : ℝ} (h : x^2 + y^2 = 1) (t s : ℝ) :
    u x t * u x s - v y t * star (v y s) = u x (t+s) ∧
    u x t * v y s + v y t * star (u x s) = v y (t+s) := by
  have hh := congrArg (fun r => r*sin t*sin s) h
  constructor <;> apply Complex.ext <;>
    simp [u,v,Real.sin_add,Real.cos_add] <;> nlinarith

end Entropic.SlabFlight
