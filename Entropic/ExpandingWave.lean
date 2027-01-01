import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Two independent bulk components. All nonlinearities enter at the wall. -/
noncomputable section
namespace Entropic.ExpandingWave
open Filter Topology

/-- Componentwise wave equation on any smooth part of the characteristic solution. -/
theorem bulk {F G f g : ℝ → ℝ}
    (hf : ∀ t, HasDerivAt F (f t) t) (hg : ∀ t, HasDerivAt G (g t) t)
    (hf' : Differentiable ℝ f) (hg' : Differentiable ℝ g) (t x : ℝ) :
    deriv (fun s => deriv (fun r => F (r-x) + G (r+x)) s) t =
    deriv (fun y => deriv (fun z => F (t-z) + G (t+z)) y) x := by
  have ht (s : ℝ) := ((HasDerivAt.comp_sub_const s x (hf _)).add
    (HasDerivAt.comp_add_const s x (hg _))).deriv
  have hx (y : ℝ) := ((HasDerivAt.comp_const_sub t y (hf _)).add
    (HasDerivAt.comp_const_add t y (hg _))).deriv
  have et : (fun s => deriv (fun r => F (r-x) + G (r+x)) s) =
      fun s => f (s-x) + g (s+x) := funext ht
  have ex : (fun y => deriv (fun z => F (t-z) + G (t+z)) y) =
      fun y => -f (t-y) + g (t+y) := funext hx
  rw [et, ex]
  exact (show deriv (fun s => f (s-x) + g (s+x)) t =
      deriv f (t-x) + deriv g (t+x) from
    ((HasDerivAt.comp_sub_const t x (hf' _).hasDerivAt).add
      (HasDerivAt.comp_add_const t x (hg' _).hasDerivAt)).deriv).trans
    (show deriv (fun y => -f (t-y) + g (t+y)) x =
      deriv f (t-x) + deriv g (t+x) from by
        have h := ((HasDerivAt.comp_const_sub t x (hf' _).hasDerivAt).neg.add
          (HasDerivAt.comp_const_add t x (hg' _).hasDerivAt)).deriv
        rw [neg_neg] at h
        exact h).symm

def ratio (v : ℝ) := (1+v)/(1-v)

theorem expanding {v : ℝ} (hv : 0 < v) (hs : v < 1) : 1 < ratio v := by
  rw [ratio, lt_div_iff₀ (by linarith : 0 < 1-v)]
  linarith

/-- A ray emitted at u hits x=v*t at t=u/(1-v), returning at ((1+v)/(1-v))*u. -/
theorem roundtrip (v u : ℝ) (hs : v < 1) :
    u/(1-v) - v*(u/(1-v)) = u ∧ u/(1-v) + v*(u/(1-v)) = ratio v*u := by
  have : 0 < 1-v := by linarith
  unfold ratio
  constructor <;> field_simp

/-- A receding wall transforms the outgoing characteristic derivative by B.
Reflection at the fixed end just copies the incoming derivative. -/
theorem returns {E : Type*} (f g : ℝ → E) (B : E → E)
    {v a : ℝ} (hs : v < 1) (ha : 0 < a) (hv : 0 < v)
    (wall : ∀ t, a ≤ t-v*t → g (t+v*t) = B (f (t-v*t)))
    (left : ∀ u, ratio v * a ≤ u → f u = g u)
    (u : ℝ) (hu : a ≤ u) (n : ℕ) :
    f ((ratio v)^n*u) = (B^[n]) (f u) := by
  have hr := expanding hv hs
  induction n with
  | zero => simp
  | succ n ih =>
    let s := (ratio v)^n*u
    have h : a ≤ s := hu.trans (le_mul_of_one_le_left (ha.le.trans hu) (one_le_pow₀ hr.le))
    obtain ⟨h₁,h₂⟩ := roundtrip v s hs
    have he := wall (s/(1-v)) (by rw [h₁]; exact h)
    rw [h₁,h₂] at he
    rw [pow_succ', mul_assoc, left _ (mul_le_mul_of_nonneg_left h (by linarith)), he,
      Function.iterate_succ_apply', ← ih]

/-- Ratio of packet energies after dilation by r and derivative gain g. -/
def factor (r g : ℝ) := r*g^2

theorem gains {r : ℝ} (hr : 0 < r) :
    factor r (1/r) = 1/r ∧ factor r (1/Real.sqrt r) = 1 := by
  unfold factor
  rw [div_pow, div_pow, Real.sq_sqrt hr.le]
  constructor <;> field_simp

theorem energy (E : ℕ → ℝ) (r g : ℝ) (step : ∀ n, E (n+1) = factor r g * E n)
    (n : ℕ) : E n = factor r g ^ n * E 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [step,ih,pow_succ',mul_assoc]

theorem bounded_launch {E a : ℕ → ℝ} {C : ℝ} (ha : Tendsto a atTop (𝓝 0))
    (hn : ∀ n, 0 ≤ E n) (h : ∀ n, E n ≤ C*a n) :
    Tendsto E atTop (𝓝 0) := by
  have ht := ha.const_mul C
  rw [mul_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht hn h

/-- Lipschitz dependence on input cannot produce finite output scatter
from vanishing noise if the accumulated gain times the width vanishes. -/
theorem sensitivity {E : Type*} [PseudoMetricSpace E] (B : E → E)
    {L : ℝ} (hl : 0 ≤ L) (h : ∀ x y, dist (B x) (B y) ≤ L * dist x y)
    (n : ℕ) (x y : E) :
    dist ((B^[n]) x) ((B^[n]) y) ≤ L^n * dist x y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ', mul_assoc]
    exact (h _ _).trans (mul_le_mul_of_nonneg_left ih hl)

end Entropic.ExpandingWave
