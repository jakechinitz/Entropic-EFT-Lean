import Entropic.Foundations.Chain
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace Entropic.Foundations.Kuhn
open Real

def area (a b c : ℝ) := √(heron a b c) / 4
def angle (x y z : ℝ) := Real.arccos (-z / √(x*y))

theorem area_diff {a b c : ℝ → ℝ} {da db dc x : ℝ}
    (ha : HasDerivAt a da x) (hb : HasDerivAt b db x) (hc : HasDerivAt c dc x)
    (hp : 0 < heron (a x) (b x) (c x)) :
    HasDerivAt (fun t => area (a t) (b t) (c t))
      (dHeron (a x) (b x) (c x) da db dc / (8 * √(heron (a x) (b x) (c x)))) x := by
  have e : HasDerivAt (fun t => heron (a t) (b t) (c t))
      (dHeron (a x) (b x) (c x) da db dc) x := by
    have t := (((((((ha.const_mul 2).mul hb).add ((hb.const_mul 2).mul hc)).add
      ((ha.const_mul 2).mul hc)).sub (ha.mul ha)).sub (hb.mul hb)).sub (hc.mul hc))
    convert t using 1
    · rfl
    unfold dHeron
    ring
  convert (e.sqrt hp.ne').div_const 4 using 1
  · rfl
  ring

/-- Differentiating the normalized inward-normal formula for the interior angle. -/
theorem angle_diff {a b c : ℝ → ℝ} {da db dc x : ℝ}
    (ha : HasDerivAt a da x) (hb : HasDerivAt b db x) (hc : HasDerivAt c dc x)
    (u : 0 < a x) (v : 0 < b x) (d : 0 < a x*b x - c x^2) :
    HasDerivAt (fun t => angle (a t) (b t) (c t))
      ((dc - c x/2*(da/a x + db/b x)) / √(a x*b x - c x^2)) x := by
  have p := mul_pos u v
  have s := Real.sqrt_pos.mpr p
  have sq := Real.sq_sqrt p.le
  have q : 1 - (-c x / √(a x*b x))^2 = (a x*b x - c x^2)/(a x*b x) := by
    rw [div_pow,neg_sq,sq]; field_simp
  have ok : 0 < 1 - (-c x / √(a x*b x))^2 := q.symm ▸ div_pos d p
  have l : -c x / √(a x*b x) ≠ -1 := by intro h; rw [h] at ok; norm_num at ok
  have r : -c x / √(a x*b x) ≠ 1 := by intro h; rw [h] at ok; norm_num at ok
  have t := (Real.hasDerivAt_arccos l r).comp x (hc.neg.div ((ha.mul hb).sqrt p.ne') s.ne')
  rw [q, Real.sqrt_div d.le] at t
  convert t using 1
  have dp := Real.sqrt_pos.mpr d
  all_goals try rfl
  simp only [Pi.mul_apply,Pi.neg_apply]
  field_simp
  all_goals try rw [sq]
  all_goals ring

end Entropic.Foundations.Kuhn
