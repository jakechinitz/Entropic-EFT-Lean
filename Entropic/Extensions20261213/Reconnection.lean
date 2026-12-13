import Entropic.Extensions20261119.AngularRule

/-!
# Four-port calibration of the angular amplitude (research note of 12 December 2026)

* `SameReading`, `reading_iff`: two normalized readings of one graph, with zero and two crossing bonds, agree exactly
  when the full-turn factor `z = 2k(2π)` equals one.
* `switch_rule`: with the semigroup law this gives `k(θ) = e^{−θ ln 2/(2π)}` through
  `Extensions20261119.AngularRule.flat_subdivision_fixes_rule`.
* `compensator`: a multiplier per crossing can hide any change of scale.
* `bulk`: the curvature log weight in the count variables, `ln 2 [6N + (4 − U)P + (6 − V)Q]`.

Inputs, not formalized: the identification of the sewn one-turn experiment with the unmeasured graph and the absence
of further joint factors. Source: `02 Research/CDT angular normalization 2026-12-12/RECONNECTION.md`.
-/

noncomputable section
namespace Entropic.Extensions20261213.Reconnection
open Real Set
open Entropic.Extensions20261119.AngularRule

/-- For the two cuts the first graph has zero and two crossing bonds respectively.
A common normalization per cut cancels in the probability of the first graph. -/
def SameReading (a b z : ℝ) : Prop :=
  a / (a + b * z^2) = (a * z^2) / (a * z^2 + b)

theorem reading_iff {a b z : ℝ} (ha : 0 < a) (hb : 0 < b) (hz : 0 < z) :
    SameReading a b z ↔ z = 1 := by
  unfold SameReading
  constructor
  · intro h
    have hc := (div_eq_div_iff (by positivity : a + b * z^2 ≠ 0)
      (by positivity : a * z^2 + b ≠ 0)).mp h
    have hp : (a*b*(z+1)*(z^2+1)) * (z-1) = 0 := by
      linarith only [hc]
    have hn : 0 < a*b*(z+1)*(z^2+1) := by positivity
    exact sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left hn.ne')
  · rintro rfl
    simp

/-- The old flat-turn premise now follows from equality of two normalized readings. -/
theorem switch_rule {a b : ℝ} {k : ℝ → ℝ} (ha : 0 < a) (hb : 0 < b)
    (hpos : ∀ θ, 0 ≤ θ → 0 < k θ)
    (hcont : ContinuousOn k (Ici 0))
    (hsplit : ∀ u, 0 ≤ u → ∀ v, 0 ≤ v → k (u + v) = k u * k v)
    (hread : SameReading a b (2 * k (2 * π))) :
    ∀ θ, 0 ≤ θ → k θ = Real.exp (-bFlat * θ) := by
  have hz := mul_pos (by norm_num : (0:ℝ) < 2) (hpos (2*π) (by positivity))
  exact flat_subdivision_fixes_rule hpos hcont hsplit ((reading_iff ha hb hz).mp hread)

/-- A per-crossing multiplier can hide any positive change of scale. -/
theorem compensator {a b z : ℝ} (ha : 0 < a) (hb : 0 < b) (hz : 0 < z) :
    SameReading a b (z * z⁻¹) := by
  rw [mul_inv_cancel₀ hz.ne']
  exact (reading_iff ha hb one_pos).mpr rfl

/-- The resulting log curvature weight in the count variables. -/
theorem bulk (N P Q U V : ℝ) :
    (6*N+4*P+6*Q)*Real.log 2 - bFlat * (2*π*(U*P+V*Q)) =
      Real.log 2 * (6*N+(4-U)*P+(6-V)*Q) := by
  linear_combination -(U*P+V*Q) * two_pi_bFlat

end Entropic.Extensions20261213.Reconnection
