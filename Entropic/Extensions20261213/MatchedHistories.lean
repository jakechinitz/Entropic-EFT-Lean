import Mathlib

/-!
# Matched finite histories (research note of 12 December 2026)

* `channels`: the hinge channel count `6N + 4P + 6Q` of a closed history at `α = 7`.
* `pair_iff`: for two histories with equal simplex counts and vertex numbers 52 and 48, equality of the bond and
  geometric log weights holds exactly when `6(L − G) = X`, with `X` a log weight per vertex.
* `rate`: with no vertex term the geometric rate per radian is `ln 2/(2π)`.
* `one_volume`, `two_fugacities`, `spacelike`: the role of a volume coefficient and of simplex fugacities.

Inputs, not formalized: the two histories and the agreement of their other data. Source:
`02 Research/CDT angular normalization 2026-12-12/MATCHED_HISTORIES.md`.
-/

noncomputable section
namespace Entropic.Extensions20261213.MatchedHistories
open Real

/-- Number of binary hinge channels, with both time orientations included. -/
def channels (N P Q : ℝ) := 6*N + 4*P + 6*Q

/-- S, T allow arbitrary simplex-type dependence on the two sides.
X is the difference in vertex log weights on the geometric side. -/
theorem pair_iff (P Q S T L G X : ℝ) :
    ((channels 52 P Q * L + S) - (channels 48 P Q * L + S) =
     (channels 52 P Q * G + T + 52*X) - (channels 48 P Q * G + T + 48*X))
    ↔ 6*(L-G) = X := by
  unfold channels
  constructor <;> intro h <;> linarith only [h]

/-- No vertex correction. G is the geometric action per full turn. -/
theorem rate (P Q S T β : ℝ)
    (h : (channels 52 P Q * log 2 + S) - (channels 48 P Q * log 2 + S) =
      (channels 52 P Q * (2*π*β) + T) - (channels 48 P Q * (2*π*β) + T)) :
    β = log 2 / (2*π) := by
  have hn : (2:ℝ)*π ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  apply (eq_div_iff hn).mpr
  unfold channels at h
  linarith only [h]

/-- After cancelling the matched vertex term, compare a (2,8) move and a
change of prism count. Only one physical-volume coefficient is allowed. -/
theorem one_volume (U V A B D F : ℝ) (hd : U*B - V*A ≠ 0)
    (hm : 6*(D*U + F*A) = 0)
    (hp : 32*(D*(U+V) + F*(A+B)) = 0) :
    D = 0 ∧ F = 0 := by
  have hu : D*U + F*A = 0 := by linarith only [hm]
  have hv : D*V + F*B = 0 := by linarith only [hu,hp]
  have h₁ : D*(U*B - V*A) = 0 := by
    rw [show D*(U*B-V*A) = (D*U+F*A)*B-(D*V+F*B)*A by ring, hu, hv]
    ring
  have h₂ : F*(U*B - V*A) = 0 := by
    rw [show F*(U*B-V*A) = (D*V+F*B)*U-(D*U+F*A)*V by ring, hu, hv]
    ring
  exact ⟨(mul_eq_zero.mp h₁).resolve_right hd, (mul_eq_zero.mp h₂).resolve_right hd⟩

/-- With independent simplex log fugacities the wedge rate can be changed. -/
theorem two_fugacities (P Q U V s t w d : ℝ) :
    -(w+d)*(U*P+V*Q) + (s+d*U)*P + (t+d*V)*Q =
    -w*(U*P+V*Q) + s*P + t*Q := by ring

/-- Alternate local argument: the real part of the continued angle sum
around a spacelike hinge. The unit modulus requirement is an input. -/
theorem spacelike (m β : ℝ)
    (h : log 2 - β*(4*(π/2) + m*0) = 0) :
    β = log 2 / (2*π) := by
  apply (eq_div_iff (mul_ne_zero two_ne_zero Real.pi_ne_zero)).mpr
  linarith only [h]

end Entropic.Extensions20261213.MatchedHistories
