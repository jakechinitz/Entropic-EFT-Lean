import Mathlib

/-!
# Clock mixtures on finite histories (research note of 12 December 2026)

* `pair_bound`: a covariance bound for a mixture from bounds on pairs of components.
* `mixture_gap`: a fluctuating duration leaves the gap `p(1 − p)(u − v)²` in the scalar semigroup identity.
* `scale`: a fixed mass turns a covariance into a connected coefficient.

Inputs, not formalized: the bounds on component pairs and the grouping by symmetry. Source:
`02 Research/CDT angular normalization 2026-12-12/CLOCK_INDEPENDENCE.md`.
-/

namespace Entropic.Extensions20261213.ClockMixture
open Finset

/-- Twice the symmetrized cross moment, using z_i = E_i[XY]. -/
theorem pair_bound {ι : Type} (s : Finset ι) (p x y z : ι → ℝ) (b : ℝ)
    (hn : ∑ i ∈ s, p i = 1)
    (hp : ∀ i ∈ s, 0 ≤ p i)
    (hb : ∀ i ∈ s, ∀ j ∈ s, z i + z j - x i*y j - x j*y i ≤ 2*b) :
    (∑ i ∈ s, p i*z i) - (∑ i ∈ s, p i*x i)*(∑ i ∈ s, p i*y i) ≤ b := by
  have inner (i : ι) (hi : i ∈ s) :
      z i + (∑ j ∈ s, p j*z j) - x i*(∑ j ∈ s, p j*y j)
        - (∑ j ∈ s, p j*x j)*y i ≤ 2*b := by
    have h := sum_le_sum (s := s) (fun j hj =>
      show p j*z i + p j*z j - x i*(p j*y j) - p j*x j*y i ≤ p j*(2*b) by
        linarith only [mul_le_mul_of_nonneg_left (hb i hi j hj) (hp j hj)])
    rw [sum_sub_distrib, sum_sub_distrib, sum_add_distrib, ← sum_mul, ← mul_sum,
      ← sum_mul, ← sum_mul, hn, one_mul, one_mul] at h
    exact h
  have h := sum_le_sum (s := s) (fun i hi =>
    show p i*z i + p i*(∑ j ∈ s, p j*z j) - p i*x i*(∑ j ∈ s, p j*y j)
      - (∑ j ∈ s, p j*x j)*(p i*y i) ≤ p i*(2*b) by
      linarith only [mul_le_mul_of_nonneg_left (inner i hi) (hp i hi)])
  rw [sum_sub_distrib, sum_sub_distrib, sum_add_distrib, ← sum_mul,
    ← sum_mul, ← mul_sum, ← sum_mul, hn, one_mul, one_mul] at h
  linarith only [h]

/-- A fluctuating duration leaves a gap in the scalar semigroup identity
even though each individual transfer composes. -/
theorem mixture_gap (p u v : ℝ) :
    p*u^2+(1-p)*v^2 - (p*u+(1-p)*v)^2 = p*(1-p)*(u-v)^2 := by ring

/-- A fixed mass turns covariance into a connected coefficient without fixing
the geometry-dependent covariance. -/
theorem scale (ε a b : ℝ) (he : ε ≠ 0) (h : ε^2*a = ε^2*b) : a = b :=
  mul_left_cancel₀ (pow_ne_zero 2 he) h

end Entropic.Extensions20261213.ClockMixture
