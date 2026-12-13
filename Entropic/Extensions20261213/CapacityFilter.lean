import Entropic.Extensions20261213.AngularSewing

/-!
# Angular sewing from a bound on conditional outputs (research note of 13 December 2026)

A sufficient condition for the rigidity of `AngularSewing` that does not assume a finite cut: if no pair of local
filters can produce an identity amplitude on `d` outputs from a coherent angle grid, a departure that vanishes on a
flat interval vanishes at every positive angle.

* `cancel`, `pick`, `extract`: with `J` the all-ones reference and `M` an invertible departure,
  `L (J + M) (M⁻¹ B) = 1`.
* `rigidity_from_filter_cap`: the contrapositive, through `AngularSewing.rigidity`.

Inputs, not formalized: the coherent preparation, the implementation of the matrices by subnormalized local filters,
and the entropy reading of the identity branch. The manuscript does not use this route. Source:
`02 Research/CDT angular normalization 2026-12-12/CAPACITY_FILTER.md`.
-/

namespace Entropic.Extensions20261213.CapacityFilter
open Matrix Entropic.Extensions20261213.AngularSewing

def ref (d : ℕ) : Matrix (Fin (d+1)) (Fin (d+1)) ℝ := Matrix.of fun _ _ => 1
def L (d : ℕ) : Matrix (Fin d) (Fin (d+1)) ℝ :=
  Matrix.of fun i j => (if i.castSucc = j then 1 else 0) -
                       (if Fin.last d = j then 1 else 0)
def B (d : ℕ) : Matrix (Fin (d+1)) (Fin d) ℝ :=
  Matrix.of fun i j => if i = j.castSucc then 1 else 0

theorem cancel (d : ℕ) : L d * ref d = 0 := by
  ext i j
  simp [Matrix.mul_apply, L, ref, Finset.sum_sub_distrib]

theorem pick (d : ℕ) : L d * B d = 1 := by
  ext i j
  have h : Fin.last d ≠ j.castSucc := by
    intro hh
    have hv := congrArg Fin.val hh
    simp at hv
    omega
  simp [Matrix.mul_apply, L, B, Matrix.one_apply, h, mul_ite]

/-- An invertible departure from the reference supplies a local
two-sided filter with an exact identity amplitude on d outputs. -/
theorem extract (d : ℕ) (M : Matrix (Fin (d+1)) (Fin (d+1)) ℝ)
    (h : M.det ≠ 0) : L d * (ref d + M) * (M⁻¹ * B d) = 1 := by
  rw [Matrix.mul_add, cancel, zero_add, Matrix.mul_assoc,
      ← Matrix.mul_assoc M, Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr h),
      Matrix.one_mul, pick]

/-- If one fixed output dimension is forbidden for all filters on
coherent angle grids, agreement on a flat interval propagates. -/
theorem rigidity_from_filter_cap (F : ℝ → ℝ) (d : ℕ) (x ε : ℝ)
    (hx : 0 < x) (he : 0 < ε)
    (flat : ∀ t, 0 < t → |t-x| < ε → F t = 0)
    (cap : ∀ (u h : ℝ) (n : ℕ),
      (∀ k : ℕ, k ≤ n+2*d → 0 < u + (k:ℝ)*h) →
      ∀ (A : Matrix (Fin d) (Fin (d+1)) ℝ) (C : Matrix (Fin (d+1)) (Fin d) ℝ),
      A * (ref d + test (fun k => F (u+(k:ℝ)*h)) d n) * C ≠ 1)
    (y : ℝ) (hy : 0 < y) : F y = 0 := by
  refine AngularSewing.rigidity F d x ε hx he flat ?_ y hy
  intro u h n pos
  by_contra hd
  exact cap u h n pos (L d) _ (extract d _ hd)

end Entropic.Extensions20261213.CapacityFilter
