import Mathlib

/-!
# A factor per vertex and a constant factor on a mixed hinge (Appendix Q.11)

* `flat`: three flat refinements with changes `(1, 6, a)`, `(1, 6, b)`, `(1, 8, c)` in vertices, `(4,1)` simplices
  and interior hinge area, `a ≠ b`, leave a log weight `X ΔV + u ΔP + z ΔA` unchanged only for `X = u = z = 0`.
  The manuscript's values are `a = 17.0097`, `b = 17.4343`, `c = 18.8133`.
* `trace_test`: positive numbers `y₁,…,y₈` with equal first three power sums `c` are all one, so `c = 8`. Applied to
  the spectrum of an eight-state three-wedge transfer divided by its scalar, a constant factor `e^{X/2}` on hinge
  orders three, six and nine requires `X = 0`.

Inputs, not formalized: the refinement geometry and its areas, and the identification of the hinge weights with the
traces of powers of one positive transfer. Source: `02 Research/CDT angular normalization 2026-12-12/VERTEX_PROBE.md`;
areas recomputed in `02 Research/Angular rule commitment 2026-12-13/vertex_check.py`.
-/

namespace Entropic.Extensions20261213.VertexProbe

/-- A common vertex term, a type constant and an area residual. -/
theorem flat (x u z a b c : ℝ) (h : a ≠ b)
    (p : x + 6*u + a*z = 0) (q : x + 6*u + b*z = 0)
    (r : x + 8*u + c*z = 0) : x = 0 ∧ u = 0 ∧ z = 0 := by
  have hz : z = 0 := (mul_eq_zero.mp (show (a-b)*z = 0 by linarith)).resolve_left
    (sub_ne_zero.mpr h)
  rw [hz, mul_zero] at p r
  exact ⟨by linarith, by linarith, hz⟩

/-- For a positive, full rank 8-state transfer, the first three
trace powers cannot absorb a constant multiplicity at fixed dimension.
y is the spectrum divided by the common positive scalar per block. -/
theorem trace_test (y : Fin 8 → ℝ) (pos : ∀ i, 0 < y i) (c : ℝ)
    (h1 : ∑ i, y i = c) (h2 : ∑ i, (y i)^2 = c)
    (h3 : ∑ i, (y i)^3 = c) : c = 8 := by
  have h : ∑ i, y i * (y i - 1)^2 = 0 := by
    have expand (i : Fin 8) : y i * (y i - 1)^2 =
        (y i)^3 - ((y i)^2 + (y i)^2) + y i := by ring
    simp_rw [expand]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, h3, h2, h1]
    ring
  have he (i : Fin 8) : y i = 1 := by
    have hz := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => mul_nonneg (pos j).le (sq_nonneg (y j - 1)))).mp h i (Finset.mem_univ i)
    have hh := (mul_eq_zero.mp hz).resolve_left (pos i).ne'
    nlinarith only [hh]
  simp [he] at h1
  linarith

end Entropic.Extensions20261213.VertexProbe
