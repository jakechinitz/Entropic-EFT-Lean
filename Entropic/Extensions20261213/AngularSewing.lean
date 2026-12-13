import Mathlib

/-!
# Finite angular sewing (Appendix Q.11, paragraph "Flat subdivision and the fixed-length host")

Let `F` be the relative departure of a complete hinge weight from the reference exponential, as a function of the
total wedge angle. If `F(s + t)` is a sum of `d` products of a function of `s` and a function of `t` (a contraction
over a cut of bounded dimension) and `F` vanishes on an open interval of positive angles, then `F` vanishes at every
positive angle.

* `test`, `extend`: on a grid, the matrix `F(t_{n+d-i+j})` is upper triangular with `F(t_{n+d})` on its diagonal once
  `F` vanishes at `d` consecutive grid points, so a singular matrix gives one more zero.
* `grid`: propagation along a grid.
* `rigidity`: vanishing of all sampled minors of order `d + 1` carries a flat interval to every positive angle.
* `finite_seam`: the same conclusion from a sum of `d` products across the cut (rank at most `d`).
* `gram`: a three-point reflection test.

Inputs, not formalized: the identification of the hinge weight with a contraction over a finite cut, the reference
exponential, and the geometry. Source: `02 Research/CDT angular normalization 2026-12-12/ANGULAR_SEWING.md`.
-/

namespace Entropic.Extensions20261213.AngularSewing
open Matrix

def test (F : ℕ → ℝ) (d n : ℕ) : Matrix (Fin (d+1)) (Fin (d+1)) ℝ :=
  Matrix.of fun i j => F (n + (d - i.val) + j.val)

/-- d consecutive zeros and a singular test matrix force one more zero. -/
theorem extend (F : ℕ → ℝ) (d n : ℕ) (hd : (test F d n).det = 0)
    (prev : ∀ k, n ≤ k → k < n+d → F k = 0) : F (n+d) = 0 := by
  have tri : (test F d n).IsUpperTriangular := by
    intro i j hij
    change j.val < i.val at hij
    change F (n + (d - i.val) + j.val) = 0
    apply prev <;> omega
  have diag (i : Fin (d+1)) : test F d n i i = F (n+d) := by
    change F (n + (d - i.val) + i.val) = _
    congr 1
    omega
  rw [Matrix.det_of_isUpperTriangular tri] at hd
  simp only [diag, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hd
  by_contra h
  exact (pow_ne_zero _ h) hd

theorem grid (F : ℕ → ℝ) (d L : ℕ)
    (first : ∀ k, k < d → F k = 0)
    (sew : ∀ n, n+d ≤ L → (test F d n).det = 0) :
    ∀ k, k ≤ L → F k = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    by_cases h : k < d
    · exact first k h
    have eqn : k-d+d=k := by omega
    have hstep := extend F d (k-d) (sew _ (by omega))
      (fun i _ l => ih i (by omega) (by omega))
    rwa [eqn] at hstep

/-- Uniform bounded rank propagates a flat interval to all positive angles.
The hypothesis is the vanishing of all sufficiently large sampled minors,
including grids of either orientation. No smoothness hypothesis is used. -/
theorem rigidity (F : ℝ → ℝ) (d : ℕ) (x ε : ℝ) (hx : 0 < x) (he : 0 < ε)
    (flat : ∀ t, 0 < t → |t-x| < ε → F t = 0)
    (sew : ∀ (u h : ℝ) (n : ℕ),
      (∀ k : ℕ, k ≤ n+2*d → 0 < u + (k:ℝ)*h) →
      (test (fun k => F (u+(k:ℝ)*h)) d n).det = 0)
    (y : ℝ) (hy : 0 < y) : F y = 0 := by
  have hp : 0 < min ε y := lt_min he hy
  obtain ⟨m, hm⟩ := exists_nat_gt ((d:ℝ)*|y-x| / min ε y)
  have hm' : 0 < (m:ℝ) := lt_of_le_of_lt
    (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)) hp.le) hm
  let h := (y-x)/(m:ℝ)
  have last : (m:ℝ)*h = y-x := mul_div_cancel₀ _ hm'.ne'
  have small : (d:ℝ)*|h| < min ε y := by
    unfold h
    rw [abs_div, abs_of_pos hm', ← mul_div_assoc, div_lt_iff₀ hm']
    rw [mul_comm (min ε y)]
    exact (div_lt_iff₀ hp).mp hm
  have pos (k : ℕ) (hk : k ≤ m+d) : 0 < x + (k:ℝ)*h := by
    rcases le_total 0 h with h0|h0
    · exact add_pos_of_pos_of_nonneg hx (mul_nonneg (Nat.cast_nonneg _) h0)
    · have hk' : (k:ℝ) ≤ (m:ℝ)+(d:ℝ) := by exact_mod_cast hk
      have hh := mul_le_mul_of_nonpos_right hk' h0
      have hh' := lt_of_lt_of_le small (min_le_right ε y)
      rw [abs_of_nonpos h0] at hh'
      linarith only [hh, hh', last]
  let G := fun k : ℕ => F (x+(k:ℝ)*h)
  have first : ∀ k, k < d → G k = 0 := by
    intro k klt
    apply flat _ (pos k (by omega))
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
    have hk' : (k:ℝ) ≤ (d:ℝ) := by exact_mod_cast klt.le
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hk' (abs_nonneg _))
      (lt_of_lt_of_le small (min_le_left ε y))
  have endpt := grid G d m first
    (fun n hn => sew x h n (fun k hk => pos k (by omega))) m le_rfl
  change F (x+(m:ℝ)*h) = 0 at endpt
  rwa [last, add_sub_cancel] at endpt

/-- The physical input can be stated directly as a finite sum across the cut.
The residual after subtracting a scalar exponential costs at most one
extra real product when the original sum is real. -/
theorem finite_seam (F : ℝ → ℝ) (d : ℕ) (x ε : ℝ) (hx : 0 < x) (he : 0 < ε)
    (flat : ∀ t, 0 < t → |t-x| < ε → F t = 0)
    (a b : ℝ → Fin d → ℝ)
    (cut : ∀ s t : ℝ, 0 < s → 0 < t → F (s+t) = ∑ k, a s k * b t k)
    (y : ℝ) (hy : 0 < y) : F y = 0 := by
  refine rigidity F d x ε hx he flat ?_ y hy
  intro u h n pos
  let l := fun i : Fin (d+1) => (u+((n+2*(d-i.val):ℕ):ℝ)*h)/2
  let r := fun j : Fin (d+1) => (u+((n+2*j.val:ℕ):ℝ)*h)/2
  let A : Matrix (Fin (d+1)) (Fin d) ℝ := Matrix.of fun i k => a (l i) k
  let B : Matrix (Fin d) (Fin (d+1)) ℝ := Matrix.of fun k j => b (r j) k
  have eq : test (fun k => F (u+(k:ℝ)*h)) d n = A * B := by
    ext i j
    have hl : 0 < l i := half_pos (pos _ (by omega))
    have hr : 0 < r j := half_pos (pos _ (by omega))
    have sum : u + ((n+(d-i.val)+j.val:ℕ):ℝ)*h = l i + r j := by
      unfold l r
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      ring
    change F (u + ((n+(d-i.val)+j.val:ℕ):ℝ)*h) = _
    rw [sum, cut _ _ hl hr, Matrix.mul_apply]
    rfl
  rw [eq]
  by_contra hdet
  have full := Matrix.rank_of_isUnit (A*B)
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet))
  have low := (Matrix.rank_mul_le_left A B).trans (Matrix.rank_le_card_width A)
  rw [full, Fintype.card_fin, Fintype.card_fin] at low
  omega

/-- A three-piece reflection test, assuming a nonnegative principal minor. -/
theorem gram (a b c : ℝ)
    (h : 0 ≤ (c - b*b) - (c - b*a) + a*(b-a)) : a = b := by
  nlinarith [sq_nonneg (a-b)]

end Entropic.Extensions20261213.AngularSewing
