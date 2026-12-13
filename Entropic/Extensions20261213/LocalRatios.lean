import Mathlib

/-!
# Local ratios of slab weights (research note of 12 December 2026)

* `linear`: a sequence with vanishing second differences is affine.
* `order_rigidity`: the slab identities force log factors per mixed-triangle order and per mixed-edge order to be
  affine in the order.
* `count_reduction`, `two_targets`, `edge_count`, `loop_ratio`: the count identities used with it; `2⁶ = 64` is the
  ratio of two histories that differ by one vertex at equal simplex counts.

Inputs, not formalized: the incidence identities of the slabs. Source:
`02 Research/CDT angular normalization 2026-12-12/LOCAL_RATIOS.md`.
-/

namespace Entropic.Extensions20261213.LocalRatios

def diff (f : ℕ → ℝ) (n : ℕ) := f (n+2) - 2*f (n+1) + f n

theorem linear (f : ℕ → ℝ) (h : ∀ n, diff f n = 0) (n : ℕ) :
    f n = f 0 + (n:ℝ)*(f 1 - f 0) := by
  have step (i : ℕ) : f (i+1) - f i = f 1 - f 0 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have hi := h i
      unfold diff at hi
      change f (i+2) - f (i+1) = _
      linarith only [hi, ih]
  induction n with
  | zero => simp
  | succ i ih =>
    rw [Nat.cast_succ]
    linarith only [ih, step i]

theorem order_rigidity (A B : ℕ → ℝ)
    (one : ∀ n, 2 * diff B (n+2) = 0)
    (two : ∀ n, 2 * diff A (n+1) + 4 * diff B (n+2) = 0)
    (p : A 1 - 2*A 2 + A 3 + B 1 - 2*B 2 + B 3 = 0)
    (q : -2*A 1 + 4*A 2 - 2*A 3 + B 0 - 2*B 1 + B 2 = 0)
    (r : A 0 - 2*A 2 + A 4 + B 2 - 2*B 3 + B 4 = 0) :
    (∀ n : ℕ, A n = A 0 + (n:ℝ)*(A 1 - A 0)) ∧
    (∀ n : ℕ, B n = B 0 + (n:ℝ)*(B 1 - B 0)) := by
  have a (n : ℕ) : diff A (n+1) = 0 := by linarith only [one n, two n]
  have b (n : ℕ) : diff B (n+2) = 0 := by linarith only [one n]
  have u := a 0
  have v := a 1
  have w := b 0
  norm_num [diff] at u v w
  constructor
  · apply linear
    intro n
    cases n with
    | zero => norm_num [diff]; linarith only [r, u, v, w]
    | succ n => exact a n
  · apply linear
    intro n
    cases n with
    | zero => norm_num [diff]; linarith only [q, u]
    | succ n =>
      cases n with
      | zero => norm_num [diff]; linarith only [p, u]
      | succ n => exact b n

/-- Midsection identity F = E + S with S = P + 3 Q/2.
Triangle incidence is 6 S, edge incidence is 4 S. -/
theorem count_reduction (F E S a b c d : ℝ) (h : F = E + S) :
    a*F + b*(6*S) + c*E + d*(4*S) =
    (a+c)*E + (a+6*b+4*d)*S := by rw [h]; ring

theorem two_targets (u v : ℝ) (a : 15*u+25*v = 0) (b : 16*u+28*v = 0) :
    u = 0 ∧ v = 0 := by constructor <;> linarith only [a,b]

/-- For a single manifold slab with all vertices on one of the two
boundary slices, each vertex link has Euler characteristic one. -/
theorem edge_count (N P Q E F : ℝ)
    (mid : F = E + P + 3*Q/2)
    (links : 2*(N+P+E) - 3*(2*P+F) + 4*(3*P+5*Q/2) - 5*(P+Q) = N) :
    E = N + Q/2 := by linarith only [mid,links]

theorem loop_ratio (x : ℝ) : 2^6 * x = 64*x := by norm_num
end Entropic.Extensions20261213.LocalRatios
