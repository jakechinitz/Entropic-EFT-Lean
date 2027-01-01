import Entropic.Clock.Correlations

/-! Uniform obstruction to closing the gap by tuning within this
two-boundary cutoff. All weights and diagonal rescalings may vary. -/
noncomputable section
namespace Entropic.Clock.Slab
def cap : Scheme → ℝ
  | .marked => 1001/1000
  | .quotient => 21/10

theorem cap_gt (s : Scheme) : 1 < cap s := by cases s <;> norm_num [cap]

theorem polynomial (s : Scheme) {u : ℝ} (p : 0 < u) :
    (reduced s u).b ^ 2 < (cap s)^2 * (reduced s u).a * (reduced s u).d := by
  rw [← sub_pos]
  cases s <;> norm_num [reduced,counts,cap,mass] <;> ring_nf <;> nlinarith [sq_nonneg u]

theorem scaling (K : Kernel) {c x y z : ℝ} (h : K.b^2 < c^2*K.a*K.d)
    (p : 0 < x) (q : 0 < y) (r : 0 < z) :
    (scale z x y K).b ^ 2 < c ^ 2 * (scale z x y K).a * (scale z x y K).d := by
  have e := mul_lt_mul_of_pos_left h (show 0 < (z*x*y)^2 by positivity)
  simp only [scale]
  linear_combination e

variable {K : Kernel}

theorem bound (h : Indefinite K) {c : ℝ} (g : 1 < c) (b : K.b^2 < c^2*K.a*K.d) :
    -ratio K < (c-1)/(c+1) := by
  have z : delta K ^ 2 = (K.a-K.d)^2 + 4*K.b^2 := Real.sq_sqrt (by positivity)
  have e : (delta K)^2 < (c*(K.a+K.d))^2 := by
    have u := mul_nonneg (show 0 ≤ c^2-1 by nlinarith) (sq_nonneg (K.a-K.d))
    linear_combination z + 4*b + u
  have t : delta K < c*(K.a+K.d) := by
    have f := h.a
    have k := h.d
    have w : 0 < c := by linarith
    have r : 0 < c*(K.a+K.d) := by positivity
    nlinarith
  rw [ratio,← neg_div]
  apply (div_lt_div_iff₀ (high_pos h) (by linarith : 0 < c+1)).mpr
  unfold low high Slab.t
  linear_combination t

theorem uniform_bound (s : Scheme) (g : Couplings) {x y : ℝ} (p : 0 < x) (q : 0 < y) :
    -ratio (kernel s g x y) < (cap s-1)/(cap s+1) := by
  apply bound (native s g p q) (cap_gt s)
  rw [reduce]
  exact scaling _ (polynomial _ (Real.exp_pos _)) p (mul_pos q (Real.exp_pos _)) (Real.exp_pos _)

def decayCeiling : Scheme → ℝ
  | .marked => (1/2001)^2
  | .quotient => (11/31)^2

theorem ceiling (s : Scheme) (g : Couplings) {x y : ℝ} (p : 0 < x) (q : 0 < y) :
    ratio (kernel s g x y)^2 < decayCeiling s := by
  have z := uniform_bound s g p q
  have r := (ratio_bounds (native s g p q)).2
  cases s <;> norm_num [decayCeiling,cap] at z ⊢ <;> nlinarith

theorem gap_bound (s : Scheme) (g : Couplings) {x y : ℝ} (p : 0 < x) (q : 0 < y) :
    0 < -Real.log (decayCeiling s) ∧ -Real.log (decayCeiling s) < gap (kernel s g x y) := by
  refine ⟨neg_pos.mpr (Real.log_neg ?_ ?_),neg_lt_neg (Real.log_lt_log
    (attenuation (native s g p q)).1 (ceiling s g p q))⟩
  all_goals cases s <;> norm_num [decayCeiling]

end Entropic.Clock.Slab
