import Entropic.Clock.Slab
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp

/-! Exact eigenchannels of the two-boundary slab. The second channel
alternates at one step. Sewing two steps gives a strict contraction. -/
noncomputable section
namespace Entropic.Clock.Slab
abbrev State := ℝ × ℝ
def dot (v w : State) := v.1*w.1 + v.2*w.2
def applyK (K : Kernel) (v : State) : State := (K.a*v.1 + K.b*v.2,K.b*v.1 + K.d*v.2)
def squareK (K : Kernel) := Kernel.mk (K.a^2+K.b^2) (K.b*(K.a+K.d)) (K.b^2+K.d^2)
def delta (K : Kernel) := Real.sqrt ((K.a-K.d)^2 + 4*K.b^2)
def t (K : Kernel) := (K.d-K.a+delta K)/2
def high (K : Kernel) := K.a+t K
def low (K : Kernel) := K.d-t K
def ground (K : Kernel) : State := (K.b,t K)
def excited (K : Kernel) : State := (-t K,K.b)
def ratio (K : Kernel) := low K / high K
def gap (K : Kernel) := -Real.log (ratio K ^ 2)
variable {K : Kernel}

theorem sew (K : Kernel) (v : State) : applyK (squareK K) v = applyK K (applyK K v) := by
  simp only [squareK,applyK,Prod.mk.injEq]; constructor <;> ring

theorem two_step (K : Kernel) (x y : ℝ) :
    quad (squareK K) x y = (K.a*x+K.b*y)^2 + (K.b*x+K.d*y)^2 := by
  simp only [quad,squareK]; ring

theorem strict (h : Indefinite K) (x y : ℝ) (n : x ≠ 0 ∨ y ≠ 0) :
    0 < quad (squareK K) x y := by
  rw [two_step]
  have d := h.sign.ne
  by_cases a : K.a*x+K.b*y = 0
  · have b : K.b*x+K.d*y ≠ 0 := by
      intro b
      apply n.elim
      · intro r; apply mul_ne_zero d r; unfold det; linear_combination K.d*a - K.b*b
      intro r; apply mul_ne_zero d r; unfold det; linear_combination K.a*b - K.b*a
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero b)
  exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero a) (sq_nonneg _)

theorem identity (K : Kernel) : t K ^ 2 + (K.a-K.d)*t K = K.b^2 := by
  have e : delta K ^ 2 = (K.a-K.d)^2 + 4*K.b^2 := Real.sq_sqrt (by positivity)
  unfold t; linear_combination e / 4

theorem t_pos (h : Indefinite K) : 0 < t K := by
  have e : delta K ^ 2 = (K.a-K.d)^2 + 4*K.b^2 := Real.sq_sqrt (by positivity)
  have z : 0 ≤ delta K := Real.sqrt_nonneg _
  have a : K.a - K.d < delta K := by
    by_contra! u
    nlinarith [sq_pos_of_pos h.b]
  unfold t; linarith

theorem high_pos (h : Indefinite K) : 0 < high K := add_pos h.a (t_pos h)
theorem low_neg (h : Indefinite K) : low K < 0 := by
  have e : low K * high K = det K := by
    unfold low high det; linear_combination -identity K
  exact neg_of_mul_neg_left (e.trans_lt h.sign) (high_pos h).le

theorem ratio_bounds (h : Indefinite K) : -1 < ratio K ∧ ratio K < 0 := by
  have p := high_pos h
  refine ⟨(lt_div_iff₀ p).mpr ?_,div_neg_of_neg_of_pos (low_neg h) p⟩
  unfold high low; linarith [h.a,h.d]

theorem attenuation (h : Indefinite K) : 0 < ratio K ^ 2 ∧ ratio K ^ 2 < 1 := by
  obtain ⟨a,b⟩ := ratio_bounds h
  exact ⟨sq_pos_of_ne_zero b.ne,by nlinarith⟩

theorem gap_positive (h : Indefinite K) : 0 < gap K :=
  neg_pos.mpr (Real.log_neg (attenuation h).1 (attenuation h).2)

theorem vacuum_eigen (K : Kernel) : applyK K (ground K) = high K • ground K := by
  ext <;> simp [ground,applyK,high]
  · ring
  · linear_combination -identity K

theorem excitation_eigen (K : Kernel) : applyK K (excited K) = low K • excited K := by
  ext <;> simp [excited,applyK,low]
  · linear_combination -identity K
  · ring

def evolve (K : Kernel) : ℕ → State → State
  | 0, v => v
  | n+1, v => (high K)⁻¹ • applyK K (evolve K n v)

theorem scale_apply (K : Kernel) (r : ℝ) (v : State) :
    applyK K (r • v) = r • applyK K v := by
  ext <;> simp [applyK] <;> ring

theorem propagate {v : State} {w : ℝ} (e : applyK K v = w • v) (r : ℝ) (n : ℕ) :
    evolve K n (r • v) = (r * (w / high K)^n) • v := by
  induction n with
  | zero => simp [evolve]
  | succ n ih =>
    rw [evolve,ih,scale_apply,e,smul_smul,smul_smul,pow_succ,div_eq_mul_inv]
    congr 1; ring

theorem stationary (h : Indefinite K) (n : ℕ) : evolve K n (ground K) = ground K := by
  simpa [div_self (high_pos h).ne'] using propagate (vacuum_eigen K) 1 n

end Entropic.Clock.Slab
