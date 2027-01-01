import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Scale-to-scale memory for a binary symmetric channel.
The scale chain is a comparison model and is not identified with a CDT sampler. -/

noncomputable section
namespace Entropic.ScaleMemory
open Finset Filter Topology

def step (p x : ℝ) := (1-p)*x + p*(1-x)

def law (p : ℕ → ℝ) (x : ℝ) : ℕ → ℝ
  | 0 => x
  | n+1 => step (p n) (law p x n)

theorem separation (p : ℕ → ℝ) (x y : ℝ) (n : ℕ) :
    law p x n - law p y n = (x-y) * ∏ i ∈ range n, (1-2*p i) := by
  induction n with
  | zero => simp [law]
  | succ n ih =>
    simp only [law, step, prod_range_succ]
    rw [← mul_assoc, ← ih]
    ring

theorem fair_erases (p : ℕ → ℝ) (x y : ℝ) {n i : ℕ} (hi : i < n) (h : p i = 1/2) :
    law p x n = law p y n := by
  apply sub_eq_zero.mp
  rw [separation, prod_eq_zero (mem_range.mpr hi) (by rw [h]; norm_num), mul_zero]

theorem certain_flip (n : ℕ) :
    |law (fun _ => 1) 1 n - law (fun _ => 1) 0 n| = 1 := by
  rw [separation, abs_mul, Finset.abs_prod]
  norm_num

/-- Effective mixing is twice the smaller of the two probabilities. -/
def loss (p : ℝ) := 1 - |1-2*p|

theorem loss_formula (p : ℝ) : loss p = 2*min p (1-p) := by
  unfold loss
  rcases le_total p (1-p) with h | h
  · rw [min_eq_left h, abs_of_nonneg (by linarith)]; ring
  · rw [min_eq_right h, abs_of_nonpos (by linarith)]; ring

theorem contrast (p : ℕ → ℝ) (n : ℕ) :
    |law p 1 n - law p 0 n| = ∏ i ∈ range n, |1-2*p i| := by
  rw [separation, abs_mul, Finset.abs_prod]
  simp

/-- Quantitative sufficient bound for forgetting, without assuming
that the signed contrast has constant orientation. -/
theorem forget_bound (p : ℕ → ℝ) (n : ℕ) :
    |law p 1 n - law p 0 n| ≤ Real.exp (-(∑ i ∈ range n, loss (p i))) := by
  rw [contrast, ← sum_neg_distrib, Real.exp_sum]
  apply prod_le_prod₀ (fun i _ => abs_nonneg _)
  intro i _
  linarith [Real.add_one_le_exp (-loss (p i)), show loss (p i) = 1 - |1-2*p i| from rfl]

theorem forget (p : ℕ → ℝ) (h : Tendsto (fun n => ∑ i ∈ range n, loss (p i)) atTop atTop) :
    Tendsto (fun n => |law p 1 n - law p 0 n|) atTop (𝓝 0) := by
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h))
    (fun _ => abs_nonneg _) (forget_bound p)

/-- A finite tail with total loss below one retains a positive fraction
of its initial contrast. -/
theorem retain (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (n : ℕ) :
    1 - ∑ i ∈ range n, loss (p i) ≤ |law p 1 n - law p 0 n| := by
  rw [contrast]
  have hn (i : ℕ) : 0 ≤ loss (p i) := by
    rw [loss_formula]
    exact mul_nonneg (by norm_num) (le_min (hp i).1 (sub_nonneg.mpr (hp i).2))
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, sum_range_succ]
    apply le_trans _ (mul_le_mul_of_nonneg_right ih (abs_nonneg _))
    have h := mul_nonneg (Finset.sum_nonneg (s := range n) (fun i _ => hn i)) (hn n)
    rw [show |1 - 2*p n| = 1 - loss (p n) by unfold loss; ring]
    linarith

/-- Partition the product at a finite prefix. -/
theorem split (p : ℕ → ℝ) (m n : ℕ) :
    |law p 1 (m+n) - law p 0 (m+n)| =
      |law p 1 m - law p 0 m| * |law (fun i => p (m+i)) 1 n - law (fun i => p (m+i)) 0 n| := by
  rw [contrast, contrast, contrast, prod_range_add]


/-- Exact criterion, including certain flips and finite fair resets. -/
theorem forget_iff (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) :
    Tendsto (fun n => |law p 1 n - law p 0 n|) atTop (𝓝 0) ↔
    (∃ i, p i = 1/2) ∨ Tendsto (fun n => ∑ i ∈ range n, loss (p i)) atTop atTop := by
  constructor
  · intro hz
    by_cases h : ∃ i, p i = 1/2
    · exact Or.inl h
    right
    push Not at h
    let S := fun n => ∑ i ∈ range n, loss (p i)
    have hn (i : ℕ) : 0 ≤ loss (p i) := by
      rw [loss_formula]
      exact mul_nonneg (by norm_num) (le_min (hp i).1 (sub_nonneg.mpr (hp i).2))
    have hm : Monotone S := monotone_nat_of_le_succ (by
      intro n
      unfold S
      rw [sum_range_succ]
      exact le_add_of_nonneg_right (hn n))
    change Tendsto S atTop atTop
    by_cases hb : BddAbove (Set.range S)
    · have hs : (Set.range S).Nonempty := Set.range_nonempty _
      obtain ⟨y,⟨m,rfl⟩,hy⟩ := exists_lt_of_lt_csSup hs
        (show sSup (Set.range S) - 1/2 < sSup (Set.range S) by linarith)
      have hpos : 0 < |law p 1 m - law p 0 m| := by
        rw [contrast]
        apply prod_pos
        intro j _
        exact abs_pos.mpr (by intro he; exact h j (by linarith))
      obtain ⟨j,hj,hsmall⟩ := ((eventually_ge_atTop m).and
        (hz.eventually (gt_mem_nhds (half_pos hpos)))).exists
      obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hj
      have hl := le_csSup hb (Set.mem_range_self (f := S) (m+n))
      unfold S at hl hy
      rw [sum_range_add] at hl
      have htail := retain (fun i => p (m+i)) (fun i => hp _) n
      have hh : 1/2 ≤ |law (fun i => p (m+i)) 1 n - law (fun i => p (m+i)) 0 n| := by
        linarith
      rw [split] at hsmall
      nlinarith
    · apply hm.tendsto_atTop_atTop
      intro b
      by_contra! small
      exact hb ⟨b, by rintro _ ⟨n,rfl⟩; exact (small n).le⟩
  · rintro (⟨i,hi⟩|hs)
    · apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop i] with n hn
      simp [fair_erases p 1 0 hn hi]
    · exact forget p hs

end Entropic.ScaleMemory
