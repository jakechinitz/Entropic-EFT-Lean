import Entropic.WaveWords
import Mathlib.Analysis.SpecificLimits.Basic

/-! Limits on one-time classical seeds and a failure of convergence
for asymptotically identical, time-dependent binary kernels. -/
noncomputable section
namespace Entropic.SeedLimits
open Finset Filter Topology

/-- For deterministic evolution the attainable word event has probability
one. Its deficit from one under the fair word law lower bounds TV. -/
theorem missing_words {S : Type} [Fintype S] (n : ℕ)
    (f : S → Fin (2^n)) :
    1 - (Fintype.card S:ℝ)/2^n ≤
      1 - ((univ.image f).card:ℝ)/2^n := by
  apply sub_le_sub_left
  have h : (univ.image f).card ≤ Fintype.card S := by
    simpa only [card_univ] using (card_image_le (s := univ) (f := f))
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

theorem missing_limit {S : Type} [Fintype S] (f : ∀ n : ℕ, S → Fin (2^n)) :
    Tendsto (fun n => 1 - ((univ.image (f n)).card:ℝ)/2^n) atTop (𝓝 1) := by
  have hh : Tendsto (fun n : ℕ => (Fintype.card S:ℝ)/2^n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have ht := (tendsto_const_nhds (x := (1:ℝ))).sub hh
  rw [sub_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds
    (fun n => missing_words n (f n)) (fun n => sub_le_self _ (by positivity))

/-- A random seed with M values and a fixed readout: some event on k-bit words has probability
one, and fair independent bits give that event at most M/2^k. The total variation distance from
fair bits is therefore at least 1 - M/2^k. -/
theorem finite_seed {S : Type} [Fintype S] (k : ℕ) (μ : S → ℝ)
    (h : ∑ s, μ s = 1) (f : S → Fin (2^k)) :
    ∃ E : Finset (Fin (2^k)), (∑ s with f s ∈ E, μ s) = 1 ∧
      1 - (Fintype.card S:ℝ)/2^k ≤ (∑ s with f s ∈ E, μ s) - (E.card:ℝ)/2^k := by
  have e : (∑ s with f s ∈ univ.image f, μ s) = 1 := by
    rw [filter_true_of_mem fun s _ => mem_image_of_mem f (mem_univ s), h]
  exact ⟨univ.image f, e, by rw [e]; exact missing_words k f⟩

/-- The kernel at time n keeps its input with probability n/(n+1)
and refreshes to b(n) otherwise. Time starts at n=1. -/
def Follows (b p : ℕ → ℝ) := ∀ n : ℕ, 1 ≤ n →
  ((n:ℝ)+1)*p (n+1) = n*p n + b n

theorem forget_initial {b p q : ℕ → ℝ} (hp : Follows b p) (hq : Follows b q)
    {n : ℕ} (hn : 1 ≤ n) : (n:ℝ)*(p n - q n) = p 1 - q 1 := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n h ih =>
    push_cast
    linarith [hp n h,hq n h]

theorem block {b p : ℕ → ℝ} (hp : Follows b p) {m : ℕ} (hm : 1 ≤ m)
    {a : ℝ} (h : ∀ n, m ≤ n → n < 2*m → b n = a) :
    2*p (2*m) = p m + a := by
  have H (j : ℕ) (hj : j ≤ m) :
      ((m:ℝ)+j)*p (m+j) = m*p m + (j:ℝ)*a := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hs := hp (m+j) (by omega)
      rw [h _ (by omega) (by omega)] at hs
      push_cast at hs ⊢
      rw [← Nat.add_assoc]
      linarith [ih (by omega)]
  have he := H m le_rfl
  rw [← two_mul m] at he
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  apply mul_left_cancel₀ hm'.ne'
  linarith

/-- Dyadic blocks alternate targets. Each transition matrix tends to the
identity. A common limit would have to equal both targets. -/
theorem no_limit {b p : ℕ → ℝ} (hp : Follows b p)
    (hb : ∀ j n : ℕ, 2^j ≤ n → n < 2*2^j → b n = if Even j then 1 else 0) :
    ¬ ∃ c, Tendsto p atTop (𝓝 c) := by
  rintro ⟨c,hc⟩
  have claim (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) (a : ℝ)
      (ht : ∀ i, (if Even (k i) then (1:ℝ) else 0) = a) : c = a := by
    have hm : Tendsto (fun i => (2:ℕ)^(k i)) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2)).comp hk
    have hh : Tendsto (fun i => 2*2^(k i) : ℕ → ℕ) atTop atTop :=
      tendsto_atTop_mono (by intro i; omega) hm
    have hl : Tendsto (fun _ : ℕ => a) atTop (𝓝 (2*c-c)) := by
      apply (((hc.comp hh).const_mul 2).sub (hc.comp hm)).congr
      intro i
      have he := block hp (show 1 ≤ 2^(k i) by exact Nat.one_le_two_pow)
        (a := a) (fun n hn hu => (hb _ _ hn hu).trans (ht i))
      dsimp
      linarith
    have := tendsto_nhds_unique hl tendsto_const_nhds
    linarith
  have e := claim (fun i => 2*i) (tendsto_atTop_mono (f := id)
    (by intro i; dsimp; omega) tendsto_id) 1 (by intro i; simp)
  have o := claim (fun i => 2*i+1) (tendsto_atTop_mono (f := id)
    (by intro i; dsimp; omega) tendsto_id) 0 (by intro i; simp)
  linarith

end Entropic.SeedLimits
