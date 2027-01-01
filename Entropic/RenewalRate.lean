import Entropic.ClosureRoot
import Entropic.RenewalAlphabet
import Mathlib.Analysis.SpecificLimits.Normed

/-! Exact accepted 10-bit-per-tick blocks with asymptotically negligible skipping. -/
noncomputable section
namespace Entropic.RenewalRate
open Finset Filter Topology FiniteModel ClosureRoot RenewalAlphabet Real

theorem energy_range : ∀ i : Fin 35, 122 ≤ level i ∧ level i ≤ 170 ∧ Even (level i) := by
  decide

theorem shell_index {n : ℕ} (u : Fin n → Fin 35) :
    ∃ j ∈ range (24*n+1), cost u = 122*n+2*j := by
  have hl : ∑ _ : Fin n, (122:ℕ) ≤ cost u :=
    sum_le_sum (fun i _ => (energy_range (u i)).1)
  have hu : cost u ≤ ∑ _ : Fin n, (170:ℕ) :=
    sum_le_sum (fun i _ => (energy_range (u i)).2.1)
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hl hu
  have he : Even (cost u) := by
    choose b hb using fun i => (energy_range (u i)).2.2
    exact ⟨∑ i, b i, by unfold cost; simp_rw [hb, sum_add_distrib]⟩
  obtain ⟨m,hm⟩ := he
  exact ⟨m-61*n,mem_range.mpr (by omega),by omega⟩

/-- Linear tangent lower bound at the lowest energy. -/
theorem normalized_bound {η : ℝ} (h : ClosureStationary η) :
    1176 * exp (-η*(122/3)) ≤ Z η := by
  have hη : η ≤ 3/100 := (stationary_bracket h).2.le.trans (by norm_num [etaHi])
  have h₀ := mul_le_mul_of_nonneg_right hη (exp_pos (-η*(122/3))).le
  have ht (k : ℝ) : (-(η*(k/3-122/3))+1)*exp (-η*(122/3)) ≤ exp (-η*(k/3)) := by
    apply le_trans (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (exp_pos _).le)
    rw [← Real.exp_add]
    apply le_of_eq
    congr 1
    ring
  simp only [Z,specR,List.map,List.sum_cons,List.sum_nil]
  linarith only [h₀,ht 122,ht 134,ht 142,ht 146,ht 152,ht 154,ht 158,ht 162,ht 164,ht 166,ht 170]

def atom (η : ℝ) (n j : ℕ) :=
  exp (-η*((122*(n:ℝ)+2*j)/3)) / Z η ^ n

theorem atom_le {η : ℝ} (h : ClosureStationary η) (n j : ℕ) :
    atom η n j ≤ (1/1176:ℝ)^n := by
  have hz := Z_pos η
  have hm : exp (-η*(122/3)) / Z η ≤ 1/1176 := by
    rw [div_le_div_iff₀ hz (by norm_num)]
    linarith [normalized_bound h]
  apply le_trans _ (pow_le_pow_left₀ (by positivity) hm n)
  rw [atom,div_pow,← Real.exp_nat_mul,div_le_div_iff_of_pos_right (by positivity),Real.exp_le_exp]
  nlinarith [mul_nonneg h.1.le (Nat.cast_nonneg (α := ℝ) j)]

/-- m j is the number of words at total three-times-energy 122n+2j.
All complete batches of 2^(10n) are used. -/
def skip (η : ℝ) (n : ℕ) (m : ℕ → ℕ) :=
  ∑ j ∈ range (24*n+1), ((m j % 2^(10*n) : ℕ) : ℝ)*atom η n j

theorem skip_le {η : ℝ} (h : ClosureStationary η) (n : ℕ) (m : ℕ → ℕ) :
    skip η n m ≤ (24*(n:ℝ)+1)*(128/147:ℝ)^n := by
  have hz := Z_pos η
  apply le_trans (b := ∑ _j ∈ range (24*n+1), (128/147:ℝ)^n)
  · apply sum_le_sum
    intro j _
    have hb : ((m j % 2^(10*n) : ℕ) : ℝ) ≤ 2^(10*n) := by
      exact_mod_cast (Nat.mod_lt (m j) (show 0 < 2^(10*n) by positivity)).le
    apply le_trans (mul_le_mul hb (atom_le h n j) (by unfold atom; positivity) (by positivity))
    rw [pow_mul, ← mul_pow]
    norm_num
  · simp

theorem vanishing {η : ℝ} (h : ClosureStationary η) (m : ℕ → ℕ → ℕ) :
    Tendsto (fun n => skip η n (m n)) atTop (𝓝 0) := by
  have h₀ : (0:ℝ) ≤ 128/147 := by norm_num
  have h₁ : (128:ℝ)/147 < 1 := by norm_num
  have ht := ((tendsto_self_mul_const_pow_of_lt_one h₀ h₁).const_mul 24).add
    (tendsto_pow_atTop_nhds_zero_of_lt_one h₀ h₁)
  rw [mul_zero,zero_add] at ht
  have hz := Z_pos η
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
  · intro n
    exact sum_nonneg (fun _ _ => by unfold atom; positivity)
  · intro n
    simpa only [add_mul,one_mul,mul_assoc] using skip_le h n (m n)

end Entropic.RenewalRate
