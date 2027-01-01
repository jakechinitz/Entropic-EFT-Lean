import Entropic.BlockDecoder
import Entropic.RenewalMass

/-! Exponential change of measure for the exact Gibbs block. Rates in nats. -/
noncomputable section
namespace Entropic.RenewalTilt
open ClosureRoot RenewalRate BlockDecoder StationaryFactor
open Real Finset Filter Topology

def tilt (η T s : ℝ) := s*T + log (Z ((1+s)*η)) - (1+s)*log (Z η)

theorem tangent (η T : ℝ) : HasDerivAt (tilt η T) (T-gshare η) 0 := by
  have hd : HasDerivAt (fun s : ℝ => (1+s)*η) η 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).const_add 1).mul_const η)
  have hz := (Z_hasDerivAt ((1+0)*η)).comp (0:ℝ) hd
  have ht := (((hasDerivAt_id' (0:ℝ)).mul_const T).add (hz.log (Z_pos _).ne')).sub
    (((hasDerivAt_id' (0:ℝ)).const_add 1).mul_const (log (Z η)))
  convert ht using 1 <;> try rfl
  rw [gshare_eq,meanK2_eq]
  simp only [Function.comp_apply,add_zero,one_mul]
  ring

theorem right {η T : ℝ} (h : T < gshare η) :
    ∃ s, 0 < s ∧ tilt η T s < 0 := by
  have ht := (tangent η T).tendsto_slope.mono_left (nhdsGT_le_nhdsNE 0)
  obtain ⟨s,hs,he⟩ := ((eventually_mem_nhdsWithin).and (ht.eventually
    (gt_mem_nhds (sub_neg.mpr h)))).exists
  change 0 < s at hs
  rw [slope_def_field,show tilt η T 0 = 0 by simp [tilt],sub_zero,sub_zero,
    div_lt_iff₀ hs,zero_mul] at he
  exact ⟨s,hs,he⟩

theorem left {η T : ℝ} (h : gshare η < T) :
    ∃ s, s < 0 ∧ tilt η T s < 0 := by
  have ht := (tangent η T).tendsto_slope.mono_left (nhdsLT_le_nhdsNE 0)
  obtain ⟨s,hs,he⟩ := ((eventually_mem_nhdsWithin).and (ht.eventually
    (lt_mem_nhds (sub_pos.mpr h)))).exists
  change s < 0 at hs
  rw [slope_def_field,show tilt η T 0 = 0 by simp [tilt],sub_zero,sub_zero,
    lt_div_iff_of_neg hs,zero_mul] at he
  exact ⟨s,hs,he⟩

theorem pos (η : ℝ) (n j : ℕ) : 0 < atom η n j := by
  unfold atom
  exact div_pos (exp_pos _) (pow_pos (Z_pos _) _)

theorem log_atom (η : ℝ) (n j : ℕ) :
    log (atom η n j) = -η*((122*n+2*(j:ℝ))/3) - n * log (Z η) := by
  rw [atom, Real.log_div (exp_pos _).ne' (pow_ne_zero n (Z_pos η).ne'),log_exp,log_pow]

theorem compare {η T s : ℝ} {n j : ℕ}
    (h : s * (-log (atom η n j) - n*T) ≤ 0) :
    atom η n j ≤ exp (tilt η T s)^n * atom ((1+s)*η) n j := by
  rw [← Real.log_le_log_iff (pos _ _ _) (mul_pos (by positivity) (pos _ _ _)),
    Real.log_mul (by positivity) (pos _ _ _).ne',Real.log_pow, Real.log_exp,tilt,log_atom,log_atom]
  rw [log_atom] at h
  linarith

def size (n j : ℕ) := (shell n j).card

theorem total (η : ℝ) (n : ℕ) :
    ∑ j ∈ range (24*n+1), (size n j:ℝ)*atom η n j = 1 := by
  let f : Source n → Option (Fin 1) := fun _ => none
  have he := failed_eq η f
  have hf : failed η f = 1 := by
    simpa [failed,f,energy] using RenewalMass.normalized η n
  rw [hf] at he
  simpa [size,count,f] using he.symm

end Entropic.RenewalTilt
