import Entropic.RenewalRate
import Entropic.RenewalRetry
import Mathlib.Algebra.BigOperators.Fin

/-! Normalization of the regrouped oriented source on blocks. -/
noncomputable section
namespace Entropic.RenewalMass
open Finset FiniteModel ClosureRoot RenewalAlphabet StationaryFactor RenewalOdds

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem regroup (w : ℕ → ℝ) :
    48 * (∑ i, w (level i)) =
    (FiniteModel.spectrum.map (fun z => (z.2:ℝ)*w z.1.toNat)).sum := by
  have he : List.ofFn level = [122,122,134,134,142,142,146,146,146,146,146,146,152,152,152,152,154,154,154,158,158,158,158,158,158,158,158,162,162,162,162,164,166,166,170] := by decide
  have ha : ∑ i, w (level i) = ((List.ofFn level).map w).sum := by
    rw [List.map_ofFn, Fin.sum_ofFn]
    rfl
  rw [ha,he,FiniteModel.exact_spectrum]
  norm_num [List.map]
  ring

theorem one_step (η : ℝ) :
    48 * (∑ i, base η ^ level i) = Z η := by
  rw [regroup (fun k => base η ^ k), ← partition_eq]
  unfold partition
  congr 1
  apply List.map_congr_left
  intro v hv
  rw [weight _ _ (spectrum_nonneg v hv)]

theorem partition_block (η : ℝ) (n : ℕ) :
    (∑ z : Block n 48, base η ^ cost z.1) = Z η^n := by
  rw [Fintype.sum_prod_type, ← one_step η, mul_pow]
  have he := Fintype.prod_sum (fun (_ : Fin n) (i : Fin 35) => base η ^ level i)
  simp only [prod_const,card_univ,Fintype.card_fin] at he
  rw [he, mul_sum]
  apply sum_congr rfl
  intro u _
  simp [cost,Finset.prod_pow_eq_pow_sum]

theorem normalized (η : ℝ) (n : ℕ) :
    (∑ z : Block n 48, base η ^ cost z.1 / Z η^n) = 1 := by
  rw [← sum_div,partition_block,div_self (pow_ne_zero n (Z_pos η).ne')]

end Entropic.RenewalMass
