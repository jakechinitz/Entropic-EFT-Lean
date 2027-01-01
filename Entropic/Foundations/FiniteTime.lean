import Entropic.Foundations.Phase

/-! A fixed-momentum test of plain time reflection for the projected
finite-spacing symbol. It concerns the midpoint embedding of metric
amplitudes. It makes no identification of this compression with the
inverse of a full gauge-fixed covariance. -/
noncomputable section
namespace Entropic.Foundations.FiniteCell
open ReggeGraviton
open scoped ComplexConjugate
attribute [local irreducible] typ base hz simplexData hzL

def block (s : ℤ) (j : Option (Fin 4)) : ℂ :=
  (1 / 48 : ℂ) * ∑ x : Idx,
    (coeff j (typ x.1 x.2.1) (typ x.1 x.2.2) (hz x.2.1 x.2.2) : ℂ) *
      phase (momentum s) (disp j (typ x.1 x.2.1) (base x.1 x.2.1)
        (typ x.1 x.2.2) (base x.1 x.2.2))

theorem evaluate (s : ℤ) (j : Option (Fin 4)) :
    block s j = (1/48 : ℂ) * ((total s j first : ℂ) + (total s j second : ℂ) * ζ) := by
  unfold block total
  rw [fastSum_eq,fastSum_eq]
  congr 1
  simp only [Idx,Fintype.sum_prod_type,Int.cast_sum,Finset.sum_mul,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun e _ =>
    Finset.sum_congr rfl fun f _ => ?_
  rw [phase_formula]
  by_cases a : coeff j (typ p e) (typ p f) (hz e f) = 0
  · simp [a]
  simp only [a,ite_false,Int.cast_mul]
  ring

theorem AA (s : ℤ) :
    KA 4 4 (momentum s) - KA 4 7 (momentum s) - KA 7 4 (momentum s) + KA 7 7 (momentum s)
    = block s none := by
  simp only [KA,block,← mul_sub,← mul_add,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : hz x.2.1 x.2.2 = 0
  · simp [cA,GA,coeff,h]
  simp only [cA,GA,h,ite_false,coeff,pol,dA,disp,Int.cast_mul,Int.cast_sub]
  ring

theorem BB (s : ℤ) (j : Fin 4) :
    KB 4 j (momentum s) - KB 7 j (momentum s) = block s (some j) := by
  simp only [KB,block,← mul_sub,← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : hz x.2.1 x.2.2 = 0
  · simp [cB,GB,coeff,h]
  by_cases e : typ x.1 x.2.2 = body j
  · simp only [cB,GB,h,ite_false,e,ite_true,coeff,pol,dB,disp,Int.cast_mul,Int.cast_sub]
    ring
  simp [cB,GB,coeff,h,e]

def projected (q : Fin 4 → ℝ) : ℂ :=
  Kred q 4 4 - Kred q 4 7 - Kred q 7 4 + Kred q 7 7

theorem reduce (s : ℤ) :
    projected (momentum s) = block s none + 2 * ∑ j : Fin 4,
      block s (some j) * conj (block s (some j)) := by
  simp only [projected,Kred,← AA,← BB,map_sub,sub_mul,mul_sub,Finset.sum_sub_distrib]
  ring

theorem forward : projected (momentum 1) = -3 := by
  rw [reduce]
  simp only [Fin.sum_univ_four,evaluate,forward_A.1,forward_A.2,
    fun j => (forward_B j).1,fun j => (forward_B j).2]
  norm_num [map_ofNat]
  linear_combination unit

theorem backward : projected (momentum (-1)) = -15 / 4 := by
  rw [reduce]
  simp only [Fin.sum_univ_four,evaluate,backward_A.1,backward_A.2,
    fun j => (backward_B j).1,fun j => (backward_B j).2]
  norm_num [map_ofNat]

theorem time_asymmetry :
    projected (momentum 1) ≠ projected (momentum (-1)) := by
  rw [forward,backward]; norm_num

end Entropic.Foundations.FiniteCell
