import Entropic.Foundations.Dual
import Entropic.Foundations.Nonlinear

/-! A complementary-minor identity gives the area relation for nonlinear
squared-length data, independent of the shape of the simplex. -/
noncomputable section
namespace Entropic.Foundations.Kuhn
open Matrix Real
abbrev Split := Fin 4 ⊕ Fin 2

theorem minor_identity (A B : Matrix Split Split ℝ) (h : A * B = 1) :
    A.det * B.toBlocks₂₂.det = A.toBlocks₁₁.det := by
  have h' :
      fromBlocks A.toBlocks₁₁ A.toBlocks₁₂ A.toBlocks₂₁ A.toBlocks₂₂ *
      fromBlocks B.toBlocks₁₁ B.toBlocks₁₂ B.toBlocks₂₁ B.toBlocks₂₂ =
      fromBlocks (1 : Matrix (Fin 4) (Fin 4) ℝ) 0 0 (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [fromBlocks_toBlocks,fromBlocks_toBlocks,h,fromBlocks_one]
  rw [fromBlocks_multiply,fromBlocks_inj] at h'
  have eq : A * fromBlocks 1 B.toBlocks₁₂ 0 B.toBlocks₂₂ =
      fromBlocks A.toBlocks₁₁ 0 A.toBlocks₂₁ 1 := by
    conv_lhs => lhs; rw [← fromBlocks_toBlocks A]
    rw [fromBlocks_multiply,h'.2.1,h'.2.2.2]
    simp
  have s := congrArg Matrix.det eq
  rw [det_mul,det_fromBlocks_zero₂₁,det_fromBlocks_zero₁₂,det_one,det_one,one_mul,mul_one] at s
  exact s

def triCM (a b c : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0,a,c,1;a,0,b,1;c,b,0,1;1,1,1,0]

theorem triangle_det (a b c : ℝ) : (triCM a b c).det = -heron a b c := by
  rw [det_succ_column_zero]
  norm_num [Fin.sum_univ_four,det_fin_three,triCM,Fin.succAbove,heron]
  ring

theorem dual_symm {A : M} (h : Aᵀ = A) (hu : IsUnit A.det) :
    ∀ i j, dual A i j = dual A j i := by
  have s : A⁻¹ = (A⁻¹)ᵀ := by
    apply Matrix.inv_eq_left_inv
    have q := congrArg Matrix.transpose (Matrix.mul_nonsing_inv A hu)
    rwa [Matrix.transpose_mul,h,Matrix.transpose_one] at q
  intro i j
  have e : A⁻¹ i j = A⁻¹ j i := congrArg (fun T : M => T i j) s
  simp only [dual,Matrix.smul_apply,e]

def gram (A : M) (i j : Fin 5) := dual A i.castSucc j.castSucc

theorem gram_closed {A : M} (hu : IsUnit A.det)
    (border : ∀ i : Fin 5, A i.castSucc 5 = 1) (zero : A 5 5 = 0) (i : Fin 5) :
    ∑ j, gram A i j = 0 := by
  have h := congrArg (fun T : M => T i.castSucc 5) (Matrix.nonsing_inv_mul A hu)
  have ne : i.castSucc ≠ (5:J) := Fin.castSucc_ne_last i
  change (A⁻¹ * A) i.castSucc 5 = (1 : M) i.castSucc 5 at h
  rw [Matrix.mul_apply,Fin.sum_univ_castSucc,Matrix.one_apply,ite_eq_right ne] at h
  have d : Fin.last 5 = (5:J) := rfl
  simp only [border,d,zero,mul_one,mul_zero,add_zero] at h
  simp only [gram,dual,Matrix.smul_apply,smul_eq_mul,← Finset.mul_sum,h,mul_zero]

theorem complementary (A : M) (hu : IsUnit A.det) (symm : Aᵀ = A)
    (σ : Split ≃ J) (a b c : ℝ)
    (faceBlock : (A.submatrix σ σ).toBlocks₁₁ = triCM a b c) :
    let i := σ (.inr 0)
    let j := σ (.inr 1)
    (-A.det) * (dual A i i * dual A j j - dual A i j ^ 2) = 4 * heron a b c := by
  have s := minor_identity (A.submatrix σ σ) ((A⁻¹).submatrix σ σ) (by
    rw [submatrix_mul_equiv,Matrix.mul_nonsing_inv A hu,submatrix_one_equiv])
  rw [det_submatrix_equiv_self,faceBlock,triangle_det,det_fin_two] at s
  let i := σ (.inr 0)
  let j := σ (.inr 1)
  change A.det * (A⁻¹ i i * A⁻¹ j j - A⁻¹ i j * A⁻¹ j i) = -heron a b c at s
  have sy : A⁻¹ j i = A⁻¹ i j := by
    have h := dual_symm symm hu j i
    simp only [dual,Matrix.smul_apply,smul_eq_mul] at h
    linarith
  rw [sy] at s
  change (-A.det) * (dual A i i * dual A j j - dual A i j ^ 2) = _
  simp only [dual,Matrix.smul_apply,smul_eq_mul]
  linear_combination -4 * s

end Entropic.Foundations.Kuhn
