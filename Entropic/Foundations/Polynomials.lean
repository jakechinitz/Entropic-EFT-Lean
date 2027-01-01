import Entropic.Foundations.Wick
import Entropic.Foundations.Transfer
import Mathlib.LinearAlgebra.Isomorphisms

/-! Reflection on field polynomials. Times of ket insertions are negative.
Reflection reverses their order and negates all their time coordinates.
The reflected moment kernel induces the Fock inner product. -/
noncomputable section
namespace Entropic.Foundations.Bose
open scoped InnerProductSpace ComplexConjugate

variable {ι : Type} [DecidableEq ι]

def mirror (x : Event ι) : Event ι := (x.1,-x.2)

theorem lower_adjoint (i : ι) (ψ φ : Core ι) :
    ⟪embed (lower i ψ),embed φ⟫_ℂ = ⟪embed ψ,embed (create i φ)⟫_ℂ := by
  have e := congrArg (starRingEnd ℂ) (adjoint i φ ψ)
  simpa only [inner_conj_symm] using e.symm

theorem adjoint_time (w : Spectrum ι) (Z : ℝ) (x : Event ι) (ψ φ : Core ι) :
    ⟪embed (insertOp w Z x ψ),embed φ⟫_ℂ =
    ⟪embed ψ,embed (insertOp w Z (mirror x) φ)⟫_ℂ := by
  have d : conj (down w Z x) = up w Z (mirror x) := by
    simp only [mirror,up,down,Complex.conj_ofReal,mul_neg,neg_mul]
  have u : conj (up w Z x) = down w Z (mirror x) := by
    simp only [mirror,up,down,Complex.conj_ofReal,neg_mul_neg]
  simp only [insertOp,LinearMap.add_apply,LinearMap.smul_apply,map_smul,map_add,
    inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,adjoint,lower_adjoint,d,u]
  rw [add_comm]; rfl

theorem reflection_moment (w : Spectrum ι) (Z : ℝ) (x y : List (Event ι)) :
    moment w Z (x.reverse.map mirror ++ y) = ⟪embed (run w Z x),embed (run w Z y)⟫_ℂ := by
  induction x generalizing y with
  | nil =>
    simp only [List.reverse_nil,List.map_nil,List.nil_append,run,moment,vacuum,embed_ket,
      lp.inner_single_left,embed_apply]
    change (run w Z y) 0 = inner ℂ (1:ℂ) ((run w Z y) 0)
    simp
  | cons a x ih =>
    rw [List.reverse_cons,List.map_append,List.map_singleton,List.append_assoc,
      List.singleton_append,ih,run,run,adjoint_time]

def historyKernel (w : Spectrum ι) (Z : ℝ) (x y : List (Event ι)) :=
  moment w Z (x.reverse.map mirror ++ y)

theorem history_positive (w : Spectrum ι) (Z : ℝ) :
    Transfer.Positive (historyKernel w Z) := by
  intro n xs a
  let ψ := ∑ i, a i • embed (run w Z (xs i))
  have e : Transfer.form (historyKernel w Z) xs a = ⟪ψ,ψ⟫_ℂ := by
    unfold ψ
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_smul_left,inner_smul_right,mul_assoc,historyKernel,reflection_moment]
  have r : ⟪ψ,ψ⟫_ℂ = ((‖ψ‖^2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_pow]; exact inner_self_eq_norm_sq_to_K _
  rw [e,r,Complex.ofReal_re,Complex.ofReal_im]
  exact ⟨sq_nonneg _,rfl⟩

theorem marked_polynomials (w : Spectrum ι) (Z g : ℝ) {η : ℝ} (h : 8*η < 49) :
    Transfer.Positive (Transfer.decorated 21 (Transfer.markWeight g η) (historyKernel w Z)) :=
  (Transfer.marked_criterion g h _).mpr (history_positive w Z)

end Entropic.Foundations.Bose
