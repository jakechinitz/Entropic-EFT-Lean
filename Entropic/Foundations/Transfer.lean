import Entropic.Foundations.Decoration
import Entropic.Foundations.Vacuum

/-! Reflection on arbitrary free Fock states with arbitrary marked
amplitudes. The factorized boundary metric is the ordinary inner product
on marks. This does not assume a sign for unknown mixed-history entries. -/
noncomputable section
namespace Entropic.Foundations.Transfer
open Bose
open scoped InnerProductSpace ComplexConjugate

abbrev History (ι : Type) := {s : ℝ // 0 ≤ s} × Space ι
variable {ι : Type}

def kernel (w : Spectrum ι) (x y : History ι) :=
  ⟪x.2,heat w (x.1.val + y.1.val) (add_nonneg x.1.property y.1.property) y.2⟫_ℂ

theorem reflected_positive (w : Spectrum ι) : Positive (kernel w) := by
  intro n x z
  let v : Fin n → Space ι := fun i => heat w (x i).1.val (x i).1.property (x i).2
  let ψ := ∑ i, z i • v i
  have eq : form (kernel w) x z = ⟪ψ,ψ⟫_ℂ := by
    unfold ψ
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_smul_left,inner_smul_right,mul_assoc]
    unfold kernel v
    rw [heat_symm,heat_add]
  have r : ⟪ψ,ψ⟫_ℂ = ((‖ψ‖^2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_pow]; exact inner_self_eq_norm_sq_to_K _
  rw [eq,r,Complex.ofReal_re,Complex.ofReal_im]
  exact ⟨sq_nonneg _,rfl⟩

theorem all_marked_histories (w : Spectrum ι) (g : ℝ) {η : ℝ} (h : 8*η < 49) :
    Positive (decorated 21 (markWeight g η) (kernel w)) :=
  (marked_criterion g h _).mpr (reflected_positive w)

theorem traced_histories (w : Spectrum ι) (g : ℝ) {η : ℝ} (h : 8*η < 49) :
    Positive (fun a b => (markWeight g η : ℂ) * kernel w a b) :=
  (traced_iff (mark_positive g h) _).mpr (reflected_positive w)

theorem graviton_lift {K : Type} (P : Momenta K) (g : ℝ) {η : ℝ} (h : 8*η < 49) :
    Positive (decorated 21 (markWeight g η) (kernel (gravitons P))) :=
  all_marked_histories (gravitons P) g h

end Entropic.Foundations.Transfer
