import Entropic.Foundations.Bosons

noncomputable section
namespace Entropic.Foundations.Bose
open scoped InnerProductSpace ComplexConjugate
open Finsupp

variable {ι : Type} [DecidableEq ι]

def embed : Core ι →ₗ[ℂ] Space ι :=
  Finsupp.lift _ ℂ _ fun n => lp.single 2 n 1

theorem embed_ket (n : Occ ι) : embed (ket n) = lp.single 2 n 1 := by
  simp [embed,ket,Finsupp.lift_apply]

theorem embed_apply (ψ : Core ι) (n : Occ ι) : (embed ψ : Space ι) n = ψ n := by
  induction ψ using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha,hb]
  | single m c =>
    simp [embed,Finsupp.lift_apply,lp.single_apply,Pi.single_apply,Finsupp.single_apply]
    by_cases e : n = m
    · simp [e]
    simp [e,Ne.symm e]

theorem faithful : Function.Injective (embed (ι := ι)) := by
  intro a b h
  ext n
  rw [← embed_apply,← embed_apply,h]

theorem complete_domain : DenseRange (embed (ι := ι)) := by
  intro ψ
  apply mem_closure_of_tendsto (lp.hasSum_single (by norm_num : (2 : ENNReal) ≠ ⊤) ψ)
  filter_upwards with s
  refine ⟨∑ n ∈ s, ψ n • ket n,?_⟩
  rw [map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_smul,embed_ket]
  change _ = lp.single (E := fun _ : Occ ι => ℂ) 2 n (ψ n)
  simpa using (map_smul (lp.singleContinuousLinearMap ℂ (fun _ : Occ ι => ℂ) 2 n) (ψ n) 1).symm

theorem orthogonal (m n : Occ ι) :
    ⟪embed (ket m),embed (ket n)⟫_ℂ = if m = n then 1 else 0 := by
  rw [embed_ket,lp.inner_single_left,embed_apply]
  simp [ket,Finsupp.single_apply,eq_comm]

theorem adjoint_kets (i : ι) (m n : Occ ι) :
    ⟪embed (create i (ket m)),embed (ket n)⟫_ℂ =
    ⟪embed (ket m),embed (lower i (ket n))⟫_ℂ := by
  rw [create_ket,lower_ket,map_smul,map_smul,inner_smul_left,inner_smul_right,
    orthogonal,orthogonal,Complex.conj_ofReal]
  by_cases z : n i = 0
  · have ne : m + step i ≠ n := by
      intro e
      have a := congrArg (fun r : Occ ι => r i) e
      simp [step,z] at a
    simp [ne,z]
  have le : step i ≤ n := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr z)
  have iff : m + step i = n ↔ m = n - step i := by
    constructor
    · intro e; rw [← e,add_tsub_cancel_right]
    · intro e; rw [e,tsub_add_cancel_of_le le]
  simp only [← iff]
  split
  · rename_i h
    rw [← h]; simp [step]
  · simp

theorem adjoint (i : ι) (ψ φ : Core ι) :
    ⟪embed (create i ψ),embed φ⟫_ℂ = ⟪embed ψ,embed (lower i φ)⟫_ℂ := by
  induction ψ using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add,inner_add_left,ha,hb]
  | single m c =>
    induction φ using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add,inner_add_right,ha,hb]
    | single n d =>
      rw [show Finsupp.single m c = c • ket m by simp [ket],
          show Finsupp.single n d = d • ket n by simp [ket]]
      simp only [map_smul,inner_smul_left,inner_smul_right,adjoint_kets]

end Entropic.Foundations.Bose
