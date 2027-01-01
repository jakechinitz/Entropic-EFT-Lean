import Entropic.Foundations.Dynamics
import Mathlib.LinearAlgebra.Isomorphisms

/-! Reflection reconstruction for the free occupation kernel. The positive
time tests here are finite superpositions of occupation insertions at
strictly positive times. The inner product is computed by reflection.
No semiclassical assumption on occupation number is made. -/
noncomputable section
namespace Entropic.Foundations.Bose
open scoped InnerProductSpace ComplexConjugate
open Finsupp

abbrev Sample (ι : Type) := {s : ℝ // 0 < s} × Occ ι
abbrev Tests (ι : Type) := Sample ι →₀ ℂ
variable {ι : Type} [DecidableEq ι]

def decay (w : Spectrum ι) (a : Sample ι) :=
  Real.exp (-energy w.freq a.2 * a.1.val)

def reflectedKernel (w : Spectrum ι) (a b : Sample ι) : ℂ :=
  if a.2 = b.2 then (Real.exp (-energy w.freq a.2 * (a.1.val + b.1.val)) : ℂ) else 0

def reconstruct (w : Spectrum ι) : Tests ι →ₗ[ℂ] Core ι :=
  Finsupp.lift _ ℂ _ fun a => (decay w a : ℂ) • ket a.2

def reflectedForm (w : Spectrum ι) (u v : Tests ι) : ℂ :=
  ∑ a ∈ u.support, ∑ b ∈ v.support, conj (u a) * v b * reflectedKernel w a b

theorem kernel_factor (w : Spectrum ι) (a b : Sample ι) :
    ⟪embed ((decay w a : ℂ) • ket a.2),embed ((decay w b : ℂ) • ket b.2)⟫_ℂ =
      reflectedKernel w a b := by
  rw [map_smul,map_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal,orthogonal]
  by_cases e : a.2 = b.2
  · simp [reflectedKernel,decay,e,mul_add,Real.exp_add]
  simp [reflectedKernel,e]

theorem reflection_identity (w : Spectrum ι) (u v : Tests ι) :
    reflectedForm w u v = ⟪embed (reconstruct w u),embed (reconstruct w v)⟫_ℂ := by
  simp only [reconstruct,Finsupp.lift_apply,Finsupp.sum,map_sum,inner_sum,sum_inner]
  rw [reflectedForm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul,inner_smul_left,map_smul embed (v j),inner_smul_right,kernel_factor,mul_assoc]

theorem os_positive (w : Spectrum ι) (u : Tests ι) :
    0 ≤ (reflectedForm w u u).re ∧ (reflectedForm w u u).im = 0 := by
  rw [reflection_identity]
  have e : ⟪embed (reconstruct w u),embed (reconstruct w u)⟫_ℂ =
      ((‖embed (reconstruct w u)‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_pow]; exact inner_self_eq_norm_sq_to_K _
  rw [e,Complex.ofReal_re,Complex.ofReal_im]
  exact ⟨sq_nonneg _,rfl⟩

theorem os_null (w : Spectrum ι) (u : Tests ι) :
    reflectedForm w u u = 0 ↔ u ∈ LinearMap.ker (reconstruct w) := by
  rw [reflection_identity,inner_self_eq_zero,LinearMap.mem_ker]
  exact ⟨fun h => faithful (h.trans (map_zero _).symm),fun h => by rw [h,map_zero]⟩

omit [DecidableEq ι] in
theorem os_onto (w : Spectrum ι) : Function.Surjective (reconstruct w) := by
  intro ψ
  induction ψ using Finsupp.induction_linear with
  | zero => exact ⟨0,map_zero _⟩
  | add a b ha hb =>
    obtain ⟨u,rfl⟩ := ha
    obtain ⟨v,rfl⟩ := hb
    exact ⟨u+v,map_add _ _ _⟩
  | single n z =>
    let a : Sample ι := (⟨1,zero_lt_one⟩,n)
    have ne : (decay w a : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
    refine ⟨Finsupp.single a (z / decay w a),?_⟩
    rw [reconstruct,Finsupp.lift_apply,Finsupp.sum_single_index (by simp),
      smul_smul,div_mul_cancel₀ _ ne]
    simp [a,ket]

def osEquiv (w : Spectrum ι) :
    (Tests ι ⧸ LinearMap.ker (reconstruct w)) ≃ₗ[ℂ] Core ι :=
  LinearMap.quotKerEquivOfSurjective (reconstruct w) (os_onto w)

theorem os_dense (w : Spectrum ι) : DenseRange (fun u => embed (reconstruct w u)) := by
  have e : Set.range (fun u => embed (reconstruct w u)) = Set.range (embed (ι := ι)) :=
    by
      ext ψ
      constructor
      · rintro ⟨u,rfl⟩; exact ⟨reconstruct w u,rfl⟩
      · rintro ⟨a,rfl⟩
        obtain ⟨u,rfl⟩ := os_onto w a
        exact ⟨u,rfl⟩
  intro ψ
  rw [e]
  exact complete_domain ψ

end Entropic.Foundations.Bose
