import Entropic.TipReadout
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! A pure channel has no correlated record. The equality of channels
is tested on matrix units, without assuming a tensor factorization. -/
noncomputable section
namespace Entropic.QuietRenewal
open scoped InnerProductSpace
variable {E I J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- An array of environment amplitudes with rank-one Gram data must
be the same scalar array times one fixed unit vector. -/
theorem gram_factor {T : Type*} (z : T → E) (u : T → ℂ)
    (h : ∀ i j, ⟪z i,z j⟫_ℂ = star (u i) * u j)
    (a : T) (ha : u a ≠ 0) :
    ∃ e : E, ‖e‖ = 1 ∧ ∀ i, z i = u i • e := by
  let e := (u a)⁻¹ • z a
  have he (i : T) : ⟪z i,e⟫_ℂ = star (u i) := by
    rw [show e = (u a)⁻¹ • z a from rfl, inner_smul_right,h]
    field_simp
  have h₁ : ⟪e,e⟫_ℂ = 1 := by
    change ⟪(u a)⁻¹ • z a,e⟫_ℂ = 1
    rw [inner_smul_left,he]
    simp [ha]
  refine ⟨e, ?_, ?_⟩
  · have hre := congrArg Complex.re h₁
    rw [inner_self_eq_norm_sq_to_K] at hre
    norm_cast at hre
    change ‖e‖ ^ 2 = 1 at hre
    nlinarith [norm_nonneg e]
  · intro i
    have hei : ⟪e,z i⟫_ℂ = u i := by
      rw [← inner_conj_symm,he]
      simp
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    rw [inner_sub_left,inner_sub_right,inner_smul_right,h,he,
      inner_smul_left,inner_sub_right,inner_smul_right,h₁,hei]
    simp [mul_comm]

/-- Z j i is the vector of all exported amplitudes for transition i→j.
Tracing the environment on every |i⟩⟨k| gives exactly U|i⟩⟨k|U†.
The conclusion holds even when the record is the entire transcript. -/
theorem unitary_export (Z : J → I → E) (U : J → I → ℂ)
    (channel : ∀ i k j l, ⟪Z l k,Z j i⟫_ℂ = star (U l k) * U j i)
    (nonzero : ∃ j i, U j i ≠ 0) :
    ∃ e : E, ‖e‖ = 1 ∧ ∀ j i, Z j i = U j i • e := by
  obtain ⟨j,i,hji⟩ := nonzero
  obtain ⟨e,h₁,he⟩ := gram_factor (fun p : J × I => Z p.1 p.2)
    (fun p => U p.1 p.2) (fun p q => channel q.2 p.2 q.1 p.1) (j,i) hji
  exact ⟨e,h₁,fun l k => he (l,k)⟩

/-- The same exported state for every superposition, including relative phases. -/
theorem superposition [Fintype I] (Z : J → I → E) (U : J → I → ℂ)
    (channel : ∀ i k j l, ⟪Z l k,Z j i⟫_ℂ = star (U l k) * U j i)
    (nonzero : ∃ j i, U j i ≠ 0) :
    ∃ e : E, ‖e‖ = 1 ∧ ∀ (ψ : I → ℂ) j,
      ∑ i, ψ i • Z j i = (∑ i, U j i * ψ i) • e := by
  obtain ⟨e,h₁,he⟩ := unitary_export Z U channel nonzero
  refine ⟨e,h₁,fun ψ j => ?_⟩
  rw [Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [he,smul_smul,mul_comm]

/-- A readable path bit costs coherence in the path-preserving model.
The two sectors correspond to a yes/no test of the entire export. -/
theorem visibility_budget {x u y v : E} {p : ℝ}
    (hx : ‖x‖^2 + ‖u‖^2 = 1) (hy : ‖y‖^2 + ‖v‖^2 = 1)
    (success : p = (‖x‖^2 + ‖v‖^2)/2) :
    (2*p-1)^2 + ‖⟪x,y⟫_ℂ + ⟪u,v⟫_ℂ‖^2 ≤ 1 := by
  rw [show 2*p-1 = ‖x‖^2-‖y‖^2 by linarith]
  exact TipReadout.binary_bound hx hy

end Entropic.QuietRenewal
