import Entropic.SlabWitness
import Mathlib.Analysis.InnerProductSpace.TensorProduct

/-! Derive the multiplier from a literal tensor product and trace.
No geometry measurement, Born collapse or external random choice is made. -/
noncomputable section
namespace Entropic.SlabDilation
open GraphRecord SlabChoice SlabLoss SlabDetector SlabWitness SlabBounds
open Finset TensorProduct FiniteModel
open scoped InnerProductSpace
variable {E F I J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [Fintype I] [Fintype J]

def ket (u : I → E) (x : I → F) (a : I → ℝ) : E ⊗[ℂ] F :=
  ∑ i, (a i : ℂ) • (u i ⊗ₜ[ℂ] x i)

theorem expansion (p : I → E) (q : J → E) (a : I → ℝ) (b : J → ℝ) :
    ⟪∑ j, (b j : ℂ) • q j, ∑ i, (a i : ℂ) • p i⟫_ℂ =
    ∑ i, (a i : ℂ) * ∑ j, (b j : ℂ) * ⟪q j,p i⟫_ℂ := by
  simp only [inner_sum,inner_smul_right,sum_inner,inner_smul_left,Complex.conj_ofReal]

theorem gram (u : I → E) (x : I → F) (a : I → ℝ)
    (v : J → E) (y : J → F) (b : J → ℝ) :
    ⟪ket v y b,ket u x a⟫_ℂ = overlap u v x y a b := by
  have h := expansion (fun i => u i ⊗ₜ[ℂ] x i) (fun j => v j ⊗ₜ[ℂ] y j) a b
  simp only [TensorProduct.inner_tmul] at h
  exact h

theorem norm_one (z : E) (h : ⟪z,z⟫_ℂ = 1) : ‖z‖ = 1 := by
  rw [inner_self_eq_norm_sq_to_K] at h
  have hh := congrArg Complex.re h
  norm_cast at hh
  change ‖z‖ ^ 2 = 1 at hh
  nlinarith [norm_nonneg z]

theorem unit {u : I → E} {x : I → F} (hu : Orthonormal ℂ u)
    (hx : Orthonormal ℂ x) {a : I → ℝ} (ha : ∑ i, a i ^ 2 = 1) :
    ‖ket u x a‖ = 1 := by
  classical
  have e (i : I) :
      ∑ j, (a j : ℂ) * (⟪u j,u i⟫_ℂ * ⟪x j,x i⟫_ℂ) = a i := by
    rw [sum_eq_single i]
    · simp [inner_self_eq_norm_sq_to_K,hu.1 i,hx.1 i]
    · intro j _ hji
      simp [hu.2 hji]
    · simp
  have h : ⟪ket u x a,ket u x a⟫_ℂ = 1 := by
    rw [gram,overlap]
    simp_rw [e,← sq,← Complex.ofReal_pow]
    rw [← Complex.ofReal_sum,ha,Complex.ofReal_one]
  exact norm_one _ h

/-- The 00 and 11 diagonal entries are unchanged. The 01 entry is
multiplied by the inner product of the two controlled preparation states.
By linearity this calculation on matrix units includes mixed input. -/
theorem trace {l r : E} (hl : ‖l‖ = 1) (hr : ‖r‖ = 1) (p q c : ℂ) :
    p * ⟪l,l⟫_ℂ = p ∧ q * ⟪r,r⟫_ℂ = q ∧
    ⟪r,c • l⟫_ℂ = ⟪r,l⟫_ℂ * c := by
  simp [inner_self_eq_norm_sq_to_K,hl,hr,inner_smul_right,mul_comm]

theorem calibrated {u : I → E} {x : I → F} {v : J → E} {y : J → F}
    (hu : Orthonormal ℂ u) (hx : Orthonormal ℂ x)
    (hv : Orthonormal ℂ v) (hy : Orthonormal ℂ y)
    {a : I → ℝ} {b : J → ℝ} (ha : ∑ i, a i ^ 2 = 1) (hb : ∑ j, b j ^ 2 = 1)
    {γ : ℂ} (hg : γ = overlap u v x y a b) (p q c : ℂ) :
    let l := ket u x a
    let r := ket v y b
    p * ⟪l,l⟫_ℂ = p ∧ q * ⟪r,r⟫_ℂ = q ∧ ⟪r,c • l⟫_ℂ = γ * c := by
  have ht := trace (unit hu hx ha) (unit hv hy hb) p q c
  have he := (gram u x a v y b).trans hg.symm
  rw [he] at ht
  exact ht

variable {η a b : ℝ}

theorem active_trace (R : Active η E F) (p q c : ℂ) :
    let l := ket R.small R.left (amp η 5)
    let r := ket R.large R.right (amp η 8)
    p * ⟪l,l⟫_ℂ = p ∧ q * ⟪r,r⟫_ℂ = q ∧ ⟪r,c • l⟫_ℂ = mark R * c := by
  have hs (n : ℕ) : ∑ i, amp η n i ^ 2 = 1 := by
    simp_rw [weights]
    exact normalized η n
  exact calibrated R.hs R.hx R.hl R.hy (hs 5) (hs 8) R.calibration p q c

/-- Even a single unobserved renewal separates the two predictions.
No further assumptions on later overlaps enter the second population. -/
theorem test (h : ClosureStationary η) (hb : Box a b) (R : Active η E F)
    (g : ℕ → ℂ) (hg : g 0 = mark R) :
    prob₀ (run (flyU a b) (flyV a b) (fun _ => 1) source 2) < 0.84 ∧
    0.86 < prob₀ (run (flyU a b) (flyV a b) g source 2) :=
  ⟨coherent_second hb, recorded_second hb g (by rw [hg]; exact (visibility h R).le)⟩

end Entropic.SlabDilation
