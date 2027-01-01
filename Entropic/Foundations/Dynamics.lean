import Entropic.Foundations.Occupation
import Entropic.Propagation.Time

/-! Positive-energy second quantization on an arbitrary discrete mode set.
Real-time evolution is an isometry on the entire completion. -/
noncomputable section
namespace Entropic.Foundations.Bose
open Entropic.Propagation
open scoped InnerProductSpace ComplexConjugate
variable {ι : Type}

def energy (ω : ι → ℝ) (n : Occ ι) := n.sum fun i k => (k : ℝ) * ω i

theorem energy_nonneg {ω : ι → ℝ} (h : ∀ i, 0 < ω i) (n : Occ ι) : 0 ≤ energy ω n :=
  Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (h i).le

theorem energy_step (ω : ι → ℝ) (i : ι) : energy ω (step i) = ω i := by
  simp [energy,step]

theorem energy_add (ω : ι → ℝ) (m n : Occ ι) : energy ω (m+n) = energy ω m + energy ω n := by
  exact Finsupp.sum_add_index' (by simp) (by intros; simp [add_mul])

def ham (ω : ι → ℝ) : Core ι →ₗ[ℂ] Core ι :=
  Finsupp.lift _ ℂ _ fun n => (energy ω n : ℂ) • ket n

theorem ham_ket (ω : ι → ℝ) (n : Occ ι) :
    ham ω (ket n) = (energy ω n : ℂ) • ket n := by
  simp [ham,ket,Finsupp.lift_apply]

theorem one_particle [DecidableEq ι] (ω : ι → ℝ) (i : ι) :
    ham ω (create i (vacuum ι)) = (ω i : ℂ) • create i (vacuum ι) := by
  rw [vacuum_create,ham_ket,energy_step]

def phase (ω : ι → ℝ) (t : ℝ) (n : Occ ι) := evolution (energy ω n) (Complex.I * t)

theorem phase_norm (ω : ι → ℝ) (t : ℝ) (n : Occ ι) : ‖phase ω t n‖ = 1 :=
  unitary_time _ _

def unitary (ω : ι → ℝ) (t : ℝ) : Space ι →ₗᵢ[ℂ] Space ι where
  toFun x := ⟨fun n => phase ω t n * x n, (lp.memℓp x).mono' fun n => by
    simp [phase_norm]⟩
  map_add' x y := by
    apply lp.ext
    funext n
    change phase ω t n * (x n + y n) = _
    exact mul_add _ _ _
  map_smul' c x := by
    apply lp.ext
    funext n
    change phase ω t n * (c * x n) = c * (phase ω t n * x n)
    ring
  norm_map' x := by
    apply le_antisymm
    · apply lp.norm_mono (by norm_num : (2:ENNReal) ≠ 0)
      intro n
      change ‖phase ω t n * x n‖ ≤ ‖x n‖
      simp [phase_norm]
    · apply lp.norm_mono (by norm_num : (2:ENNReal) ≠ 0)
      intro n
      change ‖x n‖ ≤ ‖phase ω t n * x n‖
      simp [phase_norm]

theorem unitary_add (ω : ι → ℝ) (t s : ℝ) (ψ : Space ι) :
    unitary ω (t+s) ψ = unitary ω t (unitary ω s ψ) := by
  apply lp.ext
  funext n
  change phase ω (t+s) n * ψ n = phase ω t n * (phase ω s n * ψ n)
  rw [phase,phase,phase,Complex.ofReal_add,mul_add,evolution_add,mul_assoc]

theorem unitary_zero (ω : ι → ℝ) (ψ : Space ι) : unitary ω 0 ψ = ψ := by
  apply lp.ext
  funext n
  change phase ω 0 n * ψ n = ψ n
  simp [phase,evolution]

theorem unitary_onto (ω : ι → ℝ) (t : ℝ) : Function.Surjective (unitary ω t) := by
  intro ψ
  exact ⟨unitary ω (-t) ψ,by rw [← unitary_add,add_neg_cancel,unitary_zero]⟩

/-- Bounded Euclidean transfer. Positivity follows by factoring it into
two identical half-time transfers. -/
structure Spectrum (ι : Type) where
  freq : ι → ℝ
  pos : ∀ i, 0 < freq i

def heat (w : Spectrum ι) (t : ℝ) (ht : 0 ≤ t) (ψ : Space ι) : Space ι :=
  ⟨fun n => (Real.exp (-energy w.freq n * t) : ℂ) * ψ n, (lp.memℓp ψ).mono' fun n => by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (energy_nonneg w.pos n)) ht))⟩

theorem heat_add (w : Spectrum ι) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (ψ : Space ι) :
    heat w (s+t) (add_nonneg hs ht) ψ = heat w s hs (heat w t ht ψ) := by
  apply lp.ext
  funext n
  change (Real.exp (-energy w.freq n * (s+t)) : ℂ) * ψ n =
    (Real.exp (-energy w.freq n * s) : ℂ) * ((Real.exp (-energy w.freq n * t) : ℂ) * ψ n)
  rw [mul_add,Real.exp_add,Complex.ofReal_mul,mul_assoc]

theorem heat_symm (w : Spectrum ι) {t : ℝ} (ht : 0 ≤ t) (ψ φ : Space ι) :
    ⟪heat w t ht ψ,φ⟫_ℂ = ⟪ψ,heat w t ht φ⟫_ℂ := by
  rw [lp.inner_eq_tsum,lp.inner_eq_tsum]
  refine tsum_congr fun n => ?_
  change ⟪(Real.exp (-energy w.freq n * t) : ℂ) • ψ n,φ n⟫_ℂ =
    ⟪ψ n,(Real.exp (-energy w.freq n * t) : ℂ) • φ n⟫_ℂ
  rw [inner_smul_left,inner_smul_right,Complex.conj_ofReal]

theorem heat_positive (w : Spectrum ι) {t : ℝ} (ht : 0 ≤ t) (ψ : Space ι) :
    ⟪ψ,heat w t ht ψ⟫_ℂ = (‖heat w (t/2) (by positivity) ψ‖ : ℂ)^2 := by
  have r := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (heat w (t/2) (by positivity) ψ)
  rw [heat_symm,← heat_add] at r
  simpa only [add_halves] using! r

end Entropic.Foundations.Bose
