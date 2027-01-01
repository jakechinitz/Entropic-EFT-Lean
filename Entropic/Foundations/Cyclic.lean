import Entropic.Foundations.Polynomials

/-! Strictly separated from the reflection plane, field polynomials at
one fixed time already generate a dense subspace. This identifies the
polynomial reflection quotient with the finite-particle domain. -/
noncomputable section
namespace Entropic.Foundations.Bose
open scoped InnerProductSpace ComplexConjugate
open Propagation
variable {ι : Type} [DecidableEq ι]

abbrev Words (ι : Type) := List ι →₀ ℂ
def slice (xs : List ι) := xs.map fun i => (i,(-1:ℝ))

def generate (w : Spectrum ι) (Z : ℝ) : Words ι →ₗ[ℂ] Core ι :=
  Finsupp.lift _ ℂ _ fun xs => run w Z (slice xs)

theorem invariant (w : Spectrum ι) (Z : ℝ) (i : ι) (ψ : Core ι)
    (h : ψ ∈ LinearMap.range (generate w Z)) :
    insertOp w Z (i,-1) ψ ∈ LinearMap.range (generate w Z) := by
  obtain ⟨xs,rfl⟩ := h
  induction xs using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add,map_add]; exact Submodule.add_mem _ ha hb
  | single xs z =>
    refine ⟨Finsupp.single (i::xs) z,?_⟩
    simp [generate,Finsupp.lift_apply,slice,run]

def degree (n : Occ ι) := n.sum fun _ k => k

omit [DecidableEq ι] in
theorem drop (n : Occ ι) (i : ι) (h : 0 < n i) :
    degree (n-step i) + 1 = degree n := by
  have le : step i ≤ n := Finsupp.single_le_iff.mpr h
  have add (x y : Occ ι) : degree (x+y) = degree x + degree y :=
    Finsupp.sum_add_index' (by simp) (by simp)
  have t : degree (step i) = 1 := by simp [degree,step]
  simpa only [tsub_add_cancel_of_le le,t] using (add (n-step i) (step i)).symm

theorem cyclic (w : Spectrum ι) {Z : ℝ} (hz : 0 < Z) :
    Function.Surjective (generate w Z) := by
  let S := LinearMap.range (generate w Z)
  have zero : ket (0 : Occ ι) ∈ S := by
    refine ⟨Finsupp.single [] 1,?_⟩
    simp [generate,Finsupp.lift_apply,slice,run,vacuum]
  have all (k : ℕ) : ∀ n : Occ ι, degree n < k → ket n ∈ S := by
    induction k with
    | zero => intro n hn; omega
    | succ k ih =>
      intro n hn
      by_cases e : ∀ i, n i = 0
      · have z : n = 0 := by ext i; exact e i
        rw [z]; exact zero
      obtain ⟨i,hi⟩ := not_forall.mp e
      have le : step i ≤ n := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi)
      let m := n - step i
      have md : degree m < k := by
        have d : degree m + 1 = degree n := drop n i (Nat.pos_of_ne_zero hi)
        omega
      have a := invariant w Z i _ (ih m md)
      have b : lower i (ket m) ∈ S := by
        rw [lower_ket]
        by_cases s : m i = 0
        · simp [s]
        have d := drop m i (Nat.pos_of_ne_zero s)
        exact S.smul_mem _ (ih _ (by omega))
      have c : (up w Z (i,-1) * (Real.sqrt ((m i:ℝ)+1) : ℂ)) • ket n ∈ S := by
        simp only [insertOp,LinearMap.add_apply,LinearMap.smul_apply,create_ket,
          show m + step i = n from tsub_add_cancel_of_le le] at a
        rw [← smul_smul]
        exact (S.add_mem_iff_right (S.smul_mem (down w Z (i,-1)) b)).mp a
      have nz : up w Z (i,-1) * (Real.sqrt ((m i:ℝ)+1) : ℂ) ≠ 0 := by
        have p := weight_positive (w.pos i) hz
        apply mul_ne_zero
        · exact Complex.ofReal_ne_zero.mpr (mul_pos (Real.sqrt_pos.mpr p) (Real.exp_pos _)).ne'
        · exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity : 0 < (m i:ℝ)+1)).ne'
      simpa only [inv_smul_smul₀ nz] using S.smul_mem (up w Z (i,-1) * (Real.sqrt ((m i:ℝ)+1) : ℂ))⁻¹ c
  intro ψ
  change ψ ∈ S
  induction ψ using Finsupp.induction_linear with
  | zero => exact S.zero_mem
  | add a b ha hb => exact S.add_mem ha hb
  | single n c =>
    rw [show Finsupp.single n c = c • ket n by simp [ket]]
    exact S.smul_mem _ (all (degree n + 1) n (by omega))

def reflectedWords (w : Spectrum ι) (Z : ℝ) (u v : Words ι) :=
  ∑ a ∈ u.support, ∑ b ∈ v.support, conj (u a) * v b * historyKernel w Z (slice a) (slice b)

theorem polynomial_inner (w : Spectrum ι) (Z : ℝ) (u v : Words ι) :
    reflectedWords w Z u v = ⟪embed (generate w Z u),embed (generate w Z v)⟫_ℂ := by
  simp only [generate,Finsupp.lift_apply,Finsupp.sum,map_sum,inner_sum,sum_inner]
  rw [reflectedWords]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul,inner_smul_left,map_smul,inner_smul_right,historyKernel,reflection_moment,mul_assoc]

theorem polynomial_null (w : Spectrum ι) (Z : ℝ) (u : Words ι) :
    reflectedWords w Z u u = 0 ↔ u ∈ LinearMap.ker (generate w Z) := by
  rw [polynomial_inner,inner_self_eq_zero,LinearMap.mem_ker]
  exact ⟨fun h => faithful (h.trans (map_zero _).symm),fun h => by rw [h,map_zero]⟩

def polynomial_quotient (w : Spectrum ι) {Z : ℝ} (hz : 0 < Z) :
    (Words ι ⧸ LinearMap.ker (generate w Z)) ≃ₗ[ℂ] Core ι :=
  LinearMap.quotKerEquivOfSurjective (generate w Z) (cyclic w hz)

end Entropic.Foundations.Bose
