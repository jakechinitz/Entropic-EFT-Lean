import Mathlib.Probability.Kernel.IonescuTulcea.Traj

/-!
# History laws on an unrolled layered web

Kernels may depend on the whole available history. A normalized measurable
step at every finite history is an input, including at the cutoff.
-/
noncomputable section
namespace Entropic.WebHistory
open MeasureTheory ProbabilityTheory ProbabilityTheory.Kernel Finset Preorder
open scoped ProbabilityTheory

variable {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
variable (K : (n : ℕ) → Kernel (Π i : Iic n, X i) (X (n+1))) [∀ n, IsMarkovKernel (K n)]

/-- From any prefix, the normalized continuation law on infinite histories
is unique given its finite restrictions. Mathlib's Ionescu-Tulcea theorem. -/
theorem continuation (a : ℕ) :
    ∃! η : Kernel (Π i : Iic a, X i) (Π n, X n),
      IsMarkovKernel η ∧ ∀ b ≥ a, η.map (frestrictLe b) = partialTraj K a b := by
  refine ⟨traj K a, ⟨inferInstance, fun b _ => traj_map_frestrictLe (κ := K) a b⟩, ?_⟩
  exact fun η h => eq_traj' K a η h.2

/-- A random initial layer induces a probability law with the specified
joint prefix and next-coordinate distributions. -/
theorem initial_law (μ : Measure (X 0)) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (trajMeasure μ K) ∧
    ∀ a : ℕ, (trajMeasure μ K).map (frestrictLe a) ⊗ₘ K a =
      (trajMeasure μ K).map (fun x => (frestrictLe a x, x (a+1))) := by
  refine ⟨inferInstance, fun _ => ?_⟩
  exact map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure

/-- Two different choices of the post-cutoff step can be distinguished
already by the first new coordinate of the conditional path kernel. -/
theorem different_step (L : (n : ℕ) → Kernel (Π i : Iic n, X i) (X (n+1)))
    [∀ n, IsMarkovKernel (L n)] {a : ℕ} (h : K a ≠ L a) :
    traj K a ≠ traj L a := by
  intro he
  apply h
  rw [← map_traj_succ_self (κ := K) (a := a), ← map_traj_succ_self (κ := L) (a := a),he]


/-- For an arbitrary law of the initial prefix, the mixture over all
normalized continuations matching the finite laws is unique. -/
theorem mixture (a : ℕ) (μ : Measure (Π i : Iic a, X i)) [IsProbabilityMeasure μ] :
    ∃! ν : Measure (Π n, X n), IsProbabilityMeasure ν ∧
      ∃ η : Kernel (Π i : Iic a, X i) (Π n, X n),
        (∀ b ≥ a, η.map (frestrictLe b) = partialTraj K a b) ∧ ν = η ∘ₘ μ := by
  refine ⟨traj K a ∘ₘ μ, ⟨inferInstance, traj K a,
    fun b _ => traj_map_frestrictLe (κ := K) a b, rfl⟩, ?_⟩
  rintro ν ⟨_,η,hη,rfl⟩
  rw [eq_traj' K a η hη]

end Entropic.WebHistory
