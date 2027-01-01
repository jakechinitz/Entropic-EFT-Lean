import Entropic.BlockDecoder

/-! What survives if a detector sees scalar readings alone? -/
noncomputable section
namespace Entropic.ScalarRecord
open RenewalAlphabet Finset FiniteModel RenewalRetry StationaryFactor BlockDecoder RenewalRate
variable {η : ℝ} {n m d : ℕ}

/-- Arbitrary reweighting by the total scalar leaves all accepted symbols
equiprobable. Includes conditioning on a band or a deterministic cut. -/
theorem reweight (h : ClosureStationary η)
    {f : Source n → Option (Fin m)} (hf : Balanced energy (base η) f)
    (w : ℕ → ℝ) (a b : Fin m) :
    (∑ z ∈ univ.filter (fun z => f z = some a), w (energy z)) =
    (∑ z ∈ univ.filter (fun z => f z = some b), w (energy z)) := by
  rw [decompose, decompose]
  apply sum_congr rfl
  intro j _
  have he := equal_hits h hf (122*n+2*j) a b
  simp only [hits,shell,mem_filter,mem_univ,true_and] at he ⊢
  rw [he]

/-- Even a skip flag cannot help a detector of the total scalar alone. -/
theorem total_blind {Ω : Type} [Fintype Ω] (h : ClosureStationary η)
    (hm : 1 < m) (k : Ω → ℕ) (g : ℕ → Option (Fin m))
    (hf : Balanced k (base η) (g ∘ k)) (z : Ω) : g (k z) = none := by
  cases hz : g (k z) with
  | none => rfl
  | some a =>
    letI : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr hm
    obtain ⟨b,hb⟩ := exists_ne a
    have e := equal_hits h hf (k z) a b
    unfold hits at e
    have ha : 0 < ((univ.filter (fun u => k u = k z)).filter
        (fun u => (g ∘ k) u = some a)).card := card_pos.mpr ⟨z, by simp [hz]⟩
    rw [e] at ha
    obtain ⟨u,hu⟩ := card_pos.mp ha
    simp only [mem_filter,Function.comp_apply] at hu
    have he := hu.2
    rw [hu.1.2,hz] at he
    exact (hb (Option.some.inj he.symm)).elim

/-- A full ordered trajectory of unordered labels, including the scalar
time series, cannot supply even one guaranteed fair bit. -/
theorem tag_blind {A : Type} [Fintype A] [DecidableEq A]
    (h : ClosureStationary η) (hd : 0 < d)
    (g : (Fin n → Fin 35) → A)
    (hf : Fair (fun z : Block n d => cost z.1) (base η) (fun z => g z.1)) :
    Fintype.card A = 1 := by
  let u : Fin n → Fin 35 := fun _ => 34
  have e := (shell_iff (ExactRenewal.stationary_trans h) _ _).mp hf (g u) (n*170)
  have hs : ((univ.filter (fun z : Block n d => g z.1 = g u)).filter
      (fun z => cost z.1 = n*170)) = univ.filter (fun z => cost z.1 = n*170) := by
    ext z
    simp only [mem_filter,mem_univ,true_and,top_iff]
    exact and_iff_right_of_imp fun hz => congrArg g hz
  rw [hs,top_count] at e
  exact Nat.eq_of_mul_eq_mul_right (pow_pos hd n) (by simpa using e)

end Entropic.ScalarRecord
