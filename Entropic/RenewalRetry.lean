import Entropic.ExactRenewal
import Entropic.ClosureRoot

/-! One skip symbol permits substantially more exactly fair output on
the accepted records. The lower bound holds even if rejection may
depend on the entire record. -/
noncomputable section
namespace Entropic.RenewalRetry
open Finset Polynomial RenewalAlphabet RenewalOdds StationaryFactor FiniteModel

/-- The sharp fixed-length result applies at a unique actual parameter. -/
theorem calibrated :
    ∃! η : ℝ, ClosureStationary η ∧ Transcendental ℤ (base η) ∧
      ∀ n b : ℕ, (∃ f : Block n 48 → Fin (2^b),
        Fair (fun z => cost z.1) (base η) f) ↔ b ≤ 4*n := by
  obtain ⟨η,h,hu⟩ := ClosureRoot.stationary_existsUnique
  exact ⟨η, ⟨h,ExactRenewal.stationary_trans h,fun n b => (ExactRenewal.native_bits h n b).1⟩,
    fun y hy => hu y hy.1⟩

/-- Exact equality of the masses of two events forces equality of
their counts in every shell, including when the union is a strict subset. -/
theorem equal_counts {Ω : Type} [Fintype Ω] (k : Ω → ℕ)
    {η : ℝ} (h : ClosureStationary η) {s t : Finset Ω}
    (he : mass k s (base η) = mass k t (base η)) (j : ℕ) :
    (s.filter (fun z => k z = j)).card = (t.filter (fun z => k z = j)).card := by
  have hp : enumerator k s = enumerator k t := by
    apply (transcendental_iff_injective.mp (ExactRenewal.stationary_trans h))
    simpa [enumerator,mass,map_sum] using he
  have hh := congrArg (fun p : ℤ[X] => p.coeff j) hp
  simp only [coeff_count] at hh
  exact_mod_cast hh

variable {Ω : Type} [Fintype Ω] {m : ℕ}

/-- A fair conditional readout with m possible accepted values and one skip. -/
def Balanced (k : Ω → ℕ) (x : ℝ) (f : Ω → Option (Fin m)) :=
  ∀ a b : Fin m, mass k (univ.filter (fun z => f z = some a)) x =
    mass k (univ.filter (fun z => f z = some b)) x

def hits (s : Finset Ω) (f : Ω → Option (Fin m)) (a : Fin m) :=
  (s.filter (fun z => f z = some a)).card

omit [Fintype Ω] in
theorem accounting (s : Finset Ω) (f : Ω → Option (Fin m)) :
    (∑ a, hits s f a) + (s.filter (fun z => f z = none)).card = s.card := by
  have hc (p : Ω → Prop) [DecidablePred p] :
      (s.filter p).card = ∑ z ∈ s, if p z then (1:ℕ) else 0 := by simp
  simp only [hits,hc]
  rw [sum_comm, ← sum_add_distrib]
  have he (z : Ω) : (∑ a, if f z = some a then (1:ℕ) else 0) +
      (if f z = none then 1 else 0) = 1 := by
    cases h : f z <;> simp
  simp_rw [he]
  simp

theorem equal_hits {η : ℝ} (h : ClosureStationary η) {k : Ω → ℕ}
    {f : Ω → Option (Fin m)} (hf : Balanced k (base η) f)
    (j : ℕ) (a b : Fin m) :
    hits (univ.filter (fun z => k z = j)) f a =
    hits (univ.filter (fun z => k z = j)) f b := by
  simpa only [hits,filter_filter,and_comm] using equal_counts k h (hf a b) j

theorem skip_bound {η : ℝ} (h : ClosureStationary η) {k : Ω → ℕ}
    {f : Ω → Option (Fin m)} (hf : Balanced k (base η) f)
    (hm : 0 < m) (j : ℕ) :
    let s := univ.filter (fun z => k z = j)
    s.card % m ≤ (s.filter (fun z => f z = none)).card := by
  let s := univ.filter (fun z => k z = j)
  let a : Fin m := ⟨0,hm⟩
  have he := accounting s f
  have ha : ∑ b, hits s f b = m * hits s f a := by
    rw [sum_congr rfl (fun b _ => equal_hits h hf j b a)]
    simp [s]
  rw [ha] at he
  have hb := Nat.le_div_iff_mul_le hm |>.mpr
    (show hits s f a * m ≤ s.card by rw [mul_comm]; omega)
  have hu := Nat.mul_le_mul_left m hb
  have hc := Nat.mod_add_div s.card m
  change s.card % m ≤ (s.filter (fun z => f z = none)).card
  omega

/-- Construction on a single shell. Index complete packets of m labels
by output and copy number, skipping precisely the incomplete tail. -/
theorem attain (S : Type) [Fintype S] (m : ℕ) :
    ∃ f : S → Option (Fin m), (∀ a, hits univ f a = Fintype.card S / m) ∧
      (univ.filter (fun z => f z = none)).card = Fintype.card S % m := by
  let C := Fintype.card S
  let V := (Fin m × Fin (C / m)) ⊕ Fin (C % m)
  let e : S ≃ V := Fintype.equivOfCardEq (by
    simp only [V,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    exact (Nat.div_add_mod C m).symm)
  let read : V → Option (Fin m) := Sum.elim (fun p => some p.1) (fun _ => none)
  refine ⟨read ∘ e, ?_, ?_⟩
  · intro a
    unfold hits
    rw [← Nat.cast_id (univ.filter _).card, ← sum_boole, ← Equiv.sum_comp e.symm]
    rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
    simp [read,C]
  · rw [← Nat.cast_id (univ.filter _).card, ← sum_boole, ← Equiv.sum_comp e.symm]
    rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
    simp [read,C]

end Entropic.RenewalRetry
