import Entropic.FiniteModel
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-! Exact deterministic readout from fixed-length Gibbs records.
No postselection, new random seed or variable stopping time is used. -/
noncomputable section
namespace Entropic.RenewalAlphabet
open Finset Polynomial

/-- One block for each of the 35 unordered sets. Each has 24 port
orders, and 48 states with the independent orientation included. -/
def level (j : Fin 35) : ℕ :=
  ![122, 122, 134, 134, 142, 142, 146, 146, 146, 146, 146, 146, 152, 152, 152, 152, 154, 154, 154, 158, 158, 158, 158, 158, 158, 158, 158, 162, 162, 162, 162, 164, 166, 166, 170] j

/- Connect the grouping used here to the manuscript's enumerated spectrum. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem grouped :
    FiniteModel.levels.map (fun k =>
      (k, 48 * ((List.ofFn level).count k.toNat))) = FiniteModel.spectrum := by
  rw [FiniteModel.exact_spectrum]
  decide

theorem top (j : Fin 35) : level j ≤ 170 ∧ (level j = 170 ↔ j = 34) := by
  revert j
  decide

/-- A block has one group label per tick and a combined tag.
Fix d=48 for oriented states or d=24 with orientation suppressed. -/
abbrev Block (n d : ℕ) := (Fin n → Fin 35) × Fin (d^n)
def cost {n : ℕ} (u : Fin n → Fin 35) := ∑ i, level (u i)

theorem top_iff {n : ℕ} (u : Fin n → Fin 35) :
    cost u = n*170 ↔ u = fun _ => 34 := by
  have ht : ∑ _ : Fin n, (170 : ℕ) = n*170 := by simp
  rw [cost, ← ht, sum_eq_sum_iff_of_le (fun i _ => (top (u i)).1)]
  simp only [mem_univ, true_implies, funext_iff, (top _).2]

theorem top_count (n d : ℕ) :
    (univ.filter (fun z : Block n d => cost z.1 = n*170)).card = d^n := by
  rw [← Nat.cast_inj (R := ℤ), ← sum_boole, Fintype.sum_prod_type]
  simp [top_iff]

/-- Uniformity with the common partition factor cleared. -/
def Fair {Ω A : Type} [Fintype Ω] [Fintype A] [DecidableEq A]
    (k : Ω → ℕ) (x : ℝ) (f : Ω → A) : Prop :=
  ∀ a, (Fintype.card A : ℝ) * (∑ z ∈ univ.filter (fun z => f z = a), x ^ k z)
    = ∑ z, x ^ k z

def enumerator {Ω : Type} (k : Ω → ℕ) (s : Finset Ω) : ℤ[X] := ∑ z ∈ s, X ^ k z

theorem coeff_count {Ω : Type} (k : Ω → ℕ) (s : Finset Ω) (j : ℕ) :
    (enumerator k s).coeff j = ((s.filter (fun z => k z = j)).card:ℤ) := by
  simp only [enumerator, finsetSum_coeff, coeff_X_pow, eq_comm (a := j), sum_boole]

variable {Ω A : Type} [Fintype Ω] [Fintype A] [DecidableEq A]

/-- Transcendence forbids a cancellation between different total energies.
Fairness at one such calibration is equivalent to fairness on every shell. -/
theorem shell_iff {x : ℝ} (hx : Transcendental ℤ x) (k : Ω → ℕ) (f : Ω → A) :
    Fair k x f ↔ ∀ a j, Fintype.card A *
      (((univ.filter (fun z => f z = a)).filter (fun z => k z = j)).card) =
      (univ.filter (fun z => k z = j)).card := by
  have eq (a : A) : (Fintype.card A : ℝ) *
      (∑ z ∈ univ.filter (fun z => f z = a), x ^ k z) = ∑ z, x ^ k z ↔
      C (Fintype.card A : ℤ) * enumerator k (univ.filter (fun z => f z = a)) =
      enumerator k univ := by
    rw [← (transcendental_iff_injective.mp hx).eq_iff]
    simp [enumerator, map_sum]
  unfold Fair
  apply forall_congr'
  intro a
  rw [eq a, Polynomial.ext_iff]
  apply forall_congr'
  intro j
  rw [coeff_C_mul, coeff_count, coeff_count]
  norm_cast

/-- The maximal shell obstruction is also sufficient. Reindex the
independent combined tag as an output and a leftover index. -/
theorem feasible {n d : ℕ} {x : ℝ} (hx : Transcendental ℤ x) [Nonempty A] :
    (∃ f : Block n d → A, Fair (fun z => cost z.1) x f) ↔ Fintype.card A ∣ d^n := by
  constructor
  · rintro ⟨f,h⟩
    obtain ⟨a⟩ := ‹Nonempty A›
    have b := (shell_iff hx _ f).mp h a (n*170)
    rw [top_count] at b
    exact ⟨_, b.symm⟩
  · rintro ⟨m,hm⟩
    let e : Fin (d^n) ≃ A × Fin m := Fintype.equivOfCardEq (by simp [hm])
    refine ⟨fun z => (e z.2).1, ?_⟩
    intro a
    rw [sum_filter, Fintype.sum_prod_type, Fintype.sum_prod_type, mul_sum]
    apply sum_congr rfl
    intro u _
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    simp [hm, mul_assoc]

/-- Exactly b unbiased bits are feasible precisely up to n times the
two-adic order of the tag alphabet. -/
theorem bits {n b d t r : ℕ} {x : ℝ} (hx : Transcendental ℤ x)
    (hd : d = 2^t*r) (hr : Odd r) :
    (∃ f : Block n d → Fin (2^b), Fair (fun z => cost z.1) x f) ↔ b ≤ t*n := by
  rw [feasible hx, Fintype.card_fin, hd, mul_pow, ← pow_mul]
  have hc : Nat.Coprime (2^b) (r^n) := (Nat.coprime_two_left.mpr hr).pow _ _
  rw [hc.dvd_mul_right, Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)]

end Entropic.RenewalAlphabet
