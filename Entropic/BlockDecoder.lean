import Entropic.RenewalRate
import Entropic.RenewalRetry

/-! Assemble a single deterministic decoder per block, with a failure
symbol, equal accepted masses, and optimal failure probability. -/
noncomputable section
namespace Entropic.BlockDecoder
open Finset Filter Topology RenewalAlphabet RenewalRate RenewalRetry
open StationaryFactor FiniteModel ClosureRoot RenewalOdds

abbrev Source (n : ℕ) := Block n 48
def energy {n : ℕ} (z : Source n) := cost z.1
def shell (n j : ℕ) := univ.filter (fun z : Source n => energy z = 122*n+2*j)
def index {n : ℕ} (z : Source n) := (energy z-122*n)/2
variable {n m : ℕ}

theorem spec (z : Source n) :
    index z ∈ range (24*n+1) ∧ z ∈ shell n (index z) := by
  obtain ⟨j,hj,he⟩ := shell_index z.1
  simp only [index,energy,shell,mem_filter,mem_univ,true_and,he]
  rw [mem_range] at hj ⊢
  omega

theorem unique (z : Source n) (j : ℕ) :
    z ∈ shell n j ↔ index z = j := by
  have hh := (mem_filter.mp (spec z).2).2
  simp only [shell,mem_filter,mem_univ,true_and]
  omega

/-- Partition the record sum by total energy. -/
theorem decompose (s : Finset (Source n)) (w : ℕ → ℝ) :
    ∑ z ∈ s, w (energy z) =
    ∑ j ∈ range (24*n+1), (((shell n j).filter (fun z => z ∈ s)).card : ℝ) *
      w (122*n+2*j) := by
  classical
  have H (j : ℕ) : (((shell n j).filter (fun z => z ∈ s)).card : ℝ) * w (122*n+2*j) =
      ∑ z ∈ s, if index z = j then w (energy z) else 0 := by
    rw [← sum_filter, ← nsmul_eq_mul, ← sum_const]
    apply sum_congr
    · ext z
      simp only [mem_filter,unique,and_comm]
    · intro z hz
      rw [← (mem_filter.mp ((unique z j).mpr (mem_filter.mp hz).2)).2]
  simp_rw [H]
  rw [sum_comm]
  exact sum_congr rfl fun z _ => by simp [(spec z).1]

def count (f : Source n → Option (Fin m)) (j : ℕ) (a : Option (Fin m)) :=
  ((shell n j).filter (fun z => f z = a)).card

/-- One decoder realizes the optimal counts simultaneously on all shells. -/
theorem assemble (n m : ℕ) :
    ∃ f : Source n → Option (Fin m), ∀ j,
      (∀ a, count f j (some a) = (shell n j).card / m) ∧
      count f j none = (shell n j).card % m := by
  choose g hg using fun j => attain (shell n j) m
  let f := fun z : Source n => g (index z) ⟨z,(spec z).2⟩
  have he (j : ℕ) (a : Option (Fin m)) :
      count f j a = (univ.filter (fun z : shell n j => g j z = a)).card := by
    unfold count
    rw [← Nat.cast_id ((shell n j).filter _).card, ← sum_boole, ← sum_attach]
    rw [← Nat.cast_id ((univ : Finset (shell n j)).filter _).card, ← sum_boole, attach_eq_univ]
    apply sum_congr rfl
    rintro ⟨z,hz⟩ _
    have h := (unique z j).mp hz
    subst j
    rfl
  refine ⟨f,fun j => ?_⟩
  simp only [he]
  simpa only [hits,Fintype.card_coe] using hg j

theorem exact_success {f : Source n → Option (Fin m)}
    (hf : ∀ j a, count f j (some a) = (shell n j).card / m)
    (x : ℝ) : Balanced energy x f := by
  intro a b
  unfold mass
  rw [decompose _ (fun j => x^j), decompose _ (fun j => x^j)]
  apply sum_congr rfl
  intro j _
  have he : count f j (some a) = count f j (some b) := (hf j a).trans (hf j b).symm
  simp only [count] at he
  simp only [mem_filter,mem_univ,true_and,he]

def failed (η : ℝ) (f : Source n → Option (Fin m)) :=
  ∑ z ∈ univ.filter (fun z => f z = none), base η ^ energy z / Z η ^ n

theorem failed_eq (η : ℝ) (f : Source n → Option (Fin m)) :
    failed η f = ∑ j ∈ range (24*n+1), (count f j none : ℝ) * atom η n j := by
  unfold failed
  rw [decompose _ (fun j => base η ^ j / Z η ^ n)]
  apply sum_congr rfl
  intro j _
  simp only [mem_filter,mem_univ,true_and,count,atom,base,← Real.exp_nat_mul]
  push_cast
  congr 3
  ring

def optimum (η : ℝ) (n : ℕ) := skip η n (fun j => (shell n j).card)

theorem lower {η : ℝ} (h : ClosureStationary η)
    {f : Source n → Option (Fin (2^(10*n)))} (hf : Balanced energy (base η) f) :
    optimum η n ≤ failed η f := by
  rw [failed_eq]
  unfold optimum skip
  have hz := Z_pos η
  apply sum_le_sum
  intro j _
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (skip_bound h hf (by positivity)
    (122*n+2*j))) (by unfold atom; positivity)

/-- For every block length the probability of skipping is minimal at
the stationary point. All the accepted values have exactly equal mass
at every temperature. The minimum tends to zero. -/
theorem ten_bits {η : ℝ} (h : ClosureStationary η) :
    (∀ n, ∃ f : Source n → Option (Fin (2^(10*n))),
      (∀ x, Balanced energy x f) ∧ failed η f = optimum η n ∧
      ∀ g : Source n → Option (Fin (2^(10*n))),
        Balanced energy (base η) g → failed η f ≤ failed η g) ∧
    Tendsto (optimum η) atTop (𝓝 0) := by
  refine ⟨fun n => ?_, vanishing h (fun n j => (shell n j).card)⟩
  obtain ⟨f,hf⟩ := assemble n (2^(10*n))
  have he : failed η f = optimum η n := by
    rw [failed_eq]
    unfold optimum skip
    simp_rw [fun j => (hf j).2]
  exact ⟨f,exact_success (fun j => (hf j).1), he, fun g hg => he.le.trans (lower h hg)⟩

end Entropic.BlockDecoder
