import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Positivity

/-! Bosonic occupation space. No occupation cutoff. Ladder identities
are on the common invariant finite-support domain, never postulated for
bounded operators on the whole Hilbert space. -/
noncomputable section
namespace Entropic.Foundations.Bose
open Finsupp
open scoped InnerProductSpace ComplexConjugate

abbrev Occ (ι : Type) := ι →₀ ℕ
abbrev Core (ι : Type) := Occ ι →₀ ℂ
abbrev Space (ι : Type) := lp (fun _ : Occ ι => ℂ) 2

variable {ι : Type} [DecidableEq ι]
def ket (n : Occ ι) : Core ι := Finsupp.single n 1
def step (i : ι) : Occ ι := Finsupp.single i 1
def vacuum (ι : Type) [DecidableEq ι] : Core ι := ket 0

def create (i : ι) : Core ι →ₗ[ℂ] Core ι :=
  Finsupp.lift _ ℂ _ fun n => (Real.sqrt ((n i : ℝ)+1) : ℂ) • ket (n + step i)
def lower (i : ι) : Core ι →ₗ[ℂ] Core ι :=
  Finsupp.lift _ ℂ _ fun n => (Real.sqrt (n i : ℝ) : ℂ) • ket (n - step i)

omit [DecidableEq ι] in
theorem create_ket (i : ι) (n : Occ ι) :
    create i (ket n) = (Real.sqrt ((n i : ℝ)+1) : ℂ) • ket (n + step i) := by
  simp [create,ket,Finsupp.lift_apply]

omit [DecidableEq ι] in
theorem lower_ket (i : ι) (n : Occ ι) :
    lower i (ket n) = (Real.sqrt (n i : ℝ) : ℂ) • ket (n - step i) := by
  simp [lower,ket,Finsupp.lift_apply]

theorem vacuum_lower (i : ι) : lower i (vacuum ι) = 0 := by
  simp [vacuum,lower_ket]

theorem vacuum_create (i : ι) : create i (vacuum ι) = ket (step i) := by
  simp [vacuum,create_ket]

omit [DecidableEq ι] in
theorem number (i : ι) (n : Occ ι) :
    create i (lower i (ket n)) = (n i : ℂ) • ket n := by
  rw [lower_ket,map_smul,create_ket]
  by_cases a : n i = 0
  · simp [a]
  have le : step i ≤ n := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr a)
  have e : (((n - step i) i : ℕ) : ℝ) + 1 = n i := by
    rw [Finsupp.tsub_apply,step,Finsupp.single_eq_same,Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr a)]
    simp
  rw [e,tsub_add_cancel_of_le le,smul_smul,← pow_two,← Complex.ofReal_pow,
    Real.sq_sqrt (Nat.cast_nonneg _),Complex.ofReal_natCast]

omit [DecidableEq ι] in
theorem successor (i : ι) (n : Occ ι) :
    lower i (create i (ket n)) = ((n i : ℂ)+1) • ket n := by
  rw [create_ket,map_smul,lower_ket,add_tsub_cancel_right,Finsupp.add_apply,
    step,Finsupp.single_eq_same,Nat.cast_add,Nat.cast_one,smul_smul,← pow_two,
    ← Complex.ofReal_pow,Real.sq_sqrt (by positivity)]
  push_cast; rfl

theorem distinct (i j : ι) (ne : i ≠ j) (n : Occ ι) :
    lower i (create j (ket n)) = create j (lower i (ket n)) := by
  have s : n + step j - step i = n - step i + step j := by
    ext k
    by_cases e : k = i
    · simp [e,step,ne]
    simp [step,e]
  rw [create_ket,map_smul,lower_ket,lower_ket,map_smul,create_ket,s]
  simp [step,ne,Ne.symm ne,smul_smul,mul_comm]

theorem ccr (i j : ι) (ψ : Core ι) :
    lower i (create j ψ) - create j (lower i ψ) = if i = j then ψ else 0 := by
  induction ψ using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [map_add,map_add,map_add,map_add,add_sub_add_comm,ha,hb]
    split <;> simp
  | single n c =>
    have s : Finsupp.single n c = c • ket n := by simp [ket]
    rw [s,map_smul,map_smul,map_smul,map_smul,← smul_sub]
    by_cases e : i = j
    · subst j; rw [number,successor,add_smul]; simp
    rw [distinct i j e,sub_self,smul_zero,ite_eq_right e]

theorem creations_commute (i j : ι) (ψ : Core ι) :
    create i (create j ψ) = create j (create i ψ) := by
  by_cases e : i = j
  · rw [e]
  induction ψ using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | single n c =>
    have s : Finsupp.single n c = c • ket n := by simp [ket]
    rw [s,map_smul,map_smul,map_smul,map_smul,create_ket,create_ket,map_smul,map_smul,
        create_ket,create_ket,add_right_comm n (step j) (step i)]
    simp [step,e,Ne.symm e,smul_smul,mul_comm]

end Entropic.Foundations.Bose
