import Entropic.Foundations.Vacuum

/-! The two labels of the one-particle space carry the rotation
characters obtained from the real transverse metric components. -/
noncomputable section
namespace Entropic.Foundations.Bose
open Propagation
variable {ι K : Type} [DecidableEq ι] [DecidableEq K]

theorem unitary_ket (ω : ι → ℝ) (t : ℝ) (n : Occ ι) :
    unitary ω t (embed (ket n)) = phase ω t n • embed (ket n) := by
  apply lp.ext
  funext m
  change phase ω t m * embed (ket n) m = phase ω t n * embed (ket n) m
  rw [embed_apply]
  by_cases h : n = m
  · rw [h]
  simp [ket,h]

def character (i : K × Bool) : ℝ := if i.2 then -2 else 2
def oneGraviton (k : K) (b : Bool) := embed (ket (step (k,b)))

theorem rotation_acts (k : K) (b : Bool) (θ : ℝ) :
    unitary character θ (oneGraviton k b) =
    Complex.exp (((if b then 2*θ else -(2*θ)) : ℝ) * Complex.I) • oneGraviton k b := by
  rw [oneGraviton,unitary_ket,phase,energy_step,evolution,character]
  cases b <;> norm_num <;> congr 2 <;> ring

def polarization (k : K) (a b : ℝ) :=
  ((a : ℂ) + Complex.I*b) • oneGraviton k true +
    ((a : ℂ) - Complex.I*b) • oneGraviton k false

theorem intertwines (k : K) (a b θ : ℝ) :
    unitary character θ (polarization k a b) =
    polarization k (plus θ a b) (cross θ a b) := by
  rw [polarization,polarization,map_add,map_smul,map_smul,rotation_acts,rotation_acts,
    smul_smul,smul_smul,(circular a b θ).1,(circular a b θ).2]
  simp only [ite_true,Bool.false_eq_true,ite_false]
  rw [mul_comm (_ + _),mul_comm (_ - _)]

omit [DecidableEq K] in
theorem rotation_time_commute (P : Momenta K) (θ t : ℝ) (ψ : Space (K × Bool)) :
    unitary character θ (unitary (gravitons P).freq t ψ) =
      unitary (gravitons P).freq t (unitary character θ ψ) := by
  apply lp.ext
  funext n
  change phase character θ n * (phase (gravitons P).freq t n * ψ n) =
    phase (gravitons P).freq t n * (phase character θ n * ψ n)
  ring

end Entropic.Foundations.Bose
