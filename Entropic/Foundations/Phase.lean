import Entropic.Foundations.CellSums
import Entropic.ReggeGraviton.Symbol
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace Entropic.Foundations.FiniteCell
open ReggeGraviton Complex Real
open scoped ComplexConjugate

def ζ : ℂ := Complex.exp ((Real.pi / 3 : ℝ) * Complex.I)
def momentum (s : ℤ) : Fin 4 → ℝ := ![(s:ℝ)*(2*Real.pi/3),0,0,2*Real.pi/3]

theorem cubic : ζ ^ 3 = -1 := by
  unfold ζ
  rw [← Complex.exp_nat_mul,← Complex.exp_pi_mul_I]
  push_cast
  congr 1
  ring

theorem quadratic : ζ ^ 2 = ζ - 1 := by
  have r : ζ.re = 1/2 := by
    rw [ζ,Complex.exp_ofReal_mul_I_re,Real.cos_pi_div_three]
  have nz : ζ + 1 ≠ 0 := by
    intro e
    have := congrArg Complex.re e
    norm_num [r] at this
  apply mul_left_cancel₀ nz
  linear_combination cubic

theorem unit : ζ * conj ζ = 1 := by
  rw [ζ,← Complex.exp_conj,← Complex.exp_add,map_mul,Complex.conj_ofReal,
    Complex.conj_I,mul_neg,add_neg_cancel,Complex.exp_zero]

theorem residue (n : ℤ) : ζ ^ n = (first n : ℂ) + (second n : ℂ) * ζ := by
  have z6 : ζ ^ (6 : ℤ) = 1 := by
    change ζ ^ (6:ℕ) = _
    rw [show (6:ℕ) = 3*2 by decide,pow_mul,cubic]; norm_num
  have z : ζ ≠ 0 := Complex.exp_ne_zero _
  have e : ζ ^ n = ζ ^ (n % 6) := by
    calc
      _ = ζ ^ (n%6 + 6*(n/6)) := by exact congrArg (fun k : ℤ => ζ ^ k) (by omega : n = n%6 + 6*(n/6))
      _ = _ := by rw [zpow_add₀ z,zpow_mul,z6,one_zpow,mul_one]
  rw [e,first,second]
  have a : 0 ≤ n % 6 := Int.emod_nonneg n (by decide)
  have b : n % 6 < 6 := Int.emod_lt_of_pos n (by decide)
  have cases : n%6=0 ∨ n%6=1 ∨ n%6=2 ∨ n%6=3 ∨ n%6=4 ∨ n%6=5 := by omega
  rcases cases with h|h|h|h|h|h <;> rw [h] <;> norm_num
  all_goals try linear_combination quadratic
  all_goals try linear_combination cubic
  all_goals try linear_combination ζ * cubic
  all_goals linear_combination ζ^2 * cubic - quadratic

theorem phase_formula (s : ℤ) (v : V4) :
    phase (momentum s) v = (first (freq s v) : ℂ) + (second (freq s v) : ℂ) * ζ := by
  rw [← residue,ζ,← Complex.exp_int_mul,phase]
  congr 1
  norm_num [dotH,Fin.sum_univ_four,momentum,comp,freq]
  ring

end Entropic.Foundations.FiniteCell
