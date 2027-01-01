import Entropic.Foundations.Profiles
import Entropic.Foundations.Infrared
import Entropic.Propagation.Sampling
import Mathlib.Analysis.Real.Pi.Bounds

noncomputable section
namespace Entropic.Foundations.FiniteCell
open ReggeGraviton Real
open scoped ComplexConjugate

theorem b0 (s : ℤ) (j : Fin 4) : probe false false s (some j) = block s (some j) := by
  simp [probe,block,coefficient,coeff,profile]

theorem bf (l r : Bool) : bilinear 1 l r = if l || r then 0 else -3 := by
  rw [reduced_probe]
  cases l <;> cases r <;>
    simp only [Fin.sum_univ_four,b0] <;>
    simp only [evaluate,evalProbe] <;>
    norm_num [map_ofNat,fun j => (forward_B j).1,fun j => (forward_B j).2,
      fun j => (fb j).1,fun j => (fb j).2,fun x y => (fa x y).1,fun x y => (fa x y).2]
  all_goals first | linear_combination unit | linear_combination 2 * unit | linear_combination 4 * unit

theorem bb' (l r : Bool) :
    bilinear (-1) l r = if l then if r then -12 else -3 else if r then -3 else -15/4 := by
  rw [reduced_probe]
  cases l <;> cases r <;>
    simp only [Fin.sum_univ_four,b0] <;>
    simp only [evaluate,evalProbe] <;>
    norm_num [map_ofNat,fun j => (backward_B j).1,fun j => (backward_B j).2,
      fun j => (bb j).1,fun j => (bb j).2,fun x y => (ba x y).1,fun x y => (ba x y).2]

def amp := Propagation.tensor Propagation.ex Propagation.ey 1 0
def r : ℝ := (Real.sinc (π/3) - 1) / 2
def coord (s : ℤ) (c : E) := (coords (Propagation.line (momentum s) amp).val c : ℂ)
def averaged (s : ℤ) := ∑ c, ∑ d, coord s c * Kred (momentum s) c d * coord s d

set_option maxHeartbeats 1200000 in
theorem contraction (s : ℤ) (hs : s = 1 ∨ s = -1) (a : E → ℂ) :
    ∑ c, coord s c * a c = test false a + (r : ℂ) * test true a := by
  have t : Real.sinc ((s:ℝ) * (2 * π / 3) / 2) = Real.sinc (π / 3) := by
    rcases hs with rfl|rfl
    · congr 1; push_cast; ring
    rw [show ((-1:ℤ):ℝ) * (2 * π / 3) / 2 = -(π/3) by push_cast; ring,Real.sinc_neg]
  have u : Real.sinc (2 * π / 3 / 2) = Real.sinc (π/3) := by congr 1; ring
  norm_num [Fin.sum_univ_succ,coord,coords,symIdx,Propagation.line,Propagation.diagLine,
    Propagation.pairAmp,amp,Propagation.tensor,Propagation.ex,Propagation.ey,momentum,test,r,t,u]
  ring

theorem expansion (s : ℤ) (hs : s = 1 ∨ s = -1) :
    averaged s = bilinear s false false + r * bilinear s false true +
      r * (bilinear s true false + r * bilinear s true true) := by
  let f (b : Bool) (c : E) := test b (fun d => Kred (momentum s) c d)
  have sum (c : E) : ∑ d, coord s c * Kred (momentum s) c d * coord s d =
      coord s c * (f false c + r * f true c) := by
    rw [show f false c + r * f true c = ∑ d, coord s d * Kred (momentum s) c d from
      (contraction s hs _).symm,Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    ring
  rw [averaged]
  simp only [sum]
  rw [contraction s hs (fun c => f false c + r * f true c)]
  change test false (f false + (r:ℂ) • f true) + (r:ℂ) * test true (f false + (r:ℂ) • f true) = _
  rw [map_add,map_add,map_smul,map_smul]; rfl

theorem finite_averages :
    averaged 1 = -3 ∧ averaged (-1) = -3 - 3 * ((Real.sinc (π/3) : ℂ) - 1/2)^2 := by
  rw [expansion 1 (by simp),expansion (-1) (by simp)]
  simp [bf,bb',r]
  ring

theorem sinc_bound : 1/2 < Real.sinc (π/3) := by
  have a := Real.pi_pos
  have b := Real.pi_lt_four
  have c := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have d : 4/3 < √(3:ℝ) := by nlinarith [Real.sqrt_nonneg (3:ℝ)]
  rw [Real.sinc_of_ne_zero (by positivity),Real.sin_pi_div_three]
  exact (lt_div_iff₀ (by positivity : 0 < π/3)).mpr (by linarith)

theorem averaged_asymmetry : averaged 1 ≠ averaged (-1) := by
  rw [finite_averages.1,finite_averages.2]
  have z : (Real.sinc (π/3) : ℂ) ≠ 1 / 2 := by
    intro eq
    apply sinc_bound.ne'
    apply Complex.ofReal_injective
    push_cast
    exact eq
  intro h
  have d : 3 * ((Real.sinc (π/3):ℂ) - 1/2)^2 = 0 := by linear_combination h
  exact (mul_ne_zero (by norm_num) (pow_ne_zero 2 (sub_ne_zero.mpr z))) d

open Filter Topology

/-- The exact edge-integrated test has the same leading parity. -/
theorem averaged_ir :
    Tendsto (fun ε => Propagation.lineAction ε (momentum 1) amp -
        Propagation.lineAction ε (momentum (-1)) amp) (𝓝[≠] 0) (𝓝 0) := by
  have e : FP (momentum 1) amp.val = FP (momentum (-1)) amp.val := by
    norm_num [FP,amp,Propagation.tensor,Propagation.ex,Propagation.ey,momentum,Fin.sum_univ_four]
  have a := (Propagation.line_action_limit (show Propagation.EntryLimit from symbol_limit) (momentum 1) amp).sub
    (Propagation.line_action_limit (show Propagation.EntryLimit from symbol_limit) (momentum (-1)) amp)
  rw [e,sub_self] at a
  exact a

end Entropic.Foundations.FiniteCell
