import Entropic.Foundations.FiniteTime
import Entropic.ReggeGraviton.Identify
import Entropic.Propagation.Helicity

noncomputable section
namespace Entropic.Foundations.FiniteCell
open ReggeGraviton Filter Topology

theorem reflected_momenta :
    momentum (-1) = Propagation.frequency (momentum 1) (-(momentum 1 0)) := by
  funext i
  fin_cases i <;> norm_num [momentum,Propagation.frequency]

theorem transverse (s : ℤ) :
    Propagation.TT (momentum s) (Propagation.tensor Propagation.ex Propagation.ey 1 0) :=
  Propagation.axial_TT (by simp [momentum]) (by simp [momentum]) _ _

theorem same_before_reduction : block 1 none = -4 ∧ block (-1) none = -4 := by
  rw [evaluate,evaluate,forward_A.1,forward_A.2,backward_A.1,backward_A.2]
  norm_num

theorem infrared (s : ℤ) :
    Tendsto (fun ε : ℝ => projected (ε • momentum s) / (ε:ℂ)^2) (𝓝[≠] 0)
      (𝓝 (((-(1/2) * (((s:ℝ)*(2*Real.pi/3))^2 + (2*Real.pi/3)^2)) : ℝ) : ℂ)) := by
  have h := symbol_limit (momentum s)
  have q := (((h 4 4).sub (h 4 7)).sub (h 7 4)).add (h 7 7)
  have e :
      KEH (momentum s) 4 4 - KEH (momentum s) 4 7 - KEH (momentum s) 7 4 +
        KEH (momentum s) 7 7 =
      -(1/2) * (((s:ℝ)*(2*Real.pi/3))^2 + (2*Real.pi/3)^2) := by
    norm_num [KEH,Fin.sum_univ_four,basisM,symIdx,momentum]
    ring
  rw [← e]
  simp only [projected,add_div,sub_div,Complex.ofReal_add,Complex.ofReal_sub]
  exact q

theorem parity_restored :
    Tendsto (fun ε : ℝ =>
      (projected (ε • momentum 1) - projected (ε • momentum (-1))) / (ε:ℂ)^2)
      (𝓝[≠] 0) (𝓝 0) := by
  simpa [sub_div] using (infrared 1).sub (infrared (-1))

end Entropic.Foundations.FiniteCell
