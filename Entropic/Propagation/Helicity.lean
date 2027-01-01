import Entropic.Propagation.Mode
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Active rotations in the transverse plane. For a nonzero axial null
momentum, the two real components exhaust TT and their circular combinations
transform with weights +2 and -2. -/
noncomputable section
namespace Entropic.Propagation
open Lorentzian.Symbol

def tensor (u v : V) (a b : ℝ) : S :=
  ⟨fun i j => a * (u i * u j - v i * v j) + b * (u i * v j + v i * u j), by
    intro i j; dsimp only; ring⟩

def rotU (θ : ℝ) (u v : V) : V := fun i => Real.cos θ * u i + Real.sin θ * v i
def rotV (θ : ℝ) (u v : V) : V := fun i => -Real.sin θ * u i + Real.cos θ * v i
def plus (θ a b : ℝ) := Real.cos (2*θ) * a - Real.sin (2*θ) * b
def cross (θ a b : ℝ) := Real.sin (2*θ) * a + Real.cos (2*θ) * b

theorem spin_two (u v : V) (a b θ : ℝ) :
    tensor (rotU θ u v) (rotV θ u v) a b = tensor u v (plus θ a b) (cross θ a b) := by
  apply Subtype.ext
  funext i j
  simp only [tensor,rotU,rotV,plus,cross,two_mul,Real.cos_add,Real.sin_add]
  ring

theorem circular (a b θ : ℝ) :
    ((plus θ a b : ℂ) + Complex.I * cross θ a b =
      Complex.exp ((2 * θ : ℝ) * Complex.I) * (a + Complex.I * b)) ∧
    ((plus θ a b : ℂ) - Complex.I * cross θ a b =
      Complex.exp ((-(2 * θ) : ℝ) * Complex.I) * (a - Complex.I * b)) := by
  rw [Complex.exp_mul_I,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin,
    ← Complex.ofReal_cos,← Complex.ofReal_sin,Real.cos_neg,Real.sin_neg]
  unfold plus cross
  push_cast
  constructor <;> ring_nf <;> rw [Complex.I_sq] <;> ring

def ex : V := fun i => if i = 1 then 1 else 0
def ey : V := fun i => if i = 2 then 1 else 0

theorem axial_TT {p : V} (x : p 1 = 0) (y : p 2 = 0) (a b : ℝ) :
    TT p (tensor ex ey a b) := by
  refine ⟨fun j => ?_,?_,fun j => ?_⟩
  · simp [tensor,ex,ey]
  · norm_num [tensor,ex,ey,tr,sign,Fin.sum_univ_four]
  · norm_num [tensor,ex,ey,D,sign,Fin.sum_univ_four,x,y]

theorem axial_complete {p : V} (x : p 1 = 0) (y : p 2 = 0) (z : p 3 ≠ 0)
    {h : S} (t : TT p h) : h = tensor ex ey (h.val 1 1) (h.val 1 2) := by
  have a := t.1
  have b (j : I) : h.val 3 j = 0 := by
    have e := t.2.2 j
    norm_num [D,Fin.sum_univ_four,sign,x,y,a j,z] at e
    exact e
  have c (j : I) : h.val j 0 = 0 := (h.property j 0).trans (a j)
  have d (j : I) : h.val j 3 = 0 := (h.property j 3).trans (b j)
  have r : h.val 2 2 = -h.val 1 1 := by
    have e := t.2.1
    norm_num [tr,Fin.sum_univ_four,sign,a 0,b 3] at e
    linarith
  apply Subtype.ext
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [tensor,ex,ey,a _,b,c,d,r,h.property 2 1]

end Entropic.Propagation
