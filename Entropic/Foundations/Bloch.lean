import Entropic.Foundations.AssembleWard
import Entropic.Foundations.Second

/-! Translation gauge for the entire squared-edge Hessian, including the
body diagonals. This precedes the metric reduction and holds at every
lattice momentum. -/
noncomputable section
namespace Entropic.Foundations.Ward
open ReggeGraviton
attribute [local irreducible] typ base hz simplexData hzL

abbrev P := Fin 4 → ℝ
abbrev Vector := Fin 4 → ℂ
def plane (q : P) (d : V4) :=
  Complex.exp (↑(∑ i, q i * comp d i) * Complex.I)

theorem component_add (v w : V4) (i : Fin 4) :
    comp (v+w) i = comp v i + comp w i := by
  fin_cases i <;> rfl

theorem plane_add (q : P) (d v : V4) : plane q (d+v) = plane q d * plane q v := by
  simp only [plane,component_add,Int.cast_add,mul_add,Finset.sum_add_distrib,
    Complex.ofReal_add,add_mul,Complex.exp_add]

def along (a : Vector) : V4 →+ ℂ where
  toFun v := ∑ i, (comp v i : ℂ) * a i
  map_zero' := by simp [comp,Fin.sum_univ_four]
  map_add' v w := by simp only [component_add,Int.cast_add,add_mul,Finset.sum_add_distrib]

def atSite (q : P) (a : Vector) (d : V4) : V4 →+ ℂ where
  toFun v := 2 * plane q d * along a v
  map_zero' := by simp
  map_add' v w := by rw [map_add,mul_add]

def generator (q : P) (a : Vector) (i : Fin 15) :=
  2 * along a (edge i) * (plane q (edge i) - 1)

theorem endpoint (q : P) (a : Vector) (u v r w t : V4) (k : ℤ) :
    value (atSite q a) (emit u v r w t k) =
    (if v = u then (k:ℂ) * plane q (t-r) else 0) *
      (2 * along a w * (plane q w - 1)) := by
  by_cases h : v = u
  · by_cases z : k = 0
    · simp [emit,z,value]
    rw [emit,ite_eq_left (show v = u ∧ k ≠ 0 from ⟨h,z⟩)]
    simp only [h,ite_true,value,List.map_cons,
      List.map_nil,List.sum_cons,List.sum_nil,add_zero,map_neg,map_zsmul]
    simp only [zsmul_eq_mul]
    change (k:ℂ) * (2 * plane q (t-r+w) * along a w) +
      -((k:ℂ) * (2 * plane q (t-r) * along a w)) = _
    rw [plane_add]; ring
  simp [h,value,emit]

def entry (q : P) (i j : Fin 15) (p : Fin 24) (e f : Fin 10) : ℂ :=
  if typ p e = edge i ∧ number (typ p f) = j then
    (hz e f : ℂ) * plane q (base p f - base p e) else 0

def bloch (q : P) : Matrix (Fin 15) (Fin 15) ℂ := Matrix.of fun i j =>
  (1/48 : ℂ) * ∑ p, ∑ e, ∑ f, entry q i j p e f

theorem row (q : P) (a : Vector) (i : Fin 15) :
    ∑ j, bloch q i j * generator q a j = 0 := by
  have h := exact_balance (atSite q a) i
  rw [indexed] at h
  suffices (∑ j, bloch q i j * generator q a j) =
      (1/48 : ℂ) * ∑ p : Fin 24, ∑ e : Fin 10, ∑ f : Fin 10,
        value (atSite q a) (emit (edge i) (typ p e) (base p e) (typ p f) (base p f) (hz e f)) by
    rw [this,h,mul_zero]
  simp only [bloch,Matrix.of_apply,mul_assoc,Finset.sum_mul,← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.sum_eq_single (number (typ p f))]
  · rw [endpoint,generator,recover]
    simp [entry]
  · intro j _ ne; simp [entry,Ne.symm ne]
  · simp

theorem bloch_gauge (q : P) (a : Vector) : (bloch q).mulVec (generator q a) = 0 := by
  funext i
  exact row q a i

end Entropic.Foundations.Ward
