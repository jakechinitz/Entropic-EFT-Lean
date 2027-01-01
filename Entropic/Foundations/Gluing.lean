import Entropic.Foundations.Slicing
import Entropic.Foundations.Decoration
import Entropic.Foundations.Second

/-! Site reflection on a finite union of paired path simplices.
Keep the interface variables explicit. No positive definiteness is
assumed of the local simplex amplitudes. -/
noncomputable section
namespace Entropic.Foundations.Slicing
open Transfer ReggeGraviton
open scoped ComplexConjugate

theorem mirror_add (u x y : V4) : mirror u (x+y) = mirror u x + mirror u y := by
  rw [mirror,add,add_smul,mirror,mirror]; abel

theorem reflected_simplex {u : V4} (hu : candidate u) (x : V4) (p : Fin 24) :
    ∃ q : Fin 24, ∀ m : Fin 5,
      mirror u (x + vert p.val m.val) = mirror u x + vert q.val m.val := by
  obtain ⟨i,j,h,rfl⟩ := (classification _).mp hu
  obtain ⟨q,e⟩ := mirror_cell i j h p
  exact ⟨q,fun m => by rw [mirror_add,e m]⟩

structure Half (u : V4) where
  x : V4
  p : Fin 24
  side : ∀ m : Fin 5, 0 ≤ height u (x + vert p.val m.val)

def site {u : V4} (c : Half u) (m : Fin 5) := c.x + vert c.p.val m.val

abbrev Field (L : Type) := V4 → V4 → L
abbrev Local (L : Type) := Fin 5 → Fin 5 → L
variable {u : V4} {L B I : Type}

def glue (u : V4) (b x y : Field L) : Field L := fun v w =>
  if height u v = 0 ∧ height u w = 0 then b v w
  else if 0 ≤ height u v ∧ 0 ≤ height u w then y v w
  else x (mirror u v) (mirror u w)

def restrictTo (v : Fin 5 → V4) (f : Field L) : Local L := fun i j => f (v i) (v j)

theorem halves (hu : candidate u) (c : Half u) (b x y : Field L) :
    restrictTo (site c) (glue u b x y) = restrictTo (site c) (glue u b y y) ∧
    restrictTo (mirror u ∘ site c) (glue u b x y) = restrictTo (site c) (glue u b x x) := by
  have le (i : Fin 5) : 0 ≤ height u (site c i) := c.side i
  constructor
  · funext i j; simp [restrictTo,glue,le]
  funext i j
  simp only [restrictTo,Function.comp_apply,glue,reversed hu,twice hu,neg_eq_zero]
  split
  · rename_i h
    simp [mirror,h.1,h.2]
  · rename_i h
    have n : ¬ (-height u (site c i) ≥ 0 ∧ -height u (site c j) ≥ 0) := by
      have := le i; have := le j; omega
    rw [ite_eq_right n,ite_eq_left ⟨le i,le j⟩]

variable [Fintype B] [Fintype I]

/-- Each local amplitude on the negative side is the reflected complex
conjugate. The boundary enumeration may encode shared marks and lengths. -/
def paired (c : I → Half u) (A : I → Local L → ℂ) (b : B → Field L) (x y : Field L) :=
  ∑ t, ∏ i, conj (A i (restrictTo (mirror u ∘ site (c i)) (glue u (b t) x y))) *
    A i (restrictTo (site (c i)) (glue u (b t) x y))

theorem paired_positive (hu : candidate u) (c : I → Half u) (A : I → Local L → ℂ)
    (b : B → Field L) : Positive (paired c A b) := by
  let f (t : B) (x : Field L) := ∏ i, A i (restrictTo (site (c i)) (glue u (b t) x x))
  have eq (x y : Field L) : paired c A b x y = ∑ t, conj (f t x) * f t y := by
    refine Finset.sum_congr rfl fun t _ => ?_
    unfold f
    rw [map_prod,← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [(halves hu (c i) (b t) x y).2,(halves hu (c i) (b t) x y).1]
  intro n x z
  let r (t : B) := ∑ i, z i * f t (x i)
  have e : form (paired c A b) x z = ∑ t, conj (r t) * r t := by
    simp only [form,eq,Finset.mul_sum]
    conv_rhs => rw [show (fun t => conj (r t) * r t) =
        (fun t => ∑ i, ∑ j, conj (z i) * z j * (conj (f t (x i)) * f t (x j))) from by
          funext t
          unfold r
          rw [map_sum,Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_mul,Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring]
    rw [Finset.sum_comm (f := fun t i => ∑ j, conj (z i) * z j * (conj (f t (x i)) * f t (x j)))]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [e,Complex.re_sum,Complex.im_sum]
  constructor
  · refine Finset.sum_nonneg fun t _ => ?_
    simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
    nlinarith [sq_nonneg (r t).re,sq_nonneg (r t).im]
  · exact Finset.sum_eq_zero fun t _ => by simp [Complex.mul_im]; ring

open Kuhn
def matrixOf (a : Local ℝ) : M := fun i j =>
  if hi : i.val < 5 then
    if hj : j.val < 5 then a ⟨i.val,hi⟩ ⟨j.val,hj⟩ else 1
  else if j.val < 5 then 1 else 0

def weightOf (β : ℝ) (a : Local ℝ) : ℂ :=
  Real.exp (-β * simplexAction ref (matrixOf a))

theorem marked_regge (hu : candidate u) (c : I → Half u) (b : B → Field ℝ)
    (β g : ℝ) {η : ℝ} (h : 8*η < 49) :
    Positive (decorated 21 (markWeight g η) (paired c (fun _ => weightOf β) b)) :=
  (marked_criterion g h _).mpr (paired_positive hu c _ b)

end Entropic.Foundations.Slicing
