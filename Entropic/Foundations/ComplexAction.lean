import Entropic.Foundations.Second

/-! A finite complex with shared hinge areas along the deformation.
The angle budget can be 2π at interior hinges and π at boundary hinges.
Each local triangle occurs twice in the ordered index sum. -/
noncomputable section
namespace Entropic.Foundations.ComplexAction
open Kuhn Filter Topology

variable {C H : Type} [Fintype C] [Fintype H] [DecidableEq H]
abbrev Incidence (C H : Type) := C → F → F → H

def total (link : Incidence C H) (A : C → M) (h : H) :=
  (∑ c, ∑ i, ∑ j, if link c i j = h then Regge.theta (gram (A c)) i j else 0) / 2

def action (link : Incidence C H) (budget : H → ℝ) (A : C → M) (a : H → ℝ) :=
  ∑ h, a h * (budget h - total link A h)

theorem collect (link : Incidence C H) (A : C → M) (a : H → ℝ) :
    ∑ h, a h * total link A h =
      ∑ c, (∑ i, ∑ j, a (link c i j) * Regge.theta (gram (A c)) i j) / 2 := by
  simp only [total,← Finset.sum_div,mul_div_assoc',Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [mul_ite]

/-- The variation of the total deficit action contains only area
derivatives. Area matching is needed locally along the variation. -/
theorem variation (link : Incidence C H) (budget : H → ℝ) (A B : C → M)
    (shape : ∀ c, Shape (A c)) (dir : ∀ c, Direction (B c))
    (a : ℝ → H → ℝ) (da : H → ℝ) (d : ∀ h, HasDerivAt (fun t => a t h) (da h) 0)
    (matchArea : ∀ᶠ t in 𝓝 (0:ℝ), ∀ c i j, i ≠ j →
      triangle (path (A c) (B c) t) i j = a t (link c i j)) :
    HasDerivAt (fun t => action link budget (fun c => path (A c) (B c) t) (a t))
      (action link budget A da) 0 := by
  have z (N : M) (i : F) : Regge.theta (gram N) i i = 0 := by simp [Regge.theta]
  have q (c : C) (i j : F) (e : i ≠ j) : areaSlope (A c) (B c) i j = da (link c i j) :=
    ((path_area (shape c) (B c) i j).congr_of_eventuallyEq
      (matchArea.mono fun _ ht => (ht c i j e).symm)).unique (d _)
  have part (c : C) := simplex_variation (shape c) (dir c) (fun _ _ => 0)
  have g := (HasDerivAt.fun_sum (u := Finset.univ)
    (fun h _ => (d h).mul_const (budget h))).add
    (HasDerivAt.fun_sum (u := Finset.univ) (fun c _ => part c))
  have eq : action link budget A da = (∑ h, da h * budget h) +
      ∑ c, (∑ i, ∑ j, areaSlope (A c) (B c) i j * (0 - Regge.theta (gram (A c)) i j)) / 2 := by
    simp only [action,mul_sub,Finset.sum_sub_distrib,collect,zero_sub,mul_neg,
      Finset.sum_neg_distrib,neg_div]
    rw [sub_eq_add_neg]
    congr 2
    refine Finset.sum_congr rfl fun c _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases e : i = j
    · simp [e,z]
    rw [q c i j e]
  rw [eq]
  apply g.congr_of_eventuallyEq
  filter_upwards [matchArea] with t ht
  simp only [action,mul_sub,Finset.sum_sub_distrib,collect,simplexAction,zero_sub,
    mul_neg,Finset.sum_neg_distrib,neg_div,path,Pi.add_apply]
  rw [sub_eq_add_neg]
  congr 2
  refine Finset.sum_congr rfl fun c _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases e : i = j
  · simp [e,z]
  exact congrArg (· * _) (ht c i j e).symm

end Entropic.Foundations.ComplexAction
