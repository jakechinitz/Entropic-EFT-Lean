import Entropic.Foundations.Angles

/-! The exact nonlinear Regge first variation in facet-normal coordinates.
N is the Gram matrix of the scaled facet normals. The normals sum to zero.
Hinge areas are a common scale times the area of each parallelogram of
normals. Ordered pairs are counted with a factor one half. -/
noncomputable section
namespace Entropic.Foundations.Regge
open Kuhn Real Topology Filter

variable {I : Type} [Fintype I] [DecidableEq I]

structure Regular (N : I → I → ℝ) : Prop where
  symm : ∀ i j, N i j = N j i
  closed : ∀ i, ∑ j, N i j = 0
  pos : ∀ i, 0 < N i i
  minor : ∀ i j, i ≠ j → 0 < N i i * N j j - N i j ^ 2

def hinge (κ : ℝ) (N : I → I → ℝ) (i j : I) :=
  κ * √(N i i * N j j - N i j ^ 2)

def theta (N : I → I → ℝ) (i j : I) :=
  if i = j then 0 else angle (N i i) (N j j) (N i j)

def rate (N D : I → I → ℝ) (i j : I) :=
  D i j - N i j / 2 * (D i i / N i i + D j j / N j j)

omit [DecidableEq I] in
theorem cancellation {N : I → I → ℝ} (h : Regular N) {D : I → I → ℝ}
    (cl : ∀ i, ∑ j, D i j = 0) : ∑ i, ∑ j, rate N D i j = 0 := by
  have a : (∑ i, ∑ j, N i j * (D i i / N i i / 2)) = 0 := by
    simp only [← Finset.sum_mul,h.closed,zero_mul,Finset.sum_const_zero]
  have b : (∑ i, ∑ j, N i j * (D j j / N j j / 2)) = 0 := by
    rw [Finset.sum_comm,← a]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [h.symm]
  have eq (i j : I) : rate N D i j =
      D i j - N i j * (D i i / N i i / 2) - N i j * (D j j / N j j / 2) := by
    unfold rate; ring
  simp only [eq,Finset.sum_sub_distrib,a,b,cl,Finset.sum_const_zero,sub_zero]

variable {N : ℝ → I → I → ℝ} {x : ℝ} {D : I → I → ℝ}

theorem angle_derivative (h : Regular (N x))
    (d : ∀ i j, HasDerivAt (fun t => N t i j) (D i j) x) (i j : I) :
    DifferentiableAt ℝ (fun t => theta (N t) i j) x ∧
    ∀ κ, hinge κ (N x) i j * deriv (fun t => theta (N t) i j) x =
      κ * rate (N x) D i j := by
  by_cases e : i = j
  · subst j
    have diag : rate (N x) D i i = 0 := by
      unfold rate
      have n := (h.pos i).ne'
      field_simp
      ring
    simp [theta,diag]
  have t := angle_diff (d i i) (d j j) (d i j) (h.pos i) (h.pos j) (h.minor i j e)
  simp only [theta,e,ite_false]
  refine ⟨t.differentiableAt,fun κ => ?_⟩
  rw [t.deriv,hinge,rate]
  have p := Real.sqrt_pos.mpr (h.minor i j e)
  field_simp

theorem schlafli (h : Regular (N x))
    (d : ∀ i j, HasDerivAt (fun t => N t i j) (D i j) x)
    (closed : ∀ᶠ t in 𝓝 x, ∀ i, ∑ j, N t i j = 0) (κ : ℝ) :
    ∑ i, ∑ j, hinge κ (N x) i j * deriv (fun t => theta (N t) i j) x = 0 := by
  have cl (i : I) : ∑ j, D i j = 0 := by
    have a := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => d i j)
    have eq : (fun _ : ℝ => (0:ℝ)) =ᶠ[𝓝 x] (fun t => ∑ j, N t i j) :=
      closed.mono fun _ ht => (ht i).symm
    exact (a.congr_of_eventuallyEq eq).unique (hasDerivAt_const x (0:ℝ))
  simp only [(fun i j => (angle_derivative h d i j).2 κ),← Finset.mul_sum,cancellation h cl,mul_zero]

def action (N : ℝ → I → I → ℝ) (A : ℝ → I → I → ℝ) (boundary : I → I → ℝ)
    (t : ℝ) := (∑ i, ∑ j, A t i j * (boundary i j - theta (N t) i j)) / 2

theorem nonlinear_variation (h : Regular (N x))
    (d : ∀ i j, HasDerivAt (fun t => N t i j) (D i j) x)
    (closed : ∀ᶠ t in 𝓝 x, ∀ i, ∑ j, N t i j = 0) (κ : ℝ)
    {A : ℝ → I → I → ℝ} {dA : I → I → ℝ}
    (geom : ∀ i j, A x i j = hinge κ (N x) i j)
    (da : ∀ i j, HasDerivAt (fun t => A t i j) (dA i j) x) (boundary : I → I → ℝ) :
    HasDerivAt (action N A boundary)
      ((∑ i, ∑ j, dA i j * (boundary i j - theta (N x) i j)) / 2) x := by
  have each (i j : I) := (da i j).mul
    ((angle_derivative h d i j).1.hasDerivAt.const_sub (boundary i j))
  have s := (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
    HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => each i j))).div_const 2
  simp only [Pi.mul_apply,geom,mul_neg,← sub_eq_add_neg,Finset.sum_sub_distrib,
    schlafli h d closed κ,sub_zero] at s
  exact s

end Entropic.Foundations.Regge
