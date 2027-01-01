import Entropic.Lorentzian.Symbol

/-! The time rescaling acts on every covariant index. In the quadratic
Einstein action there are three contracted pairs. The dependence on the
squared scale is therefore at most cubic. Interpolation at -1 uses only
the real scales 0, 1, 2, 3. No finite-spacing analytic continuation is used. -/
noncomputable section
namespace Entropic.Propagation
open Lorentzian.Symbol
abbrev Mat := I → I → ℝ

def scale (s : ℝ) (i : I) : ℝ := if i = 0 then s else 1
def momentum (s : ℝ) (p : V) : V := fun i => scale s i * p i
def field (s : ℝ) (h : S) : S :=
  ⟨fun i j => scale s i * scale s j * h.val i j, by
    intro i j; dsimp only; rw [mul_comm (scale s i),h.property i j]⟩

def wick (f : ℝ → ℝ) := (100 * f 0 - 75 * f 1 + 12 * f 2 - f 3) / 36

/-- The four evaluations give the unique cubic extrapolation in s². -/
theorem wick_cubic (a b c d : ℝ) :
    wick (fun s => a + b*s^2 + c*s^4 + d*s^6) = a - b + c - d := by
  unfold wick; ring

def wt (s : ℝ) (i : I) : ℝ := scale s i ^ 2

private theorem wick_prod (i j k : I) (a : ℝ) :
    wick (fun s => wt s i * wt s j * wt s k * a) = sign i * sign j * sign k * a := by
  unfold wick wt scale sign
  split_ifs <;> ring

private theorem wick_sum (f : ℝ → I → ℝ) :
    wick (fun s => ∑ i, f s i) = ∑ i, wick (fun s => f s i) := by
  simp only [wick,div_eq_mul_inv,← Finset.sum_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum]

def tri (w : V) (F : I → I → I → ℝ) :=
  ∑ i, ∑ j, ∑ k, w i * w j * w k * F i j k

theorem wick_tri (F : I → I → I → ℝ) :
    wick (fun s => tri (wt s) F) = tri sign F := by
  simp only [tri,wick_sum,wick_prod]

def q (w p : V) := ∑ i, w i * p i * p i
def tr (w : V) (h : Mat) := ∑ i, w i * h i i
def inner (w : V) (h g : Mat) := ∑ i, ∑ j, w i * w j * h i j * g i j
def D (w p : V) (h : Mat) (j : I) := ∑ i, w i * p i * h i j
def dd (w p : V) (h : Mat) := ∑ j, w j * p j * D w p h j
def crossD (w p : V) (h g : Mat) := ∑ j, w j * D w p h j * D w p g j

/-- Normalization is minus four times the Euclidean Regge quadratic form. -/
def B (w p : V) (h g : Mat) :=
  q w p * inner w h g - 2 * crossD w p h g + dd w p h * tr w g +
    dd w p g * tr w h - q w p * tr w h * tr w g

private def terms (p : V) (h g : Mat) (i j k : I) :=
  p k * p k * h i j * g i j - 2 * (p k * h k i * (p j * g j i)) +
    p j * (p k * h k j) * g i i + p j * (p k * g k j) * h i i -
    p k * p k * h j j * g i i

theorem B_tri (w p : V) (h g : Mat) : B w p h g = tri w (terms p h g) := by
  simp only [B,q,inner,crossD,dd,tr,D,tri,terms,Finset.sum_mul,Finset.mul_sum]
  simp only [← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  ring

theorem wick_B (p : V) (h g : Mat) :
    wick (fun s => B (wt s) p h g) = B sign p h g := by
  simp only [B_tri,wick_tri]

theorem rescale_B (s : ℝ) (p : V) (h g : S) :
    B (fun _ => 1) (momentum s p) (field s h).val (field s g).val =
    B (wt s) p h.val g.val := by
  rw [B_tri,B_tri]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  simp only [terms,field,momentum,wt]
  ring

theorem B_symm (w p : V) (h g : Mat) : B w p h g = B w p g h := by
  have m : inner w h g = inner w g h := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have c : crossD w p h g = crossD w p g h := by
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [B,B,m,c]; ring

theorem B_polar (w p : V) (h g : S) :
    (B w p (h+g).val (h+g).val - B w p (h-g).val (h-g).val) / 4 =
      B w p h.val g.val := by
  have t : B w p (h+g).val (h+g).val - B w p (h-g).val (h-g).val =
      2 * (B w p h.val g.val + B w p g.val h.val) := by
    simp only [B_tri,tri,← Finset.sum_sub_distrib,← Finset.sum_add_distrib,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    simp only [terms,Submodule.coe_add,Submodule.coe_sub,Pi.add_apply,Pi.sub_apply]
    ring
  rw [t,B_symm w p g.val]; ring

end Entropic.Propagation
