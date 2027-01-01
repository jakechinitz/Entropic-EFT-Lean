import Entropic.Lorentzian.Symbol
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! C12-30 in position space. On a flat background the linearized Einstein
tensor is the divergence of an antisymmetric potential. Sign convention
uses η = diag(-1,1,1,1) and the trace-reversed covariant perturbation.
All derivatives here are Fréchet derivatives. -/
noncomputable section
namespace Entropic.Lorentzian.Symbol
open scoped ContDiff

abbrev Scalar := V → ℝ
abbrev Field := I → I → Scalar

def dx (i : I) (f : Scalar) (x : V) := fderiv ℝ f x (Pi.single i 1)

private theorem commute {f : Scalar} (h : ContDiff ℝ 2 f) (i j : I) :
    dx i (dx j f) = dx j (dx i f) := by
  funext x
  have d : Differentiable ℝ (fderiv ℝ f) :=
    (h.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have key (a b : I) :
      dx a (dx b f) x = fderiv ℝ (fderiv ℝ f) x (Pi.single a 1) (Pi.single b 1) := by
    unfold dx
    rw [fderiv_clm_apply (d x) (differentiableAt_const _)]
    simp
  rw [key,key]
  exact h.contDiffAt.isSymmSndFDerivAt (by simp) _ _

def contracted (h : Field) (j : I) : Scalar := fun x =>
  ∑ a, sign a * dx a (h a j) x

def potential (h : Field) (a i j : I) : Scalar := fun x =>
  dx i (h a j) x - dx a (h i j) x + eta a j * contracted h i x - eta i j * contracted h a x

/-- Twice G⁽¹⁾ in divergence form. -/
def response (h : Field) : Field := fun i j x =>
  ∑ a, sign a * dx a (potential h a i j) x

private theorem regular_potential {h : Field} (d : ∀ i j, ContDiff ℝ 3 (h i j))
    (a i j : I) : ContDiff ℝ 2 (potential h a i j) := by
  have hd (b i j : I) : ContDiff ℝ 2 (dx b (h i j)) :=
    ((d i j).fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const
  have hc (k : I) : ContDiff ℝ 2 (contracted h k) :=
    ContDiff.sum fun b _ => contDiff_const.mul (hd b b k)
  exact (((hd i a j).sub (hd a i j)).add (contDiff_const.mul (hc i))).sub
    (contDiff_const.mul (hc a))

theorem differential_ward {h : Field} (d : ∀ i j, ContDiff ℝ 3 (h i j))
    (j : I) (x : V) : contracted (response h) j x = 0 := by
  have diff (a i : I) : DifferentiableAt ℝ (dx a (potential h a i j)) x :=
    (((regular_potential d a i j).fderiv_right (m := 1) (by norm_num)).clm_apply
      (contDiff_const (c := Pi.single a 1))).differentiable one_ne_zero x
  have inner (i : I) : dx i (response h i j) x =
      ∑ a, sign a * dx i (dx a (potential h a i j)) x := by
    unfold dx response
    rw [fderiv_fun_sum (A := fun a y => sign a * dx a (potential h a i j) y)
      (fun a _ => (diff a i).const_mul _),sum_apply]
    apply Finset.sum_congr rfl
    intro a _
    rw [fderiv_const_mul (diff a i)]
    rfl
  have flip (a i : I) : potential h a i j = -potential h i a j := by
    funext y; simp only [potential,Pi.neg_apply]; ring
  have anti (a i : I) : dx i (dx a (potential h a i j)) x =
      -dx a (dx i (potential h i a j)) x := by
    rw [commute (regular_potential d a i j),flip a i]
    have neg (k : I) (f : Scalar) : dx k (-f) = -dx k f := by
      funext y; unfold dx; rw [fderiv_neg]; rfl
    rw [neg,neg]; rfl
  unfold contracted
  simp only [inner,Finset.mul_sum]
  suffices ∀ z : ℝ, z = -z → z = 0 by
    apply this
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rw [anti]; ring
  intros; linarith

/-- Replacing ∂ by i p contributes a minus sign to the two-derivative expression.
This ties the differential identity to the operator used for the kernel count. -/
theorem fourier_response (p : V) (h : S) (i j : I) :
    -(∑ a, sign a * p a * (p i * h.val a j - p a * h.val i j +
      eta a j * div p h i - eta i j * div p h a)) = (einstein p h).val i j := by
  have sz : sign j * sign j = 1 := by unfold sign; split <;> norm_num
  have z : (∑ a, sign a * p a * (eta a j * div p h i)) = p j * div p h i := by
    rw [Finset.sum_eq_single j]
    · simp only [eta,ite_true]; linear_combination p j * div p h i * sz
    · intro a _ ha; simp [eta,ha]
    · simp
  have w : (∑ a, sign a * p a * (p i * h.val a j)) = p i * div p h j := by
    change _ = p i * ∑ a, sign a * p a * h.val a j
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
  have b : (∑ a, sign a * p a * (p a * h.val i j)) = dot p p * h.val i j := by
    unfold dot; rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intros; ring
  have c : (∑ a, sign a * p a * (eta i j * div p h a)) = eta i j * dot p (div p h) := by
    unfold dot; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
  simp only [mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib,z,w,b,c]
  change _ = dot p p * h.val i j -
    (p i * div p h j + p j * div p h i - eta i j * dot p (div p h))
  ring

end Entropic.Lorentzian.Symbol
