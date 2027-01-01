import Entropic.Foundations.Chain
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

noncomputable section
namespace Entropic.Foundations.Kuhn
open Matrix Filter Topology
abbrev M := Matrix J J ℝ

def flat : M := Matrix.of fun i j => (dist i j : ℝ)
def slopeM (e : E) : M := Matrix.of fun i j => (changeAt e i j : ℝ)
def base : M := Matrix.of fun i j => (normal i j : ℝ)
def cm (e : E) (x : ℝ) := flat + x • slopeM e
def dual (A : M) : M := (-2 : ℝ) • A⁻¹

theorem flat_product : base * flat = (-2 : ℝ) • (1 : M) := by
  ext i j
  simp only [Matrix.mul_apply,base,flat,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.one_apply]
  have c := congrArg (fun q : ℚ => (q : ℝ)) (inverse_check i j)
  push_cast at c
  split_ifs at c ⊢ <;> simpa using c

theorem flat_left : ((-1/2 : ℝ) • base) * flat = 1 := by
  rw [Matrix.smul_mul,flat_product,smul_smul]
  norm_num

theorem flat_unit : IsUnit flat.det := by
  have h := congrArg Matrix.det flat_left
  rw [Matrix.det_mul,Matrix.det_one] at h
  exact isUnit_of_mul_isUnit_right (h.symm ▸ isUnit_one : IsUnit (((-1/2 : ℝ) • base).det * flat.det))

theorem dual_flat : dual flat = base := by
  rw [dual,Matrix.inv_eq_left_inv flat_left,smul_smul]
  norm_num

theorem dual_diff {A B : M} (a : IsUnit A.det) (b : IsUnit B.det) :
    dual A - dual B = (1/2 : ℝ) • (dual A * (A - B) * dual B) := by
  have r : A⁻¹ * (A - B) * B⁻¹ = B⁻¹ - A⁻¹ := by
    rw [mul_sub,Matrix.nonsing_inv_mul A a,sub_mul,one_mul,mul_assoc,Matrix.mul_nonsing_inv B b,mul_one]
  rw [dual,dual,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,r,smul_smul,smul_smul]
  ext i j
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  ring

theorem dual_cont {A : M} (ha : IsUnit A.det) : ContinuousAt dual A := by
  have t : ContinuousAt (Ring.inverse : ℝ → ℝ) A.det := by
    have e : (Ring.inverse : ℝ → ℝ) = Inv.inv := by funext x; exact Ring.inverse_eq_inv x
    rw [e]; exact continuousAt_inv₀ ha.ne_zero
  exact (continuousAt_const (y := (-2:ℝ))).smul (continuousAt_matrix_inv A t)

/-- Exact derivative of the bordered inverse, including away from flat space. -/
theorem dual_variation {A : M} (ha : IsUnit A.det) (B : M) (i j : J) :
    HasDerivAt (fun x : ℝ => dual (A + x • B) i j)
      ((dual A * B * dual A) i j / 2) 0 := by
  let c : ℝ → M := fun x => A + x • B
  have c0 : c 0 = A := by simp [c]
  have hc : Continuous c := by unfold c; fun_prop
  have h : ContinuousAt (fun x => dual (c x)) 0 :=
    (dual_cont (A := c 0) (by rw [c0]; exact ha)).comp hc.continuousAt
  have ok : ∀ᶠ x in 𝓝[≠] (0:ℝ), IsUnit (c x).det := by
    have t := hc.matrix_det.continuousAt (x := (0:ℝ))
    have nz : (c 0).det ≠ 0 := by rw [c0]; exact ha.ne_zero
    exact (t.eventually_ne nz).filter_mono nhdsWithin_le_nhds |>.mono fun _ hx => isUnit_iff_ne_zero.mpr hx
  have k : ContinuousAt (fun x => (dual (c x) * B * dual A) i j / 2) 0 := by
    have g := (h.mul (continuousAt_const (y := B))).mul (continuousAt_const (y := dual A))
    exact (((continuous_apply j).continuousAt.comp
      ((continuous_apply i).continuousAt.comp g))).div_const 2
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have goal := k.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  rw [c0] at goal
  refine goal.congr' ?_
  filter_upwards [ok,self_mem_nhdsWithin] with x hx x0
  have xn : x ≠ 0 := x0
  rw [zero_add,zero_smul,add_zero]
  change _ = x⁻¹ * (dual (c x) i j - dual A i j)
  rw [← Matrix.sub_apply,dual_diff hx ha,show c x - A = x • B by simp [c],
    Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul]
  field_simp

theorem dual_edge (e : E) (i j : J) :
    HasDerivAt (fun x => dual (cm e x) i j) (dn e i j : ℝ) 0 := by
  have h := dual_variation flat_unit (slopeM e) i j
  rw [dual_flat] at h
  have a := congrArg (fun q : ℚ => (q : ℝ)) (rate_check e i j)
  push_cast at a
  rw [← a]
  simpa only [Matrix.mul_apply,Matrix.of_apply,base,slopeM,cm] using h

end Entropic.Foundations.Kuhn
