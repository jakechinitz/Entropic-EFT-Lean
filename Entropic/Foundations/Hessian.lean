import Entropic.Foundations.Dual
import Entropic.Foundations.Angles

/-! Recover the exact table used by the Regge symbol proof from derivatives.
The action convention uses the local contribution −∑ dA ⊗ dθ to the flat
assembled Hessian. It is distinct from differentiating the single-simplex
boundary term twice. -/
noncomputable section
namespace Entropic.Foundations.Kuhn
open ReggeGraviton Real

def side (e i : E) (x : ℝ) := (len i : ℝ) + x * (delta e i : ℝ)
def triangleArea (t e : E) (x : ℝ) :=
  area (side e (face t).1 x) (side e (face t).2.1 x) (side e (face t).2.2 x)
def dihedral (t e : E) (x : ℝ) :=
  let n := dual (cm e x)
  let i := (pair t).1
  let j := (pair t).2
  angle (n i i) (n j j) (n i j)

theorem cm_side (e i : E) (x : ℝ) :
    cm e x (pair i).1 (pair i).2 = side e i x := by
  have g : ∀ a b : E, changeAt a (pair b).1 (pair b).2 = delta a b := by decide +kernel
  simp [cm,flat,slopeM,side,len,g]

theorem side_diff (e i : E) : HasDerivAt (side e i) (delta e i : ℝ) 0 := by
  simpa only [one_mul] using! ((hasDerivAt_id' (0:ℝ)).mul_const (delta e i : ℝ)).const_add (len i : ℝ)

theorem disc_pos (t : E) : 0 < (disc t : ℝ) := by exact_mod_cast (regular t).2.2.1

theorem metric_area (t e : E) :
    heron (side e (face t).1 0) (side e (face t).2.1 0) (side e (face t).2.2 0) =
      4 * (disc t : ℝ) := by
  simp only [side,zero_mul,add_zero,heron]
  have eq := congrArg (fun r : ℚ => (r : ℝ)) (regular t).2.2.2
  unfold heron at eq
  push_cast at eq
  exact eq

theorem area_variation (t e : E) :
    HasDerivAt (triangleArea t e) ((areaRate t e : ℝ) / (16 * √(disc t : ℝ))) 0 := by
  have q := disc_pos t
  have h := area_diff (side_diff e (face t).1) (side_diff e (face t).2.1)
    (side_diff e (face t).2.2) (by rw [metric_area]; positivity)
  rw [metric_area,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),show √(4:ℝ) = 2 by rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num,
      show 8 * (2 * √(disc t : ℝ)) = 16 * √(disc t : ℝ) by ring] at h
  unfold areaRate dHeron
  push_cast
  simpa only [side,zero_mul,add_zero,dHeron] using! h

theorem angle_variation (t e : E) :
    HasDerivAt (dihedral t e) ((angleRate t e : ℝ) / √(disc t : ℝ)) 0 := by
  let i := (pair t).1
  let j := (pair t).2
  have n (a b : J) : dual (cm e 0) a b = (normal a b : ℝ) := by
    rw [cm,zero_smul,add_zero,dual_flat]; rfl
  have x : 0 < (normal i i : ℝ) := by exact_mod_cast (regular t).1
  have y : 0 < (normal j j : ℝ) := by exact_mod_cast (regular t).2.1
  have d : 0 < (normal i i : ℝ) * normal j j - (normal i j : ℝ)^2 := by
    simpa only [disc,i,j,Rat.cast_sub,Rat.cast_mul,Rat.cast_pow] using disc_pos t
  have h := angle_diff (dual_edge e i i) (dual_edge e j j) (dual_edge e i j)
    (by rw [n]; exact x) (by rw [n]; exact y) (by rw [n,n,n]; exact d)
  simp only [n] at h
  unfold angleRate disc
  push_cast
  exact h

def localH (e f : E) : ℝ :=
  ∑ t : E, -deriv (triangleArea t e) 0 * deriv (dihedral t f) 0

theorem hessian_table (e f : E) : 48 * localH e f = (hz e f : ℝ) := by
  have h := congrArg (fun r : ℚ => (r : ℝ)) (entries e f)
  push_cast at h
  rw [← h,localH,Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [(area_variation t e).deriv,(angle_variation t f).deriv]
  have p := disc_pos t
  have r := Real.sqrt_pos.mpr p
  field_simp
  rw [Real.sq_sqrt p.le]
  ring

theorem hessian_symmetric (e f : E) : localH e f = localH f e := by
  apply mul_left_cancel₀ (by norm_num : (48:ℝ) ≠ 0)
  rw [hessian_table,hessian_table,hz_symm]

end Entropic.Foundations.Kuhn
