import Entropic.Clock.Bundles
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! Native two-length simplex, independent of the flat Kuhn Hessian.
Use barycentric differences v with zero sum, in units of the spatial
edge. Mixed Euclidean square lengths are fixed by the 1:3 bundles.
The sign choice on the mixed edges is tested separately. -/
noncomputable section
namespace Entropic.Clock.Metric

def heron16 (x y z : ℝ) := 2*(x*y+x*z+y*z) - x^2-y^2-z^2
theorem area_ratio (a : ℝ) : heron16 1 a a = 3^2 * heron16 1 1 1 ↔ a = 7 := by
  unfold heron16; constructor <;> intro h <;> nlinarith

abbrev Vec := V → ℝ
def high (s : V → Bool) (i : V) : ℝ := if s i then 1 else 0
def low (s : V → Bool) (i : V) : ℝ := 1 - high s i
def dt (s : V → Bool) (v : Vec) := ∑ i, v i * high s i
def ds (s : V → Bool) (v : Vec) := ∑ i, v i * low s i
def tangent (v : Vec) := ∑ i, v i = 0
def dist2 (s : V → Bool) (a : ℝ) (i j : V) := if i = j then 0 else if s i = s j then 1 else a
def form (s : V → Bool) (a : ℝ) (v : Vec) :=
  -(∑ i, ∑ j, v i * v j * dist2 s a i j) / 2

theorem split (s : V → Bool) (a : ℝ) (i j : V) :
    dist2 s a i j = 1 - (if i = j then 1 else 0) +
      (a-1)*(high s i*low s j + low s i*high s j) := by
  by_cases e : i = j
  · subst j; cases hi : s i <;> simp [dist2,low,high,hi]
  cases hi : s i <;> cases hj : s j <;> simp [dist2,low,high,e,hi,hj]

theorem ds_eq (s : V → Bool) {v : Vec} (h : tangent v) : ds s v = -dt s v := by
  unfold tangent at h
  simp only [ds,dt,low,mul_sub,mul_one,Finset.sum_sub_distrib,h,zero_sub]

theorem formula (s : V → Bool) (a : ℝ) {v : Vec} (h : tangent v) :
    form s a v = (∑ i, v i ^ 2)/2 + (a-1) * dt s v ^ 2 := by
  unfold tangent at h
  have row (i : V) : ∑ j, v i * v j * dist2 s a i j =
      -v i ^ 2 + (a-1)*(v i*high s i*ds s v + v i*low s i*dt s v) := by
    have one (j : V) : v i*v j*dist2 s a i j = v i*v j - (if i = j then v i ^ 2 else 0)
        + (a-1)*(v i*high s i*(v j*low s j)+v i*low s i*(v j*high s j)) := by
      rw [split]
      by_cases e : i = j
      · subst j; simp only [ite_true]; ring
      simp only [e,ite_false]; ring
    simp only [one,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_ite_eq,
      Finset.mem_univ,ite_true,← Finset.mul_sum,h,mul_zero,zero_sub,dt,ds]
  simp only [form,row,Finset.sum_add_distrib,Finset.sum_neg_distrib,← Finset.mul_sum]
  rw [← Finset.sum_mul,← Finset.sum_mul]
  change -(-_ + (a-1)*(dt s v * ds s v + ds s v * dt s v))/2 = _
  rw [ds_eq s h]; ring

theorem rank_one (s : V → Bool) {v : Vec} (h : tangent v) :
    form s 7 v - form s (-7) v = 14 * dt s v ^2 := by
  rw [formula s _ h,formula s _ h]; ring

theorem flip (s : V → Bool) {v : Vec} (h : tangent v) :
    dt (fun i => !(s i)) v = -dt s v := by
  rw [← ds_eq s h]
  exact Finset.sum_congr rfl fun i _ => by cases e : s i <;> simp [high,low,e]

theorem selected_square {N : Bundles} {s u : V → Bool} (p : fits N s) (q : fits N u)
    {v : Vec} (h : tangent v) : dt s v ^ 2 = dt u v ^ 2 := by
  rcases split_unique p q with rfl|rfl
  · rfl
  rw [flip s h,neg_sq]

theorem base_pos {v : Vec} (n : v ≠ 0) : 0 < ∑ i, v i ^ 2 := by
  obtain ⟨i,e⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h; exact n (funext h)
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero e⟩

theorem spatial (s : V → Bool) (a : ℝ) {v : Vec} (h : tangent v) (n : v ≠ 0)
    (z : dt s v = 0) : 0 < form s a v := by
  rw [formula s _ h,z]; linarith [base_pos n]

theorem euclidean (s : V → Bool) {v : Vec} (h : tangent v) (n : v ≠ 0) :
    0 < form s 7 v := by
  rw [formula s _ h]; linarith [base_pos n,sq_nonneg (dt s v)]

end Entropic.Clock.Metric
