import Entropic.Clock.Metric
import Mathlib.Algebra.BigOperators.Field

/-! The unique unit-time normal points between slice barycenters.
At negative mixed square length there is exactly one negative direction
and the zero-time hyperplane remains positive. -/
noncomputable section
namespace Entropic.Clock.Metric
variable {s : V → Bool}
def top (s : V → Bool) := ∑ i, high s i
def bottom (s : V → Bool) := ∑ i, low s i
def normal (s : V → Bool) : Vec := fun i => high s i / top s - low s i / bottom s
def lapse (s : V → Bool) (a : ℝ) := a-1+(1/top s+1/bottom s)/2
def proper (s : V → Bool) := ∃ i j, s i ≠ s j

theorem numbers (p : proper s) :
    (top s = 1 ∧ bottom s = 4) ∨ (top s = 2 ∧ bottom s = 3) ∨
    (top s = 3 ∧ bottom s = 2) ∨ (top s = 4 ∧ bottom s = 1) := by
  let f (i : V) : ℕ := if s i then 1 else 0
  have c : 1 ≤ ∑ i, f i ∧ ∑ i, f i ≤ 4 := by
    have e : ∀ a b c d e : Bool,
        (∃ i j : V, ![a,b,c,d,e] i ≠ ![a,b,c,d,e] j) →
        let l := (List.finRange 5).map fun i => if ![a,b,c,d,e] i then 1 else (0:ℕ)
        1 ≤ l.sum ∧ l.sum ≤ 4 := by decide +kernel
    have v : s = ![s 0,s 1,s 2,s 3,s 4] := by funext i; fin_cases i <;> rfl
    unfold proper at p
    rw [v] at p
    have b := e _ _ _ _ _ p
    simp only [Fin.sum_univ_succ]
    simpa [List.finRange_succ,f,add_assoc] using! b
  have t : top s = ((∑ i, f i : ℕ) : ℝ) := by
    simp only [top,Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ => by cases e : s i <;> simp [high,f,e]
  have b : bottom s = 5 - top s := by
    simp [bottom,low,Finset.sum_sub_distrib,top]
  have k : (∑ i, f i) = 1 ∨ (∑ i, f i) = 2 ∨ (∑ i, f i) = 3 ∨ (∑ i, f i) = 4 := by omega
  rcases k with h|h|h|h <;> norm_num [b,t,h]

theorem nonzero (p : proper s) : top s ≠ 0 ∧ bottom s ≠ 0 := by
  rcases numbers p with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩ <;> norm_num [a,b]

theorem normal_tangent (p : proper s) : tangent (normal s) := by
  unfold tangent normal
  rw [Finset.sum_sub_distrib,← Finset.sum_div,← Finset.sum_div]
  change top s / top s - bottom s / bottom s = _
  rw [div_self (nonzero p).1,div_self (nonzero p).2,sub_self]

theorem unit_time (p : proper s) : dt s (normal s) = 1 := by
  have e (i : V) : normal s i * high s i = high s i / top s := by
    cases a : s i <;> simp [normal,low,high,a]
  simp only [dt,e,← Finset.sum_div]
  exact div_self (nonzero p).1

theorem dot_normal {v : Vec} (h : tangent v) :
    ∑ i, v i * normal s i = dt s v * (1/top s + 1/bottom s) := by
  simp only [normal,mul_sub,← mul_div_assoc,Finset.sum_sub_distrib,← Finset.sum_div]
  change dt s v / top s - ds s v / bottom s = _
  rw [ds_eq s h]; ring

theorem decomposition (p : proper s) (a : ℝ) {v : Vec} (h : tangent v) :
    form s a v = (∑ i, (v i - dt s v * normal s i)^2)/2 + lapse s a * dt s v ^ 2 := by
  have w : (∑ i, normal s i ^ 2) = 1/top s + 1/bottom s := by
    simpa only [sq,unit_time p,one_mul] using (dot_normal (s := s) (normal_tangent p))
  have e (i : V) : (v i - dt s v * normal s i)^2 =
      v i^2 - 2*dt s v*(v i*normal s i) + (dt s v)^2 * normal s i^2 := by ring
  rw [formula s _ h]
  simp only [e,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,dot_normal h,w,lapse]
  ring

theorem normal_length (p : proper s) (a : ℝ) : form s a (normal s) = lapse s a := by
  rw [decomposition p a (normal_tangent p),unit_time p]; simp

theorem causal (p : proper s) : form s (-7) (normal s) = -59/8 ∨
    form s (-7) (normal s) = -91/12 := by
  rw [normal_length p]
  rcases numbers p with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩ <;> norm_num [lapse,a,b]

theorem sign_choice (p : proper s) {a : ℝ} (e : |a| = 7) :
    (∃ v, tangent v ∧ form s a v < 0) ↔ a = -7 := by
  constructor
  · rintro ⟨v,h,n⟩
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 7)).mp e with rfl|r
    · rw [formula s _ h] at n
      linarith [sq_nonneg (dt s v),Finset.sum_nonneg (s := Finset.univ) (fun i _ => sq_nonneg (v i))]
    exact r
  rintro rfl
  exact ⟨normal s,normal_tangent p,by rcases causal p with f|f <;> linarith⟩

end Entropic.Clock.Metric
