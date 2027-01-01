import Entropic.Clock.Limit
import Entropic.Foundations.Wick

/-! Passage from transfer correlators to all ordered vacuum moments.
The higher-order hypothesis is a measurable error in the pairing recursion.
It cannot be dropped on the basis of the two-point test. -/
noncomputable section
namespace Entropic.Clock.Test
open Filter Topology Foundations.Bose
variable {ι : Type}

theorem pairing_limit (c : ℕ → Event ι → ℂ) (d : Event ι → ℂ)
    (f : ℕ → List (Event ι) → ℂ) (g : List (Event ι) → ℂ) (xs : List (Event ι))
    (a : ∀ x ∈ xs, Tendsto (fun k => c k x) atTop (𝓝 (d x)))
    (b : ∀ ys, ys.Sublist xs → ys.length < xs.length →
      Tendsto (fun k => f k ys) atTop (𝓝 (g ys))) :
    Tendsto (fun k => pairSum (c k) (f k) xs) atTop (𝓝 (pairSum d g xs)) := by
  induction xs generalizing f g with
  | nil => simp only [pairSum]; exact tendsto_const_nhds
  | cons x xs ih =>
    simp only [pairSum]
    refine ((a x (by simp)).mul (b xs (List.Sublist.cons x (List.Sublist.refl _)) (by simp))).add ?_
    refine ih (fun k ys => f k (x::ys)) (fun ys => g (x::ys))
      (fun y hy => a y (by simp [hy])) ?_
    intro ys sub len
    exact b _ (List.Sublist.cons_cons x sub) (by simpa using len)

def ordered (xs : List (Event ι)) := xs.Pairwise (fun x y => y.2 ≤ x.2)

def defect (c : Event ι → Event ι → ℂ) (f : List (Event ι) → ℂ)
    (x : Event ι) (xs : List (Event ι)) :=
  f (x::xs) - pairSum (c x) f xs

variable [DecidableEq ι]

theorem moments_limit (w : Spectrum ι) {Z : ℝ} (hz : 0 < Z)
    (c : ℕ → Event ι → Event ι → ℂ) (f : ℕ → List (Event ι) → ℂ)
    (normal : ∀ k, f k [] = 1)
    (two : ∀ x y, y.2 ≤ x.2 → Tendsto (fun k => c k x y) atTop
      (𝓝 (twoPoint w Z x.1 y.1 (x.2-y.2))))
    (higher : ∀ x xs, ordered (x::xs) →
      Tendsto (fun k => defect (c k) (f k) x xs) atTop (𝓝 0))
    (xs : List (Event ι)) (ord : ordered xs) :
    Tendsto (fun k => f k xs) atTop (𝓝 (moment w Z xs)) := by
  suffices ∀ n, ∀ ys : List (Event ι), ys.length ≤ n → ordered ys →
      Tendsto (fun k => f k ys) atTop (𝓝 (moment w Z ys)) from this _ xs le_rfl ord
  intro n
  induction n with
  | zero =>
    intro ys len _
    have z : ys = [] := List.length_eq_zero_iff.mp (by omega)
    simp only [z,normal,moment,run,vacuum_bra]; exact tendsto_const_nhds
  | succ n ih =>
    intro ys len l
    cases ys with
    | nil => simp only [normal,moment,run,vacuum_bra]; exact tendsto_const_nhds
    | cons x ys =>
      have p := List.pairwise_cons.mp l
      have q := pairing_limit (fun k => c k x)
        (fun y => twoPoint w Z x.1 y.1 (x.2-y.2)) f (moment w Z) ys
        (fun y hy => two x y (p.1 y hy))
        (fun zs sub small => ih zs (by simp only [List.length_cons] at len; omega)
          (p.2.sublist sub))
      rw [wick_recursion w hz x ys p.1]
      simpa only [defect,sub_add_cancel,zero_add] using (higher x ys l).add q

end Entropic.Clock.Test
