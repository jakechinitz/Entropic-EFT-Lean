import Entropic.Clock.Infer
import Mathlib.Basic.Real.Basic

/-! Nonvacuity and degeneracies of the labelled regular test. -/
namespace Entropic.Clock.Grid
open ReggeGraviton Foundations.Slicing
def raw (i j : Fin 4) (p : Cell) (v : V) := height (difference i j) (vert p.val v.val)
def bottom (i j : Fin 4) (p : Cell) : ℤ :=
  if ([0,1,2,3,4] : List V).any (fun v => raw i j p v < 0) then -1 else 0
def bit (i j : Fin 4) (p : Cell) (v : V) : Bool := decide (raw i j p v ≠ bottom i j p)
def labels (i j : Fin 4) : Marks := fun _ p a b c =>
  count (bit i j p a) (bit i j p b) (bit i j p c)
def time (i j : Fin 4) := height (difference i j)

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
theorem table : ∀ i j : Fin 4, i ≠ j → ∀ p : Cell,
    (∃ m n, bit i j p m ≠ bit i j p n) ∧
    ∀ v, raw i j p v = bottom i j p + level (bit i j p v) := by decide +kernel

variable {i j : Fin 4}
theorem allowed (ne : i ≠ j) : atlas (labels i j) (time i j) := by
  intro x p
  refine ⟨⟨time i j x + bottom i j p, bit i j p,(table i j ne p).1,
    fun _ _ _ _ => rfl,fun v => ?_⟩⟩
  simp only [time,Function.comp_apply,atV,add,add_assoc]
  exact congrArg (height (difference i j) x + ·) ((table i j ne p).2 v)

theorem pattern (ne : i ≠ j) : mask (labels i j) i j := by
  intro x k
  rw [(read_step (allowed ne) x k).1,step,time,add,component i j k ne]
  split
  · simp_all
  split <;> simp_all

theorem same_end : longSpatial (labels i j) := by
  obtain ⟨a,b,c,h,e⟩ := monochrome (bit i j 0)
  refine ⟨a,b,c,h,e,?_⟩
  have f : fits (labels i j 0 0) (bit i j 0) := fun _ _ _ _ => rfl
  have q : bit i j 0 0 = bit i j 0 4 :=
    (show ∀ r s : Fin 4, bit r s 0 0 = bit r s 0 4 by decide +kernel) i j
  apply Bool.eq_iff_iff.mpr
  rw [recovery f h e,recovery f h e,q]

theorem straight (ne : i ≠ j) : unfolded (time i j) i := by
  intro x
  simp [time,add,component i j i ne]
  omega

theorem read_back (ne : i ≠ j) {T : V4 → ℤ}
    (h : atlas (labels i j) T) (f : unfolded T i) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ∀ x, T x = T 0 + s * time i j x :=
  selection h (pattern ne) ne f

/-- Each of the six axes has identical simplex-type totals. -/
def splitSize (i j : Fin 4) (p : Cell) :=
  (([0,1,2,3,4] : List V).filter (bit i j p)).length

theorem histogram : ∀ i j : Fin 4, i ≠ j →
    ([1,2,3,4] : List ℕ).map (fun n =>
      ((List.finRange 24).filter fun p => splitSize i j p == n).length) = [6,6,6,6] := by
  decide +kernel

/-- Local triangle data alone cannot detect a clock folded modulo two. -/
theorem folded {N : Marks} {T : V4 → ℤ} (a : atlas N T) :
    atlas N (fun x => T x % 2) := by
  intro x p
  obtain ⟨c⟩ := a x p
  obtain ⟨r,s,h⟩ := c.both
  by_cases e : c.lo % 2 = 0
  · refine ⟨⟨0,c.side,⟨r,s,h⟩,c.reads,fun k => ?_⟩⟩
    change (T ∘ atV x p) k % 2 = _
    rw [c.height]
    cases c.side k <;> simp [level] <;> omega
  refine ⟨⟨0,(fun v => !(c.side v)),⟨r,s,by simp [h]⟩,(no_arrow c.reads).1,fun k => ?_⟩⟩
  change (T ∘ atV x p) k % 2 = _
  rw [c.height]
  cases c.side k <;> simp [level] <;> omega

theorem fold_fails (ne : i ≠ j) : ¬ unfolded (fun x => time i j x % 2) i := by
  intro f
  apply f 0
  simp only [time,add,component i j i ne,ite_true]
  omega

/-- The native lengths cannot be obtained by a uniform rescaling of the
Kuhn metric. A unit step in direction 0 crosses, a unit step in 2 does not. -/
theorem unequal_metrics :
    ¬ ∃ a : ℝ, ∀ k, a * (height (axis k) (axis k) : ℝ) =
      if time 0 1 (axis k) = 0 then 1 else 7 := by
  rintro ⟨a,h⟩
  have p := h 0
  have q := h 2
  norm_num [time,difference,axis,unit,height] at p q
  exact absurd (p.symm.trans q) (by norm_num)

end Entropic.Clock.Grid
