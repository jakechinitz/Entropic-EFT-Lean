import Entropic.Clock.Grid

namespace Entropic.Clock.Grid
open ReggeGraviton Foundations.Slicing
variable {N : Marks} {T : V4 → ℤ} {i j : Fin 4}

theorem active (a : atlas N T) (m : mask N i j) (x : V4) :
    step T i x = 1 ∨ step T i x = -1 := by
  have u := (read_step a x i).1.mp ((m _ _).mpr (.inl rfl))
  have b := (read_step a x i).2
  omega

theorem idle (a : atlas N T) (m : mask N i j) {k : Fin 4} (l : k ≠ i) (r : k ≠ j)
    (x : V4) : T (x+axis k) = T x := by
  have h := (m x k).not.mpr (not_or.mpr ⟨l,r⟩)
  exact sub_eq_zero.mp (not_not.mp ((read_step a x k).1.not.mp h))

theorem coherent (a : atlas N T) (m : mask N i j) (ne : i ≠ j) (nf : unfolded T i)
    (x : V4) : step T i x = step T i 0 := by
  have forward (y : V4) : step T i (y + axis i) = step T i y := by
    have b := active a m y
    have c := active a m (y+axis i)
    have d := nf y
    unfold step at *
    omega
  refine constant (step T i) (fun y k => ?_) x
  by_cases l : k = i
  · subst k; exact forward y
  by_cases r : k = j
  · subst k
    rw [← forward (y + axis j),add_right_comm]
    unfold step
    rw [show y+axis i+axis j+axis i = y+axis i+axis i+axis j by abel,
      diagonal a m ne (y+axis i),diagonal a m ne y]
  unfold step
  rw [add_right_comm y (axis k),idle a m l r (y+axis i),idle a m l r y]

theorem component : ∀ i j k : Fin 4, i ≠ j →
    height (difference i j) (axis k) = if k = i then 1 else if k = j then -1 else 0 := by
  decide +kernel

/-- The two active directions are read from the channel pattern.
The unknown compatible integer time may initially be nonlinear. -/
theorem selection (a : atlas N T) (m : mask N i j) (ne : i ≠ j) (nf : unfolded T i) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ∀ x, T x = T 0 + s * height (difference i j) x := by
  let s := step T i 0
  refine ⟨s,active a m 0,fun x => ?_⟩
  have eq (y : V4) (k : Fin 4) :
      T (y+axis k) - T y = s * height (difference i j) (axis k) := by
    rw [component i j k ne]
    split
    · rename_i h; subst k; rw [mul_one]; exact coherent a m ne nf _
    · rename_i l; split
      · rename_i r; subst k
        have b : step T i (y+axis j) = s := coherent a m ne nf _
        rw [step,add_right_comm,diagonal a m ne] at b
        omega
      · rename_i r; rw [idle a m l r]; ring
  have t := constant (fun y => T y - s * height (difference i j) y) (by
    intro y k
    rw [add,mul_add]
    have b := eq y k
    omega) x
  have z : height (difference i j) 0 = 0 := by simp [height]
  rw [z,mul_zero] at t
  omega

end Entropic.Clock.Grid
