import Entropic.Clock.Selection

namespace Entropic.Clock.Grid
open ReggeGraviton Foundations.Slicing
variable {N : Marks} {T : V4 → ℤ} {i j : Fin 4}

def uniform (N : Marks) := ∀ x k, signal N x k ↔ signal N 0 k
def activeAt (N : Marks) (k : Fin 4) := signal N 0 k
def longSpatial (N : Marks) :=
  ∃ i j k, distinct i j k ∧ N 0 0 i j k = 1 ∧ decode (N 0 0) i j 0 = decode (N 0 0) i j 4

theorem long_eq (a : atlas N T) (l : longSpatial N) : T (1,1,1,1) = T 0 := by
  obtain ⟨c⟩ := a 0 0
  obtain ⟨i,j,k,d,e,r⟩ := l
  have b := recovery c.reads d e 0
  have f := recovery c.reads d e 4
  rw [r] at b
  have h : c.side 4 = c.side 0 := by
    have q := f.symm.trans b
    revert q
    generalize c.side 4 = x
    generalize c.side 0 = y
    generalize c.side i = z
    decide +revert
  have eq : (T ∘ atV 0 0) 4 = (T ∘ atV 0 0) 0 := by rw [c.height,c.height,h]
  exact eq

theorem two_steps (a : atlas N T) (u : uniform N) (b : activeAt N i)
    (c : activeAt N j) (ne : i ≠ j) (x : V4) : T (x + axis i + axis j) = T x := by
  have e := (read_step a x i).2
  have f := (read_step a (x+axis i) j).2
  have g := (read_step a x i).1.mp ((u _ _).mpr b)
  have h := (read_step a (x+axis i) j).1.mp ((u _ _).mpr c)
  obtain ⟨p,r,s⟩ := pairs i j ne
  obtain ⟨d⟩ := a x p
  have l : T x = d.lo + level (d.side 0) := by simpa [atV,r] using d.height 0
  have z : T (x+axis i+axis j) = d.lo + level (d.side 2) := by
    simpa [atV,s,add_assoc] using d.height 2
  unfold step at *
  cases v : d.side 0 <;> cases w : d.side 2 <;> simp [v,w,level] at l z <;> omega

theorem has_active (a : atlas N T) (u : uniform N) : ∃ i, activeAt N i := by
  by_contra b
  have same (x : V4) (k : Fin 4) : T (x + axis k) = T x := by
    by_contra h
    exact b ⟨k,(u x k).mp ((read_step a x k).1.mpr (sub_ne_zero.mpr h))⟩
  obtain ⟨c⟩ := a 0 0
  obtain ⟨i,j,h⟩ := c.both
  have r := c.height i
  have s := c.height j
  simp only [Function.comp_apply,constant T same] at r s
  cases v : c.side i <;> cases w : c.side j <;> simp [v,w,level] at h r s <;> omega

theorem another (a : atlas N T) (u : uniform N) (l : longSpatial N)
    (b : activeAt N i) : ∃ j, i ≠ j ∧ activeAt N j := by
  by_contra h
  have same (k : Fin 4) (ne : i ≠ k) (x : V4) : T (x+axis k) = T x := by
    by_contra r
    exact h ⟨k,ne,(u x k).mp ((read_step a x k).1.mpr (sub_ne_zero.mpr r))⟩
  have perm : ∀ r : Fin 4, ∃ j k m : Fin 4,
      r ≠ j ∧ r ≠ k ∧ r ≠ m ∧ (1,1,1,1) = axis r + axis j + axis k + axis m := by decide +kernel
  obtain ⟨j,k,m,r,s,t,e⟩ := perm i
  have z := long_eq a l
  rw [e,same m t,same k s,same j r] at z
  have q := (read_step a 0 i).1.mp b
  simp [step,z] at q

theorem infer_pair (a : atlas N T) (u : uniform N) (l : longSpatial N)
    (nf : ∀ i, activeAt N i → unfolded T i) :
    ∃ i j, i ≠ j ∧ mask N i j ∧
      ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ∀ x, T x = T 0 + s * height (difference i j) x := by
  obtain ⟨i,b⟩ := has_active a u
  obtain ⟨j,ne,c⟩ := another a u l b
  have m : mask N i j := by
    intro x k
    rw [u x k]
    constructor
    · intro d
      by_contra e
      obtain ⟨r,s⟩ := not_or.mp e
      apply nf i b 0
      have f := two_steps a u b c ne (0 + axis i + axis k)
      rw [show (0:V4)+axis i+axis k+axis i+axis j = 0+axis i+axis i+axis j+axis k by abel,
        two_steps a u c d (Ne.symm s), two_steps a u b d (Ne.symm r)] at f
      exact f
    · rintro (rfl|rfl)
      · exact b
      exact c
  exact ⟨i,j,ne,m,selection a m ne (nf i b)⟩

end Entropic.Clock.Grid
