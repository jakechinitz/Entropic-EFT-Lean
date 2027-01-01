import Entropic.Clock.Infer

/-! If each time step carries a direction (the way records are exported), and that
direction is the same everywhere along each axis, then folds are impossible and the
arrow is fixed. The direction is an input. -/
namespace Entropic.Clock.Grid
open ReggeGraviton Foundations.Slicing
variable {N : Marks} {T : V4 → ℤ}

/-- `E x k` says that records are exported forward along the edge from x in direction k. -/
structure Exports (N : Marks) (T : V4 → ℤ) (E : V4 → Fin 4 → Prop) : Prop where
  agrees : ∀ x k, signal N x k → (E x k ↔ step T k x = 1)
  same : ∀ x k, E x k ↔ E 0 k

theorem no_fold {E} (a : atlas N T) (u : uniform N) (e : Exports N T E) (i : Fin 4)
    (b : activeAt N i) : unfolded T i := by
  intro x
  have p := (u x i).mpr b
  have q := (u (x + axis i) i).mpr b
  have r := e.agrees x i p
  have s := e.agrees (x + axis i) i q
  have f := (read_step a x i).1.mp p
  have g := (read_step a (x + axis i) i).1.mp q
  have h := (read_step a x i).2
  have k := (read_step a (x + axis i) i).2
  have v := (e.same x i).trans (e.same (x + axis i) i).symm
  rw [r, s] at v
  unfold step at *
  by_cases c : T (x + axis i) - T x = 1
  · have := v.mp c; omega
  · have : ¬ T (x + axis i + axis i) - T (x + axis i) = 1 := fun z => c (v.mpr z)
    omega

/-- The clock is now unique up to its origin: no fold assumption and no free sign. -/
theorem arrow {E} (a : atlas N T) (u : uniform N) (l : longSpatial N) (e : Exports N T E) :
    ∃ i j, i ≠ j ∧ mask N i j ∧ E 0 i ∧ ¬ E 0 j ∧
      ∀ x, T x = T 0 + height (difference i j) x := by
  obtain ⟨i,j,ne,m,s,hs,h⟩ := infer_pair a u l (fun i b => no_fold a u e i b)
  have bi : signal N 0 i := (m 0 i).mpr (.inl rfl)
  have bj : signal N 0 j := (m 0 j).mpr (.inr rfl)
  have ci : step T i 0 = s := by
    unfold step; rw [h (0 + axis i), zero_add, component i j i ne]; simp
  have cj : step T j 0 = -s := by
    unfold step; rw [h (0 + axis j), zero_add, component i j j ne]; simp [Ne.symm ne]
  have ei := e.agrees 0 i bi
  have ej := e.agrees 0 j bj
  rw [ci] at ei; rw [cj] at ej
  rcases hs with rfl | rfl
  · exact ⟨i,j,ne,m,ei.mpr rfl,fun z => by have := ej.mp z; omega,fun x => by rw [h x, one_mul]⟩
  · refine ⟨j,i,Ne.symm ne,fun x k => (m x k).trans or_comm,ej.mpr (by norm_num),
      fun z => by have := ei.mp z; omega,fun x => ?_⟩
    rw [h x]
    have neg : height (difference j i) x = - height (difference i j) x := by
      simp only [height, difference, Prod.fst_sub, Prod.snd_sub]; ring
    rw [neg]; ring

end Entropic.Clock.Grid
