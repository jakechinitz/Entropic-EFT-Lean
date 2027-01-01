import Entropic.Clock.Bundles
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-! No linear ansatz for the time function. Infer the active edges from
the unit triangles of translated cells and eliminate folds separately. -/
namespace Entropic.Clock.Grid
open ReggeGraviton Foundations.Slicing
abbrev Cell := Fin 24
def atV (x : V4) (p : Cell) (v : V) := x + vert p.val v.val
def axis (i : Fin 4) := unit i.val
def first (i : Fin 4) : Cell := ![0,6,12,18] i

theorem starts : ∀ i, vert (first i).val 0 = 0 ∧ vert (first i).val 1 = axis i := by decide +kernel
theorem pairs : ∀ i j, i ≠ j → ∃ p : Cell, vert p.val 0 = 0 ∧ vert p.val 2 = axis i + axis j := by
  decide +kernel

abbrev Marks := V4 → Cell → Bundles
def crossing (N : Bundles) : Prop := ∃ i j k, distinct i j k ∧ N i j k = 1 ∧
  decode N i j 0 ≠ decode N i j 1

theorem crosses {N : Bundles} {s : V → Bool} (a : fits N s) :
    crossing N ↔ s 0 ≠ s 1 := by
  have test (i j k : V) (d : distinct i j k) (e : N i j k = 1) :
      decode N i j 0 ≠ decode N i j 1 ↔ s 0 ≠ s 1 := by
    have l := recovery a d e 0
    have r := recovery a d e 1
    revert l r
    generalize decode N i j 0 = u
    generalize decode N i j 1 = v
    generalize s 0 = x
    generalize s 1 = y
    generalize s i = z
    decide +revert
  constructor
  · rintro ⟨i,j,k,d,e,w⟩; exact (test i j k d e).mp w
  intro w
  obtain ⟨i,j,k,d,e⟩ := monochrome s
  have q := (a i j k d).trans e
  exact ⟨i,j,k,d,q,(test i j k d q).mpr w⟩

def atlas (N : Marks) (T : V4 → ℤ) :=
  ∀ x p, Nonempty (Chart (N x p) (T ∘ atV x p))

def signal (N : Marks) (x : V4) (k : Fin 4) := crossing (N x (first k))
def step (T : V4 → ℤ) (i : Fin 4) (x : V4) := T (x + axis i) - T x
variable {N : Marks} {T : V4 → ℤ} {i j : Fin 4}

theorem read_step (a : atlas N T) (x : V4) (i : Fin 4) :
    (signal N x i ↔ step T i x ≠ 0) ∧ (-1 ≤ step T i x ∧ step T i x ≤ 1) := by
  obtain ⟨c⟩ := a x (first i)
  have l : T x = c.lo + level (c.side 0) := by
    simpa [atV,(starts i).1] using c.height 0
  have r : T (x + axis i) = c.lo + level (c.side 1) := by
    simpa [atV,(starts i).2] using c.height 1
  rw [signal,crosses c.reads,step,l,r]
  cases c.side 0 <;> cases c.side 1 <;> simp [level]

def mask (N : Marks) (i j : Fin 4) := ∀ x k, signal N x k ↔ k = i ∨ k = j
def unfolded (T : V4 → ℤ) (i : Fin 4) := ∀ x, T (x + axis i + axis i) ≠ T x

theorem diagonal (a : atlas N T) (m : mask N i j) (ne : i ≠ j) (x : V4) :
    T (x + axis i + axis j) = T x := by
  have e := (read_step a x i).2
  have f := (read_step a (x+axis i) j).2
  have b := (read_step a x i).1.mp ((m _ _).mpr (.inl rfl))
  have c := (read_step a (x+axis i) j).1.mp ((m _ _).mpr (.inr rfl))
  obtain ⟨p,h,k⟩ := pairs i j ne
  obtain ⟨d⟩ := a x p
  have l : T x = d.lo + level (d.side 0) := by simpa [atV,h] using d.height 0
  have r : T (x+axis i+axis j) = d.lo + level (d.side 2) := by
    simpa [atV,k,add_assoc] using d.height 2
  unfold step at *
  cases u : d.side 0 <;> cases v : d.side 2 <;> simp [u,v,level] at l r <;> omega

theorem constant (f : V4 → ℤ) (h : ∀ x i, f (x + axis i) = f x) (x : V4) : f x = f 0 := by
  have extend (y : V4) (i : Fin 4) (n : ℤ) : f (y + n • axis i) = f y := by
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih => rw [add_smul,one_smul,← add_assoc,h,ih]
    | pred n ih =>
      rw [← h (y + _ • axis i) i,add_assoc,sub_smul,one_smul,sub_add_cancel,ih]
  have expand : x = 0 + x.1 • axis 0 + x.2.1 • axis 1 + x.2.2.1 • axis 2 + x.2.2.2 • axis 3 := by
    simp [axis,unit]
  exact (congrArg f expand).trans (by rw [extend,extend,extend,extend])

end Entropic.Clock.Grid
