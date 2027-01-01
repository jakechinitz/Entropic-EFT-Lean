import Entropic.Foundations.Slicing

/-! Recover a two-level split from Q.11b's actual triangle multiplicities.
Only triples of distinct local vertices are queried. -/
namespace Entropic.Clock
abbrev V := Fin 5
abbrev Bundles := V → V → V → ℕ
def count (a b c : Bool) : ℕ := if a = b ∧ b = c then 1 else 3
def distinct (i j k : V) := i ≠ j ∧ i ≠ k ∧ j ≠ k
instance (i j k : V) : Decidable (distinct i j k) := by unfold distinct; infer_instance

def fits (N : Bundles) (s : V → Bool) :=
  ∀ i j k, distinct i j k → N i j k = count (s i) (s j) (s k)

theorem monochrome (s : V → Bool) : ∃ i j k, distinct i j k ∧ count (s i) (s j) (s k) = 1 := by
  have check : ∀ a b c d e : Bool, ∃ i j k : V, distinct i j k ∧
      count (![a,b,c,d,e] i) (![a,b,c,d,e] j) (![a,b,c,d,e] k) = 1 := by decide +kernel
  have h : s = ![s 0,s 1,s 2,s 3,s 4] := by funext i; fin_cases i <;> rfl
  rw [h]; exact check _ _ _ _ _

def decode (N : Bundles) (i j : V) (v : V) : Bool :=
  if v = i ∨ v = j then true else decide (N i j v = 1)

theorem recovery {N : Bundles} {s : V → Bool} (h : fits N s) {i j k : V}
    (d : distinct i j k) (a : N i j k = 1) (v : V) :
    decode N i j v = true ↔ s v = s i := by
  rw [h i j k d] at a
  have e : s i = s j := by unfold count at a; split at a <;> simp_all
  unfold decode
  split
  · rename_i z
    rcases z with rfl | rfl <;> simp [e]
  · rename_i z
    rw [h i j v ⟨d.1,fun t => z (.inl t.symm),fun t => z (.inr t.symm)⟩]
    simp [count,e,eq_comm]

theorem split_unique {N : Bundles} {s t : V → Bool} (a : fits N s) (b : fits N t) :
    t = s ∨ t = fun v => !(s v) := by
  obtain ⟨i,j,k,d,p⟩ := monochrome s
  have m := (a i j k d).trans p
  have rel (v : V) : t v = t i ↔ s v = s i :=
    (recovery b d m v).symm.trans (recovery a d m v)
  by_cases h : t i = s i
  · left; funext v
    have r := rel v
    cases tv : t v <;> cases sv : s v <;> cases si : s i <;> simp_all
  right; funext v
  have r := rel v
  cases tv : t v <;> cases sv : s v <;> cases ti : t i <;> cases si : s i <;> simp_all

def level (b : Bool) : ℤ := if b then 1 else 0

structure Chart (N : Bundles) (T : V → ℤ) where
  lo : ℤ
  side : V → Bool
  both : ∃ i j, side i ≠ side j
  reads : fits N side
  height : ∀ i, T i = lo + level (side i)

theorem local_rigidity {N : Bundles} {T U : V → ℤ} (a : Chart N T) (b : Chart N U) :
    (∃ c, ∀ i, U i = T i + c) ∨ (∃ c, ∀ i, U i = -T i + c) := by
  rcases split_unique a.reads b.reads with e|e
  · left; exact ⟨b.lo-a.lo,fun i => by rw [a.height,b.height,e]; omega⟩
  right; refine ⟨b.lo+a.lo+1,fun i => ?_⟩
  rw [a.height,b.height,e]
  cases z : a.side i <;> simp [z,level] <;> ring

theorem no_arrow {N : Bundles} {s : V → Bool} (h : fits N s) :
    fits N (fun i => !(s i)) ∧ s ≠ (fun i => !(s i)) := by
  constructor
  · intro i j k d
    rw [h i j k d]; simp [count]
  intro e
  have q := congrFun e 0
  cases r : s 0 <;> simp [r] at q

end Entropic.Clock
