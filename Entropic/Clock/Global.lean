import Entropic.Clock.Bundles
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Logic.Relation

/-! Propagation of the locally decoded split. Along a mixed overlap
two different levels are shared. Across a spatial seam, exclude folds
by requiring the two off-slice vertices to be on opposite levels. -/
namespace Entropic.Clock
variable {X C : Type} (cell : C → V → X) (data : C → Bundles)

def localTime (T : X → ℤ) (c : C) := fun i => T (cell c i)

structure Atlas (T : X → ℤ) where
  charts : ∀ c, Chart (data c) (localTime cell T c)

variable {cell data} {T U : X → ℤ}

def join (cell : C → V → X) (T U : X → ℤ) (c d : C) : Prop :=
  ∃ i j k l, cell c i = cell d j ∧ T (cell d j) ≠ T (cell d l) ∧
    (cell c k = cell d l ∨
      (T (cell c k) + T (cell d l) = 2*T (cell c i) ∧
       U (cell c k) + U (cell d l) = 2*U (cell c i)))

def atCell (cell : C → V → X) (T U : X → ℤ) (s a : ℤ) (c : C) :=
  ∀ i, U (cell c i) = s * T (cell c i) + a

theorem propagate (t : Atlas cell data T) (u : Atlas cell data U)
    {s a : ℤ} {c d : C} (h : atCell cell T U s a c) (e : join cell T U c d) :
    atCell cell T U s a d := by
  obtain ⟨i,j,k,l,v,n,m⟩ := e
  have p := h i
  rw [v] at p
  have q : U (cell d l) = s * T (cell d l) + a := by
    rcases m with z|⟨z,w⟩
    · rw [← z]; exact h k
    rw [v] at z w
    rw [p,h k] at w
    linear_combination w - s*z
  rcases local_rigidity (t.charts d) (u.charts d) with ⟨b,f⟩|⟨b,f⟩
  · unfold localTime at f
    have z : (s-1)*(T (cell d j)-T (cell d l)) = 0 := by
      linear_combination f j - f l - p + q
    have r := (mul_eq_zero.mp z).resolve_right (sub_ne_zero.mpr n)
    intro x; rw [show s = 1 by omega,one_mul,f x]
    rw [f j,show s = 1 by omega,one_mul] at p; omega
  · unfold localTime at f
    have z : (s+1)*(T (cell d j)-T (cell d l)) = 0 := by
      linear_combination f j - f l - p + q
    have r := (mul_eq_zero.mp z).resolve_right (sub_ne_zero.mpr n)
    intro x; rw [show s = -1 by omega,neg_one_mul,f x]
    rw [f j,show s = -1 by omega,neg_one_mul] at p; omega

theorem global_rigidity (t : Atlas cell data T) (u : Atlas cell data U)
    (root : C) (cover : ∀ x, ∃ c i, cell c i = x)
    (connected : ∀ c, Relation.ReflTransGen (join cell T U) root c) :
    ∃ s a : ℤ, (s = 1 ∨ s = -1) ∧ ∀ x, U x = s * T x + a := by
  have init : ∃ s a, (s = 1 ∨ s = -1) ∧ atCell cell T U s a root := by
    rcases local_rigidity (t.charts root) (u.charts root) with ⟨a,e⟩|⟨a,e⟩
    · exact ⟨1,a,Or.inl rfl,fun i => by rw [one_mul]; exact e i⟩
    exact ⟨-1,a,Or.inr rfl,fun i => by rw [neg_one_mul]; exact e i⟩
  obtain ⟨s,a,z,h⟩ := init
  have all (c : C) : atCell cell T U s a c := by
    induction connected c with
    | refl => exact h
    | tail _ e ih => exact propagate t u ih e
  refine ⟨s,a,z,fun x => ?_⟩
  obtain ⟨c,i,rfl⟩ := cover x
  exact all c i

end Entropic.Clock
