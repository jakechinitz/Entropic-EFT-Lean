import Mathlib.Tactic.Linarith
import Entropic.ReggeGraviton.Data
import Entropic.Propagation.Rotation

/-! Time selection is a different question from existence of a continuation.
The regular cell is invariant under a cyclic relabeling of all four axes.
The Euclidean continuum norm also has independent sign symmetries. -/
noncomputable section
namespace Entropic.Foundations.Clock
open ReggeGraviton Lorentzian.Symbol

def turn (i : Fin 4) : Fin 4 := i + 1
def order (p : Fin 24) (i : Fin 4) : Fin 4 :=
  ⟨((permList.getD p.val []).getD i.val 0) % 4, Nat.mod_lt _ (by decide)⟩
def orders := Set.range order

theorem exact_orders :
    (∀ p : Fin 24, (permList.getD p.val []).length = 4 ∧
      ∀ i : Fin 4, (order p i).val = (permList.getD p.val []).getD i.val 0) ∧
    (∀ p q : Fin 24, (∀ i, order p i = order q i) → p = q) ∧
    (∀ p : Fin 24, ∀ i k : Fin 4, order p i = order p k → i = k) := by
  decide +kernel

def rotate (s : Set (Fin 4 → Fin 4)) : Set (Fin 4 → Fin 4) :=
  (fun f => turn ∘ f) '' s

theorem cell_symmetry : rotate orders = orders := by
  have fwd : ∀ p : Fin 24, ∃ r : Fin 24, ∀ i : Fin 4, turn (order p i) = order r i := by
    decide +kernel
  have bwd : ∀ r : Fin 24, ∃ p : Fin 24, ∀ i : Fin 4, turn (order p i) = order r i := by
    decide +kernel
  apply Set.Subset.antisymm
  · rintro _ ⟨_,⟨p,rfl⟩,rfl⟩
    obtain ⟨r,h⟩ := fwd p
    exact ⟨r,funext fun i => (h i).symm⟩
  · rintro _ ⟨r,rfl⟩
    obtain ⟨p,h⟩ := bwd r
    exact ⟨order p,⟨p,rfl⟩,funext h⟩

/-- Auxiliary data can be arbitrary, as long as the relabeling acts
trivially on it. An independent marking would violate this premise. -/
theorem no_cell_axis {C : Type} (data : C)
    (choose : Set (Fin 4 → Fin 4) → C → Fin 4)
    (equivariant : choose (rotate orders) data = turn (choose orders data)) : False := by
  rw [cell_symmetry] at equivariant
  exact (show ∀ i : Fin 4, i ≠ turn i by decide) _ equivariant

def euclidean (p : V) := ∑ i, p i ^ 2
def flip (i : I) (p : V) : V := fun j => if j = i then -p j else p j
def cycle (p : V) : V := fun i => p (turn i)

theorem norm_flip (i : I) : euclidean ∘ flip i = euclidean := by
  funext p
  change euclidean (flip i p) = euclidean p
  unfold euclidean
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [flip]; split <;> simp

theorem norm_cycle : euclidean ∘ cycle = euclidean := by
  funext p
  change euclidean (cycle p) = _
  norm_num [euclidean,cycle,turn,Fin.sum_univ_four]; ring

/-- Even an unoriented invariant real time line is impossible for this
continuum datum. Equality of lines means equality up to sign for unit vectors. -/
theorem no_invariant_line (v : V)
    (f : ∀ i, flip i v = v ∨ flip i v = -v) (c : cycle v = v ∨ cycle v = -v) : v = 0 := by
  funext i
  by_contra ne
  change v i ≠ 0 at ne
  have diff : turn i ≠ i := (show ∀ j : I, turn j ≠ j by decide) i
  have zero : v (turn i) = 0 := by
    rcases f i with a|a
    · have z := congrFun a i
      simp only [flip,ite_true] at z
      exact (ne (by linarith)).elim
    · have z := congrFun a (turn i)
      simp only [flip,ite_eq_right diff,Pi.neg_apply] at z
      linarith
  rcases c with k|k
  · exact ne ((congrFun k i).symm.trans zero)
  · have t : -v i = 0 := (congrFun k i).symm.trans zero
    exact ne (neg_eq_zero.mp t)

def continuedNorm (i : I) (p : V) := euclidean p - 2*p i ^ 2

theorem chosen_norm (p : V) : continuedNorm 0 p = dot p p := by
  norm_num [continuedNorm,euclidean,dot,sign,Fin.sum_univ_four]; ring

theorem different_cones : ∃ p : V, continuedNorm 0 p = 0 ∧ continuedNorm 2 p ≠ 0 := by
  refine ⟨![1,1,0,0],?_⟩
  norm_num [continuedNorm,euclidean,Fin.sum_univ_four]

end Entropic.Foundations.Clock
