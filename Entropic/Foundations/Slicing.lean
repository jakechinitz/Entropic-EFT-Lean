import Entropic.Foundations.Balance
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Integer linear clocks on the regular complex. A one-layer time
changes by at most one on every edge. Its orthogonal reflection
must send unoriented edges to unoriented edges. -/
namespace Entropic.Foundations.Slicing
open ReggeGraviton
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

def height (u v : V4) : ℤ :=
  u.1*v.1 + u.2.1*v.2.1 + u.2.2.1*v.2.2.1 + u.2.2.2*v.2.2.2

def short (u : V4) := Ward.types.all fun v => decide (|height u v| ≤ 1)

/-- Multiply the Euclidean reflection by the squared norm to avoid division. -/
def image (u v : V4) := height u u • v - (2 * height u v) • u

def preserves (u : V4) := Ward.types.all fun v => Ward.types.any fun w =>
  image u v == height u u • w || image u v == -(height u u • w)

def difference (i j : Fin 4) := unit i.val - unit j.val

def candidate (u : V4) := u ≠ 0 ∧ short u = true ∧ preserves u = true
instance (u : V4) : Decidable (candidate u) := by unfold candidate; infer_instance

def decode (a : Fin 3) := (a.val : ℤ) - 1

theorem small : ∀ a b c d : Fin 3,
    let u : V4 := (decode a,decode b,decode c,decode d)
    candidate u → ∃ i j : Fin 4, i ≠ j ∧ u = difference i j := by decide +kernel

theorem converse : ∀ i j : Fin 4, i ≠ j → candidate (difference i j) := by decide +kernel

theorem classification (u : V4) :
    candidate u ↔ ∃ i j : Fin 4, i ≠ j ∧ u = difference i j := by
  constructor
  · intro h
    have b := List.all_eq_true.mp h.2.1
    have bound (z : ℤ) (hz : |z| ≤ 1) : ∃ a : Fin 3, z = decode a := by
      rw [abs_le] at hz
      refine ⟨⟨(z+1).toNat,by omega⟩,?_⟩
      unfold decode; simp; omega
    obtain ⟨a,ha⟩ := bound u.1 (by simpa [height,unit] using b (unit 0) (by decide))
    obtain ⟨c,hc⟩ := bound u.2.1 (by simpa [height,unit] using b (unit 1) (by decide))
    obtain ⟨d,hd⟩ := bound u.2.2.1 (by simpa [height,unit] using b (unit 2) (by decide))
    obtain ⟨e,he⟩ := bound u.2.2.2 (by simpa [height,unit] using b (unit 3) (by decide))
    have eq : u = (decode a,decode c,decode d,decode e) := by rw [← ha,← hc,← hd,← he]
    rw [eq] at h ⊢
    exact small a c d e h
  · rintro ⟨i,j,h,rfl⟩; exact converse i j h

def mirror (u v : V4) := v - height u v • u

theorem mirror_cell : ∀ i j : Fin 4, i ≠ j → ∀ p : Fin 24, ∃ q : Fin 24,
    ∀ m : Fin 5, mirror (difference i j) (vert p.val m.val) = vert q.val m.val := by
  decide +kernel

theorem range_check : ∀ i j : Fin 4, ∀ p : Fin 24, ∀ m n : Fin 5,
    height (difference i j) (vert p.val m.val) -
    height (difference i j) (vert p.val n.val) ≤ 1 := by decide +kernel

theorem add (u v w : V4) : height u (v+w) = height u v + height u w := by
  simp [height]; ring

theorem squared : ∀ i j : Fin 4, i ≠ j → height (difference i j) (difference i j) = 2 := by
  decide +kernel

theorem reversed {u : V4} (h : candidate u) (v : V4) : height u (mirror u v) = -height u v := by
  obtain ⟨i,j,ne,rfl⟩ := (classification u).mp h
  have e : ∀ a : V4, height a (mirror a v) = height a v - height a v * height a a := by
    intro a; simp [height,mirror]; ring
  rw [e,squared i j ne]; ring

theorem twice {u : V4} (h : candidate u) (v : V4) : mirror u (mirror u v) = v := by
  rw [mirror,reversed h,mirror,neg_smul,sub_neg_eq_add,sub_add_cancel]

theorem no_crossing {u : V4} (h : candidate u) (x : V4) (p : Fin 24) :
    (∀ m : Fin 5, 0 ≤ height u (x + vert p.val m.val)) ∨
    (∀ m : Fin 5, height u (x + vert p.val m.val) ≤ 0) := by
  obtain ⟨i,j,_,rfl⟩ := (classification u).mp h
  simp only [add]
  by_cases k : ∀ m : Fin 5, 0 ≤ height (difference i j) x + height (difference i j) (vert p.val m.val)
  · exact Or.inl k
  obtain ⟨n,hn⟩ := not_forall.mp k
  right; intro m
  have := range_check i j p m n
  omega

end Entropic.Foundations.Slicing
