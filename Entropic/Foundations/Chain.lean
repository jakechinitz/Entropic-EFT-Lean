import Entropic.ReggeGraviton.Data
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Cast.Lemmas

/-! Exact rational certificates for the chain simplex. Triangle t is
indexed by the opposite vertex pair. The entries of face t are the
three edge numbers (ab,bc,ac) for its ordered vertices a < b < c. -/
namespace Entropic.Foundations.Kuhn
open ReggeGraviton

set_option maxRecDepth 100000
abbrev E := Fin 10
abbrev J := Fin 6
def pair : E → J × J :=
  ![(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]
def face : E → E × E × E :=
  ![(7,9,8),(5,9,6),(4,8,6),(4,7,5),(2,9,3),(1,8,3),(1,7,2),(0,6,3),(0,5,2),(0,4,1)]

theorem pair_order : ∀ i : E, ((pair i).1.val, (pair i).2.val) = edgeEnds.getD i.val (0,0) := by
  decide

theorem complements : ∀ i : E,
    let x := pair (face i).1
    let y := pair (face i).2.1
    let z := pair (face i).2.2
    x.2 = y.1 ∧ z = (x.1,y.2) ∧
    ∀ j : J, j ≠ 5 → ((j = (pair i).1 ∨ j = (pair i).2) ↔
      (j ≠ x.1 ∧ j ≠ x.2 ∧ j ≠ y.2)) := by
  decide +kernel

def dist (i j : J) : ℚ :=
  if i = 5 ∧ j = 5 then 0 else if i = 5 ∨ j = 5 then 1 else
  (i.val - j.val : ℕ) + ((j.val - i.val : ℕ) : ℚ)
def len (i : E) := dist (pair i).1 (pair i).2

def normal : J → J → ℚ :=
  ![![1,-1,0,0,0,-1],![-1,2,-1,0,0,0],![0,-1,2,-1,0,0],
    ![0,0,-1,2,-1,0],![0,0,0,-1,1,-1],![-1,0,0,0,-1,4]]

theorem inverse_check : ∀ i j : J,
    ∑ k, normal i k * dist k j = if i = j then -2 else 0 := by decide +kernel

def changeAt (e : E) (i j : J) : ℚ :=
  if pair e = (i,j) ∨ pair e = (j,i) then 1 else 0

def dn (e : E) (i j : J) :=
  (normal i (pair e).1 * normal (pair e).2 j + normal i (pair e).2 * normal (pair e).1 j) / 2

theorem rate_check : ∀ (e : E) (i j : J),
    (∑ k, (∑ l, normal i l * changeAt e l k) * normal k j) / 2 = dn e i j := by
  decide +kernel

def heron {R : Type} [CommRing R] (a b c : R) := 2*a*b + 2*b*c + 2*a*c - a*a - b*b - c*c
def dHeron {R : Type} [CommRing R] (a b c x y z : R) :=
  2*((b+c-a)*x + (a+c-b)*y + (a+b-c)*z)
def delta (e i : E) : ℚ := if e = i then 1 else 0
def disc (t : E) :=
  normal (pair t).1 (pair t).1 * normal (pair t).2 (pair t).2 - normal (pair t).1 (pair t).2 ^ 2

def areaRate (t e : E) :=
  let r := face t
  dHeron (len r.1) (len r.2.1) (len r.2.2) (delta e r.1) (delta e r.2.1) (delta e r.2.2)

def angleRate (t e : E) :=
  let i := (pair t).1
  let j := (pair t).2
  dn e i j - normal i j / 2 * (dn e i i / normal i i + dn e j j / normal j j)

theorem regular : ∀ t : E, 0 < normal (pair t).1 (pair t).1 ∧
    0 < normal (pair t).2 (pair t).2 ∧ 0 < disc t ∧
    heron (len (face t).1) (len (face t).2.1) (len (face t).2.2) = 4 * disc t := by
  decide +kernel

theorem entries : ∀ e f : E,
    ∑ t, -3 * areaRate t e * angleRate t f / disc t = (hz e f : ℚ) := by
  decide +kernel

end Entropic.Foundations.Kuhn
