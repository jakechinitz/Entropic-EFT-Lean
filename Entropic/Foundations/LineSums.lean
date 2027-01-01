import Entropic.Foundations.CellSums
namespace Entropic.Foundations.FiniteCell
open ReggeGraviton
set_option maxRecDepth 100000

/-- The second profile represents the four changed pair coordinates
01, 02, 13 and 23 when short-edge sinc factors are included. -/
def profile (b : Bool) (v : V4) : ℤ :=
  if b then ec v 1 - ec v 2 + ec v 6 - ec v 8 else pol v

def coefficient (l r : Bool) (j : Option (Fin 4)) (a b : V4) (x : ℤ) : ℤ :=
  if x = 0 then 0 else match j with
  | none => x * profile l a * profile r b
  | some i => if b = body i then x * profile l a else 0

def part (l r : Bool) (s : ℤ) (j : Option (Fin 4)) (u : ℤ → ℤ) :=
  fastSum fun a x b y z =>
    let k := coefficient l r j a b z
    if k = 0 then 0 else k * u (freq s (disp j a x b y))

theorem fa : ∀ l r : Bool, part l r 1 none first =
    (if l = r then -192 else -96) ∧ part l r 1 none second = 0 := by decide +kernel
theorem ba : ∀ l r : Bool, part l r (-1) none first =
    (if l then if r then -768 else -96 else if r then -96 else -192) ∧
    part l r (-1) none second = 0 := by decide +kernel
theorem fb : ∀ j : Fin 4, part true false 1 (some j) first = 0 ∧
    part true false 1 (some j) second = ![0,-48,48,0] j := by decide +kernel
theorem bb : ∀ j : Fin 4, part true false (-1) (some j) first = ![0,48,-48,0] j ∧
    part true false (-1) (some j) second = 0 := by decide +kernel

end Entropic.Foundations.FiniteCell
