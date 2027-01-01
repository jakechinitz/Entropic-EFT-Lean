import Entropic.ReggeGraviton.Data

/-! Exact finite sums for a plus polarization at q = (±2π/3,0,0,2π/3).
Write the sixth-root phases in the integer basis (1, exp(iπ/3)). -/
namespace Entropic.Foundations.FiniteCell
open ReggeGraviton
set_option maxRecDepth 100000

def first (n : ℤ) : ℤ := [1,0,-1,-1,0,1].getD (n % 6).toNat 0
def second (n : ℤ) : ℤ := [0,1,1,0,-1,-1].getD (n % 6).toNat 0
def freq (s : ℤ) (v : V4) := s*v.1 + v.2.2.2
def pol (a : V4) := ec a 4 - ec a 7
def coeff (j : Option (Fin 4)) (a b : V4) (x : ℤ) : ℤ :=
  if x = 0 then 0 else match j with
  | none => x * pol a * pol b
  | some i => if b = body i then x * pol a else 0
def disp (j : Option (Fin 4)) (a r b t : V4) : V4 :=
  match j with
  | none => DA a r b t
  | some _ => DB a r t

def total (s : ℤ) (j : Option (Fin 4)) (u : ℤ → ℤ) :=
  fastSum fun a r b t x =>
    let y := coeff j a b x
    if y = 0 then 0 else y * u (freq s (disp j a r b t))

theorem forward_A : total 1 none first = -192 ∧ total 1 none second = 0 := by decide +kernel
theorem backward_A : total (-1) none first = -192 ∧ total (-1) none second = 0 := by decide +kernel

theorem forward_B : ∀ j : Fin 4, total 1 (some j) first = 0 ∧
    total 1 (some j) second = ![0,-24,24,0] j := by decide +kernel
theorem backward_B : ∀ j : Fin 4, total (-1) (some j) first = ![0,-12,12,0] j ∧
    total (-1) (some j) second = 0 := by decide +kernel

end Entropic.Foundations.FiniteCell
