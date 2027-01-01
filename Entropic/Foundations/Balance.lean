import Entropic.ReggeGraviton.Data

/-! Finite Bloch Ward certificate. Contributions at both endpoints of a
translated edge must cancel separately for every relative displacement.
All arithmetic in this file is over the integers. -/
namespace Entropic.Foundations.Ward
open ReggeGraviton
set_option maxRecDepth 100000

abbrev Bucket := List (V4 × V4)
def put (d w : V4) : Bucket → Bucket
  | [] => [(d,w)]
  | (k,v)::xs => if d = k then (k,w+v)::xs else (k,v)::put d w xs

def collect : Bucket → Bucket
  | [] => []
  | (d,w)::xs => put d w (collect xs)

def emit (u a r v t : V4) (x : ℤ) : Bucket :=
  if a = u ∧ x ≠ 0 then
    [(t-r+v,x • v),(t-r,-(x • v))] else []

def terms (u : V4) : Bucket :=
  simplexData.flatMap fun S => (S.zip hzL).flatMap fun er =>
    (S.zip er.2).flatMap fun fx =>
      emit u er.1.1 er.1.2 fx.1.1 fx.1.2 fx.2

def types : List V4 :=
  [(1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1),
   (1,1,0,0),(1,0,1,0),(1,0,0,1),(0,1,1,0),(0,1,0,1),(0,0,1,1),
   (1,1,1,0),(1,1,0,1),(1,0,1,1),(0,1,1,1),(1,1,1,1)]

theorem types_cover : ∀ p : Fin 24, ∀ e : Fin 10, typ p e ∈ types := by decide +kernel

def balanced (u : V4) := (collect (terms u)).all (fun z => z.2 == 0)

theorem ward_check : ∀ i : Fin 15, balanced (types.getD i.val 0) = true := by decide +kernel

end Entropic.Foundations.Ward
