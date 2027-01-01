import Entropic.Foundations.LineSums
import Entropic.Foundations.FiniteTime

noncomputable section
namespace Entropic.Foundations.FiniteCell
open ReggeGraviton
open scoped ComplexConjugate
attribute [local irreducible] typ base hz simplexData hzL
abbrev E := Fin 10

def test (b : Bool) : (E → ℂ) →ₗ[ℂ] ℂ where
  toFun f := if b then f 1 - f 2 + f 6 - f 8 else f 4 - f 7
  map_add' f g := by cases b <;> simp <;> ring
  map_smul' a f := by cases b <;> simp <;> ring

def probe (l r : Bool) (s : ℤ) (j : Option (Fin 4)) : ℂ :=
  (1 / 48 : ℂ) * ∑ x : Idx,
    (coefficient l r j (typ x.1 x.2.1) (typ x.1 x.2.2) (hz x.2.1 x.2.2) : ℂ) *
      phase (momentum s) (disp j (typ x.1 x.2.1) (base x.1 x.2.1)
        (typ x.1 x.2.2) (base x.1 x.2.2))

theorem evalProbe (l r : Bool) (s : ℤ) (j : Option (Fin 4)) :
    probe l r s j = (1/48 : ℂ) * ((part l r s j first : ℂ) + (part l r s j second : ℂ) * ζ) := by
  unfold probe part
  rw [fastSum_eq,fastSum_eq]
  congr 1
  simp only [Idx,Fintype.sum_prod_type,Int.cast_sum,Finset.sum_mul,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun e _ =>
    Finset.sum_congr rfl fun f _ => ?_
  rw [phase_formula]
  by_cases a : coefficient l r j (typ p e) (typ p f) (hz e f) = 0
  · simp [a]
  simp only [a,ite_false,Int.cast_mul]
  ring

theorem probeA (l r : Bool) (s : ℤ) :
    test l (fun c => test r (fun d => KA c d (momentum s))) = probe l r s none := by
  have eq (a b : V4) (k : ℤ) (p : ℂ) :
      test l (fun c => test r (fun d => (GA c d a b k : ℂ) * p)) =
      (coefficient l r none a b k : ℂ) * p := by
    by_cases h : k = 0
    · simp [GA,h,coefficient,test]
    cases l <;> cases r <;> simp [test,GA,coefficient,h,profile,pol] <;> ring
  have m (b : Bool) (F : E → ℂ) :
      test b (fun c => (1/48:ℂ) * F c) = 1/48 * test b F := map_smul (test b) _ F
  have n (b : Bool) (F : Idx → E → ℂ) :
      test b (fun c => ∑ x, F x c) = ∑ x, test b (F x) := by
    rw [show (fun c => ∑ x, F x c) = ∑ x, F x by funext i; rw [Finset.sum_apply],map_sum]
  simp only [KA,probe,m,n,cA,dA,disp,eq]

theorem probeB (l : Bool) (s : ℤ) (j : Fin 4) :
    test l (fun c => KB c j (momentum s)) = probe l false s (some j) := by
  cases l <;> simp only [test,LinearMap.coe_mk,AddHom.coe_mk,KB,probe,ite_true,ite_false,
    Bool.false_eq_true,← mul_sub,← mul_add,← Finset.sum_sub_distrib,← Finset.sum_add_distrib] <;>
    congr 1 <;> refine Finset.sum_congr rfl fun x _ => ?_
  all_goals
    by_cases h : hz x.2.1 x.2.2 = 0
    · simp [cB,GB,coefficient,h]
    by_cases e : typ x.1 x.2.2 = body j
    · simp [cB,GB,h,e,coefficient,pol,profile,dB,disp]; ring
    simp [cB,GB,coefficient,h,e]

def bilinear (s : ℤ) (l r : Bool) :=
  test l (fun c => test r (fun d => Kred (momentum s) c d))

theorem reduced_probe (s : ℤ) (l r : Bool) :
    bilinear s l r = probe l r s none + 2 * ∑ j : Fin 4,
      probe l false s (some j) * conj (probe r false s (some j)) := by
  rw [← probeA]
  simp only [← probeB]
  have e (x : Bool) (a : E → ℂ) (B : Fin 4 → E → ℂ) :
      test x (fun i => a i + 2 * ∑ j, B j i) = test x a + 2 * ∑ j, test x (B j) := by
    change test x (a + (2:ℂ) • (fun i => ∑ j, B j i)) = _
    rw [map_add,map_smul,smul_eq_mul,show (fun i => ∑ j, B j i) = ∑ j, B j by funext i; rw [Finset.sum_apply],map_sum]
  have d (x : Bool) (z : ℂ) (a : E → ℂ) :
      test x (fun i => z * conj (a i)) = z * conj (test x a) := by
    cases x <;> simp [test] <;> ring
  have c (x : Bool) (z : ℂ) (a : E → ℂ) :
      test x (fun i => a i * z) = test x a * z := by
    cases x <;> simp [test] <;> ring
  simp only [bilinear,Kred,e,d,c]

end Entropic.Foundations.FiniteCell
