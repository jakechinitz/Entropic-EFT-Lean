import Entropic.Foundations.Balance
import Entropic.ReggeGraviton.Symbol

noncomputable section
namespace Entropic.Foundations.Ward
open ReggeGraviton

def edge (i : Fin 15) := types.getD i.val 0
def number (u : V4) : Fin 15 := ⟨types.idxOf u % 15, Nat.mod_lt _ (by decide)⟩

theorem catalogue : ∀ i : Fin 15, number (edge i) = i := by decide +kernel

theorem recover : ∀ p : Fin 24, ∀ e : Fin 10, edge (number (typ p e)) = typ p e := by
  decide +kernel

def value (g : V4 → V4 →+ ℂ) (xs : Bucket) := (xs.map fun x => g x.1 x.2).sum

theorem put_value (g : V4 → V4 →+ ℂ) (d w : V4) (xs : Bucket) :
    value g (put d w xs) = g d w + value g xs := by
  induction xs with
  | nil => simp [put,value]
  | cons kv xs ih =>
    obtain ⟨k,v⟩ := kv
    by_cases h : d = k
    · subst k; simp [value,put,map_add,add_assoc]
    simp only [value] at ih
    simp [value,put,h,ih,add_left_comm]

theorem collect_value (g : V4 → V4 →+ ℂ) (xs : Bucket) :
    value g (collect xs) = value g xs := by
  induction xs with
  | nil => rfl
  | cons dw xs ih =>
    obtain ⟨d,w⟩ := dw
    rw [collect,put_value,ih]
    simp [value]

theorem exact_balance (g : V4 → V4 →+ ℂ) (i : Fin 15) : value g (terms (edge i)) = 0 := by
  rw [← collect_value]
  have b : (collect (terms (edge i))).all (fun z => z.2 == 0) = true := ward_check i
  suffices ∀ xs : Bucket, xs.all (fun z => z.2 == 0) = true → value g xs = 0 from this _ b
  intro xs
  induction xs with
  | nil => simp [value]
  | cons z xs ih =>
    simp only [List.all_cons,Bool.and_eq_true,beq_iff_eq]
    rintro ⟨a,c⟩
    have r := ih c
    simp only [value] at r
    simp [value,r,a]

private theorem flat_eq {α : Type} (g : V4 → V4 →+ ℂ) (d : α) (f : α → Bucket) :
    ∀ (l : List α) (n : ℕ), l.length = n →
      value g (l.flatMap f) = ∑ i : Fin n, value g (f (l.getD i.val d))
  | [], _, h => by subst h; simp [value]
  | _ :: _, 0, h => by simp at h
  | a :: l, n+1, h => by
    have v (x y : Bucket) : value g (x ++ y) = value g x + value g y := by
      simp [value]
    rw [List.flatMap_cons,v,Fin.sum_univ_succ,flat_eq g d f l n (by simpa using h)]
    simp

private theorem zip_eq {α β : Type} (g : V4 → V4 →+ ℂ)
    (a : α) (b : β) (f : α × β → Bucket) :
    ∀ (l : List α) (r : List β) (n : ℕ), l.length = n → r.length = n →
      value g ((l.zip r).flatMap f) =
        ∑ i : Fin n, value g (f (l.getD i.val a,r.getD i.val b))
  | [], _, _, h, _ => by subst h; simp [value]
  | _ :: _, _, 0, h, _ => by simp at h
  | _ :: _, [], _+1, _, h => by simp at h
  | x :: l, y :: r, n+1, h, k => by
    have v (u w : Bucket) : value g (u ++ w) = value g u + value g w := by
      simp [value]
    rw [List.zip_cons_cons,List.flatMap_cons,v,Fin.sum_univ_succ,
      zip_eq g a b f l r n (by simpa using h) (by simpa using k)]
    simp

theorem indexed (g : V4 → V4 →+ ℂ) (u : V4) :
    value g (terms u) = ∑ p : Fin 24, ∑ e : Fin 10, ∑ f : Fin 10,
      value g (emit u (typ p e) (base p e) (typ p f) (base p f) (hz e f)) := by
  rw [terms,flat_eq g [] _ simplexData 24 simplexData_length]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [zip_eq g (0,0) [] _ _ hzL 10 (simplexData_rows p) hzL_length]
  refine Finset.sum_congr rfl fun e _ => ?_
  dsimp only
  rw [zip_eq g (0,0) 0 _ _ _ 10 (simplexData_rows p) (hzL_rows e)]
  rfl

end Entropic.Foundations.Ward
