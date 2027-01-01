import Entropic.ScalarRecord

/-! Fair comparison of ordered scalar readings with an unknown iid law.
Each block at depth r contains 2^r readings in chronological order. -/
noncomputable section
namespace Entropic.DyadicCoin
open Finset Filter Topology

def Tree (A : Type) : ℕ → Type
  | 0 => A
  | r+1 => Tree A r × Tree A r

variable {A : Type} {r : ℕ}

@[instance_reducible] def finiteTree (A : Type) [Fintype A] : ∀ r, Fintype (Tree A r)
  | 0 => inferInstanceAs (Fintype A)
  | r+1 =>
    letI : Fintype (Tree A r) := finiteTree A r
    inferInstanceAs (Fintype (Tree A r × Tree A r))

instance [Fintype A] : Fintype (Tree A r) := finiteTree A r

def flat (a : A) : ∀ r, Tree A r
  | 0 => a
  | r+1 => (flat a r, flat a r)

def weight (p : A → ℝ) : ∀ r, Tree A r → ℝ
  | 0 => p
  | r+1 => fun z => weight p r z.1 * weight p r z.2

variable [Fintype A]

def join {B : Type} [Fintype B] (f : B → ℝ) (x y : B) : ℝ :=
  if Fintype.equivFin B x = Fintype.equivFin B y then f x
  else if Fintype.equivFin B x < Fintype.equivFin B y then 1 else -1

def coin (A : Type) [Fintype A] : ∀ r, Tree A r → ℝ
  | 0 => fun _ => 0
  | r+1 => fun z => join (coin A r) z.1 z.2

theorem alternatives (r : ℕ) (z : Tree A r) :
    coin A r z = 0 ∨ coin A r z = 1 ∨ coin A r z = -1 := by
  induction r with
  | zero => exact Or.inl rfl
  | succ r ih =>
    simp only [coin,join]
    split
    · exact ih _
    · split <;> simp

theorem skip_iff (r : ℕ) (z : Tree A r) :
    coin A r z = 0 ↔ ∃ a, z = flat a r := by
  induction r with
  | zero => exact ⟨fun _ => ⟨z,rfl⟩,fun _ => rfl⟩
  | succ r ih =>
    obtain ⟨u,v⟩ := z
    change join (coin A r) u v = 0 ↔ ∃ a, (u,v) = (flat a r,flat a r)
    simp only [join,Equiv.apply_eq_iff_eq,Prod.mk.injEq]
    by_cases h : u = v
    · subst v
      simpa using ih u
    · rw [ite_eq_right ((Fintype.equivFin (Tree A r)).injective.ne h)]
      constructor
      · split <;> norm_num
      · rintro ⟨a,ha,hb⟩
        exact (h (ha.trans hb.symm)).elim

theorem fair (r : ℕ) (p : A → ℝ) :
    (∑ z, weight p r z * coin A r z) = 0 := by
  classical
  induction r generalizing p with
  | zero => simp [coin]
  | succ r ih =>
    let w := weight p r
    let f := coin A r
    let S := fun x y => w x * w y * join f x y
    change (∑ z : Tree A r × Tree A r, S z.1 z.2) = 0
    rw [Fintype.sum_prod_type]
    have h (x y : Tree A r) : S x y + S y x =
        if x = y then 2 * (w x * w x * f x) else 0 := by
      by_cases he : x = y
      · subst y
        simp [S,join,two_mul]
      · have hn := (Fintype.equivFin _).injective.ne he
        rcases lt_or_gt_of_ne hn with hlt|hlt
        · simp [S,join,he,Ne.symm he,hlt,hlt.not_gt]
          ring
        · simp [S,join,he,Ne.symm he,hlt,hlt.not_gt]
          ring
    have hh : (∑ x, ∑ y, (S x y + S y x)) = 0 := by
      simp_rw [h]
      simp only [sum_ite_eq,mem_univ,ite_true,← mul_sum]
      have ew (k : ℕ) (x : Tree A k) : weight (fun a => p a * p a) k x =
          weight p k x * weight p k x := by
        induction k with
        | zero => rfl
        | succ k hk =>
          simp only [weight,hk]
          ring
      have hi := ih (fun a => p a * p a)
      simp_rw [ew] at hi
      exact mul_eq_zero_of_right _ hi
    simp only [sum_add_distrib] at hh
    rw [sum_comm (f := fun x y => S y x)] at hh
    linarith

omit [Fintype A] in
theorem flat_injective (r : ℕ) : Function.Injective (fun a : A => flat a r) := by
  induction r with
  | zero => exact fun _ _ h => h
  | succ r ih =>
    intro a b h
    change (flat a r,flat a r) = (flat b r,flat b r) at h
    exact ih (congrArg Prod.fst h)

omit [Fintype A] in
theorem const_mass (p : A → ℝ) (a : A) (r : ℕ) :
    weight p r (flat a r) = p a ^ (2^r) := by
  induction r with
  | zero => change p a = p a ^ (2^0:ℕ); simp
  | succ r ih => rw [flat,weight,pow_succ,pow_mul,sq]; exact congrArg₂ (· * ·) ih ih

theorem skip (p : A → ℝ) (r : ℕ) :
    (∑ z ∈ univ.filter (fun z => coin A r z = 0), weight p r z) =
      ∑ a, p a ^ (2^r) := by
  classical
  have he : univ.filter (fun z => coin A r z = 0) =
      univ.image (fun a : A => flat a r) := by
    ext z
    simp only [mem_filter,mem_univ,true_and,skip_iff,mem_image]
    exact exists_congr fun a => eq_comm
  rw [he,sum_image (flat_injective r).injOn]
  simp only [const_mass]

theorem vanishes (p : A → ℝ) (hp : ∀ a, 0 ≤ p a) (hlt : ∀ a, p a < 1) :
    Tendsto (fun r => ∑ z ∈ univ.filter (fun z => coin A r z = 0), weight p r z)
      atTop (𝓝 0) := by
  simp_rw [skip]
  simpa using tendsto_finsetSum (s := (univ : Finset A)) (fun a _ =>
    (tendsto_pow_atTop_nhds_zero_of_lt_one (hp a) (hlt a)).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))))

/-- A decoder required to be fair on every iid law must skip every
constant history, by testing point masses. -/
theorem mandatory (r : ℕ) (g : Tree A r → ℝ)
    (hg : ∀ p : A → ℝ, (∀ a, 0 ≤ p a) → ∑ a, p a = 1 →
      (∑ z, weight p r z * g z) = 0)
    (z : Tree A r) (hz : coin A r z = 0) : g z = 0 := by
  classical
  obtain ⟨a,rfl⟩ := (skip_iff r z).mp hz
  let p := fun b => if b = a then (1:ℝ) else 0
  have e (k : ℕ) (x : Tree A k) : weight p k x = if x = flat a k then 1 else 0 := by
    induction k with
    | zero =>
      change (if (x : A) = a then (1:ℝ) else 0) = _
      split <;> split <;> first | rfl | contradiction
    | succ k ih =>
      obtain ⟨u,v⟩ := x
      rw [weight,flat]
      simp only [ih]
      by_cases hu : u = flat a k <;> by_cases hv : v = flat a k
      · subst u; subst v; simp; rfl
      all_goals
        split_ifs <;> try norm_num
        all_goals
          exfalso
          apply (show (u,v) ≠ (flat a k,flat a k) by simp [hu,hv])
          assumption
  have h := hg p (fun a => by simp [p]; split <;> norm_num) (by simp [p])
  simpa [e] using h

end Entropic.DyadicCoin
