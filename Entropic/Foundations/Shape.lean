import Entropic.Foundations.Minor

/-! Nondegenerate nonlinear squared-length data. The three complementary
vertices and the border are placed first, followed by the omitted pair. -/
noncomputable section
namespace Entropic.Foundations.Kuhn
open Matrix Real Filter Topology
abbrev F := Fin 5

def remaining (i j : F) : List J :=
  [0,1,2,3,4].filter fun a => a != i.castSucc && a != j.castSucc

def pick (i j : F) (k : Fin 4) : J := (remaining i j).getD k.val 5

def index (i j : F) : Split → J
  | .inl a => pick i j a
  | .inr b => if b = 0 then i.castSucc else j.castSucc

theorem pick_border : ∀ i j : F, i ≠ j → pick i j 3 = 5 := by decide +kernel

def chart (i j : F) (ne : i ≠ j) : Split ≃ J :=
  Equiv.ofBijective (index i j) (by
    rw [Fintype.bijective_iff_injective_and_card]
    have inj : ∀ i j : F, i ≠ j → ∀ a b : Split, index i j a = index i j b → a = b := by
      decide +kernel
    exact ⟨fun a b h => inj i j ne a b h,by decide⟩)

structure Shape (A : M) : Prop where
  symm : Aᵀ = A
  diag : ∀ i, A i i = 0
  border : ∀ i : F, A i.castSucc 5 = 1
  neg : A.det < 0
  normal : ∀ i, 0 < gram A i i
  minor : ∀ i j, i ≠ j → 0 < gram A i i * gram A j j - gram A i j ^ 2

theorem Shape.unit {A : M} (h : Shape A) : IsUnit A.det := isUnit_iff_ne_zero.mpr h.neg.ne

theorem Shape.regular {A : M} (h : Shape A) : Regge.Regular (gram A) :=
  ⟨fun i j => dual_symm h.symm h.unit i.castSucc j.castSucc,
    gram_closed h.unit h.border (h.diag _), h.normal,h.minor⟩

def sideA (A : M) (i j : F) := A (pick i j 0) (pick i j 1)
def sideB (A : M) (i j : F) := A (pick i j 1) (pick i j 2)
def sideC (A : M) (i j : F) := A (pick i j 0) (pick i j 2)

theorem face_block {A : M} (h : Shape A) {i j : F} (ne : i ≠ j) :
    (A.submatrix (chart i j ne) (chart i j ne)).toBlocks₁₁ =
      triCM (sideA A i j) (sideB A i j) (sideC A i j) := by
  have sym (x y : J) : A y x = A x y := congrArg (fun B : M => B x y) h.symm
  have b (u : Fin 4) (hu : u ≠ 3) : A (pick i j u) 5 = 1 := by
    have p : ∀ x y : F, x ≠ y → ∀ v : Fin 4, v ≠ 3 → ∃ z : F, pick x y v = z.castSucc := by
      decide +kernel
    obtain ⟨z,hz⟩ := p i j ne u hu
    rw [hz,h.border]
  have c (u : Fin 4) (hu : u ≠ 3) : A 5 (pick i j u) = 1 := (sym _ _).trans (b u hu)
  ext x y
  change A (pick i j x) (pick i j y) = _
  fin_cases x <;> fin_cases y <;>
    norm_num [triCM,sideA,sideB,sideC,h.diag,pick_border i j ne,b,c]
  all_goals exact sym _ _

def triangle (A : M) (i j : F) :=
  if i = j then 0 else area (sideA A i j) (sideB A i j) (sideC A i j)

theorem identity {A : M} (h : Shape A) {i j : F} (ne : i ≠ j) :
    (-A.det) * (gram A i i * gram A j j - gram A i j ^ 2) =
      4 * heron (sideA A i j) (sideB A i j) (sideC A i j) :=
  complementary A h.unit h.symm (chart i j ne) _ _ _ (face_block h ne)

theorem heron_pos {A : M} (h : Shape A) {i j : F} (ne : i ≠ j) :
    0 < heron (sideA A i j) (sideB A i j) (sideC A i j) := by
  have z := mul_pos (neg_pos.mpr h.neg) (h.minor i j ne)
  rw [identity h ne] at z
  linarith

theorem area_normal {A : M} (h : Shape A) (i j : F) :
    triangle A i j = Regge.hinge (√(-A.det) / 8) (gram A) i j := by
  by_cases ne : i = j
  · subst j; simp [triangle,Regge.hinge,pow_two]
  rw [triangle,ite_eq_right ne,area,Regge.hinge]
  have q := congrArg Real.sqrt (identity h ne)
  rw [Real.sqrt_mul (neg_pos.mpr h.neg).le,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),
    show √(4:ℝ) = 2 by rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num] at q
  linear_combination -q / 8

end Entropic.Foundations.Kuhn
