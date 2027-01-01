import Entropic.Foundations.Shape
import Entropic.Foundations.Hessian

/-! Genuine first variation of a simplex contribution as a function of
the ten squared lengths. Boundary constants can distribute a hinge's
total angle among incident simplices. -/
noncomputable section
namespace Entropic.Foundations.Kuhn
open Matrix Real Filter Topology

def path (A B : M) (x : ℝ) := A + x • B
def areaSlope (A B : M) (i j : F) :=
  if i = j then 0 else
  dHeron (sideA A i j) (sideB A i j) (sideC A i j) (sideA B i j) (sideB B i j) (sideC B i j) /
    (8 * √(heron (sideA A i j) (sideB A i j) (sideC A i j)))

structure Direction (B : M) : Prop where
  symm : Bᵀ = B
  diag : ∀ i, B i i = 0
  border : ∀ i : F, B i.castSucc 5 = 0

def simplexAction (boundary : F → F → ℝ) (A : M) :=
  (∑ i, ∑ j, triangle A i j * (boundary i j - Regge.theta (gram A) i j)) / 2

theorem path_area {A : M} (h : Shape A) (B : M) (i j : F) :
    HasDerivAt (fun t => triangle (path A B t) i j) (areaSlope A B i j) 0 := by
  by_cases e : i = j
  · simp [triangle,e,areaSlope]; exact hasDerivAt_const _ _
  have v (a b : J) : HasDerivAt (fun t => path A B t a b) (B a b) 0 := by
    simpa only [one_mul] using! ((hasDerivAt_id' (0:ℝ)).mul_const (B a b)).const_add (A a b)
  have g := area_diff (v (pick i j 0) (pick i j 1)) (v (pick i j 1) (pick i j 2))
    (v (pick i j 0) (pick i j 2)) (by simp only [path,zero_smul,add_zero]; exact heron_pos h e)
  simp only [path,zero_smul,add_zero] at g
  simp only [triangle,areaSlope,e,ite_false]
  exact g

theorem path_closed {A B : M} (h : Shape A) (b : Direction B) :
    ∀ᶠ t in 𝓝 0, ∀ i, ∑ j, gram (path A B t) i j = 0 := by
  have c : Continuous (path A B) := by unfold path; fun_prop
  have z : (path A B 0).det ≠ 0 := by simpa [path] using h.unit.ne_zero
  filter_upwards [c.matrix_det.continuousAt.eventually_ne z] with t ht
  exact gram_closed (isUnit_iff_ne_zero.mpr ht) (by
    intro i; simp [path,h.border,b.border]) (by simp [path,h.diag,b.diag])

/-- The area-gradient form follows from the nonlinear action, with no
separate angle cancellation or normal-area hypothesis. -/
theorem simplex_variation {A B : M} (h : Shape A) (b : Direction B) (boundary : F → F → ℝ) :
    HasDerivAt (fun t : ℝ => simplexAction boundary (A + t • B))
      ((∑ i, ∑ j, areaSlope A B i j * (boundary i j - Regge.theta (gram A) i j)) / 2) 0 := by
  let N := fun t => gram (path A B t)
  let D := fun i j : F => (dual A * B * dual A) i.castSucc j.castSucc / 2
  have z : path A B 0 = A := by simp [path]
  have a : N 0 = gram A := by simp only [N,z]
  have d : ∀ i j, HasDerivAt (fun t => N t i j) (D i j) 0 :=
    fun i j => dual_variation h.unit B i.castSucc j.castSucc
  have e := Regge.nonlinear_variation (N := N) (x := 0)
    (by rw [a]; exact h.regular) d (path_closed h b) (√(-A.det) / 8)
    (A := fun t => triangle (path A B t))
    (by intro i j; rw [z,a]; exact area_normal h i j) (path_area h B) boundary
  rw [a] at e
  exact e

theorem flat_symm : flatᵀ = flat := by
  have q : ∀ i j : J, dist i j = dist j i := by decide +kernel
  ext i j
  exact congrArg (fun a : ℚ => (a:ℝ)) (q j i)

theorem flat_det : flat.det = -16 := by
  let σ := chart 3 4 (by decide)
  have e : (flat.submatrix σ σ).toBlocks₁₁ = triCM 1 1 2 := by
    ext i j
    change (dist (pick 3 4 i) (pick 3 4 j) : ℝ) = _
    fin_cases i <;> fin_cases j <;> norm_num [triCM,pick,remaining,dist]
  have x := complementary flat flat_unit flat_symm σ 1 1 2 e
  change -flat.det * (dual flat 3 3 * dual flat 4 4 - dual flat 3 4 ^ 2) = _ at x
  rw [dual_flat] at x
  norm_num [base,normal,heron] at x
  linarith

theorem flat_shape : Shape flat := by
  have b : ∀ i : F, dist i.castSucc 5 = 1 ∧ 0 < normal i.castSucc i.castSucc := by decide +kernel
  have r : ∀ i j : F, i ≠ j → 0 <
      normal i.castSucc i.castSucc * normal j.castSucc j.castSucc - normal i.castSucc j.castSucc ^ 2 := by
    decide +kernel
  refine ⟨flat_symm,?_,?_,by rw [flat_det]; norm_num,?_,?_⟩
  · intro i; simp [flat,show dist i i = 0 from (show ∀ j, dist j j = 0 by decide +kernel) i]
  · intro i; simp [flat,(b i).1]
  · intro i; rw [gram,dual_flat]; simp only [base,Matrix.of_apply]; exact_mod_cast (b i).2
  · intro i j ne; simp only [gram,dual_flat,base,Matrix.of_apply]; exact_mod_cast r i j ne

theorem edge_direction (e : E) : Direction (slopeM e) := by
  have a : ∀ f : E, (∀ i j : J, changeAt f i j = changeAt f j i) ∧
      (∀ i, changeAt f i i = 0) ∧ ∀ i : F, changeAt f i.castSucc 5 = 0 := by decide +kernel
  refine ⟨?_,?_,?_⟩
  · ext i j; exact congrArg (fun x : ℚ => (x:ℝ)) ((a e).1 j i)
  · intro i; simp [slopeM,(a e).2.1]
  · intro i; simp [slopeM,(a e).2.2]

end Entropic.Foundations.Kuhn
