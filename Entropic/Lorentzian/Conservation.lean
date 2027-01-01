import Entropic.Lorentzian.Geometry

/-! EFT conventions for C11-46, C13-03 and O.3. All tensors have one raised
index in an orthonormal frame. The source normalization κ is constant. -/
noncomputable section
namespace Entropic.Lorentzian.EFT
open FieldTheory.Cartan FieldTheory.Cartan.Contractions FieldTheory.Cartan.FieldVacuum
open Single FixedLambda ExpandingCylinder Gravity

abbrev Stress := Point → Idx → Idx → ℝ
def RegularStress (v : Patch) (T : Stress) :=
  ∀ x ∈ v.U, ∀ i j, DifferentiableAt ℝ (fun y => T y i j) x

variable {v : Patch} {T : Stress} {κ : ℝ}

theorem scale_div (κ : ℝ) (d : RegularStress v T) {x : Point} (hx : x ∈ v.U) (j : Idx) :
    divergence v (κ • T) x j = κ * divergence v T x j := by
  unfold divergence along
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply,smul_eq_mul,fderiv_const_mul (d x hx i j),
    smul_apply,mul_add,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- C11-46. In physical units κ = 8πG/c⁴. -/
theorem matter_conservation (g : Smooth v) (hk : κ ≠ 0) (Λ : ℝ)
    (eq : Sourced v (fun _ => Λ) (κ • T)) (d : RegularStress v T) :
    ∀ x ∈ v.U, ∀ j, divergence v T x j = 0 := by
  have d' : RegularStress v (κ • T) := fun x hx i j => (d x hx i j).const_mul κ
  intro x hx j
  have a := (matter g eq d').mp ⟨Λ,fun _ _ => rfl⟩ x hx j
  rw [scale_div κ d hx] at a
  exact (mul_eq_zero.mp a).resolve_left hk

/-- O.3. With a separately conserved ordinary sector M, only the capacity
stress C supplies the gradient of V. The constant offset may be arbitrary. -/
theorem capacity_exchange (g : Smooth v) (hk : κ ≠ 0) (Λ : ℝ)
    {M C : Stress} {V : Point → ℝ}
    (eq : Sourced v (fun y => Λ + κ * V y) (κ • (M + C)))
    (dm : RegularStress v M) (dc : RegularStress v C)
    (dv : ∀ x ∈ v.U, DifferentiableAt ℝ V x)
    (ordinary : ∀ x ∈ v.U, ∀ j, divergence v M x j = 0) :
    ∀ x ∈ v.U, ∀ j, divergence v C x j = along v.E j V x := by
  intro x hx j
  have dt : RegularStress v (M+C) := fun y hy i k => (dm y hy i k).fun_add (dc y hy i k)
  have a := (exchange g eq hx (fun i k => (dt x hx i k).const_mul κ) j).2
  have add : divergence v (M+C) x j = divergence v M x j + divergence v C x j := by
    unfold divergence along
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply,fderiv_fun_add (dm x hx i j) (dc x hx i j),
      add_apply]
    rw [add_add_add_comm]
    congr 1
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [scale_div κ dt hx,add,ordinary x hx j,zero_add] at a
  apply mul_left_cancel₀ hk
  rw [a]
  unfold along
  rw [fderiv_const_add, fderiv_const_mul (dv x hx)]
  rfl

def stressTrace (T : Stress) (x : Point) := ∑ i, T x i i
def lambdaField (v : Patch) (κ : ℝ) (T : Stress) (x : Point) :=
  (scalarCurvature v x + κ * stressTrace T x) / 4

/-- C13-03. The trace-free equation and conservation give a single Λ
throughout the connected chart, including for nonzero matter trace. -/
theorem unimodular (g : Smooth v) (κ : ℝ) (d : RegularStress v T)
    (tf : ∀ x ∈ v.U, ∀ i j, mixedRicci (curvature v.E v.Γ x) i j -
      (if i = j then scalarCurvature v x / 4 else 0) =
      κ * (T x i j - (if i = j then stressTrace T x / 4 else 0)))
    (cons : ∀ x ∈ v.U, ∀ j, divergence v T x j = 0) :
    ∃ Λ : ℝ, (∀ x ∈ v.U, scalarCurvature v x + κ * stressTrace T x = 4 * Λ) ∧
      Sourced v (fun _ => Λ) (κ • T) := by
  have eq : Sourced v (lambdaField v κ T) (κ • T) := by
    intro x hx i j
    have q := tf x hx i j
    simp only [einsteinTensor,lambdaField,Pi.smul_apply,smul_eq_mul]
    split_ifs at q ⊢ <;> linarith
  obtain ⟨Λ,c⟩ := (matter g eq (fun x hx i j => (d x hx i j).const_mul κ)).mpr
    (fun x hx j => by rw [scale_div κ d hx,cons x hx j,mul_zero])
  refine ⟨Λ,fun x hx => ?_,fun x hx i j => ?_⟩
  · have a := c x hx; unfold lambdaField at a; linarith
  · rw [← c x hx]; exact eq x hx i j

end Entropic.Lorentzian.EFT
