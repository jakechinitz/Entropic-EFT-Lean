import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! C09-63 and C12-30. Fourier symbol on flat Lorentzian spacetime, in trace-reversed
coordinates. The two longitudinal terms in Mostaque, Derivations/Gravity.lean,
linearized_ricci, give the gauge term below after trace reversal. We work directly
with the full symmetric tensor, without fixing harmonic gauge or orienting p. -/
noncomputable section
namespace Entropic.Lorentzian.Symbol
open Module LinearMap
abbrev I := Fin 4
abbrev V := I → ℝ
def symmetric : Submodule ℝ (I → I → ℝ) where
  carrier := {h | ∀ i j, h i j = h j i}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro a b ha hb i j
    exact congrArg₂ (· + ·) (ha i j) (hb i j)
  smul_mem' := by
    intro c a ha i j
    exact congrArg (fun x : ℝ => c * x) (ha i j)

abbrev S := ↥symmetric

private def coords : S ≃ₗ[ℝ] (Fin 10 → ℝ) where
  toFun h := ![h.val 0 0, h.val 0 1, h.val 0 2, h.val 0 3,
    h.val 1 1, h.val 1 2, h.val 1 3, h.val 2 2, h.val 2 3, h.val 3 3]
  invFun x := ⟨![![x 0,x 1,x 2,x 3], ![x 1,x 4,x 5,x 6],
    ![x 2,x 5,x 7,x 8], ![x 3,x 6,x 8,x 9]], by
    intro i j; fin_cases i <;> fin_cases j <;> rfl⟩
  left_inv h := by
    apply Subtype.ext
    funext i j
    fin_cases i <;> fin_cases j <;> first | rfl | exact h.property _ _
  right_inv x := by funext i; fin_cases i <;> rfl
  map_add' x y := by funext i; fin_cases i <;> rfl
  map_smul' c x := by funext i; fin_cases i <;> rfl

theorem dimS : finrank ℝ S = 10 := by rw [coords.finrank_eq]; simp

def sign (i : I) : ℝ := if i = 0 then -1 else 1
def dot (p a : V) : ℝ := ∑ i, sign i * p i * a i
def eta (i j : I) : ℝ := if i = j then sign i else 0

def div (p : V) : S →ₗ[ℝ] V where
  toFun h j := ∑ i, sign i * p i * h.val i j
  map_add' h k := by
    funext j
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c h := by
    funext j
    simp [Finset.mul_sum,mul_left_comm]

/-- Trace reversal of p ⊗ a + a ⊗ p. -/
def gauge (p : V) : V →ₗ[ℝ] S where
  toFun a := ⟨fun i j => p i * a j + p j * a i - eta i j * dot p a, by
    intro i j
    by_cases e : i = j
    · subst i; rfl
    · simp [eta,e,Ne.symm e,add_comm]⟩
  map_add' a b := by
    apply Subtype.ext; funext i j
    simp [dot,mul_add, Finset.sum_add_distrib]; ring
  map_smul' c a := by
    apply Subtype.ext; funext i j
    have hd : dot p (c • a) = c * dot p a := by simp [dot,Finset.mul_sum,mul_left_comm]
    change p i * (c * a j) + p j * (c * a i) - eta i j * dot p (c • a) =
      c * (p i * a j + p j * a i - eta i j * dot p a)
    rw [hd]; ring

theorem div_gauge (p a : V) : div p (gauge p a) = dot p p • a := by
  funext j
  have sj : sign j * sign j = 1 := by unfold sign; split <;> norm_num
  change (∑ i, sign i * p i * (p i * a j + p j * a i - eta i j * dot p a)) =
    dot p p * a j
  have z : (∑ i, sign i * p i * (eta i j * dot p a)) = p j * dot p a := by
    rw [Finset.sum_eq_single j]
    · unfold eta; rw [ite_eq_left rfl]; linear_combination p j * dot p a * sj
    · intro i _ h; simp [eta,h]
    · simp
  simp only [mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib,z]
  have aux : (∑ i, sign i * p i * (p j * a i)) = p j * dot p a := by
    unfold dot; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
  rw [aux,add_sub_cancel_right]
  unfold dot; rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intros; ring

/-- Twice the linearized Einstein symbol on trace-reversed perturbations. -/
def einstein (p : V) : S →ₗ[ℝ] S :=
  dot p p • LinearMap.id - (gauge p).comp (div p)

theorem apply_symbol (p : V) (h : S) :
    einstein p h = dot p p • h - gauge p (div p h) := rfl

/-- Linear Ward identity, without a gauge condition. -/
theorem ward (p : V) (h : S) : div p (einstein p h) = 0 := by
  rw [apply_symbol,map_sub,map_smul,div_gauge,sub_self]

theorem pure_gauge (p a : V) : einstein p (gauge p a) = 0 := by
  rw [apply_symbol,div_gauge,map_smul,sub_self]

private theorem component {p : V} (hp : p ≠ 0) : ∃ i, p i ≠ 0 := by
  by_contra! bad
  exact hp (funext bad)

theorem gauge_injective {p : V} (hp : p ≠ 0) : Function.Injective (gauge p) := by
  suffices ∀ a, gauge p a = 0 → a = 0 by
    intro a b e
    exact sub_eq_zero.mp (this _ (by rw [map_sub,e,sub_self]))
  intro a h
  have eq (i j : I) : p i * a j + p j * a i - eta i j * dot p a = 0 :=
    congrArg (fun x : S => x.val i j) h
  have tr : dot p a = 0 := by
    have u := eq 0 0; have v := eq 1 1; have w := eq 2 2; have z := eq 3 3
    norm_num [eta,dot,sign,Fin.sum_univ_four] at u v w z ⊢
    linear_combination (u - v - w - z) / 2
  obtain ⟨i,hi⟩ := component hp
  have ai : a i = 0 := by
    apply (mul_eq_zero.mp (show p i * a i = 0 from ?_)).resolve_left hi
    have t := eq i i; rw [tr] at t; linarith
  funext j
  have t := eq i j
  rw [tr,ai,mul_zero,mul_zero,add_zero,sub_zero] at t
  exact (mul_eq_zero.mp t).resolve_left hi

/-- A covector dual to p exists even when p is null. -/
theorem div_surjective {p : V} (hp : p ≠ 0) : Function.Surjective (div p) := by
  obtain ⟨k,hk⟩ := component hp
  let n : V := fun i => if i = k then (sign k * p k)⁻¹ else 0
  have dn : dot p n = 1 := by
    have nz : sign k ≠ 0 := by unfold sign; split <;> norm_num
    unfold dot
    rw [Finset.sum_eq_single k]
    · simpa only [n,ite_true] using mul_inv_cancel₀ (mul_ne_zero nz hk)
    · intro i _ h; simp [n,h]
    · simp
  intro a
  refine ⟨⟨fun i j => n i * a j + a i * n j - n i * (dot p a * n j),
    by intro i j; ring⟩, ?_⟩
  funext j
  change (∑ i, sign i * p i * (n i * a j + a i * n j - n i * (dot p a * n j))) = a j
  calc
    _ = dot p n * a j + dot p a * n j - dot p n * (dot p a * n j) := by
      simp only [dot, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← mul_assoc, ← Finset.sum_mul]
    _ = _ := by rw [dn]; ring

theorem off_shell {p : V} (h : dot p p ≠ 0) :
    ker (einstein p) = range (gauge p) := by
  ext x
  constructor
  · intro hx
    rw [mem_ker,apply_symbol,sub_eq_zero] at hx
    exact ⟨(dot p p)⁻¹ • div p x, by rw [map_smul,← hx, inv_smul_smul₀ h]⟩
  · rintro ⟨a,rfl⟩; exact pure_gauge p a

theorem on_shell {p : V} (hp : p ≠ 0) (h : dot p p = 0) :
    ker (einstein p) = ker (div p) := by
  ext x
  rw [mem_ker,mem_ker,apply_symbol,h,zero_smul,zero_sub,neg_eq_zero]
  exact ⟨fun e => gauge_injective hp (e.trans (map_zero _).symm), fun e => by rw [e,map_zero]⟩

theorem gauge_dim {p : V} (hp : p ≠ 0) : finrank ℝ (range (gauge p)) = 4 := by
  rw [finrank_range_of_inj (gauge_injective hp)]; simp [V,I]

theorem off_shell_dim {p : V} (h : dot p p ≠ 0) : finrank ℝ (ker (einstein p)) = 4 := by
  rw [off_shell h,gauge_dim]
  intro e; subst p; simp [dot] at h

theorem on_shell_dim {p : V} (hp : p ≠ 0) (h : dot p p = 0) :
    finrank ℝ (ker (einstein p)) = 6 := by
  have a := (div p).finrank_range_add_finrank_ker
  rw [range_eq_top.mpr (div_surjective hp),finrank_top,dimS] at a
  rw [on_shell hp h]
  have b : finrank ℝ V = 4 := by simp [V,I]
  omega

theorem two_polarizations {p : V} (hp : p ≠ 0) (h : dot p p = 0) :
    finrank ℝ (ker (einstein p)) - finrank ℝ (range (gauge p)) = 2 := by
  rw [on_shell_dim hp h,gauge_dim hp]

def trace (x : S) : ℝ := ∑ i, sign i * x.val i i

def rev : S →ₗ[ℝ] S where
  toFun x := ⟨fun i j => x.val i j - eta i j * trace x / 2, by
    intro i j
    by_cases e : i = j
    · subst i; rfl
    · simp [eta,e,Ne.symm e,x.property i j]⟩
  map_add' x y := by
    apply Subtype.ext; funext i j
    simp [trace,mul_add,Finset.sum_add_distrib]; ring
  map_smul' c x := by
    apply Subtype.ext; funext i j
    have t : trace (c • x) = c * trace x := by simp [trace,Finset.mul_sum,mul_left_comm]
    change c * x.val i j - eta i j * trace (c • x) / 2 =
      c * (x.val i j - eta i j * trace x / 2)
    rw [t]; ring

theorem involution (x : S) : rev (rev x) = x := by
  have t : trace (rev x) = - trace x := by
    norm_num [trace,rev,eta,sign,Fin.sum_univ_four]
    ring
  apply Subtype.ext; funext i j
  change x.val i j - eta i j * trace x / 2 - eta i j * trace (rev x) / 2 = x.val i j
  rw [t]; ring

def metricGauge (p : V) := rev.comp (gauge p)
def metricEinstein (p : V) := (einstein p).comp rev

theorem metricGauge_apply (p a : V) (i j : I) :
    (metricGauge p a).val i j = p i * a j + p j * a i := by
  have t : trace (gauge p a) = -2 * dot p a := by
    norm_num [trace,gauge,eta,sign,dot,Fin.sum_univ_four]
    ring
  change p i * a j + p j * a i - eta i j * dot p a - eta i j * trace (gauge p a) / 2 = _
  rw [t]; ring

theorem metric_ward (p : V) (h : S) : div p (metricEinstein p h) = 0 := ward p (rev h)

theorem metric_gauge_le (p : V) : range (metricGauge p) ≤ ker (metricEinstein p) := by
  rintro _ ⟨a,rfl⟩
  change einstein p (rev (rev (gauge p a))) = 0
  rw [involution,pure_gauge]

theorem metric_off_shell {p : V} (h : dot p p ≠ 0) :
    ker (metricEinstein p) = range (metricGauge p) := by
  refine le_antisymm ?_ (metric_gauge_le p)
  intro x hx
  have e : rev x ∈ ker (einstein p) := hx
  rw [off_shell h] at e
  obtain ⟨a,ha⟩ := e
  exact ⟨a, (congrArg rev ha).trans (involution x)⟩

theorem metric_gauge_dim {p : V} (hp : p ≠ 0) :
    finrank ℝ (range (metricGauge p)) = 4 := by
  have inj : Function.Injective rev := Function.LeftInverse.injective involution
  rw [finrank_range_of_inj (show Function.Injective (metricGauge p) from
    inj.comp (gauge_injective hp))]
  simp [V,I]

theorem metric_kernel_dim (p : V) :
    finrank ℝ (ker (metricEinstein p)) = finrank ℝ (ker (einstein p)) := by
  have a := (metricEinstein p).finrank_range_add_finrank_ker
  have b := (einstein p).finrank_range_add_finrank_ker
  have e : range (metricEinstein p) = range (einstein p) := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩; exact ⟨rev x,rfl⟩
    · rintro ⟨x,rfl⟩; exact ⟨rev x,congrArg (einstein p) (involution x)⟩
  rw [e] at a
  omega

theorem metric_count {p : V} (hp : p ≠ 0) :
    finrank ℝ (ker (metricEinstein p)) = (if dot p p = 0 then 6 else 4) ∧
    finrank ℝ (range (metricGauge p)) = 4 := by
  refine ⟨?_,metric_gauge_dim hp⟩
  rw [metric_kernel_dim]
  split
  · exact on_shell_dim hp ‹_›
  · exact off_shell_dim ‹_›


/-- The gauge map with codomain restricted to the solution space. -/
def residualGauge (p : V) : V →ₗ[ℝ] ker (metricEinstein p) :=
  (metricGauge p).codRestrict _ (fun a => metric_gauge_le p ⟨a,rfl⟩)

/-- Real dimension of a vector space modulo a subspace. -/
def quotientDim (M : Type) [AddCommGroup M] [Module ℝ M] (N : Submodule ℝ M) : ℕ :=
  finrank ℝ (M ⧸ N)

private theorem quotient_sum (M : Type) [AddCommGroup M] [Module ℝ M]
    [Module.Finite ℝ M] (N : Submodule ℝ M) :
    quotientDim M N + finrank ℝ N = finrank ℝ M :=
  N.finrank_quotient_add_finrank

/-- The dimension of the quotient itself, including off-shell vanishing. -/
theorem physical_dimension {p : V} (hp : p ≠ 0) :
    quotientDim (ker (metricEinstein p)) (range (residualGauge p)) =
      (if dot p p = 0 then 2 else 0) := by
  have inj : Function.Injective (residualGauge p) := by
    intro a b h
    have v : rev (gauge p a) = rev (gauge p b) :=
      congrArg (fun y : ker (metricEinstein p) => y.val) h
    exact gauge_injective hp (Function.LeftInverse.injective involution v)
  have r : finrank ℝ (range (residualGauge p)) = 4 := by
    rw [finrank_range_of_inj inj]; simp [V,I]
  have d := quotient_sum (ker (metricEinstein p)) (range (residualGauge p))
  rw [r,(metric_count hp).1] at d
  split_ifs at d ⊢ <;> omega

end Entropic.Lorentzian.Symbol
