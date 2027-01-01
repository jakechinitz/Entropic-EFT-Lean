import Entropic.Foundations.Vacuum

/-! Ordered free Euclidean moments. The recursion pairs the first
insertion with each later insertion once, preserving multiplicity and
the order of all remaining factors. -/
noncomputable section
namespace Entropic.Foundations.Bose
open Propagation
open scoped InnerProductSpace
variable {ι : Type} [DecidableEq ι]

theorem lower_commute (i j : ι) (ψ : Core ι) : lower i (lower j ψ) = lower j (lower i ψ) := by
  by_cases e : i = j
  · rw [e]
  induction ψ using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | single n c =>
    have s : Finsupp.single n c = c • ket n := by simp [ket]
    rw [s,map_smul,map_smul,map_smul,map_smul,lower_ket,lower_ket,map_smul,map_smul,
        lower_ket,lower_ket,tsub_tsub,tsub_tsub,add_comm (step j)]
    simp [step,e,Ne.symm e,smul_smul,mul_comm]

def bra (ι : Type) : Core ι →ₗ[ℂ] ℂ := Finsupp.lapply 0

theorem vacuum_bra : bra ι (vacuum ι) = 1 := by
  change (ket (0 : Occ ι)) 0 = _
  simp [ket]

omit [DecidableEq ι] in
theorem bra_create (i : ι) (ψ : Core ι) : bra ι (create i ψ) = 0 := by
  induction ψ using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha,hb]
  | single n c =>
    have s : Finsupp.single n c = c • ket n := by simp [ket]
    have ne : n + step i ≠ 0 := by
      intro h
      have e := congrArg (fun v : Occ ι => v i) h
      simp [step] at e
    rw [s,map_smul,create_ket,map_smul,map_smul]
    have z : bra ι (ket (n + step i)) = 0 := by
      change (ket (n+step i)) 0 = _
      simp [ket,ne]
    rw [z,smul_zero,smul_zero]

abbrev Event (ι : Type) := ι × ℝ

def down (w : Spectrum ι) (Z : ℝ) (x : Event ι) : ℂ :=
  ↑(Real.sqrt (weight (w.freq x.1) Z) * Real.exp (-w.freq x.1 * x.2))
def up (w : Spectrum ι) (Z : ℝ) (x : Event ι) : ℂ :=
  ↑(Real.sqrt (weight (w.freq x.1) Z) * Real.exp (w.freq x.1 * x.2))

def insertOp (w : Spectrum ι) (Z : ℝ) (x : Event ι) : Core ι →ₗ[ℂ] Core ι :=
  down w Z x • lower x.1 + up w Z x • create x.1

def run (w : Spectrum ι) (Z : ℝ) : List (Event ι) → Core ι
  | [] => vacuum ι
  | x::xs => insertOp w Z x (run w Z xs)

def moment (w : Spectrum ι) (Z : ℝ) (xs : List (Event ι)) := bra ι (run w Z xs)

theorem exchange (w : Spectrum ι) (Z : ℝ) (i : ι) (x : Event ι) (ψ : Core ι) :
    lower i (insertOp w Z x ψ) =
      insertOp w Z x (lower i ψ) + (if i = x.1 then up w Z x else 0) • ψ := by
  simp only [insertOp,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,
    lower_commute i x.1,sub_eq_iff_eq_add.mp (ccr i x.1 ψ)]
  split <;> simp [smul_add,add_comm,add_left_comm]

def pairSum (c : Event ι → ℂ) : (List (Event ι) → ℂ) → List (Event ι) → ℂ
  | _, [] => 0
  | f, x::xs => c x * f xs + pairSum c (fun ys => f (x::ys)) xs

theorem contractions (w : Spectrum ι) (Z : ℝ) (i : ι) (c : ℂ)
    (xs : List (Event ι)) (f : Core ι →ₗ[ℂ] ℂ) :
    c * f (lower i (run w Z xs)) =
    pairSum (fun x => c * (if i = x.1 then up w Z x else 0))
      (fun ys => f (run w Z ys)) xs := by
  induction xs generalizing f with
  | nil => simp [run,vacuum_lower,pairSum]
  | cons x xs ih =>
    rw [run,exchange,map_add,map_smul,smul_eq_mul,mul_add,pairSum,add_comm]
    have h := ih (f.comp (insertOp w Z x))
    simp only [LinearMap.comp_apply] at h
    simp only [run,h,mul_assoc]

theorem wick_recursion (w : Spectrum ι) {Z : ℝ} (hz : 0 < Z)
    (x : Event ι) (xs : List (Event ι)) (order : ∀ y ∈ xs, y.2 ≤ x.2) :
    moment w Z (x::xs) =
      pairSum (fun y => twoPoint w Z x.1 y.1 (x.2 - y.2)) (moment w Z) xs := by
  have eq (y : Event ι) (e : y.2 ≤ x.2) :
      down w Z x * (if x.1 = y.1 then up w Z y else 0) =
        twoPoint w Z x.1 y.1 (x.2 - y.2) := by
    rw [two_point w hz]
    by_cases h : x.1 = y.1
    · rw [ite_eq_left h,ite_eq_left h,down,up,← h,cov,abs_of_nonneg (sub_nonneg.mpr e),
        show -w.freq x.1 * (x.2-y.2) = -w.freq x.1*x.2 + w.freq x.1*y.2 by ring,Real.exp_add,
        ← Complex.ofReal_mul]
      congr 1
      rw [mul_mul_mul_comm,← pow_two,Real.sq_sqrt (weight_positive (w.pos x.1) hz).le]
    simp [h]
  rw [moment,run,insertOp,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,
    map_add,map_smul,map_smul,bra_create,smul_zero,add_zero,smul_eq_mul,contractions]
  have congruence (l : List (Event ι)) (g : List (Event ι) → ℂ) (o : ∀ y ∈ l, y.2 ≤ x.2) :
      pairSum (fun y => down w Z x * (if x.1 = y.1 then up w Z y else 0)) g l =
        pairSum (fun y => twoPoint w Z x.1 y.1 (x.2-y.2)) g l := by
    induction l generalizing g with
    | nil => rfl
    | cons y ys ih =>
      rw [pairSum,pairSum,eq y (o y (by simp)),ih _ (fun a ha => o a (by simp [ha]))]
  exact congruence xs (moment w Z) order

end Entropic.Foundations.Bose
