import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A positivity criterion for the complete factorized kernel. The host
labels may include worldlines, histories and arbitrary superpositions.
Independent marked amplitudes are kept on both sides of the reflection. -/
noncomputable section
namespace Entropic.Foundations.Transfer
open scoped ComplexConjugate

variable {X : Type}

def form {n : ℕ} (K : X → X → ℂ) (x : Fin n → X) (z : Fin n → ℂ) :=
  ∑ i, ∑ j, conj (z i) * z j * K (x i) (x j)

def Positive (K : X → X → ℂ) : Prop :=
  ∀ (n : ℕ) (x : Fin n → X) (z : Fin n → ℂ), 0 ≤ (form K x z).re ∧ (form K x z).im = 0

def markWeight (g η : ℝ) := 9 * Real.exp (-g) * (Real.sqrt (1 - 8*η/49))^21

theorem mark_positive (g : ℝ) {η : ℝ} (h : 8*η < 49) : 0 < markWeight g η := by
  have e : 0 < 1 - 8*η/49 := by linarith
  unfold markWeight
  positivity

abbrev Mark (m : ℕ) := Fin m → ℂ

def decorated (m : ℕ) (w : ℝ) (K : X → X → ℂ) (a b : X × Mark m) :=
  (w : ℂ) * K a.1 b.1 * ∑ k, conj (a.2 k) * b.2 k

theorem expand {n m : ℕ} (w : ℝ) (K : X → X → ℂ)
    (x : Fin n → X × Mark m) (z : Fin n → ℂ) :
    form (decorated m w K) x z =
    (w : ℂ) * ∑ k, form K (fun i => (x i).1) (fun i => z i * (x i).2 k) := by
  simp only [form,decorated,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul]; ring

theorem positive_lift {w : ℝ} (hw : 0 ≤ w) {K : X → X → ℂ} (h : Positive K) (m : ℕ) :
    Positive (decorated m w K) := by
  intro n x z
  rw [expand,Complex.re_ofReal_mul,Complex.im_ofReal_mul,Complex.re_sum,Complex.im_sum]
  exact ⟨mul_nonneg hw (Finset.sum_nonneg fun _ _ => (h _ _ _).1),
    by rw [Finset.sum_eq_zero (fun _ _ => (h _ _ _).2),mul_zero]⟩

theorem positive_iff {w : ℝ} (hw : 0 < w) (K : X → X → ℂ) (m : ℕ) :
    Positive (decorated (m+1) w K) ↔ Positive K := by
  refine ⟨?_,fun h => positive_lift hw.le h _⟩
  intro h n x z
  let u : Mark (m+1) := fun k => if k = 0 then 1 else 0
  have e : (∑ k, conj (u k) * u k) = 1 := by
    rw [Finset.sum_eq_single 0]
    · simp [u]
    · intro k _ hk; simp [u,hk]
    · simp
  have v := h n (fun i => (x i,u)) z
  have eq : form (decorated (m+1) w K) (fun i => (x i,u)) z = w * form K x z := by
    simp only [form,decorated,e,mul_one,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [eq,Complex.re_ofReal_mul,Complex.im_ofReal_mul] at v
  exact ⟨nonneg_of_mul_nonneg_right v.1 hw,(mul_eq_zero.mp v.2).resolve_left hw.ne'⟩

theorem traced_iff {w : ℝ} (hw : 0 < w) (K : X → X → ℂ) :
    Positive (fun a b => (w : ℂ) * K a b) ↔ Positive K := by
  have eq {n : ℕ} (x : Fin n → X) (z : Fin n → ℂ) :
      form (fun a b => (w : ℂ) * K a b) x z = w * form K x z := by
    simp only [form,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  constructor
  · intro h n x z
    have v := h n x z
    rw [eq,Complex.re_ofReal_mul,Complex.im_ofReal_mul] at v
    exact ⟨nonneg_of_mul_nonneg_right v.1 hw,(mul_eq_zero.mp v.2).resolve_left hw.ne'⟩
  · intro h n x z
    rw [eq,Complex.re_ofReal_mul,Complex.im_ofReal_mul,(h n x z).2,mul_zero]
    exact ⟨mul_nonneg hw.le (h n x z).1,rfl⟩

theorem marked_criterion (g : ℝ) {η : ℝ} (h : 8*η < 49) (K : X → X → ℂ) :
    Positive (decorated 21 (markWeight g η) K) ↔ Positive K :=
  positive_iff (mark_positive g h) K 20

/-- Two symmetric completions agree on both one-dimensional diagonal
blocks. The mixed history terms decide positivity. -/
def completion (r : ℝ) (i j : Fin 2) : ℂ := if i = j then 1 else r

theorem ambiguity :
    (∀ i, completion 1 i i = completion 2 i i) ∧ Positive (completion 1) ∧
    ¬ Positive (completion 2) := by
  refine ⟨by simp [completion],?_,?_⟩
  · intro n x z
    have e : form (completion 1) x z = conj (∑ i, z i) * (∑ i, z i) := by
      simp [form,completion,map_sum,Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
    rw [e]
    generalize (∑ i, z i) = v
    simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.mul_im]
    exact ⟨by nlinarith [sq_nonneg v.re,sq_nonneg v.im],by ring⟩
  · intro h
    have r := (h 2 id (fun i => if i = 0 then 1 else -1)).1
    norm_num [form,Fin.sum_univ_two,completion] at r

theorem undecided_by_marks (g : ℝ) {η : ℝ} (h : 8*η < 49) :
    Positive (decorated 21 (markWeight g η) (completion 1)) ∧
    ¬ Positive (decorated 21 (markWeight g η) (completion 2)) := by
  rw [marked_criterion g h,marked_criterion g h]
  exact ambiguity.2

end Entropic.Foundations.Transfer
