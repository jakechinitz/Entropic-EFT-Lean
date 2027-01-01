import Entropic.Foundations.Decoration
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.SpecificLimits.Basic

/-! What the traced factor actually determines. All comparisons below
hold for a geometry-independent decoration. -/
noncomputable section
namespace Entropic.Foundations.Transfer
open Filter Topology

theorem survival (g : ℝ) (p : 0 < g) :
    0 < 1 - Real.exp (-7*g) ∧ 1 - Real.exp (-7*g) < 1 := by
  have l := Real.exp_lt_one_iff.mpr (show -7*g < 0 by linarith)
  have r := Real.exp_pos (-7*g)
  constructor <;> linarith

/-- Summation over a nine-dimensional internal trace. -/
def traced (g η : ℝ) (F : ℂ → ℂ) (z : ℂ) :=
  ∑ _ : Fin 9, ((Real.exp (-g) * (Real.sqrt (1-8*η/49))^21 : ℝ) : ℂ) * F z

theorem trace_formula (g η : ℝ) (F : ℂ → ℂ) (z : ℂ) :
    traced g η F z = (markWeight g η : ℂ) * F z := by
  simp [traced,markWeight]; ring

theorem same_zeros (g : ℝ) {η : ℝ} (h : 8*η < 49) (F : ℂ → ℂ) (z : ℂ) :
    traced g η F z = 0 ↔ F z = 0 := by
  have p := Complex.ofReal_ne_zero.mpr (mark_positive g h).ne'
  rw [trace_formula,mul_eq_zero]; simp [p]

theorem residue_iff (g : ℝ) {η : ℝ} (h : 8*η < 49) (F : ℂ → ℂ) (a r : ℂ) :
    Tendsto (fun z => (z-a) * traced g η F z) (𝓝[≠] a) (𝓝 ((markWeight g η:ℂ)*r)) ↔
    Tendsto (fun z => (z-a) * F z) (𝓝[≠] a) (𝓝 r) := by
  have e : (fun z => (z-a) * traced g η F z) =
      (fun z => (markWeight g η : ℂ) * ((z-a) * F z)) := by
    funext z; rw [trace_formula]; ring
  rw [e]
  constructor
  · intro l
    have p := Complex.ofReal_ne_zero.mpr (mark_positive g h).ne'
    simpa only [inv_mul_cancel_left₀ p] using l.const_mul (markWeight g η:ℂ)⁻¹
  exact fun l => l.const_mul _

theorem positive_residue (g : ℝ) {η : ℝ} (h : 8*η < 49) (r : ℝ) :
    0 < markWeight g η * r ↔ 0 < r := mul_pos_iff_of_pos_left (mark_positive g h)

variable {X Y : Type} [Fintype X] [Fintype Y]

/-- A normalized closed capacity observable of a factorized finite sum. -/
def observation (G : X → ℂ) (D A : Y → ℂ) :=
  (∑ x, ∑ y, G x * D y * A y) / (∑ x, ∑ y, G x * D y)

theorem normalization (G : X → ℂ) (D : Y → ℂ) (hg : ∑ x, G x ≠ 0) (hd : ∑ y, D y ≠ 0) :
    (∑ x, ∑ y, G x * D y) ≠ 0 := by
  have e := mul_ne_zero hg hd
  rw [Finset.sum_mul] at e
  simpa only [Finset.mul_sum] using e

theorem cancel_host (G : X → ℂ) (h : ∑ x, G x ≠ 0) (D A : Y → ℂ) :
    observation G D A = (∑ y, D y * A y) / (∑ y, D y) := by
  have split (F : Y → ℂ) : (∑ x, ∑ y, G x * F y) = (∑ x, G x) * (∑ y, F y) := by
    rw [Finset.sum_mul]; simp only [Finset.mul_sum]
  simp only [observation,mul_assoc,split]
  exact mul_div_mul_left _ _ h

theorem host_independence (G H : X → ℂ) (hg : ∑ x, G x ≠ 0) (hh : ∑ x, H x ≠ 0)
    (D A : Y → ℂ) :
    observation G D A = observation H D A := by
  rw [cancel_host G hg,cancel_host H hh]

end Entropic.Foundations.Transfer
