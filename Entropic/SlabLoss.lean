import Entropic.GraphRecord
import Entropic.SlabBounds

/-! Observable dynamics of a two-geometry density matrix.
z = ρ₀₀ - ρ₁₁, c = 2ρ₀₁. A fresh branch record multiplies c by γ. -/
noncomputable section
namespace Entropic.SlabLoss
open Filter Topology
structure Data where
  z : ℂ
  c : ℂ

def step (u v γ : ℂ) (s : Data) : Data :=
  ⟨((↑(‖u‖^2-‖v‖^2 : ℝ) : ℂ)*s.z + u*star v*s.c) + v*star u*star s.c,
    γ*((-2*u*v*s.z + u^2*s.c) - v^2*star s.c)⟩

/-- Expand UρU† with rows (u,v), (-v*,u*), then retain the diagonal
and multiply the off diagonal by the inner product of the two records. -/
theorem conjugate (u v γ p q r : ℂ) :
    let a := u*p+v*star r
    let b := u*r+v*q
    let d := -star v*p+star u*star r
    let e := -star v*r+star u*q
    let s := step u v γ ⟨p-q,2*r⟩
    s.z = a*star u+b*star v - (d*(-v)+e*u) ∧
    s.c = 2*γ*(a*(-v)+b*u) := by
  have h (x : ℂ) : (↑(‖x‖^2 : ℝ) : ℂ) = x * star x := by
    rw [Complex.sq_norm,Complex.star_def,Complex.mul_conj]
  simp only [step,Complex.ofReal_sub,h,star_mul,star_ofNat]
  constructor <;> ring

def size (s : Data) := ‖s.z‖ + 2*‖s.c‖

theorem nonneg (s : Data) : 0 ≤ size s := by unfold size; positivity

variable {u v γ : ℂ}

theorem cross (h : ‖u‖^2 + ‖v‖^2 = 1) : 2*‖u‖*‖v‖ ≤ 1 := by
  nlinarith [sq_nonneg (‖u‖-‖v‖)]

theorem diag (s : Data) (γ : ℂ) (h : ‖u‖^2 + ‖v‖^2 = 1)
    (hv : 0.05 < ‖v‖^2 ∧ ‖v‖^2 < 0.07) :
    ‖(step u v γ s).z‖ ≤ 0.9*‖s.z‖+‖s.c‖ := by
  have hz : |‖u‖^2-‖v‖^2| ≤ 0.9 := abs_le.mpr (by constructor <;> linarith [hv.1,hv.2])
  simp only [step]
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_add_le _ _) le_rfl).trans
  simp only [norm_mul,norm_star,Complex.norm_real,Real.norm_eq_abs]
  linarith [mul_le_mul_of_nonneg_right hz (norm_nonneg s.z),
    mul_le_mul_of_nonneg_right (cross h) (norm_nonneg s.c)]

theorem coherence (s : Data) (h : ‖u‖^2 + ‖v‖^2 = 1) (hg : ‖γ‖ ≤ 1/250) :
    ‖(step u v γ s).c‖ ≤ (1/250)*(‖s.z‖+‖s.c‖) := by
  simp only [step,norm_mul]
  apply mul_le_mul hg _ (norm_nonneg _) (by norm_num)
  apply (norm_sub_le _ _).trans
  apply (add_le_add (norm_add_le _ _) le_rfl).trans
  simp only [norm_mul,norm_pow,norm_star,norm_neg,Complex.norm_ofNat]
  linarith [mul_le_mul_of_nonneg_right (cross h) (norm_nonneg s.z),
    congrArg (fun x => x*‖s.c‖) h]

theorem contract (s : Data) (h : ‖u‖^2 + ‖v‖^2 = 1)
    (hv : 0.05 < ‖v‖^2 ∧ ‖v‖^2 < 0.07) (hg : ‖γ‖ ≤ 1/250) :
    size (step u v γ s) ≤ 0.91 * size s := by
  unfold size
  linarith [diag s γ h hv,coherence s h hg,norm_nonneg s.z,norm_nonneg s.c]

def run (u v : ℂ) (g : ℕ → ℂ) (s : Data) : ℕ → Data
  | 0 => s
  | n+1 => step u v (g n) (run u v g s n)

theorem relax (s : Data) (h : ‖u‖^2 + ‖v‖^2 = 1)
    (hv : 0.05 < ‖v‖^2 ∧ ‖v‖^2 < 0.07) {g : ℕ → ℂ} (hg : ∀ n, ‖g n‖ ≤ 1/250) :
    (∀ n, size (run u v g s n) ≤ 0.91^n * size s) ∧
    Tendsto (fun n => size (run u v g s n)) atTop (𝓝 0) := by
  have b (n : ℕ) : size (run u v g s n) ≤ 0.91^n * size s := by
    induction n with
    | zero => simp [run]
    | succ n ih =>
      rw [run,pow_succ',mul_assoc]
      exact (contract _ h hv (hg n)).trans (mul_le_mul_of_nonneg_left ih (by norm_num))
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 0.91)
    (by norm_num)).mul_const (size s)
  rw [zero_mul] at ht
  exact ⟨b,tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => nonneg _) b⟩

end Entropic.SlabLoss
