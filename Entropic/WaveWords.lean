import Entropic.AngleTransfer
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Half-circle measurements along a single expanding trajectory. -/
noncomputable section
namespace Entropic.WaveWords
open Set MeasureTheory

/-- The most significant n bits of a phase, with the terminating
convention at dyadic endpoints. -/
def label (x : ℝ) (n : ℕ) : ℤ := ⌊(2:ℝ)^n*x⌋

/-- A one-bit half-circle readout in turns. -/
def bit (x : ℝ) (n : ℕ) : ℤ :=
  if Int.fract ((2:ℝ)^n*x) < 1/2 then 0 else 1

theorem append_bit (x : ℝ) (n : ℕ) :
    label x (n+1) = 2*label x n + bit x n := by
  unfold label bit
  rw [pow_succ', mul_assoc, Int.floor_eq_iff]
  have hl := Int.floor_le ((2:ℝ)^n*x)
  have hu := Int.lt_floor_add_one ((2:ℝ)^n*x)
  unfold Int.fract
  split <;> push_cast <;> constructor <;> linarith

def record (x : ℝ) : ℕ → ℤ
  | 0 => 0
  | n+1 => 2*record x n + bit x n

theorem readout {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) (n : ℕ) :
    record x n = label x n := by
  induction n with
  | zero => simpa [record, label] using (Int.floor_eq_zero_iff.mpr hx).symm
  | succ n ih => rw [record, ih, append_bit]

/-- A specified n-bit word corresponds to exactly one dyadic phase interval. -/
theorem cylinder (n : ℕ) {k : ℤ} (hk : 0 ≤ k) (hu : k < 2^n) :
    {x : ℝ | x ∈ Ico (0:ℝ) 1 ∧ record x n = k} =
    Ico ((k:ℝ)/2^n) ((k+1:ℝ)/2^n) := by
  have h₀ : (0:ℝ) ≤ k := by exact_mod_cast hk
  have h₁ : (k:ℝ)+1 ≤ (2:ℝ)^n := by exact_mod_cast (show k+1 ≤ 2^n by omega)
  have eq (x : ℝ) : label x n = k ↔ x ∈ Ico ((k:ℝ)/2^n) ((k+1:ℝ)/2^n) := by
    rw [label, Int.floor_eq_iff, mem_Ico, div_le_iff₀ (by positivity),
      lt_div_iff₀ (by positivity), mul_comm ((2:ℝ)^n) x]
  ext x
  constructor
  · rintro ⟨hx,he⟩
    exact (eq x).mp ((readout hx n).symm.trans he)
  · intro h
    have hx : x ∈ Ico (0:ℝ) 1 :=
      ⟨le_trans (by positivity) h.1, h.2.trans_le ((div_le_one (by positivity)).mpr h₁)⟩
    exact ⟨hx, (readout hx n).trans ((eq x).mpr h)⟩

/-- Uniform phase generates fair independent bits in every finite window.
The phase evolution itself is deterministic. -/
theorem word_mass (n : ℕ) {k : ℤ} (hk : 0 ≤ k) (hu : k < 2^n) :
    volume {x : ℝ | x ∈ Ico (0:ℝ) 1 ∧ record x n = k} =
      ENNReal.ofReal (1/(2:ℝ)^n) := by
  rw [cylinder n hk hu, Real.volume_Ico]
  congr 1
  ring

end Entropic.WaveWords
