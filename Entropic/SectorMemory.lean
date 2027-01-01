import Entropic.RenewedWall

/-! The extra half-sector bit is a noiseless observation of the incident
residual even when the coarser sequence is independent and uniform. -/
noncomputable section
namespace Entropic.SectorMemory
open RenewedWall WaveWords Filter Topology

/-- Start at the first outgoing reflection. No access to the input
angle, the drive or any earlier encounter is assumed by the decoder. -/
def half (x : ℝ) (b : ℕ → ℤ) (n : ℕ) : ℤ :=
  if Int.fract (phase x b (n+1)) < 1/2 then 0 else 1

def decode (x : ℝ) (b : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => 2*decode x b n + half x b n

def residual (x : ℝ) := Int.fract (2*x)

theorem mark (x : ℝ) (b : ℕ → ℤ) (n : ℕ) :
    half x b n = bit (residual x) n := by
  have he : (2:ℝ)^(n+1)*x = 2^n*residual x + ↑((2:ℤ)^n*⌊2*x⌋) := by
    unfold residual Int.fract
    push_cast
    ring
  rw [half,bit,fine,he,Int.fract_add_intCast]

theorem reconstruct (x : ℝ) (b : ℕ → ℤ) (n : ℕ) :
    decode x b n = ⌊(2:ℝ)^n * residual x⌋ := by
  have he : decode x b n = record (residual x) n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [decode,ih,mark,record]
  rw [he]
  exact readout ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩ n

def estimate (x : ℝ) (b : ℕ → ℤ) (n : ℕ) := (decode x b n : ℝ) / 2^n

theorem precision (x : ℝ) (b : ℕ → ℤ) (n : ℕ) :
    estimate x b n ≤ residual x ∧ residual x < estimate x b n + (1/2:ℝ)^n := by
  rw [estimate,reconstruct,div_pow,one_pow,← add_div,
      div_le_iff₀ (by positivity),lt_div_iff₀ (by positivity),mul_comm (residual x)]
  exact ⟨Int.floor_le _,Int.lt_floor_add_one _⟩

theorem recover (x : ℝ) (b : ℕ → ℤ) :
    Tendsto (estimate x b) atTop (𝓝 (residual x)) := by
  have hl := (tendsto_const_nhds (x := residual x)).sub
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
  rw [sub_zero] at hl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
    (fun n => (sub_lt_iff_lt_add.mpr (precision x b n).2).le)
    (fun n => (precision x b n).1)

/-- The exact equivalence classes for the entire refined bit stream. -/
theorem indistinguishable (x y : ℝ) (b c : ℕ → ℤ) :
    half x b = half y c ↔ residual x = residual y := by
  constructor
  · intro h
    have e : estimate x b = estimate y c := by
      funext n
      unfold estimate
      have hd : decode x b n = decode y c n := by
        induction n with
        | zero => rfl
        | succ n ih => rw [decode,ih,h,decode]
      rw [hd]
    exact tendsto_nhds_unique (recover x b) (e.symm ▸ recover y c)
  · intro h
    funext n
    rw [mark,mark,h]

end Entropic.SectorMemory
