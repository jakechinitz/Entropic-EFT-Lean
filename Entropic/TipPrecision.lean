import Entropic.AngleTransfer
import Entropic.TipReadout
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Classical angle grids and quantum preparations are different input models. -/
noncomputable section
namespace Entropic.TipPrecision
open Real Filter Topology

/-- A b-place dyadic error vanishes exactly after b doublings, for
every probability law on the grid and every common starting angle. -/
theorem erased {b n : ℕ} (h : b ≤ n) (k : ℕ) (x : ℝ) :
    Int.fract ((2:ℝ)^n * (x + k/2^b)) = Int.fract ((2:ℝ)^n*x) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [mul_add, show (2:ℝ)^(b+m)*(k/2^b) = ((2^m*k:ℕ) : ℝ) by
    push_cast; rw [pow_add]; field_simp, Int.fract_add_natCast]

/-- With b=n+d places exactly the last d bits survive. -/
theorem residue (n d k : ℕ) :
    Int.fract ((2:ℝ)^n * (k/2^(n+d))) = (↑(k % 2^d) : ℝ)/2^d := by
  let m : ℕ := 2^d
  have hm : 0 < m := by unfold m; positivity
  have he : (k : ℝ) = ↑(k % m) + (m:ℝ)*↑(k / m) := by
    exact_mod_cast (Nat.mod_add_div k m).symm
  have h₁ : (2:ℝ)^n * (k/2^(n+d)) = ↑(k % m)/(m:ℝ) + ↑(k / m) := by
    rw [show (2:ℝ)^n * (k/2^(n+d)) = (k:ℝ)/m by
      unfold m; push_cast; rw [pow_add]; field_simp]
    conv_lhs => rw [he]
    field_simp
  rw [h₁, Int.fract_add_natCast, Int.fract_eq_self.mpr
    ⟨by positivity, (div_lt_one (by positivity : (0:ℝ) < m)).mpr
      (by exact_mod_cast Nat.mod_lt k hm)⟩]
  unfold m
  push_cast
  rfl

/-- Coupling a continuous tip with an angle error of at most one grid
spacing gives an unwrapped error no larger than 2^(-d). -/
theorem precision (n d : ℕ) {u v : ℝ} (h : |u-v| ≤ 1/2^(n+d)) :
    |(2:ℝ)^n*u-2^n*v| ≤ 1/2^d := by
  rw [← mul_sub,abs_mul,abs_of_pos (by positivity : (0:ℝ)<2^n)]
  apply le_trans (mul_le_mul_of_nonneg_left h (by positivity))
  rw [pow_add]
  exact le_of_eq (by field_simp)

/-- The event "at least one orthogonal readout" has probability
1 - cos(θ)^(2m) in the rotated product state and zero at angle zero. -/
theorem projection_gap {θ : ℝ} {m : ℕ} (h : 1 ≤ (m:ℝ)*(sin θ)^2) :
    1/2 ≤ 1 - (cos θ ^ 2)^m := by
  have hc : cos θ ^ 2 ≤ exp (-(sin θ)^2) := by
    linarith [Real.add_one_le_exp (-(sin θ)^2),Real.sin_sq_add_cos_sq θ]
  have hh := pow_le_pow_left₀ (sq_nonneg _) hc m
  rw [← Real.exp_nat_mul] at hh
  have h₁ : exp ((m:ℝ)*(-(sin θ)^2)) ≤ exp (-1) := Real.exp_le_exp.mpr (by linarith)
  have h₂ : exp (-1) ≤ 1/2 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 1])
  linarith

/-- An explicit test achieves constant probability separation with 4^n
independent copies for the quarter-turn pair after n reflections. -/
theorem sufficient (n : ℕ) :
    1/2 ≤ 1 - (cos (π/(2*2^n)) ^ 2)^(4^n : ℕ) := by
  apply projection_gap
  have hu : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
  have hh := Real.le_sin_mul (by positivity : (0:ℝ) ≤ 1/2^n)
    ((div_le_one (by positivity)).mpr hu)
  rw [show π/2 * (1/2^n) = π/(2*2^n) by ring] at hh
  apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh 2)
    (by positivity : (0:ℝ) ≤ ↑(4^n:ℕ)))
  push_cast
  rw [div_pow, ← pow_mul, Nat.mul_comm n 2, pow_mul]
  norm_num

open scoped InnerProductSpace

/-- The exact pair in the wave model is separated by a right angle. -/
theorem pair (n : ℕ) :
    (AngleTransfer.double^[n]) (AngleTransfer.direction 0) = (1,0) ∧
    (AngleTransfer.double^[n]) (AngleTransfer.direction (π/(2*2^n))) = (0,1) := by
  rw [AngleTransfer.angle_after, AngleTransfer.angle_after,
    show (2:ℝ)^n * (π/(2*2^n)) = π/2 by field_simp]
  simp [AngleTransfer.direction]

/-- A binary detector with probability gap at least one half on the
quarter-turn pair needs at least 4^n/π² copies under the product encoding. -/
theorem necessary {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {x u y v : E} {n m : ℕ}
    (hx : ‖x‖^2 + ‖u‖^2 = 1) (hy : ‖y‖^2 + ‖v‖^2 = 1)
    (h : ‖⟪x,y⟫_ℂ + ⟪u,v⟫_ℂ‖ = |cos (π/(2*2^n))|^m)
    (gap : 1/2 ≤ |‖x‖^2 - ‖y‖^2|) :
    (4:ℝ)^n ≤ m*π^2 := by
  have ha := pow_le_pow_left₀ (by norm_num) gap 2
  rw [sq_abs] at ha
  have hc := TipReadout.copy_cost (ha.trans (TipReadout.record_gap hx hy h))
  linarith

/-- A periodic sequence of laws with two distinct values has no limit. -/
theorem two_limits {f : ℕ → ℝ} {a b : ℝ} (hne : a ≠ b)
    (he : ∀ n, f (2*n) = a) (ho : ∀ n, f (2*n+1) = b) :
    ¬ ∃ c, Tendsto f atTop (𝓝 c) := by
  rintro ⟨c,hc⟩
  have step : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (f := id) (by intro n; dsimp; omega) tendsto_id
  have h₁ : Tendsto (fun _ : ℕ => a) atTop (𝓝 c) :=
    (hc.comp step).congr (fun n => he n)
  have h₂ : Tendsto (fun _ : ℕ => b) atTop (𝓝 c) :=
    (hc.comp (tendsto_atTop_mono (g := fun n => 2*n+1)
      (by intro n; omega) step)).congr (fun n => ho n)
  exact hne ((tendsto_nhds_unique tendsto_const_nhds h₁).trans
    (tendsto_nhds_unique h₂ tendsto_const_nhds))

/-- A point preparation in the expanding wave has no limiting second
component despite the conserved packet energy. -/
theorem cycling {s : ℝ} (hs : s^2 = 3/4) :
    ¬ ∃ c, Tendsto (fun n => ((AngleTransfer.double^[n])
      (AngleTransfer.third s)).2) atTop (𝓝 c) := by
  apply two_limits (a := s) (b := -s) (by intro h; nlinarith)
  · intro n
    rw [(AngleTransfer.alternating hs n).1]; rfl
  · intro n
    rw [(AngleTransfer.alternating hs n).2]; rfl

end Entropic.TipPrecision
