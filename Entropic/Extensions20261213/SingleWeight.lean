import Mathlib
import Entropic.Extensions20261119.AngularRule

/-!
# One weight per history (Section 1.1, second commitment; Appendices Q.11, Q.11b, J.12)

The second commitment states that a history has one weight, the trace of the angular transfer carried by its bonds,
and that one full turn of that transfer is the bond state. This file proves the algebra the manuscript attaches to
that statement.

* `full_turn_state_iff`, `hinge_trace`: for a scalar wedge transfer on the two-state half-bond, "one full turn is
  the state `I₂/2`" is `2 k(2π) = 1`, and the trace of the transfer is `2k`.
* `commitment_fixes_rule`: with the semigroup law this gives `k(θ) = e^{−θ ln 2/(2π)}`, through
  `Extensions20261119.AngularRule.flat_subdivision_fixes_rule`.
* `no_second_weight`: a factor `e^{λ S}` multiplying the bond trace leaves the weight of a history with `S ≠ 0`
  equal to its bond trace only for `λ = 0`.
* `sliceExponent`, `slice_exponent_values`, `slice_factor_boundaries`, `slice_pair_ratio`: the slice factor
  `D = exp{X (3V − N₃ − 10)/6}` equals one on the boundary of a four-simplex `(5, 5)` and on its stellar
  subdivision `(6, 8)`, and changes the relative weight of two two-step histories with middle slices `(11, 27)`
  and `(10, 27)` by `e^X`.
* `slab_two_step_psd`, `slice_factor_sews`: inserting a slice factor as `D T D` keeps the two-step kernel positive
  semidefinite and sews as the original slabs with interior measure `D C D`, for every `D`. Sewing and positivity
  therefore leave `D` free.
* `remainder_form`, `two_ratios_fix_coefficients`, `density_limit`, `in_host_normalization`: on the fixed-length
  host, with the hinge traces retained and free coefficients on `N₄₁` and `N₃₂`, two sequences of closed histories
  with different limiting `N₃₂/N₄₁` on which the log-weight density beyond the curvature term vanishes fix both
  coefficients.

Inputs, not formalized: that a wedge acts as a scalar of its angle alone (lattice Bisognano–Wichmann property),
the absence of a flat hinge in the `α = 7` host (wedge angles from Gram matrices, checked numerically in
`02 Research/Angular rule commitment 2026-12-13/host_check.py`), the matched pair of histories, and the two
sequences of closed histories with limiting ratios `0.8198` and `0.7123`
(`02 Research/CDT angular normalization 2026-12-12/NOTE.md`). The commitment itself is a premise.
-/

noncomputable section
namespace Entropic.Extensions20261213.SingleWeight
open Real Set Filter Topology Matrix
open Entropic.Extensions20261119.AngularRule

/-- For a scalar transfer on the half-bond, "one full turn is the bond state `I₂/2`" is `2κ = 1`. -/
theorem full_turn_state_iff (κ : ℝ) :
    κ • (1 : Matrix (Fin 2) (Fin 2) ℝ) = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ↔ 2 * κ = 1 := by
  constructor
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
    linarith
  · intro h
    have hκ : κ = 1 / 2 := by linarith
    rw [hκ]

/-- The trace of a scalar transfer on the half-bond. -/
theorem hinge_trace (κ : ℝ) : Matrix.trace (κ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 2 * κ := by
  rw [Matrix.trace_smul, Matrix.trace_one]
  simp
  ring

/-- The second commitment with the semigroup law gives the angular rule. -/
theorem commitment_fixes_rule {k : ℝ → ℝ}
    (hpos : ∀ θ, 0 ≤ θ → 0 < k θ) (hcont : ContinuousOn k (Ici 0))
    (hsplit : ∀ a, 0 ≤ a → ∀ c, 0 ≤ c → k (a + c) = k a * k c)
    (hstate : k (2 * π) • (1 : Matrix (Fin 2) (Fin 2) ℝ) = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) :
    ∀ θ, 0 ≤ θ → k θ = Real.exp (-bFlat * θ) :=
  flat_subdivision_fixes_rule hpos hcont hsplit ((full_turn_state_iff _).mp hstate)

/-- A second weight `e^{λS}` on a history whose bond trace `W` is its whole weight has `λ = 0` when `S ≠ 0`. -/
theorem no_second_weight (lam S W : ℝ) (hW : W ≠ 0) (hS : S ≠ 0)
    (h : W * Real.exp (lam * S) = W) : lam = 0 := by
  have h1 : Real.exp (lam * S) = 1 := by
    have h' : W * Real.exp (lam * S) = W * 1 := by rw [mul_one]; exact h
    exact mul_left_cancel₀ hW h'
  have h2 : lam * S = 0 := by
    have h3 := congrArg Real.log h1
    rwa [Real.log_exp, Real.log_one] at h3
  exact (mul_eq_zero.mp h2).resolve_right hS

/-- The exponent `3V − N₃ − 10` of the slice factor. -/
def sliceExponent (V N3 : ℤ) : ℤ := 3 * V - N3 - 10

theorem slice_exponent_values :
    sliceExponent 5 5 = 0 ∧ sliceExponent 6 8 = 0 ∧ sliceExponent 11 27 = -4 ∧ sliceExponent 10 27 = -7 := by
  unfold sliceExponent
  norm_num

/-- The slice factor `D = exp{X (3V − N₃ − 10)/6}`. -/
def sliceFactor (X : ℝ) (V N3 : ℤ) : ℝ := Real.exp (X * (sliceExponent V N3 : ℝ) / 6)

theorem slice_factor_boundaries (X : ℝ) : sliceFactor X 5 5 = 1 ∧ sliceFactor X 6 8 = 1 := by
  unfold sliceFactor sliceExponent
  constructor <;> norm_num

/-- Two two-step histories with middle slices `(11, 27)` and `(10, 27)`: the slice factor enters squared and
changes their relative weight by `e^X`. -/
theorem slice_pair_ratio (X : ℝ) :
    (sliceFactor X 11 27) ^ 2 / (sliceFactor X 10 27) ^ 2 = Real.exp X := by
  unfold sliceFactor sliceExponent
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_sub]
  congr 1
  push_cast
  ring

variable {n : Type*} [Fintype n]

/-- A slice factor inserted as `D T D` keeps the two-step kernel positive semidefinite, for every `D`. -/
theorem slab_two_step_psd (T D : Matrix n n ℝ) : ((D * T * D)ᴴ * (D * T * D)).PosSemidef :=
  Matrix.posSemidef_conjTranspose_mul_self _

/-- Sewing two modified slabs with interior measure `C` is sewing the original slabs with interior measure
`D C D`, between the outer factors. -/
theorem slice_factor_sews (T D C : Matrix n n ℝ) :
    (D * T * D) * C * (D * T * D) = D * (T * (D * C * D) * T) * D := by
  simp only [Matrix.mul_assoc]

/-- With the hinge traces retained, `ln W = 6 ln 2 N₀ + a N₄₁ + b N₃₂`, and the curvature sum
`R = 6N₀ + xN₄₁ + yN₃₂` in turns, the log weight beyond the curvature term is linear in the simplex counts. -/
theorem remainder_form (N P Q a b x y : ℝ) :
    (6 * Real.log 2 * N + a * P + b * Q) - Real.log 2 * (6 * N + x * P + y * Q)
      = (a - x * Real.log 2) * P + (b - y * Real.log 2) * Q := by
  ring

/-- Two different limiting ratios fix both coefficients. -/
theorem two_ratios_fix_coefficients (α β q₁ q₂ : ℝ) (h : q₁ ≠ q₂)
    (h₁ : α + β * q₁ = 0) (h₂ : α + β * q₂ = 0) : α = 0 ∧ β = 0 := by
  have hβ : β = 0 := by
    have hm : β * (q₁ - q₂) = 0 := by linarith
    rcases mul_eq_zero.mp hm with h0 | h0
    · exact h0
    · exact absurd (sub_eq_zero.mp h0) h
  refine ⟨?_, hβ⟩
  rw [hβ] at h₁
  linarith

/-- Along a sequence of closed histories with `Q/P → q ≥ 0`, a vanishing density `(αP + βQ)/(P + Q)` gives
`α + βq = 0`. -/
theorem density_limit (α β q : ℝ) (P Q : ℕ → ℝ) (hq : 0 ≤ q) (hP : ∀ m, 0 < P m)
    (hr : Tendsto (fun m => Q m / P m) atTop (𝓝 q))
    (h0 : Tendsto (fun m => (α * P m + β * Q m) / (P m + Q m)) atTop (𝓝 0)) :
    α + β * q = 0 := by
  have key : ∀ m, (α * P m + β * Q m) / (P m + Q m) = (α + β * (Q m / P m)) / (1 + Q m / P m) := by
    intro m
    have hp : P m ≠ 0 := (hP m).ne'
    have e1 : α * P m + β * Q m = P m * (α + β * (Q m / P m)) := by field_simp
    have e2 : P m + Q m = P m * (1 + Q m / P m) := by field_simp
    rw [e1, e2, mul_div_mul_left _ _ hp]
  have hden : (1 + q) ≠ 0 := by positivity
  have lim : Tendsto (fun m => (α + β * (Q m / P m)) / (1 + Q m / P m)) atTop
      (𝓝 ((α + β * q) / (1 + q))) :=
    (tendsto_const_nhds.add (hr.const_mul β)).div (tendsto_const_nhds.add hr) hden
  have h0' : Tendsto (fun m => (α + β * (Q m / P m)) / (1 + Q m / P m)) atTop (𝓝 0) := by
    simpa only [key] using h0
  have hz : (α + β * q) / (1 + q) = 0 := tendsto_nhds_unique lim h0'
  rcases div_eq_zero_iff.mp hz with h1 | h1
  · exact h1
  · exact absurd h1 hden

/-- Two sequences of closed histories with different limiting ratios, on which the log-weight density beyond the
curvature term vanishes, fix both simplex coefficients of the host weight. -/
theorem in_host_normalization (a b x y q₁ q₂ : ℝ) (P₁ Q₁ P₂ Q₂ : ℕ → ℝ)
    (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂) (hne : q₁ ≠ q₂)
    (hP₁ : ∀ m, 0 < P₁ m) (hP₂ : ∀ m, 0 < P₂ m)
    (hr₁ : Tendsto (fun m => Q₁ m / P₁ m) atTop (𝓝 q₁))
    (hr₂ : Tendsto (fun m => Q₂ m / P₂ m) atTop (𝓝 q₂))
    (h₁ : Tendsto (fun m => ((a - x * Real.log 2) * P₁ m + (b - y * Real.log 2) * Q₁ m) / (P₁ m + Q₁ m))
      atTop (𝓝 0))
    (h₂ : Tendsto (fun m => ((a - x * Real.log 2) * P₂ m + (b - y * Real.log 2) * Q₂ m) / (P₂ m + Q₂ m))
      atTop (𝓝 0)) :
    a = x * Real.log 2 ∧ b = y * Real.log 2 := by
  have e₁ := density_limit _ _ q₁ P₁ Q₁ hq₁ hP₁ hr₁ h₁
  have e₂ := density_limit _ _ q₂ P₂ Q₂ hq₂ hP₂ hr₂ h₂
  obtain ⟨ha, hb⟩ := two_ratios_fix_coefficients _ _ q₁ q₂ hne e₁ e₂
  exact ⟨sub_eq_zero.mp ha, sub_eq_zero.mp hb⟩

end Entropic.Extensions20261213.SingleWeight
