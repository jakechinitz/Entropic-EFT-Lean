import Mathlib

/-!
# Ring curvature, the auxiliary separation and the slot count of the occupied hexagon (Appendix I.7a)

The occupied adjoint ring of I.7a has, in each adjoint eigenphase `φ`, a six-site twisted cycle with pinning `ϑ` at
the anchor. This file proves the algebra behind the 14 December 2026 revision of I.7a.

Auxiliary separation:

* `cos_pi_div_six_le`, `path_lowest`: the lowest Dirichlet eigenvalue of the five-site path is
  `2 − 2cos(π/6) = 2 − √3`, and for every total phase `φ` some free plane wave on the six-site cycle has
  `2 − 2cos((φ + 2πk)/6) ≤ 2 − √3` (`cycle_plane_wave`).
* `separation`: with the lowest eigenvalue of each phase sector below `2 − √3 + 5ϑ/6` and below `2`, and the second
  above `2 + ϑ − √3`, every sector has separation at least `max(ϑ/6, ϑ − 2)`, positive for every `ϑ > 0`.

Curvature of the scalar branch:

* `F`, `hasDerivAt_F`, `hasDerivAt_F'`: `F(s) = s D₅(ϑ+s) − 2D₄(ϑ+s)` and its first two derivatives; the second is
  `10x⁴ − 48x² + 18 + s(20x³ − 24x)` with `x = ϑ + s`.
* `F''_pos`: positive for `ϑ ≥ 4`, `s ≥ 0`.

Quartic matching to the finite-count action:

* `adjoint_moments`: for `θ₁ + θ₂ + θ₃ = 0` the six nonzero adjoint phases `θᵢ − θⱼ` have
  `Σφ² = 6T`, `Σφ⁴ = 9T²`, `T = Σθᵢ²`.
* `ring_quartic`: with `a_t J = βA/16`, `s₊ − s = (2/A)(y + (B/A²)y²)` and `y = 1 − cos φ` to fourth order, the ring
  action is `(3β/8)T − (3β/64)(1 − η)T²`, `η = 6B/A²`.
* `count_quartic`: `βδ + β²δ²/(2M)` with `δ = 3T/8 − 3T²/64` is `(3β/8)T − (3β/64)(1 − 3β/(2M))T²` plus terms
  of order `T³`.
* `eta_at_two`, `vartheta_at_two`: at `x = 2` the pinning is zero and `η = 35/36`.
* `slot_condition`: `3β/(2M) < 35/36` exactly when `M > 54β/35`.
* `fourteen_slots`: for `β = 8.7736610450` and the return bound `M ≥ 13.8693`, an integer count satisfies both
  conditions exactly when it is at least fourteen.

Clock normalization:

* `clock_square`: `r = 4√2/3` has `r² = 32/9`, so `3r²/16 = 2/3`.
* `common_cone`: `dκ_E = 2h/r`, `dκ_M = r/(8h)` satisfy `4 (dκ_E)(dκ_M) = 1`, and
  `g² = 16h/(√3 r) = 2√6 h`.

Inputs, not formalized: the Schur-complement identity and the monotonicity of `ϑ(x)` and `η(x)` on `x > 2` (checked
symbolically in `02 Research/Ring curvature matching 2026-12-14/coupling.py`), the value of `β` from the character
moments of I.4 and I.5, the return-probability bound of I.6, and the strong-pinning resolvent estimates.
-/

noncomputable section
namespace Entropic.Extensions20261214.RingMatching

open Real

/-! ## Auxiliary separation -/

/-- `2 − 2cos(π/6) = 2 − √3`, the lowest eigenvalue of the five-site Dirichlet path. -/
theorem path_lowest : 2 - 2 * Real.cos (π / 6) = 2 - Real.sqrt 3 := by
  rw [Real.cos_pi_div_six]; ring

/-- On `|x| ≤ π/6`, `cos x ≥ cos(π/6)`. -/
theorem cos_pi_div_six_le {x : ℝ} (hx : |x| ≤ π / 6) : Real.cos (π / 6) ≤ Real.cos x := by
  rw [← Real.cos_abs x]
  apply Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg x)
  · linarith [Real.pi_pos]
  · exact hx

/-- For every total phase `φ` one plane wave of the six-site twisted cycle has eigenvalue at most `2 − √3`. -/
theorem cycle_plane_wave (φ : ℝ) :
    ∃ k : ℤ, 2 - 2 * Real.cos ((φ + 2 * π * k) / 6) ≤ 2 - Real.sqrt 3 := by
  refine ⟨-round (φ / (2 * π)), ?_⟩
  have hπ : 0 < 2 * π := by positivity
  have hr : |φ / (2 * π) - round (φ / (2 * π))| ≤ 1 / 2 := abs_sub_round _
  have hx : |(φ + 2 * π * ((-round (φ / (2 * π)) : ℤ) : ℝ)) / 6| ≤ π / 6 := by
    have e : (φ + 2 * π * ((-round (φ / (2 * π)) : ℤ) : ℝ)) / 6
        = (2 * π / 6) * (φ / (2 * π) - round (φ / (2 * π))) := by
      push_cast; field_simp; ring
    rw [e, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * π / 6)]
    calc 2 * π / 6 * |φ / (2 * π) - round (φ / (2 * π))| ≤ 2 * π / 6 * (1 / 2) :=
          mul_le_mul_of_nonneg_left hr (by positivity)
      _ = π / 6 := by ring
  have := cos_pi_div_six_le hx
  rw [Real.cos_pi_div_six] at this
  linarith

/-- The separation of every phase sector, from the plane-wave bound, the anchor trial state and interlacing with
the five-site path. -/
theorem separation {ϑ e₁ e₂ : ℝ} (hϑ : 0 < ϑ)
    (h₁ : e₁ ≤ 2 - Real.sqrt 3 + 5 * ϑ / 6) (h₁' : e₁ ≤ 2) (h₂ : 2 + ϑ - Real.sqrt 3 ≤ e₂) :
    max (ϑ / 6) (ϑ - 2) ≤ e₂ - e₁ ∧ 0 < e₂ - e₁ := by
  have hs : Real.sqrt 3 ≤ 2 := by
    rw [show (2:ℝ) = Real.sqrt 4 by rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  refine ⟨max_le (by linarith) (by linarith), by linarith⟩

/-! ## Curvature of the scalar branch -/

/-- `D₄(x) = x⁴ − 3x² + 1`. -/
def D4 (x : ℝ) : ℝ := x ^ 4 - 3 * x ^ 2 + 1
/-- `D₅(x) = x⁵ − 4x³ + 3x`. -/
def D5 (x : ℝ) : ℝ := x ^ 5 - 4 * x ^ 3 + 3 * x

/-- The Schur-complement function of the scalar branch, `F(s) = s D₅(ϑ+s) − 2D₄(ϑ+s)`. -/
def F (ϑ s : ℝ) : ℝ := s * D5 (ϑ + s) - 2 * D4 (ϑ + s)

/-- Its first derivative. -/
def F' (ϑ s : ℝ) : ℝ :=
  D5 (ϑ + s) + s * (5 * (ϑ + s) ^ 4 - 12 * (ϑ + s) ^ 2 + 3) - 2 * (4 * (ϑ + s) ^ 3 - 6 * (ϑ + s))

/-- Its second derivative, `10x⁴ − 48x² + 18 + s(20x³ − 24x)` with `x = ϑ + s`. -/
def F'' (ϑ s : ℝ) : ℝ :=
  10 * (ϑ + s) ^ 4 - 48 * (ϑ + s) ^ 2 + 18 + s * (20 * (ϑ + s) ^ 3 - 24 * (ϑ + s))

theorem F_poly (ϑ s : ℝ) : F ϑ s =
    s * ((ϑ + s) ^ 5 - 4 * (ϑ + s) ^ 3 + 3 * (ϑ + s)) - 2 * ((ϑ + s) ^ 4 - 3 * (ϑ + s) ^ 2 + 1) := rfl

theorem hasDerivAt_F (ϑ s : ℝ) : HasDerivAt (F ϑ) (F' ϑ s) s := by
  have hx : HasDerivAt (fun s : ℝ => ϑ + s) 1 s := (hasDerivAt_id s).const_add ϑ
  have h :=
    ((hasDerivAt_id s).mul (((hx.pow 5).sub ((hx.pow 3).const_mul 4)).add (hx.const_mul 3))).sub
      ((((hx.pow 4).sub ((hx.pow 2).const_mul 3)).add_const 1).const_mul 2)
  convert h using 1
  · funext t; simp [F, D4, D5]
  · simp [F', D5]; ring

theorem hasDerivAt_F' (ϑ s : ℝ) : HasDerivAt (F' ϑ) (F'' ϑ s) s := by
  have hx : HasDerivAt (fun s : ℝ => ϑ + s) 1 s := (hasDerivAt_id s).const_add ϑ
  have hD5 := ((hx.pow 5).sub ((hx.pow 3).const_mul 4)).add (hx.const_mul 3)
  have hq := (((hx.pow 4).const_mul 5).sub ((hx.pow 2).const_mul 12)).add_const 3
  have hD4 := ((hx.pow 3).const_mul 4).sub (hx.const_mul 6)
  have h := (hD5.add ((hasDerivAt_id s).mul hq)).sub (hD4.const_mul 2)
  convert h using 1
  · funext t; simp [F', D5]
  · simp [F'']; ring

/-- The second derivative is positive on the strong-pinning branch. -/
theorem F''_pos {ϑ s : ℝ} (hϑ : 4 ≤ ϑ) (hs : 0 ≤ s) : 0 < F'' ϑ s := by
  unfold F''
  set x := ϑ + s with hxdef
  have hx : 4 ≤ x := by linarith
  have hx2 : 16 ≤ x ^ 2 := by nlinarith
  have h1 : 0 < 10 * x ^ 4 - 48 * x ^ 2 + 18 := by
    nlinarith [mul_le_mul_of_nonneg_left hx2 (sq_nonneg x)]
  have h2 : 0 ≤ 20 * x ^ 3 - 24 * x := by nlinarith [sq_nonneg x]
  nlinarith [mul_nonneg hs h2]

/-! ## Quartic matching -/

/-- The six nonzero adjoint phases of `diag(θ₁, θ₂, θ₃)`, `θ₁ + θ₂ + θ₃ = 0`. -/
theorem adjoint_moments (a b c : ℝ) (h : a + b + c = 0) :
    let T := a ^ 2 + b ^ 2 + c ^ 2
    2 * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) = 6 * T ∧
    2 * ((a - b) ^ 4 + (b - c) ^ 4 + (c - a) ^ 4) = 9 * T ^ 2 := by
  intro T
  have hc : c = -a - b := by linarith
  subst hc
  constructor <;> ring

/-- The ring action to fourth order. With `Σy = 3T − 3T²/8` and `Σy² = 9T²/4` (from `adjoint_moments` and
`y = φ²/2 − φ⁴/24 + O(φ⁶)`), and `a_t J = βA/16`, the summed cost `a_t J Σ (2/A)(y + (B/A²)y²)` is
`(3β/8)T − (3β/64)(1 − 6B/A²)T²`. -/
theorem ring_quartic (β A B T : ℝ) (hA : A ≠ 0) :
    β * A / 16 * ((2 / A) * ((3 * T - 3 * T ^ 2 / 8) + B / A ^ 2 * (9 * T ^ 2 / 4)))
      = 3 * β / 8 * T - 3 * β / 64 * (1 - 6 * B / A ^ 2) * T ^ 2 := by
  field_simp; ring

/-- The finite-count action `−M ln(1 − βδ/M) = βδ + β²δ²/(2M) + …` with `δ = 3T/8 − 3T²/64`: the exact remainder
of the first two terms beyond the quartic order is displayed. -/
theorem count_quartic (β M T : ℝ) (hM : M ≠ 0) :
    β * (3 * T / 8 - 3 * T ^ 2 / 64) + β ^ 2 * (3 * T / 8 - 3 * T ^ 2 / 64) ^ 2 / (2 * M)
      = 3 * β / 8 * T - 3 * β / 64 * (1 - 3 * β / (2 * M)) * T ^ 2
        + β ^ 2 / (2 * M) * (-(9 / 256) * T ^ 3 + 9 / 4096 * T ^ 4) := by
  field_simp; ring

/-- The pinning as a function of `x = ϑ + s₊` at zero flux. -/
def varthetaOf (x : ℝ) : ℝ := x - 2 * (x ^ 2 - 2) / (x * (x ^ 2 - 3))

/-- The quartic ratio `η = 6B/A²` at zero flux as a function of `x`. -/
def etaOf (x : ℝ) : ℝ :=
  12 * x ^ 2 * (x ^ 2 - 3) * (5 * x ^ 6 - 19 * x ^ 4 + 17 * x ^ 2 + 21) /
    ((x ^ 2 - 1) ^ 2 * (x ^ 6 - 4 * x ^ 4 + 3 * x ^ 2 + 12) ^ 2)

theorem vartheta_at_two : varthetaOf 2 = 0 := by norm_num [varthetaOf]

theorem eta_at_two : etaOf 2 = 35 / 36 := by norm_num [etaOf]

/-- Quartic matching `η = 3β/(2M)` has a solution with `η < 35/36` exactly when `M > 54β/35`. -/
theorem slot_condition {β M : ℝ} (hM : 0 < M) :
    3 * β / (2 * M) < 35 / 36 ↔ 54 * β / 35 < M := by
  rw [div_lt_iff₀ (by positivity), div_lt_iff₀ (by norm_num : (0:ℝ) < 35)]
  constructor <;> intro h <;> nlinarith

/-- At `β = 8.7736610450` the ring condition is `M > 13.5365…`; with the return bound `M ≥ 13.8693` of I.6 the
admissible integer counts are exactly those at least fourteen. -/
theorem fourteen_slots (M : ℕ) :
    (54 * (8.7736610450 : ℝ) / 35 < M ∧ (13.8693 : ℝ) ≤ M) ↔ 14 ≤ M := by
  constructor
  · rintro ⟨-, h⟩
    rcases Nat.lt_or_ge M 14 with hlt | hge
    · have : (M : ℝ) ≤ 13 := by exact_mod_cast Nat.lt_succ_iff.mp hlt
      linarith
    · exact hge
  · intro h
    have : (14 : ℝ) ≤ M := by exact_mod_cast h
    constructor <;> norm_num <;> linarith

/-! ## Clock normalization -/

theorem clock_square : (4 * Real.sqrt 2 / 3) ^ 2 = 32 / 9 ∧ 3 * (4 * Real.sqrt 2 / 3) ^ 2 / 16 = 2 / 3 := by
  have h : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  constructor <;> nlinarith [h]

/-- The common cone `4d²κ_Eκ_M = 1` and the coupling `g² = 8dκ_E/√3 = 2√6 h` at `r = 4√2/3`. -/
theorem common_cone {h : ℝ} (hh : 0 < h) :
    let r := 4 * Real.sqrt 2 / 3
    4 * (2 * h / r) * (r / (8 * h)) = 1 ∧ 8 * (2 * h / r) / Real.sqrt 3 = 2 * Real.sqrt 6 * h := by
  intro r
  have h2 : 0 < Real.sqrt 2 := by positivity
  have h3 : 0 < Real.sqrt 3 := by positivity
  have hr : 0 < r := by positivity
  have h6 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  constructor
  · field_simp; norm_num
  · rw [h6]
    have e2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have e3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    simp only [r]
    field_simp
    nlinarith [e2, e3]

end Entropic.Extensions20261214.RingMatching
