import Mathlib

/-!
# Direction records, the free Wilson term and the diamond spinor response (Appendices I.9 and S.7)

I.9 derives the one-particle damping `γ_W = R s`, `R = λd/(2c)`, from a direction record of strength `s` renewed at
rate `λ`. The research notes of 14 December 2026 ask when one shared renewal per cell can supply the many-body Wilson
term, and compute the long-wavelength response of the filled diamond spinor. This file proves their algebra.

Shared renewal (Record bound):

* `mode_rank`: the projection orthogonal to the symmetric combination of four transported neighbours, with spin and
  `N_c` colours, has rank `g = 3(2N_c)`.
* `rate_bound`: if `M` stars each contribute at most `2λ` (signed contractions) to the expectation difference
  between the two extreme half-filled states and the generator difference is `λ s M g`, then `s ≤ 2/g`;
  `rate_bound_pos`: `s ≤ 1/g` for positive contractions.
* `sharp_signed`, `sharp_positive`: `K = I − sX` with spectrum of `X` in `[0, g]` is a contraction for `s ≤ 2/g`,
  and positive for `s ≤ 1/g`.
* `wilson_ceiling`: at `R = 0.2732`, `2R/6 < 0.0911 < 1/8 < 0.1435` and `2R/18 < 0.0304`.
* `extra_phases`, `extra_wilson`, `extra_record`: at phases `c·(1, i, −1, −i)`, `Σz = Σz² = 0`, the Wilson symbol
  is `8`, `V·V = 0`, `V†V = 16/3`; `inv_cube`: `z⁴ = −1` gives `z⁻³ = −z`.

Free marks (Independent records):

* `pair_return`, `shared_two`: `1 − (1 − d_i)(1 − d_j) = d_i + d_j − d_id_j`; a shared mark on two modes decays at
  `λ(2s − s²)`, short of additivity by `λs²`.
* `exterior_rank_one`: nonnegative eigenvalues with vanishing pair sum have at most one nonzero entry.
* `intensity_variance`: `E f² − (E f)² = E(f − Ef)² ≥ 0` for a finite mixture.

Filled sea:

* `cutoff_condition`: the extra branch `m + 8b` reaches `1` exactly when `b ≥ (1 − m)/8`; at `m = 0.00225` the
  threshold is `3991/32000`.
* `sea_arithmetic`: `0.456 R < 3991/32000`, `(3991/32000)/R > 0.85⁵`, the reference-sea factors `2⁻⁵` and `2⁻¹⁷`, and
  the three-colour exclusion `−0.613 − 4(0.32)(0.30) − 4R/3 > −1.792` from the certified band enclosures.

Long-wavelength response:

* `zone_center`: `v²/(2m³V) = 2/(3m³N³)` at `v² = 1/3`, `V = N³/4`, and its shares `> 96%`, `> 89%` of the
  finite-box electric values `0.94478`, `0.42975` at `m = 0.3`, `N = 3, 4`.
* `electric_average`, `current_average`: the angular averages `1/(3vk³)` and `v/(3k³)` from `⟨x²⟩ = ⟨z²⟩ = 1/3`,
  `⟨x²z²⟩ = 1/15`; `log_ratio`: the leading logarithms give `Z_B/Z_E = v²`.

Inputs, not formalized: the Fock-space operator statements, Poisson averaging, the band integrals and their
enclosures, and the numerical response tables (`02 Research/Diamond fermion response 2026-12-14`).
-/

noncomputable section
namespace Entropic.Extensions20261214.FermionRecord

open Complex

/-! ## Shared renewal -/

theorem mode_rank (Nc : ℕ) : 4 * (2 * Nc) - 2 * Nc = 3 * (2 * Nc) := by omega

/-- The rate bound from the two extreme half-filled states. -/
theorem rate_bound {ι : Type*} (stars : Finset ι) (k₁ k₂ : ι → ℝ) {rate s g : ℝ}
    (hrate : 0 < rate) (hg : 0 < g) (hM : 0 < stars.card)
    (hgen : rate * s * stars.card * g = rate * ∑ b ∈ stars, (k₂ b - k₁ b))
    (hk : ∀ b ∈ stars, k₂ b - k₁ b ≤ 2) : s ≤ 2 / g := by
  have hsum : ∑ b ∈ stars, (k₂ b - k₁ b) ≤ stars.card * 2 := by
    calc ∑ b ∈ stars, (k₂ b - k₁ b) ≤ ∑ _b ∈ stars, (2:ℝ) := Finset.sum_le_sum hk
      _ = stars.card * 2 := by simp
  have hc : (0:ℝ) < stars.card := by exact_mod_cast hM
  have : s * stars.card * g ≤ stars.card * 2 := by
    have h := hgen
    have : rate * (s * stars.card * g) ≤ rate * (stars.card * 2) := by
      calc rate * (s * stars.card * g) = rate * s * stars.card * g := by ring
        _ = rate * ∑ b ∈ stars, (k₂ b - k₁ b) := h
        _ ≤ rate * (stars.card * 2) := mul_le_mul_of_nonneg_left hsum hrate.le
    exact le_of_mul_le_mul_left this hrate
  rw [le_div_iff₀ hg]
  nlinarith

theorem rate_bound_pos {ι : Type*} (stars : Finset ι) (k₁ k₂ : ι → ℝ) {rate s g : ℝ}
    (hrate : 0 < rate) (hg : 0 < g) (hM : 0 < stars.card)
    (hgen : rate * s * stars.card * g = rate * ∑ b ∈ stars, (k₂ b - k₁ b))
    (hk : ∀ b ∈ stars, k₂ b - k₁ b ≤ 1) : s ≤ 1 / g := by
  have hsum : ∑ b ∈ stars, (k₂ b - k₁ b) ≤ stars.card * 1 := by
    calc ∑ b ∈ stars, (k₂ b - k₁ b) ≤ ∑ _b ∈ stars, (1:ℝ) := Finset.sum_le_sum hk
      _ = stars.card * 1 := by simp
  have hc : (0:ℝ) < stars.card := by exact_mod_cast hM
  have : s * stars.card * g ≤ stars.card * 1 := by
    have : rate * (s * stars.card * g) ≤ rate * (stars.card * 1) := by
      calc rate * (s * stars.card * g) = rate * s * stars.card * g := by ring
        _ = rate * ∑ b ∈ stars, (k₂ b - k₁ b) := hgen
        _ ≤ rate * (stars.card * 1) := mul_le_mul_of_nonneg_left hsum hrate.le
    exact le_of_mul_le_mul_left this hrate
  rw [le_div_iff₀ hg]
  nlinarith

/-- `1 − s n ∈ [−1, 1]` for `n ∈ [0, g]` and `0 ≤ s ≤ 2/g`. -/
theorem sharp_signed {s g n : ℝ} (hg : 0 < g) (hs : 0 ≤ s) (hsg : s ≤ 2 / g) (hn : 0 ≤ n) (hng : n ≤ g) :
    -1 ≤ 1 - s * n ∧ 1 - s * n ≤ 1 := by
  have : s * g ≤ 2 := by rwa [le_div_iff₀ hg] at hsg
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hng hs]

theorem sharp_positive {s g n : ℝ} (hg : 0 < g) (hs : 0 ≤ s) (hsg : s ≤ 1 / g) (hn : 0 ≤ n) (hng : n ≤ g) :
    0 ≤ 1 - s * n ∧ 1 - s * n ≤ 1 := by
  have : s * g ≤ 1 := by rwa [le_div_iff₀ hg] at hsg
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hng hs]

/-- The largest Wilson coefficients a shared renewal can supply at `R ≤ 0.2732`. -/
theorem wilson_ceiling {R : ℝ} (hR : R ≤ 0.2732) :
    2 * R / 6 < 0.0911 ∧ (0.0911 : ℝ) < 1 / 8 ∧ (1 : ℝ) / 8 < 0.1435 ∧ 2 * R / 18 < 0.0304 ∧ 2 * R / 6 < 0.168 := by
  refine ⟨by linarith, by norm_num, by norm_num, by linarith, by linarith⟩

/-- The extra momentum: the four phases `c·(1, i, −1, −i)`. -/
def extraPhase (c : ℂ) : Fin 4 → ℂ := ![c, c * I, -c, -(c * I)]

theorem extra_phases (c : ℂ) :
    (∑ j, extraPhase c j) = 0 ∧ (∑ j, extraPhase c j ^ 2) = 0 := by
  constructor
  · simp [extraPhase, Fin.sum_univ_four]
  · simp [extraPhase, Fin.sum_univ_four, mul_pow, I_sq]

/-- The six pair cosines `Re(z_j z̄_l)` at the extra momentum sum to `−2` for `|c| = 1`, so `W = Σ(1 − cos) = 8`. -/
theorem extra_wilson (c : ℂ) (hc : c * starRingEnd ℂ c = 1) :
    (6 : ℝ) - (((extraPhase c 0 * starRingEnd ℂ (extraPhase c 1)).re + (extraPhase c 0 * starRingEnd ℂ (extraPhase c 2)).re
      + (extraPhase c 0 * starRingEnd ℂ (extraPhase c 3)).re + (extraPhase c 1 * starRingEnd ℂ (extraPhase c 2)).re
      + (extraPhase c 1 * starRingEnd ℂ (extraPhase c 3)).re + (extraPhase c 2 * starRingEnd ℂ (extraPhase c 3)).re))
      = 8 := by
  have h1 : ∀ w : ℂ, c * w * starRingEnd ℂ c = w := fun w => by
    rw [mul_comm c w, mul_assoc, hc, mul_one]
  simp only [extraPhase, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, map_mul, map_neg, conj_I]
  have e1 : c * (starRingEnd ℂ c * -I) = -I := by rw [← mul_assoc, hc, one_mul]
  have e2 : c * -starRingEnd ℂ c = -1 := by rw [mul_neg, hc]
  have e3 : c * -(starRingEnd ℂ c * -I) = I := by
    rw [mul_neg, ← mul_assoc, hc]; ring
  have e4 : c * I * -starRingEnd ℂ c = -I := by
    rw [mul_neg, mul_right_comm, hc]; ring
  have e5 : c * I * -(starRingEnd ℂ c * -I) = -1 := by
    have : c * I * -(starRingEnd ℂ c * -I) = (c * starRingEnd ℂ c) * (I * I) := by ring
    rw [this, hc, I_mul_I]; ring
  have e6 : -c * -(starRingEnd ℂ c * -I) = -I := by
    have : -c * -(starRingEnd ℂ c * -I) = (c * starRingEnd ℂ c) * (-I) := by ring
    rw [this, hc]; ring
  rw [e1, e2, e3, e4, e5, e6]
  simp
  norm_num

/-- `V·V = (4/3)Σz² − (1/3)(Σz)² = 0` and `V†V = (4/3)Σ|z|² − (1/3)|Σz|² = 16/3` at the extra momentum. -/
theorem extra_record (c : ℂ) (hc : Complex.normSq c = 1) :
    4 / 3 * (∑ j, extraPhase c j ^ 2) - 1 / 3 * (∑ j, extraPhase c j) ^ 2 = 0 ∧
    4 / 3 * (∑ j, Complex.normSq (extraPhase c j)) - 1 / 3 * Complex.normSq (∑ j, extraPhase c j) = 16 / 3 := by
  obtain ⟨h1, h2⟩ := extra_phases c
  refine ⟨by rw [h1, h2]; ring, ?_⟩
  rw [h1]
  simp [extraPhase, Fin.sum_univ_four, Complex.normSq_mul, Complex.normSq_neg, hc]
  norm_num

/-- `z⁴ = −1` gives `z⁻³ = −z`, so the five-edge improvement is a multiple of the nearest-neighbour symbol there. -/
theorem inv_cube {z : ℂ} (hz : z ^ 4 = -1) : z⁻¹ ^ 3 = -z := by
  have hz0 : z ≠ 0 := by
    rintro rfl; norm_num at hz
  have h3 : z ^ 3 ≠ 0 := pow_ne_zero 3 hz0
  rw [inv_pow, inv_eq_iff_eq_inv, ← one_div, eq_div_iff (neg_ne_zero.mpr hz0)]
  linear_combination -hz

/-! ## Free marks -/

theorem pair_return (di dj : ℝ) : 1 - (1 - di) * (1 - dj) = di + dj - di * dj := by ring

theorem shared_two (rate s : ℝ) : rate * (1 - (1 - s) ^ 2) = rate * (2 * s) - rate * s ^ 2 := by ring

/-- Exterior square: nonnegative eigenvalues of `D` with vanishing pair sum have pairwise zero products, i.e.
`rank D ≤ 1`. -/
theorem exterior_rank_one {n : ℕ} (d : Fin n → ℝ) (hd : ∀ i, 0 ≤ d i)
    (h : ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, d p.1 * d p.2 = 0) :
    ∀ i j, i ≠ j → d i * d j = 0 := by
  intro i j hij
  have hnn : ∀ p ∈ (Finset.univ : Finset (Fin n)).offDiag, 0 ≤ d p.1 * d p.2 :=
    fun p _ => mul_nonneg (hd _) (hd _)
  have := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h (i, j) (by simp [hij])
  simpa using this

/-- A fluctuating shared intensity: `E f² − (E f)² = E(f − E f)² ≥ 0`. -/
theorem intensity_variance {ι : Type*} (S : Finset ι) (w f : ι → ℝ) (hw : ∀ i ∈ S, 0 ≤ w i)
    (h1 : ∑ i ∈ S, w i = 1) :
    (∑ i ∈ S, w i * f i ^ 2) - (∑ i ∈ S, w i * f i) ^ 2
      = ∑ i ∈ S, w i * (f i - ∑ j ∈ S, w j * f j) ^ 2 ∧
    (∑ i ∈ S, w i * f i) ^ 2 ≤ ∑ i ∈ S, w i * f i ^ 2 := by
  set m := ∑ j ∈ S, w j * f j
  have expand : ∑ i ∈ S, w i * (f i - m) ^ 2
      = (∑ i ∈ S, w i * f i ^ 2) - 2 * m * (∑ i ∈ S, w i * f i) + m ^ 2 * ∑ i ∈ S, w i := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _; ring
  have eq : (∑ i ∈ S, w i * f i ^ 2) - m ^ 2 = ∑ i ∈ S, w i * (f i - m) ^ 2 := by
    rw [expand, h1]; ring
  refine ⟨eq, ?_⟩
  have : 0 ≤ ∑ i ∈ S, w i * (f i - m) ^ 2 :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  linarith

/-! ## Filled sea -/

theorem cutoff_condition (m b : ℝ) : 1 ≤ m + 8 * b ↔ (1 - m) / 8 ≤ b := by
  constructor <;> intro h <;> linarith

theorem threshold_value : (1 - (0.00225 : ℝ)) / 8 = 3991 / 32000 := by norm_num

theorem sea_arithmetic :
    (0.456 : ℝ) * 0.2732 < 3991 / 32000 ∧ (0.85 : ℝ) ^ 5 < 3991 / 32000 / 0.2732 ∧
    ((1 : ℝ) - 1 / 2) ^ (6 * 1 - 1) = 1 / 32 ∧ ((1 : ℝ) - 1 / 2) ^ (6 * 3 - 1) = 1 / 131072 ∧
    (-0.613 : ℝ) - 4 * 0.32 * 0.30 - 4 * 0.2732 / 3 > -1.792 := by
  norm_num

/-! ## Long-wavelength response -/

/-- The zone-center electric term `v²/(2m³V)` with `v² = 1/3`, `V = N³/4`. -/
theorem zone_center (m N : ℝ) (hm : m ≠ 0) (hN : N ≠ 0) :
    (1 / 3) / (2 * m ^ 3 * (N ^ 3 / 4)) = 2 / (3 * m ^ 3 * N ^ 3) := by
  field_simp; ring

theorem zone_center_shares :
    0.96 * 0.94478 < 2 / (3 * (0.3 : ℝ) ^ 3 * 3 ^ 3) ∧ 2 / (3 * (0.3 : ℝ) ^ 3 * 3 ^ 3) < 0.94478 ∧
    0.89 * 0.42975 < 2 / (3 * (0.3 : ℝ) ^ 3 * 4 ^ 3) ∧ 2 / (3 * (0.3 : ℝ) ^ 3 * 4 ^ 3) < 0.42975 := by
  norm_num

/-- The electric shell integrand `2·2v²(1 − x²)/(2vk)³` averaged with `⟨x²⟩ = 1/3`. -/
theorem electric_average {v k : ℝ} (hv : v ≠ 0) (hk : k ≠ 0) :
    2 * 2 * v ^ 2 * (1 - 1 / 3) / (2 * v * k) ^ 3 = 1 / (3 * v * k ^ 3) := by
  field_simp; ring

/-- The `q²` coefficient `v[1 + (1 − 2x²)(1 − 2z²) + (1 − x²)(1 − z²)]/(4k³)`, linear in `x²`, `z²`, `x²z²`,
averaged with `⟨x²⟩ = ⟨z²⟩ = 1/3`, `⟨x²z²⟩ = 1/15`. -/
theorem current_average {v k : ℝ} (hk : k ≠ 0) :
    v * (3 - 3 * (1 / 3) - 3 * (1 / 3) + 5 * (1 / 15)) / (4 * k ^ 3) = v / (3 * k ^ 3) := by
  field_simp; ring

theorem current_integrand (x2 z2 : ℝ) :
    1 + (1 - 2 * x2) * (1 - 2 * z2) + (1 - x2) * (1 - z2) = 3 - 3 * x2 - 3 * z2 + 5 * (x2 * z2) := by ring

theorem log_ratio {v L : ℝ} (hv : v ≠ 0) (hL : L ≠ 0) :
    (v * L / (6 * Real.pi ^ 2)) / (L / (6 * Real.pi ^ 2 * v)) = v ^ 2 := by
  have : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

/-- Conditional record strengths for the improved speed match `r_W ≃ 0.168`. -/
theorem record_targets :
    (0.224 : ℝ) * (3 / 4) = 0.168 ∧ 0.62 < (0.168 : ℝ) / 0.2683 ∧ (0.168 : ℝ) / 0.2683 < 0.63 ∧
    0.61 < (0.168 : ℝ) / 0.2732 ∧ (0.168 : ℝ) / 0.2732 < 0.62 := by
  norm_num

end Entropic.Extensions20261214.FermionRecord
