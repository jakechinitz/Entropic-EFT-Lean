import Mathlib

/-!
# The full diamond scalar determinant misses the common speed (Appendix S.7)

For the gapped complex scalar of S.4 on the diamond lattice times discrete time, with spatial bond length one,
`a² = 32/9`, straight link integrals and zero bare stiffness, each closed walk of length `n` carries weight `r^n/n`,
and the squared spatial and mixed areas give `Z_B` and `Z_E`. This file proves the algebra of the bound
`c² = Z_B/Z_E < 0.9` of 14 December 2026.

Tetrahedral covariance (unit vectors with `d_i·d_j = −1/3`, step probabilities `u_i`, `Σu_i = 1`):

* `variance_eq`: `V = 1 − |μ|² = (8/3)e₂(u)`.
* `defect_eq`: `D = V² − Tr C² = (32/3)e₃(u)`.

Bound at every order:

* `magnetic_per_count`: `⟨B⟩ = p³D/(6(p − 1))` with `D ≤ 2/3` gives `b_p ≤ p³/(9(p − 1))`.
* `variance_lower`: `S_p/S_{p−1} ≥ 7` gives `V̄_p = (4/3)(1 − 4S_{p−1}/S_p) ≥ 4/7`.
* `electric_lower`: for `4/7 ≤ V ≤ 1`, `e_p = a²(2p/(2p + 1))[(p + 1)V/3 + (1 − V)/2] ≥ (128/189)(p + 1)`.
* `large_q_ratio`: for `p ≥ 3`, `q ≥ p/2`, `b_p/(q e_p) ≤ (21/64)p²/(p² − 1) ≤ 189/512`.
* `small_q_ratio`: for `p ≥ 6`, `2q < p`, `S_p/S_{p−1} ≤ 16`,
  `(S_p/S_{p−1})(q + 1)b_p/[2p(2p − 1)e_{p−1}] ≤ 441/880`.
* `finite_cases`: the maxima `3/22`, `5/36`, `99/532` at `p = 3, 4, 5` lie below `441/880`.
* `total_bound`: `189/512 + 441/880 < 9/10`; `assemble`: with each electric term used at most once in each case,
  the magnetic sum is below `0.9` times the electric sum.
* `speed_bracket`: `0.05893092 < c² < 0.05893095` gives `0.2427569 < c < 0.2427570`.

Inputs, not formalized: the walk counts `S_p`, `W_pq` and the conditional moments of the areas, the log-convexity
`7 ≤ S_p/S_{p−1} ≤ 16`, and the exact rational sums through length 240 with their tail bound
(`02 Research/Diamond photon speed 2026-12-14/check.py`).
-/

noncomputable section
namespace Entropic.Extensions20261214.DiamondPhoton

/-- `|μ|²` for step probabilities `a, b, c, d` on the four tetrahedral unit vectors. -/
def meanSq (a b c d : ℝ) : ℝ :=
  a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 - 2 / 3 * (a * b + a * c + a * d + b * c + b * d + c * d)

/-- `Tr C²` of the step covariance. -/
def covSq (a b c d : ℝ) : ℝ :=
  (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) + 2 / 9 * (a * b + a * c + a * d + b * c + b * d + c * d)
  - 2 * (a * (a - (b + c + d) / 3) ^ 2 + b * (b - (a + c + d) / 3) ^ 2
        + c * (c - (a + b + d) / 3) ^ 2 + d * (d - (a + b + c) / 3) ^ 2)
  + meanSq a b c d ^ 2

def e2 (a b c d : ℝ) : ℝ := a * b + a * c + a * d + b * c + b * d + c * d
def e3 (a b c d : ℝ) : ℝ := a * b * c + a * b * d + a * c * d + b * c * d

theorem variance_eq {a b c d : ℝ} (h : a + b + c + d = 1) : 1 - meanSq a b c d = 8 / 3 * e2 a b c d := by
  have hd : d = 1 - a - b - c := by linarith
  subst hd; unfold meanSq e2; ring

theorem defect_eq {a b c d : ℝ} (h : a + b + c + d = 1) :
    (1 - meanSq a b c d) ^ 2 - covSq a b c d = 32 / 3 * e3 a b c d := by
  have hd : d = 1 - a - b - c := by linarith
  subst hd; unfold covSq meanSq e3; ring

theorem magnetic_per_count {p D : ℝ} (hp : 1 < p) (hD : D ≤ 2 / 3) :
    p ^ 3 * D / (6 * (p - 1)) ≤ p ^ 3 / (9 * (p - 1)) := by
  have h1 : 0 < p - 1 := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : 0 ≤ p ^ 3 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hD (mul_nonneg this h1.le)]

theorem variance_lower {ρ : ℝ} (hρ : 7 ≤ ρ) : 4 / 7 ≤ 4 / 3 * (1 - 4 / ρ) := by
  have hρ0 : 0 < ρ := by linarith
  have : 4 / ρ ≤ 4 / 7 := by
    rw [div_le_div_iff₀ hρ0 (by norm_num)]; linarith
  linarith

theorem electric_lower {p V : ℝ} (hp : 1 ≤ p) (hV : 4 / 7 ≤ V) :
    128 / 189 * (p + 1) ≤ 32 / 9 * (2 * p / (2 * p + 1)) * ((p + 1) * V / 3 + (1 - V) / 2) := by
  have h0 : 0 < 2 * p + 1 := by linarith
  rw [show 32 / 9 * (2 * p / (2 * p + 1)) * ((p + 1) * V / 3 + (1 - V) / 2)
      = 32 / 9 * (2 * p) * ((2 * p - 1) * V / 6 + 1 / 2) / (2 * p + 1) by field_simp; ring]
  rw [le_div_iff₀ h0]
  nlinarith [mul_le_mul_of_nonneg_left hV (by nlinarith : (0:ℝ) ≤ 2 * p * (2 * p - 1))]

/-- Case `q ≥ p/2`. -/
theorem large_q_ratio {p q b e : ℝ} (hp : 3 ≤ p) (hq : p / 2 ≤ q)
    (hb : b ≤ p ^ 3 / (9 * (p - 1))) (he : 128 / 189 * (p + 1) ≤ e) :
    b / (q * e) ≤ 189 / 512 := by
  have hq0 : 0 < q := by linarith
  have he0 : 0 < e := by nlinarith
  rw [div_le_iff₀ (by positivity)]
  have h1 : b ≤ p ^ 3 / (9 * (p - 1)) := hb
  have hden : 0 < 9 * (p - 1) := by linarith
  have key : p ^ 3 / (9 * (p - 1)) ≤ 189 / 512 * (p / 2 * (128 / 189 * (p + 1))) := by
    rw [div_le_iff₀ hden]; nlinarith [sq_nonneg p]
  have mono : p / 2 * (128 / 189 * (p + 1)) ≤ q * e :=
    mul_le_mul hq he (by positivity) hq0.le
  nlinarith

/-- `(21/64)p²/(p² − 1) ≤ 189/512` for `p ≥ 3`. -/
theorem large_q_constant {p : ℝ} (hp : 3 ≤ p) : 21 / 64 * p ^ 2 / (p ^ 2 - 1) ≤ 189 / 512 := by
  have : 0 < p ^ 2 - 1 := by nlinarith
  rw [div_le_iff₀ this]; nlinarith

/-- Case `q < p/2`, `p ≥ 6`: comparison with the electric term of length `p − 1, q + 1`. -/
theorem small_q_ratio {p q b e ρ : ℝ} (hp : 6 ≤ p) (hq : 0 ≤ q) (hqp : 2 * q + 1 ≤ p)
    (hρ : ρ ≤ 16) (hb : b ≤ p ^ 3 / (9 * (p - 1))) (hb0 : 0 ≤ b)
    (he : 128 / 189 * p ≤ e) :
    ρ * (q + 1) * b / (2 * p * (2 * p - 1) * e) ≤ 441 / 880 := by
  have hp1 : 0 < p - 1 := by linarith
  have he0 : 0 < e := by nlinarith
  have hden : 0 < 2 * p * (2 * p - 1) * e := by
    have : 0 < 2 * p - 1 := by linarith
    positivity
  rw [div_le_iff₀ hden]
  -- numerator bound
  have hn : ρ * (q + 1) * b ≤ 16 * ((p + 1) / 2) * (p ^ 3 / (9 * (p - 1))) := by
    have hq1 : q + 1 ≤ (p + 1) / 2 := by linarith
    have hb' : 0 ≤ p ^ 3 / (9 * (p - 1)) := by positivity
    calc ρ * (q + 1) * b ≤ 16 * (q + 1) * b := by
          have : 0 ≤ (q + 1) * b := by positivity
          nlinarith
      _ ≤ 16 * ((p + 1) / 2) * b := by nlinarith
      _ ≤ 16 * ((p + 1) / 2) * (p ^ 3 / (9 * (p - 1))) := by
          apply mul_le_mul_of_nonneg_left hb; positivity
  have hd : 2 * p * (2 * p - 1) * (128 / 189 * p) ≤ 2 * p * (2 * p - 1) * e := by
    apply mul_le_mul_of_nonneg_left he
    have : 0 < 2 * p - 1 := by linarith
    positivity
  have key : 16 * ((p + 1) / 2) * (p ^ 3 / (9 * (p - 1)))
      ≤ 441 / 880 * (2 * p * (2 * p - 1) * (128 / 189 * p)) := by
    rw [show 16 * ((p + 1) / 2) * (p ^ 3 / (9 * (p - 1))) = 8 * (p + 1) * p ^ 3 / (9 * (p - 1)) by
      field_simp; norm_num]
    rw [div_le_iff₀ (by linarith)]
    have h3 : 0 ≤ p ^ 3 := by positivity
    -- reduces to 29p² − 181p + 42 ≥ 0 times p³
    have hq : 0 ≤ 29 * p ^ 2 - 181 * p + 42 := by nlinarith
    nlinarith [mul_nonneg h3 hq]
  nlinarith

theorem finite_cases : (3:ℝ) / 22 ≤ 441 / 880 ∧ (5:ℝ) / 36 ≤ 441 / 880 ∧ (99:ℝ) / 532 ≤ 441 / 880 := by
  norm_num

theorem total_bound : (189:ℝ) / 512 + 441 / 880 < 9 / 10 := by norm_num

/-- Assembling the two cases: each electric term is used at most once in each case. -/
theorem assemble {B B₁ B₂ E : ℝ} (hB : B = B₁ + B₂) (h₁ : B₁ ≤ 189 / 512 * E) (h₂ : B₂ ≤ 441 / 880 * E)
    (hE : 0 < E) : B < 9 / 10 * E := by
  rw [hB]; nlinarith [total_bound]

/-- The speed at `t/m = 0.14` from the certified square. -/
theorem speed_bracket {c : ℝ} (hc : 0 ≤ c) (lo : 0.05893092 < c ^ 2) (hi : c ^ 2 < 0.05893095) :
    0.2427569 < c ∧ c < 0.2427570 := by
  constructor
  · by_contra h; push Not at h
    have : c ^ 2 ≤ 0.2427569 ^ 2 := by nlinarith
    norm_num at this; linarith
  · by_contra h; push Not at h
    have : 0.2427570 ^ 2 ≤ c ^ 2 := by nlinarith
    norm_num at this; linarith

end Entropic.Extensions20261214.DiamondPhoton
