import Mathlib

/-!
# The product mean field of the native CP⁸ gluing (Appendix S.9)

For product measures on a periodic four-dimensional cubic lattice the native fidelity gluing reduces to a single-site
variational free energy `F(H) = Tr H²/(2K) − ln ∫ e^{z†Hz}`, `K = κ z_c`. This file proves the algebra of the
14 December 2026 result that every ordered minimizer selects one complex line, and the reduction of the coexistence
condition.

* `bond_square`: `−κ Σ_bonds Tr(Q_xQ_y) = (κ/2)Σ_bonds Tr(Q_x − Q_y)² − (κ z_c/2)Σ_x Tr Q_x²` on a lattice where
  every site has `z_c` bonds, stated for one bond.
* `split_moments`: for a uniform split `x_i = cu`, `x_j = c(1 − u)`, `∫(x_i − x_j)² = 2∫x_ix_j = c²/3`.
* `no_three_distinct`: equal pair moments `1/K` and a positive triple moment force `h_j = h_k`.
* `repeated_unstable`: a repeated upper eigenvalue with `⟨x_ix_j⟩ > 1/K` has negative splitting curvature.
* `rank_one_trace`, `order_parameter`: for `H = t(P₁ − I/N)`, `Tr H² = t²(N − 1)/N`; with `⟨P⟩` of eigenvalue `p`
  on the line, `N Tr Q²/(N − 1) = s²`, `s = (Np − 1)/(N − 1)`.
* `stationary_form`, `coexistence_form`: `F'(t) = ((N − 1)/N)(t/K − s)`, and at a stationary point
  (`K = t/s`) the condition `F(t) = F(0) = 0` reads `t(p + 1/N)/2 = ln M(t)`.
* `coeff_step`, `coeff_unimodal`: the coefficients `(n + 1)/((N + n)(N + n + 1))` rise up to `n = N − 2` and fall
  after it; the positive coefficients of `M(t)(s/t − 1/K)` therefore form one block.
* `origin_stable`: the disordered point is stable for `K < N(N + 1)`, i.e. `κ < 45/4` at `N = 9`, `z_c = 8`.
* `coexistence_value`: the root `t = 25.28111182894` with `s = 0.644018446143422` gives `κ = t/(8s) ∈ (4.90690,
  4.90692)` and the order-parameter jump `s² ∈ (0.41475, 0.41477)`.

Inputs, not formalized: the integration by parts on the simplex, the two-root bound through Rolle's theorem and the
decimal evaluation of the series `M(t)` (`02 Research/CP8 mean field 2026-12-14/check.py`).
-/

noncomputable section
namespace Entropic.Extensions20261214.CP8MeanField

/-- The bond energy in completed-square form, for commuting scalar stand-ins of the traces. -/
theorem bond_square (κ qx qy qxy : ℝ) :
    -κ * qxy = κ / 2 * (qx - 2 * qxy + qy) - κ / 2 * (qx + qy) := by ring

/-- Uniform splitting of `x_i + x_j = c`: the mean square difference is twice the mean product. -/
theorem split_moments (c : ℝ) :
    (∫ u in (0:ℝ)..1, (c * u - c * (1 - u)) ^ 2) = c ^ 2 / 3 ∧
    2 * (∫ u in (0:ℝ)..1, (c * u) * (c * (1 - u))) = c ^ 2 / 3 := by
  constructor
  · have hderiv : ∀ x ∈ Set.uIcc (0:ℝ) 1,
        HasDerivAt (fun u : ℝ => c ^ 2 * (2 * u - 1) ^ 3 / 6) ((c * x - c * (1 - x)) ^ 2) x := by
      intro x _
      have h := (((hasDerivAt_id' x).const_mul 2).sub_const 1).pow 3 |>.const_mul (c ^ 2) |>.div_const 6
      convert h using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (by apply Continuous.intervalIntegrable; fun_prop)]
    ring
  · have hderiv : ∀ x ∈ Set.uIcc (0:ℝ) 1,
        HasDerivAt (fun u : ℝ => c ^ 2 * (u ^ 2 / 2 - u ^ 3 / 3)) ((c * x) * (c * (1 - x))) x := by
      intro x _
      have h := (((hasDerivAt_id' x).pow 2).div_const 2).sub (((hasDerivAt_id' x).pow 3).div_const 3)
        |>.const_mul (c ^ 2)
      convert h using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (by apply Continuous.intervalIntegrable; fun_prop)]
    ring

/-- Stationarity gives `⟨x_ix_j⟩ = 1/K` for each unequal pair; with spectator `x_i`,
`⟨x_ix_j⟩ − ⟨x_ix_k⟩ = (h_j − h_k)⟨x_ix_jx_k⟩`. A positive triple moment then forces `h_j = h_k`. -/
theorem no_three_distinct {K mij mik hj hk T : ℝ}
    (hij : mij = 1 / K) (hik : mik = 1 / K) (hid : mij - mik = (hj - hk) * T) (hT : 0 < T) :
    hj = hk := by
  have : (hj - hk) * T = 0 := by rw [← hid, hij, hik]; ring
  rcases mul_eq_zero.mp this with h | h
  · linarith
  · linarith

/-- Splitting a repeated eigenvalue by `±ε`: the curvature `2/K − 2⟨x_ix_j⟩` is negative once
`⟨x_ix_j⟩ > 1/K`. -/
theorem repeated_unstable {K m : ℝ} (hm : 1 / K < m) : 2 / K - 2 * m < 0 := by
  have : 2 / K = 2 * (1 / K) := by ring
  linarith

/-- `Tr H²` for `H = t(P₁ − I/N)`: one eigenvalue `t(1 − 1/N)` and `N − 1` eigenvalues `−t/N`. -/
theorem rank_one_trace (t N : ℝ) (hN : N ≠ 0) :
    (t * (1 - 1 / N)) ^ 2 + (N - 1) * (t / N) ^ 2 = t ^ 2 * (N - 1) / N := by
  field_simp; ring

/-- The normalized squared order parameter of a one-line state is `s²`. -/
theorem order_parameter (p N : ℝ) (hN : N ≠ 0) (hN1 : N - 1 ≠ 0) :
    N / (N - 1) * ((p - 1 / N) ^ 2 + (N - 1) * ((1 - p) / (N - 1) - 1 / N) ^ 2)
      = ((N * p - 1) / (N - 1)) ^ 2 := by
  field_simp; ring

/-- `F'(t) = (N−1)t/(NK) + 1/N − p` is `((N − 1)/N)(t/K − s)`. -/
theorem stationary_form (t K p N : ℝ) (hN : N ≠ 0) (hN1 : N - 1 ≠ 0) :
    (N - 1) * t / (N * K) + 1 / N - p = (N - 1) / N * (t / K - (N * p - 1) / (N - 1)) := by
  field_simp; ring

/-- At a stationary point `K = t/s`, the condition `F(t) = 0` with `F = (N−1)t²/(2NK) + t/N − L` is
`t(p + 1/N)/2 = L`, `L = ln M(t)`. -/
theorem coexistence_form (t p N L : ℝ) (hN : N ≠ 0) (hN1 : N - 1 ≠ 0) :
    (N - 1) * t ^ 2 / (2 * N * (t / ((N * p - 1) / (N - 1)))) + t / N - L
      = t * (p + 1 / N) / 2 - L := by
  field_simp; ring

/-- The coefficient `(n + 1)/((N + n)(N + n + 1))` of the series condition. -/
def coeff (N : ℝ) (n : ℕ) : ℝ := (n + 1) / ((N + n) * (N + n + 1))

/-- One step of the coefficients: the sign is that of `N − 2 − n`. -/
theorem coeff_step (N : ℝ) (hN : 0 < N) (n : ℕ) :
    coeff N (n + 1) - coeff N n = (N - 2 - n) / ((N + n) * (N + n + 1) * (N + n + 2)) := by
  unfold coeff
  have h0 : (0:ℝ) < N + n := by positivity
  push_cast
  field_simp
  ring

theorem coeff_mono (N : ℝ) (hN : 0 < N) {n : ℕ} (hn : (n : ℝ) ≤ N - 2) : coeff N n ≤ coeff N (n + 1) := by
  have := coeff_step N hN n
  have hpos : (0:ℝ) < (N + n) * (N + n + 1) * (N + n + 2) := by positivity
  have : 0 ≤ coeff N (n + 1) - coeff N n := by rw [this]; exact div_nonneg (by linarith) hpos.le
  linarith

theorem coeff_anti (N : ℝ) (hN : 0 < N) {n : ℕ} (hn : N - 2 ≤ n) : coeff N (n + 1) ≤ coeff N n := by
  have := coeff_step N hN n
  have hpos : (0:ℝ) < (N + n) * (N + n + 1) * (N + n + 2) := by positivity
  have : coeff N (n + 1) - coeff N n ≤ 0 := by rw [this]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) hpos.le
  linarith

/-- Unimodality: between two indices the coefficient is at least the smaller endpoint value, so the indices with
`coeff > 1/K` form one block. -/
theorem coeff_unimodal (N : ℝ) (hN : 0 < N) {a n b : ℕ} (han : a ≤ n) (hnb : n ≤ b) :
    min (coeff N a) (coeff N b) ≤ coeff N n := by
  by_cases hc : (n : ℝ) ≤ N - 2
  · -- rising from a to n
    apply min_le_of_left_le
    induction n, han using Nat.le_induction with
    | base => exact le_rfl
    | succ k hak ih =>
      have hk : (k : ℝ) ≤ N - 2 := by push_cast at hc; linarith
      exact (ih (by omega) hk).trans (coeff_mono N hN hk)
  · -- falling from n to b
    push Not at hc
    apply min_le_of_right_le
    induction b, hnb using Nat.le_induction with
    | base => exact le_rfl
    | succ k hnk ih =>
      have hk : N - 2 ≤ (k : ℝ) := by
        have : (n : ℝ) ≤ k := by exact_mod_cast hnk
        linarith
      exact (coeff_anti N hN hk).trans ih

theorem coeff_block (N K : ℝ) (hN : 0 < N) {a n b : ℕ} (han : a ≤ n) (hnb : n ≤ b)
    (ha : 1 / K < coeff N a) (hb : 1 / K < coeff N b) : 1 / K < coeff N n :=
  lt_of_lt_of_le (lt_min ha hb) (coeff_unimodal N hN han hnb)

/-- At `N = 9` the coefficients peak at `n = 7, 8`, both `1/34`. -/
theorem coeff_peak : coeff 9 7 = 1 / 34 ∧ coeff 9 8 = 1 / 34 := by
  unfold coeff; norm_num

/-- The disordered point is stable for `K < N(N + 1)`; at `N = 9`, `z_c = 8` this is `κ < 45/4`. -/
theorem origin_stable (κ : ℝ) : 8 * κ < 9 * (9 + 1) ↔ κ < 45 / 4 := by
  constructor <;> intro h <;> linarith

/-- The coexistence coupling and the jump from the decimal root of `check.py`. -/
theorem coexistence_value :
    let t : ℝ := 25.28111182894
    let s : ℝ := 0.644018446143422
    4.90690 < t / (8 * s) ∧ t / (8 * s) < 4.90692 ∧ 0.41475 < s ^ 2 ∧ s ^ 2 < 0.41477 ∧ t / (8 * s) < 45 / 4 := by
  norm_num

end Entropic.Extensions20261214.CP8MeanField
