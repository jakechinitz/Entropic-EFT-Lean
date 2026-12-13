import Mathlib

/-!
# The unit of the formation count (Section 20, Appendix O.15; research note of 13 December 2026)

* `click_bounds`, `count_band`, `one_per_nat`: if a source of cost `D` splits into `n` equivalent parts for every `n`,
  each silent with probability `e^{−D/n}` and with excess counts bounded by `K (D/n)²`, its mean count is `D`.
* `no_common_split`: the two moment identities of a common product split contradict a diagonal overlap above one.
* `count_varies`, `export_overlap`: the mean count is not fixed by the silent probability; an isometric product
  export of an unchanged source cannot distinguish it from a nonorthogonal vacuum.
* `shell_bound`, `saturated_product`, `link`: the largest universal ratio that fits every shell satisfies
  `r a = c`; with one unit per nat, `(a₀/cH)(Ω_c/Ω_b) = 1` in the bare convention.

Inputs, not formalized: the subdivision hypothesis, the shell reading of the formation budget and maximal filling.
The manuscript states the unit and the filling as premises. Source:
`02 Research/Galaxy formation normalization 2026-12-13/RESULT.md`.
-/

namespace Entropic.Extensions20261213.SourceCount

/-- A silent branch of probability exp(-u) gives this click probability.
    The lower bound uses exp u ≥ 1 + u. -/
theorem click_bounds (u : ℝ) (hu : 0 ≤ u) :
    u - u^2 ≤ 1 - Real.exp (-u) ∧ 1 - Real.exp (-u) ≤ u := by
  have a := Real.add_one_le_exp (-u)
  have b := mul_le_mul_of_nonneg_right (Real.add_one_le_exp u)
    (Real.exp_pos (-u)).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at b
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left a hu]
  · linarith

/-- Cost D split into n fragments. The full mean is n times the per-piece
    mean. Excess counts beyond the first click are at most K u² per piece. -/
theorem count_band (D n K μ : ℝ) (hD : 0 ≤ D) (hn : 0 < n)
    (lo : 1 - Real.exp (-(D/n)) ≤ μ/n)
    (hi : μ/n ≤ 1 - Real.exp (-(D/n)) + K * (D/n)^2) :
    (D-μ)*n ≤ D^2 ∧ (μ-D)*n ≤ K*D^2 := by
  obtain ⟨a,b⟩ := click_bounds (D/n) (div_nonneg hD hn.le)
  have l := a.trans lo
  have h := hi.trans (add_le_add_left b (K * (D/n)^2))
  constructor
  · field_simp at l
    nlinarith
  · field_simp at h
    nlinarith

theorem one_per_nat (D K μ : ℝ) (hD : 0 ≤ D)
    (pieces : ∀ n : ℕ, 0 < (n : ℝ) →
       1 - Real.exp (-(D/n)) ≤ μ/n ∧
       μ/n ≤ 1 - Real.exp (-(D/n)) + K * (D/n)^2) :
    μ = D := by
  rcases lt_trichotomy μ D with h|h|h
  · obtain ⟨n,hn⟩ := exists_nat_gt (max 0 (D^2/(D-μ)))
    obtain ⟨a,b⟩ := max_lt_iff.mp hn
    have t := (div_lt_iff₀ (sub_pos.mpr h)).mp b
    have l := (count_band D n K μ hD a (pieces n a).1 (pieces n a).2).1
    nlinarith
  · exact h
  · obtain ⟨n,hn⟩ := exists_nat_gt (max 0 (K*D^2/(μ-D)))
    obtain ⟨a,b⟩ := max_lt_iff.mp hn
    have t := (div_lt_iff₀ (sub_pos.mpr h)).mp b
    have l := (count_band D n K μ hD a (pieces n a).1 (pieces n a).2).2
    nlinarith

/-- A common product split of the normalized exclusions would force
    both moment identities. The diagonal overlap exceeds one. -/
theorem no_common_split {ι : Type} [Fintype ι] (q h : ι → ℝ) (j : ι)
    (hq : ∀ i, 0 < q i) (diag : 1 < h j)
    (first : ∑ i, q i * h i = ∑ i, q i)
    (second : ∑ i, q i * (h i)^2 = ∑ i, q i) : False := by
  have z : ∑ i, q i * (h i - 1)^2 = 0 := by
    calc
      _ = ∑ i, (q i * (h i)^2 - 2 * (q i * h i) + q i) := by
         apply Finset.sum_congr rfl
         intro i _
         ring
      _ = 0 := by
         rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, first, second]
         ring
  have r := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => mul_nonneg (hq i).le (sq_nonneg (h i - 1)))).mp z j (Finset.mem_univ _)
  exact (mul_pos (hq j) (pow_pos (sub_pos.mpr diag) 2)).ne' r

/-- Same activation probability p and cost per elementary unit. A second,
    distinct unit with conditional probability t changes the mean. -/
theorem count_varies (p t s : ℝ) (hp : 0 < p) (h : t < s) :
    p*(1+t) < p*(1+s) := by
  exact mul_lt_mul_of_pos_left (by linarith) hp

/-- If the source remains a pure state, an isometric product export
    cannot distinguish that source from a nonorthogonal vacuum. -/
theorem export_overlap (a b : ℝ) (ha : a ≠ 0) (h : a = a*b) : b = 1 :=
  mul_left_cancel₀ ha (by simpa using h.symm : a*b = a*1)

/-- Under the paper's matched shell convention a proposed universal
    ratio r must fit every pre-release shell. The family of positive
    densities d has supremum a, possibly unattained. -/
theorem shell_bound {ι : Type} (d : ι → ℝ) (a r c : ℝ)
    (hr : 0 ≤ r) (hc : 0 ≤ c)
    (upper : ∀ i, d i ≤ a)
    (sharp : ∀ y : ℝ, y < a → ∃ i, y < d i) :
    (∀ i, r * d i ≤ c) ↔ r * a ≤ c := by
  constructor
  · intro fits
    by_contra! h
    have pos : 0 < r := hr.lt_of_ne (by
      intro z
      rw [← z,zero_mul] at h
      exact (not_lt.mpr hc) h)
    obtain ⟨i,hi⟩ := sharp (c/r) ((div_lt_iff₀ pos).mpr (by nlinarith))
    have := (div_lt_iff₀ pos).mp hi
    nlinarith [fits i]
  · intro h i
    exact (mul_le_mul_of_nonneg_left (upper i) hr).trans h

/-- Saturation means maximal over all feasible source budgets, not
    merely an arbitrarily prescribed smaller capacity that fills. -/
theorem saturated_product {ι : Type} (d : ι → ℝ) (a r c : ℝ)
    (ha : 0 < a) (hr : 0 ≤ r) (hc : 0 ≤ c)
    (upper : ∀ i, d i ≤ a)
    (sharp : ∀ y : ℝ, y < a → ∃ i, y < d i)
    (fits : ∀ i, r * d i ≤ c)
    (maximal : ∀ z : ℝ, 0 ≤ z → (∀ i, z * d i ≤ c) → z ≤ r) :
    r * a = c := by
  have h := (shell_bound d a r c hr hc upper sharp).mp fits
  have hn := div_nonneg hc ha.le
  have q := (shell_bound d a (c/a) c hn hc upper sharp).mpr
    (div_mul_cancel₀ c ha.ne').le
  exact le_antisymm h ((div_le_iff₀ ha).mp (maximal (c/a) hn q))

/-- r is the bare ratio and a the measured acceleration scale in c H units.
    d is the number of ladders per displaced nat. Transport of the source
    count to the shell allowance and maximality are explicit hypotheses. -/
theorem link {ι : Type} (d : ι → ℝ) (a r D μ K : ℝ)
    (ha : 0 < a) (hr : 0 ≤ r) (hD : 0 < D)
    (pieces : ∀ n : ℕ, 0 < (n : ℝ) →
       1 - Real.exp (-(D/n)) ≤ μ/n ∧
       μ/n ≤ 1 - Real.exp (-(D/n)) + K * (D/n)^2)
    (upper : ∀ i, d i ≤ a)
    (sharp : ∀ y : ℝ, y < a → ∃ i, y < d i)
    (fits : ∀ i, r * d i ≤ μ / D)
    (maximal : ∀ z : ℝ, 0 ≤ z → (∀ i, z * d i ≤ μ / D) → z ≤ r) :
    r * a = 1 := by
  have iden : μ / D = 1 := by
    rw [one_per_nat D K μ hD.le pieces, div_self hD.ne']
  simp only [iden] at fits maximal
  exact saturated_product d a r 1 ha hr zero_le_one upper sharp fits maximal

end Entropic.Extensions20261213.SourceCount
