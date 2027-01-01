import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-!
# What the largest scale remembers of the smallest

`state` follows a quantum state through layers of varying size under recorded steps. The weights of
the possible next records always add up to the weight of the record so far, and are never negative.

The second part follows a probability law outward from the cell scale by one rule per scale, on a
finite set of states. It proves sufficient conditions for three outcomes: the rule forgets the cell
law (`forgets`), settles on one future (`settles`), or keeps a part of it (`remembers`). They are not
exhaustive: a periodic rule, or one that changes with scale, can oscillate without a limit. For one bit the
deciding quantity is the sum of its flip chances (`bit_forgotten`, `bit_kept`).

Which case holds for gravity is open. The analogy is spontaneous stochasticity after blow-up in
turbulence models (Mailybaev and coauthors).
-/

open Finset Filter Topology Matrix
open scoped ComplexOrder

set_option linter.unusedSectionVars false

noncomputable section
namespace Entropic.Extensions20270101.AfterCollapse

/-! ## Quantum records: odds stay normalized at every step -/

section Records
variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
variable {D : ℕ → Type*} [∀ n, Fintype (D n)] [∀ n, DecidableEq (D n)]

/-- State after `n` recorded steps, for layers whose state spaces may differ in size. -/
def state (Φ : ∀ n, Ω → Matrix (D n) (D n) ℂ →ₗ[ℂ] Matrix (D (n + 1)) (D (n + 1)) ℂ)
    (ρ : Matrix (D 0) (D 0) ℂ) (f : ℕ → Ω) : ∀ n, Matrix (D n) (D n) ℂ
  | 0 => ρ
  | n + 1 => Φ n (f n) (state Φ ρ f n)

variable (Φ : ∀ n, Ω → Matrix (D n) (D n) ℂ →ₗ[ℂ] Matrix (D (n + 1)) (D (n + 1)) ℂ)
  (ρ : Matrix (D 0) (D 0) ℂ)

theorem state_congr {f g : ℕ → Ω} {n : ℕ} (h : ∀ k < n, f k = g k) :
    state Φ ρ f n = state Φ ρ g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [state]; rw [h n (by omega), ih fun k hk => h k (by omega)]

/-- The weights of the possible next records add up to the weight of the record so far. -/
theorem next_record_complete
    (norm : ∀ n A, ∑ a, (Φ n a A).trace = A.trace) (f : ℕ → Ω) (n : ℕ) :
    ∑ a, (state Φ ρ (Function.update f n a) (n + 1)).trace = (state Φ ρ f n).trace := by
  rw [← norm n (state Φ ρ f n)]
  refine Finset.sum_congr rfl fun a _ => ?_
  have e : state Φ ρ (Function.update f n a) n = state Φ ρ f n :=
    state_congr Φ ρ fun k hk => Function.update_of_ne (by omega) _ _
  simp only [state, Function.update_self, e]

/-- The weights are never negative. -/
theorem record_weight_nonneg
    (pos : ∀ n a A, A.PosSemidef → (Φ n a A).PosSemidef) (hρ : ρ.PosSemidef)
    (f : ℕ → Ω) (n : ℕ) : 0 ≤ (state Φ ρ f n).trace := by
  have : ∀ n, (state Φ ρ f n).PosSemidef := by
    intro n
    induction n with
    | zero => exact hρ
    | succ n ih => exact pos n _ _ ih
  exact (this n).trace_nonneg

end Records

/-! ## A4. What the largest scale remembers of the smallest -/

section Chain
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- A probability law on a finite set of states. -/
structure IsLaw (μ : S → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ μ x
  total : ∑ x, μ x = 1

/-- A normalized rule from one scale to the next. -/
structure IsRule (K : Matrix S S ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ K x y
  total : ∀ x, ∑ y, K x y = 1

/-- Total size of a difference. For laws this is twice the largest gap in any probability. -/
def size (d : S → ℝ) : ℝ := ∑ x, |d x|

theorem size_nonneg (d : S → ℝ) : 0 ≤ size d := Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem abs_le_size (d : S → ℝ) (x : S) : |d x| ≤ size d :=
  Finset.single_le_sum (f := fun x => |d x|) (fun _ _ => abs_nonneg _) (mem_univ x)

theorem IsLaw.size_sub_le {μ ν : S → ℝ} (hμ : IsLaw μ) (hν : IsLaw ν) : size (μ - ν) ≤ 2 := by
  calc size (μ - ν) ≤ ∑ x, (μ x + ν x) := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [Pi.sub_apply, abs_le]
        constructor <;> linarith [hμ.nonneg x, hν.nonneg x]
    _ = 2 := by rw [Finset.sum_add_distrib, hμ.total, hν.total]; norm_num

theorem IsRule.mul {K M : Matrix S S ℝ} (hK : IsRule K) (hM : IsRule M) : IsRule (K * M) where
  nonneg x y := Finset.sum_nonneg fun z _ => mul_nonneg (hK.nonneg x z) (hM.nonneg z y)
  total x := by
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hM.total, mul_one, hK.total]

theorem IsRule.one : IsRule (1 : Matrix S S ℝ) where
  nonneg x y := by rw [Matrix.one_apply]; split <;> norm_num
  total x := by simp [Matrix.one_apply]

theorem IsRule.pow {K : Matrix S S ℝ} (hK : IsRule K) (n : ℕ) : IsRule (K ^ n) := by
  induction n with
  | zero => simpa using IsRule.one
  | succ n ih => rw [pow_succ]; exact ih.mul hK

theorem sum_vecMul {K : Matrix S S ℝ} (hK : IsRule K) (d : S → ℝ) :
    ∑ y, (d ᵥ* K) y = ∑ x, d x := by
  simp only [Matrix.vecMul, dotProduct]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hK.total, mul_one]

theorem IsLaw.step {μ : S → ℝ} (hμ : IsLaw μ) {K : Matrix S S ℝ} (hK : IsRule K) :
    IsLaw (μ ᵥ* K) where
  nonneg y := Finset.sum_nonneg fun x _ => mul_nonneg (hμ.nonneg x) (hK.nonneg x y)
  total := by rw [sum_vecMul hK, hμ.total]

/-- If a rule gives every state a share `ε` of one common law, differences shrink by `1 - ε`. -/
theorem shrink {K : Matrix S S ℝ} (hK : IsRule K) {ν : S → ℝ} (hν : IsLaw ν) {ε : ℝ}
    (share : ∀ x y, ε * ν y ≤ K x y) {d : S → ℝ} (hd : ∑ x, d x = 0) :
    size (d ᵥ* K) ≤ (1 - ε) * size d := by
  have h1 : ∀ y, |(d ᵥ* K) y| ≤ ∑ x, |d x| * (K x y - ε * ν y) := by
    intro y
    have e : (d ᵥ* K) y = ∑ x, d x * (K x y - ε * ν y) := by
      simp only [Matrix.vecMul, dotProduct, mul_sub, Finset.sum_sub_distrib]
      rw [← Finset.sum_mul, hd]; ring
    rw [e]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    rw [abs_mul, abs_of_nonneg (sub_nonneg.2 (share x y))]
  calc size (d ᵥ* K) ≤ ∑ y, ∑ x, |d x| * (K x y - ε * ν y) := Finset.sum_le_sum fun y _ => h1 y
    _ = ∑ x, |d x| * (1 - ε) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, hK.total, ← Finset.mul_sum, hν.total, mul_one]
    _ = (1 - ε) * size d := by rw [← Finset.sum_mul, mul_comm]; rfl

theorem size_step_le {K : Matrix S S ℝ} (hK : IsRule K) (d : S → ℝ) :
    size (d ᵥ* K) ≤ size d := by
  calc size (d ᵥ* K) ≤ ∑ y, ∑ x, |d x| * K x y := by
        refine Finset.sum_le_sum fun y _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
        exact Finset.sum_le_sum fun x _ => by rw [abs_mul, abs_of_nonneg (hK.nonneg x y)]
    _ = size d := by
        rw [Finset.sum_comm]
        simp only [← Finset.mul_sum, hK.total, mul_one]; rfl

theorem shrink_many {K : Matrix S S ℝ} (hK : IsRule K) {ν : S → ℝ} (hν : IsLaw ν) {ε : ℝ}
    (hε : ε ≤ 1) {m : ℕ} (share : ∀ x y, ε * ν y ≤ (K ^ m) x y) {d : S → ℝ}
    (hd : ∑ x, d x = 0) (n : ℕ) : size (d ᵥ* K ^ n) ≤ (1 - ε) ^ (n / m) * size d := by
  have hj : ∀ j : ℕ, size (d ᵥ* (K ^ m) ^ j) ≤ (1 - ε) ^ j * size d := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ (K ^ m), ← Matrix.vecMul_vecMul]
      refine (shrink (hK.pow m) hν share (by rw [sum_vecMul ((hK.pow m).pow j), hd])).trans ?_
      calc (1 - ε) * size (d ᵥ* (K ^ m) ^ j) ≤ (1 - ε) * ((1 - ε) ^ j * size d) :=
            mul_le_mul_of_nonneg_left ih (by linarith)
        _ = (1 - ε) ^ (j + 1) * size d := by ring
  have e : K ^ n = (K ^ m) ^ (n / m) * K ^ (n % m) := by
    rw [← pow_mul, ← pow_add, Nat.div_add_mod]
  rw [e, ← Matrix.vecMul_vecMul]
  exact (size_step_le (hK.pow _) _).trans (hj _)

/-- **Forgets.** If after `m` scales every cell state leads to a share `ε > 0` of one common law,
there is a single large-scale law. Every cell law approaches it at a stated rate. -/
theorem forgets {K : Matrix S S ℝ} (hK : IsRule K) {ν : S → ℝ} (hν : IsLaw ν) {ε : ℝ}
    (h0 : 0 < ε) (h1 : ε ≤ 1) {m : ℕ} (share : ∀ x y, ε * ν y ≤ (K ^ m) x y) :
    ∃! π : S → ℝ, IsLaw π ∧ π ᵥ* K = π ∧
      ∀ μ, IsLaw μ → ∀ n, size (μ ᵥ* K ^ n - π) ≤ 2 * (1 - ε) ^ (n / m) := by
  have hr0 : 0 ≤ 1 - ε := by linarith
  have hr1 : 1 - ε < 1 := by linarith
  have zero_sum : ∀ {a b : S → ℝ}, IsLaw a → IsLaw b → ∑ x, (a - b) x = 0 := by
    intro a b ha hb
    simp only [Pi.sub_apply, Finset.sum_sub_distrib, ha.total, hb.total, sub_self]
  have hKm := hK.pow m
  let u : ℕ → S → ℝ := fun j => ν ᵥ* (K ^ m) ^ j
  have hu : ∀ j, IsLaw (u j) := fun j => hν.step (hKm.pow j)
  have hmj : ∀ (d : S → ℝ), ∑ x, d x = 0 → ∀ j,
      size (d ᵥ* (K ^ m) ^ j) ≤ (1 - ε) ^ j * size d := by
    intro d hd j
    have := shrink_many hKm hν h1 (m := 1) (by simpa using share) hd j
    simpa using this
  have hc : CauchySeq u := by
    refine cauchySeq_of_le_geometric (1 - ε) 2 hr1 fun j => ?_
    rw [dist_comm, dist_pi_le_iff (by positivity)]
    intro x
    have e : u (j + 1) - u j = (ν ᵥ* K ^ m - ν) ᵥ* (K ^ m) ^ j := by
      simp only [u, Matrix.sub_vecMul, Matrix.vecMul_vecMul, ← pow_succ']
    have h2 := hmj _ (zero_sum (hν.step hKm) hν) j
    rw [← e] at h2
    have h3 := (hν.step hKm).size_sub_le hν
    rw [Real.dist_eq]
    calc |u (j + 1) x - u j x| ≤ size (u (j + 1) - u j) := abs_le_size (u (j + 1) - u j) x
      _ ≤ (1 - ε) ^ j * 2 := h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
      _ = 2 * (1 - ε) ^ j := by ring
  obtain ⟨π, hπ⟩ := cauchySeq_tendsto_of_complete hc
  have hx : ∀ x, Tendsto (fun j => u j x) atTop (𝓝 (π x)) := tendsto_pi_nhds.1 hπ
  have lawπ : IsLaw π := by
    refine ⟨fun x => ge_of_tendsto' (hx x) fun j => (hu j).nonneg x, ?_⟩
    refine tendsto_nhds_unique (tendsto_finsetSum _ fun x _ => hx x) ?_
    simp only [(hu _).total]; exact tendsto_const_nhds
  have fixm : π ᵥ* K ^ m = π := by
    have h2 : Tendsto (fun j => u j ᵥ* K ^ m) atTop (𝓝 (π ᵥ* K ^ m)) := by
      refine tendsto_pi_nhds.2 fun y => ?_
      exact tendsto_finsetSum _ fun x _ => (hx x).mul_const _
    have h3 : (fun j => u j ᵥ* K ^ m) = fun j => u (j + 1) := by
      funext j; simp only [u, Matrix.vecMul_vecMul, ← pow_succ]
    rw [h3] at h2
    exact tendsto_nhds_unique h2 (hπ.comp (tendsto_add_atTop_nat 1))
  have eq_of_size : ∀ {a b : S → ℝ}, size (a - b) ≤ 0 → a = b := by
    intro a b h
    funext x
    have := (abs_le_size (a - b) x).trans h
    have := abs_nonpos_iff.1 this
    simpa [sub_eq_zero] using this
  have fix : π ᵥ* K = π := by
    apply eq_of_size
    have h2 := shrink hKm hν share (zero_sum (lawπ.step hK) lawπ)
    have e : (π ᵥ* K - π) ᵥ* K ^ m = π ᵥ* K - π := by
      rw [Matrix.sub_vecMul, fixm, Matrix.vecMul_vecMul, ← pow_succ', pow_succ,
        ← Matrix.vecMul_vecMul, fixm]
    rw [e] at h2
    nlinarith [size_nonneg (π ᵥ* K - π)]
  have fixn : ∀ n, π ᵥ* K ^ n = π := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ← Matrix.vecMul_vecMul, ih, fix]
  refine ⟨π, ⟨lawπ, fix, fun μ hμ n => ?_⟩, ?_⟩
  · have e : μ ᵥ* K ^ n - π = (μ - π) ᵥ* K ^ n := by rw [Matrix.sub_vecMul, fixn]
    rw [e]
    refine (shrink_many hK hν h1 share (zero_sum hμ lawπ) n).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hμ.size_sub_le lawπ) (by positivity)
  · rintro σ ⟨hσ, fσ, -⟩
    have fσn : ∀ n, σ ᵥ* K ^ n = σ := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, ← Matrix.vecMul_vecMul, ih, fσ]
    apply eq_of_size
    have h2 := shrink hKm hν share (zero_sum hσ lawπ)
    rw [Matrix.sub_vecMul, fσn, fixm] at h2
    nlinarith [size_nonneg (σ - π)]

/-- **Settles.** If every cell state leads to the same state `s` after `m` scales, the large-scale
future is that one state, exactly. -/
theorem settles {K : Matrix S S ℝ} (hK : IsRule K) {m : ℕ} {s : S}
    (h : ∀ x y, (K ^ m) x y = if y = s then 1 else 0) {μ : S → ℝ} (hμ : IsLaw μ) {n : ℕ}
    (hn : m ≤ n) : μ ᵥ* K ^ n = fun y => if y = s then 1 else 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [pow_add, ← Matrix.vecMul_vecMul]
  funext y
  simp only [Matrix.vecMul, dotProduct, h]
  rw [← Finset.sum_mul]
  have := (hμ.step (hK.pow k)).total
  simp only [Matrix.vecMul, dotProduct] at this
  rw [this, one_mul]

/-- **Remembers.** If states in `C` never leave it and states outside never enter, the chance of
`C` at the largest scale is the chance the cells gave it. -/
theorem remembers {K : Matrix S S ℝ} {C : Finset S} (stay : ∀ x ∈ C, ∑ y ∈ C, K x y = 1)
    (out : ∀ x ∉ C, ∑ y ∈ C, K x y = 0) (μ : S → ℝ) (n : ℕ) :
    ∑ y ∈ C, (μ ᵥ* K ^ n) y = ∑ x ∈ C, μ x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← Matrix.vecMul_vecMul, ← ih]
    change ∑ y ∈ C, ∑ x, (μ ᵥ* K ^ n) x * K x y = _
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    rw [← Finset.sum_subset (Finset.subset_univ C) (fun x _ hx => by rw [out x hx, mul_zero])]
    exact Finset.sum_congr rfl fun x hx => by rw [stay x hx, mul_one]

/-- So two cell laws that differ on such a class never share a large-scale limit. -/
theorem remembers_limits {K : Matrix S S ℝ} {C : Finset S}
    (stay : ∀ x ∈ C, ∑ y ∈ C, K x y = 1) (out : ∀ x ∉ C, ∑ y ∈ C, K x y = 0)
    {μ μ' π : S → ℝ} (h : Tendsto (fun n : ℕ => μ ᵥ* K ^ n) atTop (𝓝 π))
    (h' : Tendsto (fun n : ℕ => μ' ᵥ* K ^ n) atTop (𝓝 π)) : ∑ x ∈ C, μ x = ∑ x ∈ C, μ' x := by
  have key : ∀ {μ : S → ℝ}, Tendsto (fun n : ℕ => μ ᵥ* K ^ n) atTop (𝓝 π) →
      ∑ x ∈ C, μ x = ∑ x ∈ C, π x := by
    intro μ h
    have h2 := tendsto_finsetSum C fun x _ => (tendsto_pi_nhds.1 h) x
    simp only [remembers stay out] at h2
    exact tendsto_nhds_unique tendsto_const_nhds h2
  rw [key h, key h']

end Chain

/-! ## One bit carried outward, flipped with chance `p n` at scale `n` -/

section Bit
variable {p q : ℕ → ℝ}

theorem bit_bias (step : ∀ n, q (n + 1) = (1 - p n) * q n + p n * (1 - q n)) (n : ℕ) :
    q n - 1 / 2 = (q 0 - 1 / 2) * ∏ k ∈ range n, (1 - 2 * p k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ← ih, step]; ring

/-- If the flip chances add up without bound, the bit is forgotten. -/
theorem bit_forgotten (h0 : ∀ n, 0 ≤ p n) (h1 : ∀ n, p n ≤ 1 / 2)
    (step : ∀ n, q (n + 1) = (1 - p n) * q n + p n * (1 - q n))
    (div : Tendsto (fun n => ∑ k ∈ range n, p k) atTop atTop) :
    Tendsto q atTop (𝓝 (1 / 2)) := by
  have hz : Tendsto (fun n => ∏ k ∈ range n, (1 - 2 * p k)) atTop (𝓝 0) := by
    have hexp : Tendsto (fun n => Real.exp (-(∑ k ∈ range n, p k))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp div
    refine squeeze_zero (fun n => Finset.prod_nonneg fun k _ => by linarith [h1 k]) (fun n => ?_) hexp
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun k _ => by linarith [h1 k]) fun k _ => ?_
    have := Real.add_one_le_exp (-(p k))
    linarith [h0 k]
  have h2 := (hz.const_mul (q 0 - 1 / 2)).add_const (1 / 2)
  rw [mul_zero, zero_add] at h2
  refine h2.congr fun n => ?_
  have := bit_bias step n
  linarith

theorem one_sub_sum_le_prod {a : ℕ → ℝ} (h0 : ∀ n, 0 ≤ a n) (h1 : ∀ n, a n ≤ 1) (n : ℕ) :
    1 - ∑ k ∈ range n, a k ≤ ∏ k ∈ range n, (1 - a k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have hP : ∏ k ∈ range n, (1 - a k) ≤ 1 :=
      Finset.prod_le_one₀ (fun k _ => by linarith [h1 k]) fun k _ => by linarith [h0 k]
    nlinarith [h0 n]

/-- If the flip chances have a finite sum, a fixed part of the bit survives to every scale. -/
theorem bit_kept (h0 : ∀ n, 0 ≤ p n) (h1 : ∀ n, p n < 1 / 2)
    (step : ∀ n, q (n + 1) = (1 - p n) * q n + p n * (1 - q n)) (hs : Summable p) :
    ∃ c > 0, ∀ n, c * |q 0 - 1 / 2| ≤ |q n - 1 / 2| := by
  have hpos : ∀ n, 0 < ∏ k ∈ range n, (1 - 2 * p k) :=
    fun n => Finset.prod_pos fun k _ => by linarith [h1 k]
  obtain ⟨M, hM⟩ : ∃ M, ∑' k, p (k + M) < 1 / 4 :=
    ((tendsto_order.1 (tendsto_sum_nat_add p)).2 (1 / 4) (by norm_num)).exists
  have tail : ∀ n, (1 : ℝ) / 2 ≤ ∏ k ∈ range n, (1 - 2 * p (k + M)) := by
    intro n
    have h2 := one_sub_sum_le_prod (a := fun k => 2 * p (k + M))
      (fun k => by linarith [h0 (k + M)]) (fun k => by linarith [h1 (k + M)]) n
    have h3 : ∑ k ∈ range n, p (k + M) ≤ ∑' k, p (k + M) :=
      ((summable_nat_add_iff M).2 hs).sum_le_tsum _ fun k _ => h0 _
    rw [← Finset.mul_sum] at h2
    linarith
  refine ⟨(∏ k ∈ range M, (1 - 2 * p k)) / 2, half_pos (hpos M), fun n => ?_⟩
  rw [bit_bias step n, abs_mul, abs_of_pos (hpos n), mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have whole : ∏ k ∈ range (M + n), (1 - 2 * p k) ≤ ∏ k ∈ range n, (1 - 2 * p k) := by
    rw [add_comm, Finset.prod_range_add]
    refine mul_le_of_le_one_right (hpos n).le ?_
    exact Finset.prod_le_one₀ (fun k _ => by linarith [h1 (n + k)]) fun k _ => by linarith [h0 (n + k)]
  refine le_trans ?_ whole
  rw [Finset.prod_range_add]
  have := tail n
  simp only [add_comm _ M] at this
  nlinarith [hpos M]

end Bit

end Entropic.Extensions20270101.AfterCollapse
