import Entropic.RenewalTilt

/-! Sharp first-order threshold for postselected, exact fixed-size outputs. -/
noncomputable section
namespace Entropic.RenewalThreshold
open ClosureRoot RenewalRate BlockDecoder RenewalTilt RenewalRetry StationaryFactor FiniteModel
open Real Finset Filter Topology

def loss (η : ℝ) (n m : ℕ) :=
  ∑ j ∈ range (24*n+1), ((size n j % m : ℕ):ℝ)*atom η n j

theorem best {η : ℝ} (h : ClosureStationary η) (n m : ℕ) (hm : 0 < m) :
    (∃ f : Source n → Option (Fin m),
      (∀ x : ℝ, Balanced energy x f) ∧ failed η f = loss η n m) ∧
    ∀ g : Source n → Option (Fin m), Balanced energy (base η) g → loss η n m ≤ failed η g := by
  obtain ⟨f,hf⟩ := assemble n m
  refine ⟨⟨f,exact_success (fun j => (hf j).1),?_⟩,?_⟩
  · rw [failed_eq]
    unfold loss size
    simp_rw [fun j => (hf j).2]
  · intro g hg
    rw [failed_eq]
    unfold loss size
    apply sum_le_sum
    intro j _
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (skip_bound h hg hm
      (122*n+2*j))) (pos _ _ _).le

theorem mass_le_one (η : ℝ) (n j : ℕ) (hj : j ∈ range (24*n+1)) :
    (size n j:ℝ)*atom η n j ≤ 1 := by
  rw [← total η n]
  exact single_le_sum (f := fun k => (size n k:ℝ)*atom η n k)
    (fun k _ => mul_nonneg (Nat.cast_nonneg _) (pos η n k).le) hj

theorem loss_nonneg (η : ℝ) (n m : ℕ) : 0 ≤ loss η n m :=
  sum_nonneg fun _ _ => mul_nonneg (by positivity) (pos _ _ _).le

theorem loss_le_one (η : ℝ) (n m : ℕ) : loss η n m ≤ 1 := by
  rw [← total η n]
  unfold loss
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.mod_le _ _)) (pos _ _ _).le

theorem tilt_total (η s T : ℝ) (n : ℕ) :
    (∑ j ∈ range (24*n+1), (size n j:ℝ) *
      (exp (tilt η T s)^n * atom ((1+s)*η) n j)) = exp (tilt η T s)^n := by
  simp_rw [← mul_assoc, mul_comm _ (exp (tilt η T s)^n), mul_assoc]
  rw [← mul_sum,total,mul_one]

/-- Split into heavy atoms, controlled by a change of parameter,
and light atoms, controlled by one incomplete group per shell. -/
theorem low_bound {η R T s : ℝ} (hs : 0 < s)
    {n m : ℕ} (hm : 0 < m) (h : (m:ℝ) ≤ exp (n*R)) :
    loss η n m ≤ exp (tilt η T s)^n + (24*n+1)*exp (R-T)^n := by
  have hconst : (∑ _j ∈ range (24*n+1), exp (R-T)^n) = (24*n+1)*exp (R-T)^n := by simp
  rw [← tilt_total η s T n, ← hconst, ← sum_add_distrib]
  unfold loss
  apply sum_le_sum
  intro j hj
  by_cases hu : -log (atom η n j) ≤ n*T
  · exact le_add_of_le_of_nonneg (mul_le_mul (Nat.cast_le.mpr (Nat.mod_le _ _))
      (RenewalTilt.compare (mul_nonpos_of_nonneg_of_nonpos hs.le (sub_nonpos.mpr hu)))
      (pos _ _ _).le (by positivity)) (by positivity)
  · have ha : atom η n j ≤ exp (-(n*T)) := by
      rw [← Real.log_le_log_iff (pos _ _ _) (exp_pos _), log_exp]
      linarith
    have hb : ((size n j % m:ℕ):ℝ) ≤ exp (n*R) :=
      (Nat.cast_le.mpr (Nat.mod_lt _ hm).le).trans h
    apply le_add_of_nonneg_of_le (mul_nonneg (by positivity)
      (mul_nonneg (by positivity) (pos _ _ _).le))
    apply le_trans (mul_le_mul hb ha (pos _ _ _).le (by positivity))
    rw [← exp_add,← exp_nat_mul, mul_sub, sub_eq_add_neg]

/-- Any shell with fewer than m words has zero accepted mass. In a
larger shell each individual word already has mass ≤ 1/m. -/
theorem high_bound {η R s : ℝ} (hs : s < 0)
    {n m : ℕ} (h : exp (n*R) ≤ (m:ℝ)) :
    1 - loss η n m ≤ exp (tilt η R s)^n := by
  rw [← total η n, ← tilt_total η s R n]
  unfold loss
  rw [← sum_sub_distrib]
  apply sum_le_sum
  intro j hj
  by_cases hc : size n j < m
  · rw [Nat.mod_eq_of_lt hc,sub_self]
    exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (pos _ _ _).le)
  · have ha : exp (n*R)*atom η n j ≤ 1 :=
      (mul_le_mul_of_nonneg_right (h.trans (Nat.cast_le.mpr (le_of_not_gt hc)))
        (pos _ _ _).le).trans (mass_le_one η n j hj)
    have hb := Real.log_le_log (mul_pos (exp_pos _) (pos _ _ _)) ha
    rw [Real.log_mul (exp_pos _).ne' (pos _ _ _).ne',log_exp,log_one] at hb
    apply le_trans (sub_le_self _ (mul_nonneg (by positivity) (pos _ _ _).le))
    exact mul_le_mul_of_nonneg_left (RenewalTilt.compare
      (mul_nonpos_of_nonpos_of_nonneg hs.le (by linarith))) (by positivity)

theorem below {η R : ℝ} (hr : R < gshare η)
    (m : ℕ → ℕ) (hm : ∀ n, 0 < m n) (h : ∀ n, (m n:ℝ) ≤ exp (n*R)) :
    Tendsto (fun n => loss η n (m n)) atTop (𝓝 0) := by
  obtain ⟨T,ht,ht'⟩ := exists_between hr
  obtain ⟨s,hs,he⟩ := RenewalTilt.right ht'
  have ha := tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos _).le (exp_lt_one_iff.mpr he)
  have hu := exp_lt_one_iff.mpr (sub_neg.mpr ht)
  have hb := tendsto_self_mul_const_pow_of_lt_one (exp_pos _).le hu
  have hc := tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos _).le hu
  have hd := ha.add ((hb.const_mul 24).add hc)
  rw [mul_zero,zero_add,zero_add] at hd
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hd
    (fun n => loss_nonneg _ _ _)
  intro n
  simpa only [add_mul,one_mul,mul_assoc] using low_bound (η := η) (T := T) hs (hm n) (h n)

theorem above {η R : ℝ} (hr : gshare η < R)
    (m : ℕ → ℕ) (h : ∀ n : ℕ, exp (n*R) ≤ (m n:ℝ)) :
    Tendsto (fun n => loss η n (m n)) atTop (𝓝 1) := by
  obtain ⟨s,hs,he⟩ := RenewalTilt.left hr
  have ha := tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos _).le (exp_lt_one_iff.mpr he)
  have hb := (tendsto_const_nhds (x := (1:ℝ))).sub ha
  rw [sub_zero] at hb
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hb tendsto_const_nhds _
    (fun n => loss_le_one _ _ _)
  intro n
  exact sub_le_comm.mp (high_bound hs (h n))

end Entropic.RenewalThreshold
