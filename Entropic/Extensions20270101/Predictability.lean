import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Predictability in a layered web, and bounds on a collapse with a shortest length

A web has points in numbered layers, and each point above the first layer has a causal neighbour
one layer down. Then every causal past reaches the first layer, so the web has no Cauchy horizon
(`first_layer_cauchy`). A normalized rule for the next layer gives exactly one law on complete
histories (`unique_history_law`). Steps at least `τ` apart cannot pile up before a finite time
(`finitely_many_layers`).

The last section bounds a collapse that shrinks by a fixed factor per echo when lengths below `L`
do not exist. The count `2^(h^(-1/10))` of updates per setting and the bound `h ≤ 2^(-100)` are read
from OpenAI, *Vacuum gravitational collapse I* (30 December 2026), Vb1.2 and Vb2.2. They enter only
as hypotheses. That preprint is not formalized or checked here.

Inputs: the layering, the shortest time and the normalized rule. Their large-scale Lorentz
invariance is not addressed.
-/

open MeasureTheory ProbabilityTheory Finset Filter Topology

noncomputable section
namespace Entropic.Extensions20270101.Predictability

/-! ## A1. Every causal past reaches the first layer -/

/-- Points in numbered layers. `Step u v` says that `u` immediately precedes `v`. -/
structure LayeredWeb (V : Type*) where
  layer : V → ℕ
  Step : V → V → Prop
  step_layer : ∀ {u v}, Step u v → layer v = layer u + 1
  has_past : ∀ v, 0 < layer v → ∃ u, Step u v

namespace LayeredWeb
variable {V : Type*} (W : LayeredWeb V)

/-- A web given by pieces: each point above the first layer shares a piece with a point one
layer down. This is how a layered triangulation meets `has_past`. -/
def ofPieces {P : Type*} (layer : V → ℕ) (mem : V → P → Prop)
    (h : ∀ v, 0 < layer v → ∃ p u, mem v p ∧ mem u p ∧ layer v = layer u + 1) :
    LayeredWeb V where
  layer := layer
  Step u v := layer v = layer u + 1 ∧ ∃ p, mem u p ∧ mem v p
  step_layer h := h.1
  has_past v hv := by
    obtain ⟨p, u, hvp, hup, e⟩ := h v hv
    exact ⟨u, e, p, hup, hvp⟩

/-- `c` is a causal path followed backwards for `n` steps. -/
def Back (c : ℕ → V) (n : ℕ) : Prop := ∀ k < n, W.Step (c (k + 1)) (c k)

theorem back_layer {c : ℕ → V} {n : ℕ} (h : W.Back c n) :
    ∀ k ≤ n, W.layer (c k) + k = W.layer (c 0) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro hk
    have h1 := W.step_layer (h k (by omega))
    have h2 := ih (by omega)
    omega

/-- No causal path can be followed back for ever. -/
theorem no_endless_past (c : ℕ → V) : ¬ ∀ k, W.Step (c (k + 1)) (c k) := by
  intro h
  have := W.back_layer (c := c) (n := W.layer (c 0) + 1) (fun k _ => h k) _ le_rfl
  omega

/-- A backward path that cannot be continued ends in layer 0, after exactly as many steps as
the layer number it started from. -/
theorem inextendible_ends_at_start {c : ℕ → V} {n : ℕ} (h : W.Back c n)
    (stop : ¬ ∃ u, W.Step u (c n)) : W.layer (c n) = 0 ∧ n = W.layer (c 0) := by
  have h0 : W.layer (c n) = 0 := by
    by_contra hne
    exact stop (W.has_past _ (Nat.pos_of_ne_zero hne))
  have := W.back_layer h n le_rfl
  exact ⟨h0, by omega⟩

/-- Such a path exists from every point. -/
theorem exists_full_past (v : V) :
    ∃ c : ℕ → V, c 0 = v ∧ W.Back c (W.layer v) ∧ W.layer (c (W.layer v)) = 0 := by
  classical
  let f : V → V := fun v => if h : 0 < W.layer v then (W.has_past v h).choose else v
  have hf : ∀ v, 0 < W.layer v → W.Step (f v) v := by
    intro v h
    simp only [f, h, dite_true]
    exact (W.has_past v h).choose_spec
  let c : ℕ → V := fun n => f^[n] v
  have key : ∀ k ≤ W.layer v, W.layer (c k) + k = W.layer v := by
    intro k
    induction k with
    | zero => simp [c]
    | succ k ih =>
      intro hk
      have h2 := ih (by omega)
      have h1 := W.step_layer (hf (c k) (by omega))
      have e : c (k + 1) = f (c k) := Function.iterate_succ_apply' f k v
      rw [e]; omega
  refine ⟨c, rfl, ?_, by have := key _ le_rfl; omega⟩
  intro k hk
  have e : c (k + 1) = f (c k) := Function.iterate_succ_apply' f k v
  rw [e]
  exact hf _ (by have := key k hk.le; omega)

/-- The future domain of dependence: points all of whose inextendible pasts meet `S`. -/
def Dependence (S : Set V) : Set V :=
  {v | ∀ (c : ℕ → V) (n : ℕ), c 0 = v → W.Back c n → (¬ ∃ u, W.Step u (c n)) →
    ∃ k ≤ n, c k ∈ S}

/-- The first layer determines the domain of the whole web: there is no Cauchy horizon. -/
theorem first_layer_cauchy : W.Dependence {v | W.layer v = 0} = Set.univ := by
  ext v
  simp only [Set.mem_univ, iff_true]
  intro c n _ hb stop
  exact ⟨n, le_rfl, (W.inextendible_ends_at_start hb stop).1⟩

/-- Any later layer does the same for everything after it. -/
theorem later_layer_cauchy (m : ℕ) :
    {v | m ≤ W.layer v} ⊆ W.Dependence {v | W.layer v = m} := by
  intro v hv c n h0 hb stop
  obtain ⟨_, hn⟩ := W.inextendible_ends_at_start hb stop
  subst h0
  simp only [Set.mem_ofPred_eq] at hv ⊢
  refine ⟨W.layer (c 0) - m, by omega, ?_⟩
  have := W.back_layer hb (W.layer (c 0) - m) (by omega)
  omega

end LayeredWeb

/-! ## A2. One law on whole histories -/

section Law
variable {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]

/-- `P` starts from `μ₀` and its next layer always follows the rule `κ`, which may use the whole
history so far. -/
structure Follows (μ₀ : Measure (X 0))
    (κ : (n : ℕ) → Kernel (Π i : Iic n, X i) (X (n + 1))) (P : Measure (Π n, X n)) : Prop where
  start : P.map (fun x => x 0) = μ₀
  next : ∀ n, (P.map (Preorder.frestrictLe n)) ⊗ₘ κ n
    = P.map (fun x => (Preorder.frestrictLe n x, x (n + 1)))

theorem follows_trajMeasure (μ₀ : Measure (X 0)) [IsProbabilityMeasure μ₀]
    (κ : (n : ℕ) → Kernel (Π i : Iic n, X i) (X (n + 1))) [∀ n, IsMarkovKernel (κ n)] :
    Follows μ₀ κ (Kernel.trajMeasure μ₀ κ) := by
  refine ⟨?_, fun n => Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure⟩
  let E := MeasurableEquiv.piUnique (fun i : Iic 0 => X i)
  have e : (fun x : Π n, X n => x 0) = E ∘ Preorder.frestrictLe 0 := rfl
  have hE : E ∘ E.symm = id := by funext a; exact E.apply_symm_apply a
  rw [e, ← Measure.map_map E.measurable (by fun_prop), Kernel.trajMeasure,
    Measure.map_comp _ _ (by fun_prop), Kernel.traj_map_frestrictLe, Kernel.partialTraj_self,
    Measure.id_comp, Measure.map_map E.measurable E.symm.measurable]
  change μ₀.map (E ∘ E.symm) = μ₀
  rw [hE, Measure.map_id]

/-- A starting law and a normalized rule for each step fix exactly one probability law on
complete histories. -/
theorem unique_history_law (μ₀ : Measure (X 0)) [IsProbabilityMeasure μ₀]
    (κ : (n : ℕ) → Kernel (Π i : Iic n, X i) (X (n + 1))) [∀ n, IsMarkovKernel (κ n)] :
    ∃! P : Measure (Π n, X n), IsProbabilityMeasure P ∧ Follows μ₀ κ P := by
  have hpref : ∀ P : Measure (Π n, X n), Follows μ₀ κ P → ∀ Q, Follows μ₀ κ Q →
      ∀ n, P.map (Preorder.frestrictLe n) = Q.map (Preorder.frestrictLe n) := by
    intro P hP Q hQ n
    induction n with
    | zero =>
      have e : (Preorder.frestrictLe 0 : (Π n, X n) → Π i : Iic 0, X i)
          = (MeasurableEquiv.piUnique (fun i : Iic 0 => X i)).symm ∘ (fun x => x 0) := by
        funext x i
        obtain ⟨i, hi⟩ := i
        obtain rfl : i = 0 := by simpa using hi
        rfl
      rw [e, ← Measure.map_map (by fun_prop) (by fun_prop),
        ← Measure.map_map (by fun_prop) (by fun_prop), hP.start, hQ.start]
    | succ n ih =>
      let g : (Π i : Iic n, X i) × X (n + 1) → Π i : Iic (n + 1), X i :=
        fun z => IicProdIoc n (n + 1) (z.1, MeasurableEquiv.piSingleton n z.2)
      have hg : Measurable g := by
        apply measurable_IicProdIoc.comp
        fun_prop
      have e : (Preorder.frestrictLe (n + 1) : (Π n, X n) → Π i : Iic (n + 1), X i)
          = g ∘ (fun x => (Preorder.frestrictLe n x, x (n + 1))) := by
        funext x i
        obtain ⟨i, hi⟩ := i
        have hi' : i ≤ n + 1 := by simpa using hi
        by_cases h : i ≤ n
        · simp [g, IicProdIoc_def, h]
        · obtain rfl : i = n + 1 := by omega
          simp [g, IicProdIoc_def, MeasurableEquiv.piSingleton]
      rw [e, ← Measure.map_map hg (by fun_prop), ← Measure.map_map hg (by fun_prop),
        ← hP.next n, ← hQ.next n, ih]
  have hT := follows_trajMeasure μ₀ κ
  refine ⟨Kernel.trajMeasure μ₀ κ, ⟨inferInstance, hT⟩, ?_⟩
  · rintro Q ⟨-, hQ⟩
    have h := hpref _ hQ _ hT
    have lim : ∀ R : Measure (Π n, X n),
        (∀ n, R.map (Preorder.frestrictLe n)
          = (Kernel.trajMeasure μ₀ κ).map (Preorder.frestrictLe n)) →
        IsProjectiveLimit R (fun S : Finset ℕ => (Kernel.trajMeasure μ₀ κ).map S.restrict) := by
      intro R hR S
      have hS : S ⊆ Iic (S.sup id) := fun i hi => by simpa using Finset.le_sup (f := id) hi
      have e : (S.restrict : (Π n, X n) → Π i : S, X i)
          = Finset.restrict₂ hS ∘ Preorder.frestrictLe (S.sup id) := rfl
      rw [e, ← Measure.map_map (by fun_prop) (by fun_prop), hR,
        Measure.map_map (by fun_prop) (by fun_prop)]
      rfl
    exact (lim Q h).unique (lim _ fun _ => rfl)

end Law

/-! ## A3. No infinite pile-up of steps -/

/-- If consecutive layers are at least `τ > 0` apart, only finitely many occur by time `T`. -/
theorem layer_count_bound {t : ℕ → ℝ} {τ T : ℝ} (hτ : 0 < τ)
    (h : ∀ n, t n + τ ≤ t (n + 1)) {n : ℕ} (hn : t n ≤ T) : (n : ℝ) ≤ (T - t 0) / τ := by
  have key : ∀ n : ℕ, t 0 + n * τ ≤ t n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => push_cast; linarith [h n]
  rw [le_div_iff₀ hτ]
  linarith [key n]

theorem finitely_many_layers {t : ℕ → ℝ} {τ : ℝ} (hτ : 0 < τ)
    (h : ∀ n, t n + τ ≤ t (n + 1)) (T : ℝ) : {n | t n ≤ T}.Finite := by
  refine (Set.finite_Iic ⌊(T - t 0) / τ⌋₊).subset fun n hn => ?_
  exact Nat.le_floor (layer_count_bound hτ h hn)

/-- The contrast: echoes whose durations shrink by a fixed factor all fit before a finite time. -/
theorem shrinking_echoes_accumulate {T q : ℝ} (hT : 0 < T) (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) :
    ∑ k ∈ range n, T * q ^ k < T / (1 - q) := by
  have h1 : 0 < 1 - q := by linarith
  rw [← Finset.mul_sum, lt_div_iff₀ h1, mul_assoc, geom_sum_mul_neg]
  have := pow_pos hq0 n
  nlinarith

/-! ## B. A collapse in a web with a shortest length -/

/-- A region shrinking by `e^P` per echo has at most `log (R/L) / P` echoes above size `L`. -/
theorem echo_budget {R L P : ℝ} (hR : 0 < R) (hL : 0 < L) (hP : 0 < P) {n : ℕ}
    (h : L ≤ R * Real.exp (-(P * n))) : (n : ℝ) ≤ Real.log (R / L) / P := by
  rw [le_div_iff₀ hP]
  have h1 := Real.log_le_log hL h
  rw [Real.log_mul hR.ne' (Real.exp_pos _).ne', Real.log_exp] at h1
  rw [Real.log_div hR.ne' hL.ne']
  linarith

/-- With `h ≤ 2^(-100)`, one setting is held for `2^(h^(-1/10)) ≥ 2^1024` updates. -/
theorem setting_cost {h : ℝ} (h0 : 0 < h) (h1 : h ≤ (2 : ℝ) ^ (-100 : ℝ)) :
    (2 : ℝ) ^ 1024 ≤ (2 : ℝ) ^ (h ^ (-(1 / 10) : ℝ)) := by
  have e : ((2 : ℝ) ^ (-100 : ℝ)) ^ (-(1 / 10) : ℝ) = 1024 := by
    rw [← Real.rpow_mul (by norm_num)]
    norm_num
  have h2 : ((1024 : ℕ) : ℝ) ≤ h ^ (-(1 / 10) : ℝ) := by
    push_cast
    rw [← e]
    exact Real.rpow_le_rpow_of_nonpos h0 h1 (by norm_num)
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h2

/-- If each update takes at least one e-fold, no region up to `10^61` times the shortest length
can complete a setting. -/
theorem setting_never_completed {R L h d : ℝ} (hR : 0 < R) (hL : 0 < L) (hRL : R / L ≤ 10 ^ 61)
    (h0 : 0 < h) (h1 : h ≤ (2 : ℝ) ^ (-100 : ℝ)) (hd : 1 ≤ d) :
    Real.log (R / L) < (2 : ℝ) ^ (h ^ (-(1 / 10) : ℝ)) * d := by
  have hl : Real.log (R / L) ≤ 61 * Real.log 10 := by
    calc Real.log (R / L) ≤ Real.log (10 ^ 61) := Real.log_le_log (div_pos hR hL) hRL
      _ = 61 * Real.log 10 := by rw [Real.log_pow]; norm_num
  have h10 : Real.log 10 ≤ 9 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 10 by norm_num)
    linarith
  have big : (1024 : ℝ) ≤ (2 : ℝ) ^ 1024 :=
    calc (1024 : ℝ) = 2 ^ 10 := by norm_num
      _ ≤ 2 ^ 1024 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have hM := big.trans (setting_cost h0 h1)
  generalize (2 : ℝ) ^ (h ^ (-(1 / 10) : ℝ)) = M at hM ⊢
  have hd' : M * 1 ≤ M * d := mul_le_mul_of_nonneg_left hd (by linarith)
  linarith

/-- While waves of length `h R` are still at least one cell `L` long, a memory of `h^(-s)` bits
with `s ≤ 2` is within the area count `(R/L)^2`. Resolution is lost before memory. -/
theorem memory_fits_while_resolved {R L h s : ℝ} (hL : 0 < L) (h0 : 0 < h) (h1 : h ≤ 1)
    (hs : s ≤ 2) (res : L ≤ h * R) : h ^ (-s) ≤ (R / L) ^ 2 := by
  have a : 1 / h ≤ R / L := by
    rw [div_le_div_iff₀ h0 hL]; linarith
  have b : h ^ (-s) ≤ h ^ (-2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge h0 h1 (by linarith)
  have c : h ^ (-2 : ℝ) = (1 / h) ^ 2 := by
    rw [Real.rpow_neg h0.le, Real.rpow_two, one_div, inv_pow]
  rw [c] at b
  exact b.trans (pow_le_pow_left₀ (by positivity) a 2)

end Entropic.Extensions20270101.Predictability
