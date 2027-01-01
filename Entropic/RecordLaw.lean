import Entropic.WebHistory
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Tactic.Linarith

/-!
# From a consistent record tree to one infinite law
Finite complete instruments on the retained system can be adaptive.
The result concerns measured records. No infinite Hilbert tensor product is assumed.
-/
noncomputable section
namespace Entropic.RecordLaw
open MeasureTheory ProbabilityTheory ProbabilityTheory.Kernel Finset Preorder
open scoped ProbabilityTheory ENNReal
variable {A : Type} [Fintype A] [Inhabited A]

abbrev Word (A : Type) (n : ℕ) := Iic n → A

def prev {n : ℕ} (z : Word A (n+1)) : Word A n :=
  fun i => z ⟨i, mem_Iic.mpr (Nat.le.step (mem_Iic.mp i.prop))⟩

def last {n : ℕ} (z : Word A (n+1)) : A := z ⟨n+1,mem_Iic.mpr le_rfl⟩

structure Tree (A : Type) [Fintype A] where
  w : (n : ℕ) → Word A n → ℝ
  child : (n : ℕ) → Word A n → A → ℝ
  start : ∑ a, w 0 (fun _ => a) = 1
  pos : ∀ n z, 0 ≤ w n z
  nonneg : ∀ n z a, 0 ≤ child n z a
  mass : ∀ n z, ∑ a, child n z a = w n z
  link : ∀ n z, w (n+1) z = child n (prev z) (last z)

variable (T : Tree A)

def odds (n : ℕ) (z : Word A n) (a : A) : ℝ := by
  classical
  exact if T.w n z = 0 then (if a = default then 1 else 0) else T.child n z a / T.w n z

theorem odds_pos (n : ℕ) (z : Word A n) (a : A) : 0 ≤ odds T n z a := by
  unfold odds
  split
  · split <;> norm_num
  · exact div_nonneg (T.nonneg _ _ _) (T.pos _ _)

theorem odds_sum (n : ℕ) (z : Word A n) : ∑ a, odds T n z a = 1 := by
  classical
  by_cases h : T.w n z = 0
  · simp [odds,h]
  · simp only [odds, ite_eq_right h, ← sum_div, T.mass, div_self h]

theorem odds_mul (n : ℕ) (z : Word A n) (a : A) :
    odds T n z a * T.w n z = T.child n z a := by
  by_cases h : T.w n z = 0
  · have ha := single_le_sum (s := univ) (f := T.child n z)
      (fun i _ => T.nonneg n z i) (mem_univ a)
    rw [T.mass, h] at ha
    rw [h, mul_zero, le_antisymm ha (T.nonneg _ _ _)]
  · simp only [odds, ite_eq_right h, div_mul_cancel₀ _ h]

def dist (f : A → ℝ) (hp : ∀ a, 0 ≤ f a) (hs : ∑ a, f a = 1) : PMF A :=
  PMF.ofFintype (fun a => ENNReal.ofReal (f a)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => hp a), hs, ENNReal.ofReal_one])

variable [MeasurableSpace A] [MeasurableSingletonClass A]

def K (n : ℕ) : Kernel (Word A n) A :=
  Kernel.ofFunOfCountable fun z => (dist _ (odds_pos T n z) (odds_sum T n z)).toMeasure

instance markov (n : ℕ) : IsMarkovKernel (K T n) where
  isProbabilityMeasure z := by
    change IsProbabilityMeasure (dist _ (odds_pos T n z) (odds_sum T n z)).toMeasure
    infer_instance

def init : PMF A := dist _ (fun a => T.pos 0 (fun _ => a)) T.start

def cut (n : ℕ) : (ℕ → A) → Word A n := frestrictLe n (π := fun _ => A)

omit [Fintype A] [Inhabited A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem split_event (n : ℕ) (z : Word A (n+1)) :
    cut (n+1) ⁻¹' {z} =
    (fun x : ℕ → A => (cut n x, x (n+1))) ⁻¹' ({prev z} ×ˢ {last z}) := by
  ext x
  change cut (n+1) x = z ↔ cut n x = prev z ∧ x (n+1) = last z
  constructor
  · rintro rfl
    exact ⟨rfl,rfl⟩
  · rintro ⟨h,e⟩
    funext ⟨i,hi⟩
    have hl := mem_Iic.mp hi
    by_cases hi' : i ≤ n
    · exact congrFun h ⟨i,mem_Iic.mpr hi'⟩
    · obtain rfl : i = n+1 := by omega
      exact e

def path : Measure (ℕ → A) := trajMeasure (X := fun _ => A) (init T).toMeasure (K T)

theorem cylinders (n : ℕ) (z : Word A n) :
    (path T).map (cut n) {z} = ENNReal.ofReal (T.w n z) := by
  induction n with
  | zero =>
    let E := MeasurableEquiv.piUnique (fun _ : Iic 0 => A)
    unfold path cut
    rw [trajMeasure, Measure.map_comp _ _ (by fun_prop), traj_map_frestrictLe,
      partialTraj_self, Measure.id_comp]
    change (init T).toMeasure.map E.symm {z} = _
    rw [Measure.map_apply E.symm.measurable (measurableSet_singleton _),
      show E.symm ⁻¹' {z} = {E z} by ext a; exact E.symm_apply_eq,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    have he : (fun _ : Iic 0 => E z) = z := E.symm_apply_apply z
    change ENNReal.ofReal (T.w 0 (fun _ => E z)) = _
    rw [he]
  | succ n ih =>
    have eq : (path T).map (cut n) ⊗ₘ K T n =
        (path T).map (fun x => (cut n x, x (n+1))) :=
      map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure (X := fun _ => A)
    have : IsProbabilityMeasure (path T) := by unfold path; infer_instance
    rw [Measure.map_apply (by unfold cut; fun_prop) (measurableSet_singleton _),
      split_event, ← Measure.map_apply (by unfold cut; fun_prop)
        ((measurableSet_singleton _).prod (measurableSet_singleton _)), ← eq,
      Measure.compProd_apply_prod (measurableSet_singleton _) (measurableSet_singleton _),
      lintegral_singleton, ih, T.link]
    have hk (u : Word A n) (a : A) : K T n u {a} = ENNReal.ofReal (odds T n u a) :=
      PMF.toMeasure_apply_singleton (dist _ (odds_pos T n u) (odds_sum T n u)) a
        (measurableSet_singleton _)
    rw [hk, ← ENNReal.ofReal_mul (odds_pos _ _ _ _), odds_mul]

/-- Every consistent finite alphabet tree has exactly one probability law
with all its prescribed cylinder masses, including null histories. -/
theorem unique_records : ∃! μ : Measure (ℕ → A), IsProbabilityMeasure μ ∧
    ∀ n z, μ.map (cut n) {z} = ENNReal.ofReal (T.w n z) := by
  refine ⟨path T, ⟨by unfold path; infer_instance, cylinders T⟩, ?_⟩
  rintro μ ⟨hμ,h⟩
  have he (n : ℕ) : μ.map (cut n) = (path T).map (cut n) :=
    Measure.ext_of_singleton (fun z => (h n z).trans (cylinders T n z).symm)
  have lim : IsProjectiveLimit μ (fun S : Finset ℕ => (path T).map (S.restrict (π := fun _ => A))) := by
    intro S
    have hs : S ⊆ Iic (S.sup id) := fun i hi => by simpa using Finset.le_sup (f := id) hi
    have e : (S.restrict (π := fun _ => A) : (ℕ → A) → S → A) = Finset.restrict₂ (π := fun _ => A) hs ∘ cut (S.sup id) := rfl
    rw [e, ← Measure.map_map (by fun_prop) (by unfold cut; fun_prop), he,
      Measure.map_map (by fun_prop) (by unfold cut; fun_prop)]
    rfl
  have : IsProbabilityMeasure (path T) := by unfold path; infer_instance
  exact lim.unique (fun _ => rfl)

/-- Unnormalised vectors after consecutive readouts. The retained
state may include a purification and a record of Kraus indices. -/
def branch {E : Type*} (seed : A → E) (M : ∀ n, Word A n → A → E → E) :
    ∀ n, Word A n → E
  | 0, z => seed (z ⟨0,mem_Iic.mpr le_rfl⟩)
  | n+1, z => M n (prev z) (last z) (branch seed M n (prev z))

/-- The finite complete-instrument norm identity fixes a unique law
on *infinite recorded histories*, even for feedback and zero-probability
branches. No stationarity or mixing assumption is needed. -/
theorem born_records {E : Type*} [NormedAddCommGroup E]
    (seed : A → E) (M : ∀ n, Word A n → A → E → E)
    (unit : ∑ a, ‖seed a‖^2 = 1)
    (complete : ∀ n z v, ∑ a, ‖M n z a v‖^2 = ‖v‖^2) :
    ∃! μ : Measure (ℕ → A), IsProbabilityMeasure μ ∧
      ∀ n z, μ.map (cut n) {z} = ENNReal.ofReal (‖branch seed M n z‖^2) := by
  let t : Tree A := {
    w := fun n z => ‖branch seed M n z‖^2
    child := fun n z a => ‖M n z a (branch seed M n z)‖^2
    start := unit
    pos := fun _ _ => sq_nonneg _
    nonneg := fun _ _ _ => sq_nonneg _
    mass := fun n z => complete n z _
    link := fun _ _ => rfl }
  exact unique_records t

end Entropic.RecordLaw
