import Entropic.Propagation.Sampling
import Entropic.Propagation.Helicity
import Entropic.Propagation.Retarded

noncomputable section
namespace Entropic.Propagation
open Lorentzian.Symbol MeasureTheory Filter Topology LinearMap Module

def lineStationary (p : V) (h : S) : Prop :=
  ∀ g : S, Tendsto (fun ε => lineContinued ε p h g) (𝓝[≠] 0) (𝓝 0)

theorem line_iff (L : EntryLimit) (p : V) (h : S) :
    lineStationary p h ↔ metricEinstein p h = 0 := by
  rw [← separates]
  constructor
  · exact fun e g => tendsto_nhds_unique (line_continued_limit L p h g) (e g)
  · intro e g; simpa only [e g] using line_continued_limit L p h g

/-- No field equation occurs in the specification of the solution space.
The explicit gauge map is the infinitesimal metric gauge transformation. -/
def Sector (p : V) : Prop :=
  ∃ X : Submodule ℝ S, (∀ h, h ∈ X ↔ stationary p h) ∧
    (∀ h, h ∈ X ↔ lineStationary p h) ∧
    finrank ℝ X = (if dot p p = 0 then 6 else 4) ∧
    ∃ G : V →ₗ[ℝ] X, (∀ a, (G a).val = metricGauge p a) ∧
      quotientDim X (range G) = (if dot p p = 0 then 2 else 0)

theorem sector_of_limit (L : EntryLimit) {p : V} (hp : p ≠ 0) : Sector p :=
  ⟨ker (metricEinstein p), fun h => (stationary_iff L p h).symm,
    fun h => (line_iff L p h).symm,(metric_count hp).1,
    residualGauge p,fun _ => rfl,physical_dimension hp⟩

theorem representative_of_limit (L : EntryLimit) {p : V} (hp : p ≠ 0) (e : dot p p = 0)
    {h : S} (s : lineStationary p h) :
    ∃! a : V, TT p (h + metricGauge p a) :=
  unique_TT hp e ((line_iff L p h).mp s)

/-- All nonzero physical polarizations have a positive spectral weight
and a causal inverse with the same kinetic normalization. -/
theorem mode_of_limit (L : EntryLimit) {p : V} (hp : p ≠ 0) (e : dot p p = 0)
    {h : S} (t : TT p h) (hn : h ≠ 0) :
    lineStationary p h ∧ 0 < weight |p 0| (normSq h) ∧
    (∀ ω : ℝ, Tendsto (fun ε => continued ε (frequency p ω) h h) (𝓝[≠] 0)
      (𝓝 ((|p 0|^2 - ω^2) * normSq h))) ∧
    (∀ z : ℂ, 0 < z.im →
      (∫ u in Set.Ioi (0:ℝ), retarded |p 0| (normSq h) u * Complex.exp (Complex.I * z * u)) =
        ((((|p 0| : ℝ) : ℂ)^2 - z^2) * normSq h)⁻¹) := by
  have a := abs_pos.mpr (null_time hp e)
  have b := norm_positive hn
  refine ⟨(line_iff L p h).mpr ((temporal_solution hp e t.1).mpr t),
    weight_positive a b,fun ω => ?_,fun _ hz => retarded_transform a b hz⟩
  have x : spatialSq p = |p 0|^2 := by rw [sq_abs]; exact sub_eq_zero.mp ((dispersion p).symm.trans e)
  rw [← x]
  exact TT_real_time L t ω

end Entropic.Propagation
