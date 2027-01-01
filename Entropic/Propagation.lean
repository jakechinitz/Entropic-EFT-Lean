import Entropic.Propagation.Sector
import Entropic.Propagation.Frame
import Entropic.Propagation.Continuation
import Entropic.ReggeGraviton.Identify
import Entropic.ReggeGraviton.Schur

/-! The regular Freudenthal–Kuhn branch. The input data are the flat
simplex Hessian table and the choice of time direction and continuation.
No continuum field equation, null-space count or dispersion relation
is a hypothesis of the following theorems. -/
noncomputable section
namespace Entropic.Propagation
open Lorentzian.Symbol MeasureTheory Filter Topology

theorem regular_limit : EntryLimit := ReggeGraviton.symbol_limit

theorem regge_equation (p : V) (h : S) :
    (stationary p h ↔ metricEinstein p h = 0) ∧
    (lineStationary p h ↔ metricEinstein p h = 0) :=
  ⟨stationary_iff regular_limit p h,line_iff regular_limit p h⟩

theorem regge_sector {p : V} (hp : p ≠ 0) : Sector p := sector_of_limit regular_limit hp

theorem regge_TT {p : V} (hp : p ≠ 0) (e : dot p p = 0)
    {h : S} (s : lineStationary p h) : ∃! a : V, TT p (h + metricGauge p a) :=
  representative_of_limit regular_limit hp e s

/-- Every radiative solution has exactly one decomposition after a
transverse frame is fixed. The two tensor amplitudes transform by twice
the frame angle, as proved in spin_two and circular. -/
theorem regge_helicities {p : V} (hp : p ≠ 0) (e : dot p p = 0) :
    ∃ u v : V, Frame p u v ∧ ∀ h : S, lineStationary p h ↔
      ∃! x : V × ℝ × ℝ, tensor u v x.2.1 x.2.2 + metricGauge p x.1 = h := by
  obtain ⟨u,v,f⟩ := frame_exists p
  refine ⟨u,v,f,fun h => ?_⟩
  rw [line_iff regular_limit]
  constructor
  · intro m
    obtain ⟨x,hx⟩ := (full_basis hp e f).2 ⟨h,m⟩
    have t : tensor u v x.2.1 x.2.2 + metricGauge p x.1 = h :=
      congrArg (fun y : LinearMap.ker (metricEinstein p) => y.val) hx
    refine ⟨x,t,fun y hy => (full_basis hp e f).1 ?_⟩
    exact Subtype.ext (hy.trans t.symm)
  · rintro ⟨x,rfl,_⟩
    exact (modeMap e f x).property

theorem regge_covariance {p : V} (hp : p ≠ 0) (e : dot p p = 0)
    {h : S} (t : TT p h) (hn : h ≠ 0) (ω : ℝ) :
    Tendsto (fun ε => (((-4 * action ε (frequency p ω) h)⁻¹ : ℝ) : ℂ)) (𝓝[≠] 0)
      (𝓝 (∫ τ : ℝ, (cov |p 0| (normSq h) τ : ℂ) * Complex.exp (-(ω * Complex.I * τ)))) :=
  lattice_transform regular_limit hp e t hn ω

theorem regge_mode {p : V} (hp : p ≠ 0) (e : dot p p = 0)
    {h : S} (t : TT p h) (hn : h ≠ 0) :
    lineStationary p h ∧ 0 < weight |p 0| (normSq h) ∧
    (∀ ω : ℝ, Tendsto (fun ε => continued ε (frequency p ω) h h) (𝓝[≠] 0)
      (𝓝 ((|p 0|^2 - ω^2) * normSq h))) ∧
    (∀ z : ℂ, 0 < z.im →
      (∫ u in Set.Ioi (0:ℝ), retarded |p 0| (normSq h) u * Complex.exp (Complex.I * z * u)) =
        ((((|p 0| : ℝ) : ℂ)^2 - z^2) * normSq h)⁻¹) :=
  mode_of_limit regular_limit hp e t hn

end Entropic.Propagation
