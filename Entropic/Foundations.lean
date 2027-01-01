import Entropic.Foundations.Adapted
import Entropic.Foundations.ComplexAction
import Entropic.Foundations.Gluing
import Entropic.Foundations.Exchange
import Entropic.Foundations.Evolution
import Entropic.Foundations.Trace
import Entropic.Foundations.Assembly
import Entropic.Foundations.Bloch
import Entropic.Foundations.Selection
import Entropic.Foundations.LineTest
import Entropic.Foundations.Helicity
import Entropic.Foundations.Reflection
import Entropic.Foundations.Cyclic

/-! End-to-end statements for the chosen regular branch.
The continuation, free bosonic quantization and factorized mark metric
are explicit constructions. The finite time test and the clock obstruction
limit what follows directly from the microscopic data. -/
noncomputable section
namespace Entropic.Foundations
open Propagation Lorentzian.Symbol Filter Topology MeasureTheory
open Bose

/-- This coefficient is assembled from the derivatives of areas and angles.
The previous projected scalar limit only depended on the tabulated kernel. -/
def geometricAction (ε : ℝ) (k : V) (h : S) :=
  ∑ c, ∑ d, ReggeGraviton.coords h.val c * (Kuhn.symbol (ε • k) c d / (ε : ℂ)^2).re *
    ReggeGraviton.coords h.val d

theorem geometric_equation (p : V) (h : S) :
    (∀ g : S, Tendsto (fun ε => wick fun s =>
      geometricAction ε (momentum s p) (field s (h-g)) -
      geometricAction ε (momentum s p) (field s (h+g))) (𝓝[≠] 0) (𝓝 0)) ↔
    metricEinstein p h = 0 := by
  unfold geometricAction
  rw [Kuhn.assembled]
  exact (regge_equation p h).1

theorem geometric_vacuum {K : Type} [DecidableEq K] (P : Momenta K) (k : K) (b : Bool)
    {h : S} (t : TT (P.p k) h) (ne : h ≠ 0) (ω : ℝ) :
    Tendsto (fun ε => (((-4 * geometricAction ε (frequency (P.p k) ω) h)⁻¹ : ℝ) : ℂ))
      (𝓝[≠] 0) (𝓝 (∫ x : ℝ, twoPoint (gravitons P) (normSq h) (k,b) (k,b) x *
        Complex.exp (-(ω * Complex.I * x)))) := by
  unfold geometricAction
  rw [Kuhn.assembled]
  exact vacuum_from_lattice P k b t ne ω

theorem marked_free_sector {K : Type} [DecidableEq K] (P : Momenta K) (Z g : ℝ)
    {η : ℝ} (hη : 8*η < 49) :
    Transfer.Positive (Transfer.decorated 21 (Transfer.markWeight g η)
      (historyKernel (gravitons P) Z)) ∧
    Transfer.Positive (Transfer.decorated 21 (Transfer.markWeight g η)
      (Transfer.kernel (gravitons P))) :=
  ⟨marked_polynomials (gravitons P) Z g hη, Transfer.graviton_lift P g hη⟩

end Entropic.Foundations
