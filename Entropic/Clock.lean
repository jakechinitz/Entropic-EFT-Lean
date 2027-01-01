import Entropic.Clock.Angular
import Entropic.Clock.Readout
import Entropic.Clock.Arrow
import Entropic.Clock.ExportOrder
import Entropic.Clock.Quantum
import Entropic.Clock.WickLimit

/-! Native clock and transfer results. The finite two-boundary experiment
and the variable-cutoff transverse-traceless criterion are separate. -/
noncomputable section
namespace Entropic.Clock

namespace Slab
/-- Both boundary conventions, at arbitrary local angular and volume
coefficients. The histogram in Slab is the finite input to this result. -/
theorem finite_sector (s : Scheme) (b u v : ℝ) {x y : ℝ} (p : 0 < x) (q : 0 < y) :
    let K := kernel s (Angular.parameters b u v) x y
    quad K K.b (-K.a) < 0 ∧
    (∀ r t, r ≠ 0 ∨ t ≠ 0 → 0 < quad (squareK K) r t) ∧
    Foundations.Transfer.Positive (reflected K) ∧
    (∀ ns : List ℕ, (stateC K (ns.map fun n : ℕ => (n:ℂ))).1 =
      (moment K (ns.map (2*·)) : ℂ)) ∧
    (∀ t, quantum K [t] = (variance K:ℂ) * Propagation.evolution (gap K) (Complex.I*t)) ∧
    (0 < -Real.log (decayCeiling s) ∧ -Real.log (decayCeiling s) < gap K) ∧
    ¬ (moment K [0,0] = 0 ∧ moment K [0,0,0] = 3 * variance K ^ 2) := by
  have h := native s (Angular.parameters b u v) p q
  exact ⟨one_step h,strict h,positive h,reconstruct h,wightman _,gap_bound _ _ p q,non_gaussian h⟩

end Slab

namespace Test
open Filter Topology Propagation Foundations.Bose
variable {I : Type} [Fintype I]

/-- The Gaussian built from a finite covariance matrix, evaluated
against an arbitrary real test vector. -/
def gaussian (M : I → I → ℝ) (f : I → ℝ) :=
  Real.exp (-(∑ i, ∑ j, f i * M i j * f j)/2)

theorem gaussian_limit (M : ℕ → I → I → ℝ) (G : I → I → ℝ)
    (lim : ∀ i j, Tendsto (fun k => M k i j) atTop (𝓝 (G i j))) (f : I → ℝ) :
    Tendsto (fun k => gaussian (M k) f) atTop (𝓝 (gaussian G f)) := by
  have e : Tendsto (fun k => ∑ i, ∑ j, f i * M k i j * f j) atTop
      (𝓝 (∑ i, ∑ j, f i * G i j * f j)) :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      ((lim i j).const_mul _).mul_const _
  exact (e.neg.div_const 2).rexp

/-- The lag residuals must be verified on the microscopic observables.
The higher-order residual is independent of the three-lag test. -/
theorem tt_moments {K : Type} [DecidableEq K] (P : Momenta K)
    (box : ℕ → Cutoff) (X : ∀ k, K × Bool → (box k).H)
    {Z : ℝ} (hz : 0 < Z) (a : ℕ → ℝ) (ha : ∀ k, 0 ≤ a k)
    (n : ℝ → ℕ → ℕ) (tn : ∀ τ, Tendsto (fun k => a k * (n τ k : ℝ)) atTop (𝓝 |τ|))
    (equal : ∀ i j, Tendsto (fun k => C (box k).T (X k i) (X k j) 0) atTop
      (𝓝 (if i = j then weight ((gravitons P).freq j) Z else 0)))
    (small : ∀ i j τ, Tendsto (fun k => ‖X k i‖ * ((n τ k : ℝ) *
      Real.sqrt (D (box k).T (X k j) (stepFactor ((gravitons P).freq j) (a k))))) atTop (𝓝 0))
    (f : ℕ → List (Event (K × Bool)) → ℂ) (normal : ∀ k, f k [] = 1)
    (higher : ∀ x xs, ordered (x::xs) →
      Tendsto (fun k => defect (fun u v => (C (box k).T (X k u.1) (X k v.1)
        (n (u.2-v.2) k) : ℂ)) (f k) x xs) atTop (𝓝 0))
    (xs : List (Event (K × Bool))) (ord : ordered xs) :
    Tendsto (fun k => f k xs) atTop (𝓝 (moment (gravitons P) Z xs)) :=
  moments_limit _ hz (fun k u v => (C (box k).T (X k u.1) (X k v.1)
      (n (u.2-v.2) k) : ℂ)) f normal
    (fun x y _ => tt_limit P x.1 y.1 box X hz a ha _ (tn (x.2-y.2)) (equal _ _) (small _ _ _))
    higher xs ord

end Test
end Entropic.Clock
