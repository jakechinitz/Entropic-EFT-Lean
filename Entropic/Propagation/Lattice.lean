import Entropic.Propagation.Equation
import Entropic.ReggeGraviton.Symbol
import Entropic.ReggeGraviton.Continuum

/-! We take the real part on real metric amplitudes. Each sample is taken
on the Euclidean reduced kernel. The extrapolation targets the leading
quadratic coefficient only. -/
noncomputable section
namespace Entropic.Propagation
open Lorentzian.Symbol Filter Topology
open ReggeGraviton (Kred KEH FP KEH_quad)

/-- Type of the existing entrywise Regge theorem. -/
def EntryLimit : Prop := ∀ (k : V) (c d : Fin 10),
    Tendsto (fun ε : ℝ => Kred (ε • k) c d / (ε : ℂ)^2) (𝓝[≠] 0) (𝓝 (KEH k c d : ℂ))

def action (ε : ℝ) (k : V) (h : S) :=
  ∑ c, ∑ d, ReggeGraviton.coords h.val c * (Kred (ε • k) c d / (ε : ℂ)^2).re *
    ReggeGraviton.coords h.val d

def continued (ε : ℝ) (p : V) (h g : S) :=
  wick fun s => action ε (momentum s p) (field s (h-g)) -
    action ε (momentum s p) (field s (h+g))

def stationary (p : V) (h : S) : Prop :=
  ∀ g : S, Tendsto (fun ε => continued ε p h g) (𝓝[≠] 0) (𝓝 0)

theorem B_one (p : V) (h : S) :
    B (fun _ => 1) p h.val h.val = -4 * FP p h.val := by
  have t : dd (fun _ => 1) p h.val = ∑ i, ∑ j, p i * h.val i j * p j := by
    rw [Finset.sum_comm (f := fun i j => p i * h.val i j * p j)]
    simp only [dd,D,one_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [B,t]
  simp only [q,inner,crossD,tr,D,FP,one_mul,pow_two]
  ring

theorem action_limit (L : EntryLimit) (k : V) (h : S) :
    Tendsto (fun ε => action ε k h) (𝓝[≠] 0) (𝓝 (FP k h.val)) := by
  rw [← KEH_quad k h.val h.property]
  refine tendsto_finsetSum _ fun c _ => tendsto_finsetSum _ fun d _ => ?_
  have t : Tendsto (fun ε : ℝ => (Kred (ε • k) c d / (ε : ℂ)^2).re)
      (𝓝[≠] 0) (𝓝 (KEH k c d)) := (Complex.continuous_re.tendsto _).comp (L k c d)
  exact (tendsto_const_nhds.mul t).mul tendsto_const_nhds

theorem sample_limit (L : EntryLimit) (p : V) (h g : S) (s : ℝ) :
    Tendsto (fun ε => action ε (momentum s p) (field s (h-g)) -
      action ε (momentum s p) (field s (h+g))) (𝓝[≠] 0) (𝓝 (B (wt s) p h.val g.val)) := by
  have t := (action_limit L (momentum s p) (field s (h-g))).sub
    (action_limit L (momentum s p) (field s (h+g)))
  rw [← B_polar,← rescale_B,← rescale_B,B_one,B_one,
    show ∀ a b : ℝ, (-4 * a - -4 * b) / 4 = b - a by intros; ring]
  exact t

theorem continued_limit (L : EntryLimit) (p : V) (h g : S) :
    Tendsto (fun ε => continued ε p h g) (𝓝[≠] 0)
      (𝓝 (inner sign (metricEinstein p h).val g.val)) := by
  rw [pairing,← wick_B]
  have t := sample_limit L p h g
  exact ((((tendsto_const_nhds.mul (t 0)).sub (tendsto_const_nhds.mul (t 1))).add
    (tendsto_const_nhds.mul (t 2))).sub (t 3)).div_const 36

theorem stationary_iff (L : EntryLimit) (p : V) (h : S) :
    stationary p h ↔ metricEinstein p h = 0 := by
  rw [← separates]
  constructor
  · exact fun e g => tendsto_nhds_unique (continued_limit L p h g) (e g)
  · intro e g; simpa only [e g] using continued_limit L p h g

end Entropic.Propagation
