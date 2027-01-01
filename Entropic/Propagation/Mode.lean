import Entropic.Propagation.Polarization
import Entropic.Propagation.Lattice

/-! Fixed spatial momentum. The TT scalar covariance is the reciprocal
of the restricted Hessian. Inversion of the full finite lattice matrix
and interchange of that inverse with the continuum limit are not used. -/

noncomputable section
namespace Entropic.Propagation
open Lorentzian.Symbol Filter Topology

def frequency (p : V) (ω : ℝ) : V := fun j => if j = 0 then ω else p j
def spatialSq (p : V) := p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2

theorem dispersion (p : V) : dot p p = spatialSq p - p 0 ^ 2 := by
  norm_num [dot,sign,Fin.sum_univ_four,spatialSq]; ring

theorem TT_frequency {p : V} {h : S} (t : TT p h) (ω : ℝ) : TT (frequency p ω) h := by
  refine ⟨t.1,t.2.1,fun j => ?_⟩
  rw [← t.2.2 j]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases a : i = 0
  · simp [a,t.1 j]
  simp [frequency,a]

theorem TT_real_time (L : EntryLimit) {p : V} {h : S} (t : TT p h) (ω : ℝ) :
    Tendsto (fun ε => continued ε (frequency p ω) h h) (𝓝[≠] 0)
      (𝓝 ((spatialSq p - ω^2) * normSq h)) := by
  have e := continued_limit L (frequency p ω) h h
  rw [TT_eigen (TT_frequency t ω)] at e
  have m (a : ℝ) : inner sign (a • h).val h.val = a * normSq h := by
    rw [← temporal_norm t.1]
    simp only [inner,Submodule.coe_smul,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [m,dispersion] at e
  simpa [frequency,spatialSq] using e

theorem TT_euclidean (L : EntryLimit) {p : V} {h : S} (t : TT p h) (ω : ℝ) :
    Tendsto (fun ε => -4 * action ε (frequency p ω) h) (𝓝[≠] 0)
      (𝓝 ((spatialSq p + ω^2) * normSq h)) := by
  have td (j : I) : D (fun _ => 1) (frequency p ω) h.val j = 0 := by
    rw [← t.2.2 j]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases a : i = 0
    · simp [a,t.1 j]
    simp [frequency,sign,a]
  have tt : tr (fun _ => 1) h.val = 0 := by
    rw [← t.2.1]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases a : i = 0
    · simp [a,t.1 0]
    simp [sign,a]
  have n : inner (fun _ => 1) h.val h.val = normSq h := by simp [inner,normSq,pow_two]
  have s : q (fun _ => 1) (frequency p ω) = spatialSq p + ω^2 := by
    norm_num [q,Fin.sum_univ_four,frequency,spatialSq]; ring
  have e := (action_limit L (frequency p ω) h).const_mul (-4)
  rw [← B_one,B,n,tt,s] at e
  simpa [crossD,td] using e

theorem covariance_limit (L : EntryLimit) {p : V} (hp : p ≠ 0) (e : dot p p = 0)
    {h : S} (t : TT p h) (hn : h ≠ 0) (ω : ℝ) :
    Tendsto (fun ε => (-4 * action ε (frequency p ω) h)⁻¹) (𝓝[≠] 0)
      (𝓝 (((|p 0|^2 + ω^2) * normSq h)⁻¹)) := by
  have x : spatialSq p = |p 0|^2 := by rw [sq_abs]; exact sub_eq_zero.mp ((dispersion p).symm.trans e)
  rw [← x]
  apply (TT_euclidean L t ω).inv₀
  rw [x]
  have a := abs_pos.mpr (null_time hp e)
  have b := norm_positive hn
  positivity

end Entropic.Propagation
