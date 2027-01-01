import Entropic.Propagation.Mode
import Entropic.Sweep.Temporal

/-! A continuum time kernel for each nonzero on-shell polarization.
The reflection form below is tested on arbitrary finite families of
complex amplitudes at nonnegative times, at fixed spatial momentum. -/
noncomputable section
namespace Entropic.Propagation
open Lorentzian.Symbol MeasureTheory Filter Topology

def weight (E Z : ℝ) := (2 * E * Z)⁻¹
def cov (E Z τ : ℝ) := weight E Z * Real.exp (-E * |τ|)
def evolution (E : ℝ) (z : ℂ) := Complex.exp (-E * z)

theorem transform {E : ℝ} (he : 0 < E) (Z ω : ℝ) :
    (∫ τ : ℝ, (cov E Z τ : ℂ) * Complex.exp (-(ω * Complex.I * τ))) =
      ((((E^2 + ω^2) * Z)⁻¹ : ℝ) : ℂ) := by
  simp only [cov,Complex.ofReal_mul,mul_assoc (weight E Z : ℂ)]
  rw [integral_const_mul,Sweep.Ana.two_sided_transform E ω he]
  unfold weight
  push_cast
  have ne : (E : ℂ) ≠ 0 := by exact_mod_cast he.ne'
  have d : (E : ℂ)^2 + ω^2 ≠ 0 := by
    exact_mod_cast (show 0 < E^2 + ω^2 by positivity).ne'
  by_cases hz : Z = 0
  · simp [hz]
  have nz : (Z : ℂ) ≠ 0 := by exact_mod_cast hz
  field_simp

theorem lattice_transform (L : EntryLimit) {p : V} (hp : p ≠ 0) (e : dot p p = 0)
    {h : S} (t : TT p h) (hn : h ≠ 0) (ω : ℝ) :
    Tendsto (fun ε => (((-4 * action ε (frequency p ω) h)⁻¹ : ℝ) : ℂ)) (𝓝[≠] 0)
      (𝓝 (∫ τ : ℝ, (cov |p 0| (normSq h) τ : ℂ) * Complex.exp (-(ω * Complex.I * τ)))) := by
  rw [transform (abs_pos.mpr (null_time hp e))]
  exact (Complex.continuous_ofReal.tendsto _).comp (covariance_limit L hp e t hn ω)

theorem weight_positive {E Z : ℝ} (he : 0 < E) (hz : 0 < Z) : 0 < weight E Z := by
  unfold weight; positivity

theorem factor {E Z s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    cov E Z (s + t) = weight E Z * Real.exp (-E * s) * Real.exp (-E * t) := by
  rw [cov,abs_of_nonneg (add_nonneg hs ht),mul_add,Real.exp_add,mul_assoc]

open scoped ComplexConjugate

def reflected {n : ℕ} (E Z : ℝ) (t : Fin n → ℝ) (a : Fin n → ℂ) :=
  ∑ i, ∑ j, conj (a i) * cov E Z (t i + t j) * a j

theorem reflection_factor {n : ℕ} (E Z : ℝ) (t : Fin n → ℝ) (ht : ∀ i, 0 ≤ t i)
    (a : Fin n → ℂ) :
    reflected E Z t a =
      (weight E Z : ℂ) * conj (∑ i, a i * Real.exp (-E * t i)) *
        (∑ i, a i * Real.exp (-E * t i)) := by
  rw [reflected,map_sum,mul_assoc,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [factor (ht i) (ht j),map_mul,Complex.conj_ofReal]
  push_cast; ring

theorem reflection_positive {n : ℕ} {E Z : ℝ} (he : 0 < E) (hz : 0 < Z)
    (t : Fin n → ℝ) (ht : ∀ i, 0 ≤ t i) (a : Fin n → ℂ) :
    0 ≤ (reflected E Z t a).re ∧ (reflected E Z t a).im = 0 := by
  rw [reflection_factor E Z t ht a,mul_assoc]
  generalize (∑ i, a i * (Real.exp (-E * t i) : ℂ)) = z
  have eq : conj z * z = ((z.re^2 + z.im^2 : ℝ) : ℂ) := by
    apply Complex.ext <;> simp only [Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im] <;> ring
  rw [eq,← Complex.ofReal_mul,Complex.ofReal_re,Complex.ofReal_im]
  exact ⟨mul_nonneg (weight_positive he hz).le (add_nonneg (sq_nonneg _) (sq_nonneg _)),rfl⟩

theorem cov_transfer (E Z : ℝ) {τ : ℝ} (h : 0 ≤ τ) :
    (cov E Z τ : ℂ) = weight E Z * evolution E τ := by
  rw [cov,abs_of_nonneg h,evolution]; push_cast; rfl

theorem evolution_add (E : ℝ) (s t : ℂ) :
    evolution E (s+t) = evolution E s * evolution E t := by
  rw [evolution,evolution,evolution,mul_add,Complex.exp_add]

theorem unitary_time (E t : ℝ) : ‖evolution E (Complex.I * t)‖ = 1 := by
  simp [evolution,Complex.norm_exp]

theorem time_generator (E t : ℝ) :
    HasDerivAt (fun u : ℝ => evolution E (Complex.I * u))
      (-(E : ℂ) * Complex.I * evolution E (Complex.I * t)) t := by
  have e := (((hasDerivAt_id t).ofReal_comp.const_mul Complex.I).const_mul (-(E : ℂ))).cexp
  simpa [evolution,mul_comm] using e

end Entropic.Propagation
