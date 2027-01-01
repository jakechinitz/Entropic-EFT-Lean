import Entropic.Propagation.Lattice
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! First variation of the length of a fixed straight edge. The phase
is measured from its initial endpoint. -/
noncomputable section
namespace Entropic.Propagation
open Lorentzian.Symbol MeasureTheory Filter Topology
open ReggeGraviton (V4 comp ec symIdx)

/-- The integer edge map used in the actual lattice table, on the rows
that carry metric data. The body rows are separate Schur variables. -/
theorem edge_map (v : V4) (hv : ReggeGraviton.weight v ≤ 3) (h : S) :
    ∑ c, (ec v c : ℝ) * ReggeGraviton.coords h.val c =
    ∑ i, ∑ j, (comp v i : ℝ) * (comp v j : ℝ) * h.val i j := by
  have h10 := h.property 1 0
  have h20 := h.property 2 0
  have h21 := h.property 2 1
  have h30 := h.property 3 0
  have h31 := h.property 3 1
  have h32 := h.property 3 2
  norm_num [Fin.sum_univ_succ,ec,hv,ReggeGraviton.coords,symIdx,h10,h20,h21,h30,h31,h32]
  ring

def length (ℓ : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  ∫ t in Set.Ioc (0:ℝ) 1, Real.sqrt (ℓ^2 + x * f t)

theorem length_variation {ℓ : ℝ} (hl : 0 < ℓ) (f : ℝ → ℝ) (hf : Continuous f)
    {M : ℝ} (hm : 0 < M) (b : ∀ t, |f t| ≤ M) :
    HasDerivAt (length ℓ f) ((∫ t in Set.Ioc (0:ℝ) 1, f t) / (2 * ℓ)) 0 := by
  let μ := volume.restrict (Set.Ioc (0:ℝ) 1)
  let F (x t : ℝ) := Real.sqrt (ℓ^2 + x * f t)
  let G (x t : ℝ) := f t / (2 * F x t)
  let U := {x : ℝ | |x| * M < ℓ^2 / 2}
  have hu : U ∈ 𝓝 0 := (isOpen_lt (by fun_prop : Continuous (fun x : ℝ => |x| * M))
    (continuous_const (y := ℓ^2 / 2))).mem_nhds (by simp; positivity)
  have lo (t : ℝ) (x : ℝ) (hx : x ∈ U) : ℓ^2 / 2 < ℓ^2 + x * f t := by
    have u : |x * f t| < ℓ^2 / 2 := by
      rw [abs_mul]; exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (b t) (abs_nonneg _)) hx
    linarith [(abs_lt.mp u).1]
  have c (x : ℝ) : Continuous (F x) := by unfold F; fun_prop
  have d := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := F) (F' := G) (bound := fun _ => M / ℓ) hu
    (Eventually.of_forall fun x => (c x).aestronglyMeasurable)
    (show Integrable (F 0) μ from (c 0).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
    (show Continuous (G 0) by simpa [G,F,Real.sqrt_sq hl.le] using hf.div_const (2*ℓ)).aestronglyMeasurable
  have bd : ∀ᵐ t ∂μ, ∀ x ∈ U, ‖G x t‖ ≤ M / ℓ := by
    refine Eventually.of_forall fun t x hx => ?_
    have r : ℓ / 2 ≤ F x t := by
      unfold F
      exact Real.le_sqrt_of_sq_le (by nlinarith [lo t x hx])
    have s : ℓ ≤ 2 * F x t := by linarith
    unfold G
    rw [Real.norm_eq_abs,abs_div,abs_of_pos (hl.trans_le s)]
    exact (div_le_div_of_nonneg_right (b t) (hl.trans_le s).le).trans
      (div_le_div_of_nonneg_left hm.le hl s)
  have diff : ∀ᵐ t ∂μ, ∀ x ∈ U, HasDerivAt (F · t) (G x t) x := by
    refine Eventually.of_forall fun t x hx => ?_
    have pos : 0 < ℓ^2 + x * f t := lt_trans (by positivity) (lo t x hx)
    simpa [F,G] using (((hasDerivAt_id' x).mul_const (f t)).const_add (ℓ^2)).sqrt pos.ne'
  have e := (d bd (integrable_const _) diff).2
  simpa [length,G,F,μ,Real.sqrt_sq hl.le,integral_div] using! e

def wave (r t : ℝ) := Complex.exp (r * Complex.I * t)
def response (a : ℂ) (ℓ r : ℝ) :=
  a / (2 * ℓ) * Complex.exp ((r / 2 : ℝ) * Complex.I) * Real.sinc (r / 2)

theorem plane_average (r : ℝ) :
    ∫ t in Set.Ioc (0:ℝ) 1, wave r t =
      Complex.exp ((r / 2 : ℝ) * Complex.I) * Real.sinc (r / 2) := by
  rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  by_cases h : r = 0
  · simp [h,wave]
  have hr : (r : ℂ) ≠ 0 := by exact_mod_cast h
  unfold wave
  rw [integral_exp_mul_complex (mul_ne_zero hr Complex.I_ne_zero),
    Real.sinc_of_ne_zero (by exact div_ne_zero h two_ne_zero)]
  simp only [Complex.ofReal_zero,Complex.ofReal_one,mul_one,mul_zero,Complex.exp_zero,
    Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_sin,Complex.sin]
  rw [← mul_div_assoc,← mul_div_assoc,← mul_assoc,mul_sub,← Complex.exp_add,← Complex.exp_add,
    show (r : ℂ) / 2 * Complex.I + (r : ℂ) / 2 * Complex.I = r * Complex.I by ring,
    show (r : ℂ) / 2 * Complex.I + -((r : ℂ) / 2) * Complex.I = 0 by ring,Complex.exp_zero]
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring


/-- Complex notation packages the two actual real derivatives of length,
one for each quadrature of the perturbation. -/
theorem edge_response (a : ℂ) {ℓ : ℝ} (hl : 0 < ℓ) (r : ℝ) :
    HasDerivAt (length ℓ (fun t => (a * wave r t).re)) (response a ℓ r).re 0 ∧
    HasDerivAt (length ℓ (fun t => (a * wave r t).im)) (response a ℓ r).im 0 := by
  have c : Continuous (fun t => a * wave r t) := by unfold wave; fun_prop
  have i : IntegrableOn (fun t => a * wave r t) (Set.Ioc (0:ℝ) 1) :=
    c.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have b (t : ℝ) : ‖a * wave r t‖ ≤ ‖a‖ + 1 := by
    simp [wave,Complex.norm_exp]
  have e : response a ℓ r = (∫ t in Set.Ioc (0:ℝ) 1, a * wave r t) / ↑(2 * ℓ : ℝ) := by
    rw [integral_const_mul,plane_average,response]; push_cast; ring
  rw [e,div_eq_mul_inv,← Complex.ofReal_inv,Complex.mul_re,Complex.mul_im]
  simp only [Complex.ofReal_im,Complex.ofReal_re,mul_zero,zero_add,sub_zero,← div_eq_mul_inv]
  have rr : (∫ t in Set.Ioc (0:ℝ) 1, a * wave r t).re =
      ∫ t in Set.Ioc (0:ℝ) 1, (a * wave r t).re := (integral_re i).symm
  have ii : (∫ t in Set.Ioc (0:ℝ) 1, a * wave r t).im =
      ∫ t in Set.Ioc (0:ℝ) 1, (a * wave r t).im := (integral_im i).symm
  rw [rr,ii]
  exact ⟨length_variation hl _ (Complex.continuous_re.comp c) (by positivity : 0 < ‖a‖+1)
      (fun t => (Complex.abs_re_le_norm _).trans (b t)),
    length_variation hl _ (Complex.continuous_im.comp c) (by positivity : 0 < ‖a‖+1)
      (fun t => (Complex.abs_im_le_norm _).trans (b t))⟩

theorem midpoint_limit (a : ℂ) (ℓ r : ℝ) :
    Tendsto (fun ε : ℝ => response a ℓ (ε*r) -
      a / (2 * ℓ) * Complex.exp (((ε*r) / 2 : ℝ) * Complex.I)) (𝓝 0) (𝓝 0) := by
  have c : Continuous (fun ε : ℝ => response a ℓ (ε*r) -
      a / (2 * ℓ) * Complex.exp (((ε*r) / 2 : ℝ) * Complex.I)) := by
    unfold response; have := Real.continuous_sinc; fun_prop
  simpa [response] using c.tendsto 0

end Entropic.Propagation
