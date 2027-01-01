import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! N.13, after the stated congruence. A separated propagating shape
mode on the full log-volume line and a hypothetical terminating cut. -/
noncomputable section
namespace Entropic.VolumeCut
open Complex
open scoped Real

def freq (l : ℝ) := Real.sqrt (24*l-81/2)
theorem dispersion {l : ℝ} (h : 27/16 < l) :
    0 < freq l ∧ freq l ^ 2 = 24*l-81/2 := by
  have hp : 0 < 24*l-81/2 := by linarith
  exact ⟨Real.sqrt_pos.mpr hp,Real.sq_sqrt hp.le⟩

theorem example_mode : freq (5/2) = Real.sqrt (39/2) := by
  unfold freq
  norm_num

def wave (w : ℝ) (x : ℝ) := exp ((x:ℂ)*(w*I))

theorem unit_wave (w x : ℝ) : ‖wave w x‖ = 1 := by
  simp [wave,norm_exp]

theorem first (w x : ℝ) :
    HasDerivAt (wave w) (wave w x * (w*I)) x := by
  unfold wave
  simpa using! ((Complex.ofRealCLM.hasDerivAt (x := x)).mul_const
    ((w:ℂ)*I)).cexp

theorem bulk {l : ℝ} (h : 27/16 < l) (x : ℝ) :
    deriv (deriv (wave (freq l))) x + ((24:ℂ)*l-81/2)*wave (freq l) x = 0 := by
  have e : deriv (wave (freq l)) = fun t => wave (freq l) t * (freq l * I) :=
    funext fun t => (first _ t).deriv
  rw [e,((first _ x).mul_const ((freq l:ℂ)*I)).deriv]
  have hh : (freq l:ℂ)^2 = 24*l-81/2 := by
    have e := congrArg (fun t : ℝ => (t:ℂ)) (dispersion h).2
    simpa using e
  rw [← hh]
  linear_combination (wave (freq l) x * (freq l:ℂ)^2) * Complex.I_sq

/-- At a cut, normalized boundary data are χ = a+b and
χ'/ω = i(b-a). The real line condition is Aχ+Bχ'/ω = 0. -/
def boundary (A B : ℝ) (a b : ℂ) :=
  (A:ℂ)*(a+b)+B*I*(b-a) = 0

def R (A B : ℝ) : ℂ := -((A:ℂ)-B*I)/(A+B*I)

theorem solve {A B : ℝ} (h : (A:ℂ)+B*I ≠ 0) (a b : ℂ) :
    boundary A B a b ↔ b = R A B * a := by
  rw [boundary,R,div_mul_eq_mul_div,eq_div_iff h]
  constructor <;> intro he <;> linear_combination he

theorem elastic {A B : ℝ} (h : (A:ℂ)+B*I ≠ 0) : ‖R A B‖ = 1 := by
  have e : (A:ℂ)-B*I = star ((A:ℂ)+B*I) := by simp [sub_eq_add_neg]
  rw [R,norm_div,norm_neg,e,norm_star,div_self (norm_ne_zero_iff.mpr h)]

theorem choices : R 1 0 = -1 ∧ R 0 1 = 1 := by
  simp [R]

/-- There is no restriction on the elastic phase from this boundary
form alone. Choose a normal to the half-angle direction. -/
theorem all_phases (z : ℂ) (hz : ‖z‖ = 1) :
    ∃ A B : ℝ, (A:ℂ)+B*I ≠ 0 ∧ R A B = z := by
  by_cases he : z = 1
  · exact ⟨0,1,by simp,choices.2.trans he.symm⟩
  let c := 1 - star z
  have hc : (c.re:ℂ)+c.im*I = c := Complex.re_add_im _
  have hn : c ≠ 0 := by
    intro h
    have hs : star z = 1 := (sub_eq_zero.mp h).symm
    exact he (by simpa using congrArg star hs)
  have hm : z*star z = 1 := by rw [star_def,mul_conj,← Complex.sq_norm,hz]; norm_num
  refine ⟨c.re,c.im,hc.symm ▸ hn,?_⟩
  have hd : (c.re:ℂ)-c.im*I = star c := by
    calc
      _ = star ((c.re:ℂ)+c.im*I) := by
        rw [star_add,star_mul,Complex.star_def,
          conj_ofReal,conj_ofReal,conj_I]
        ring
      _ = star c := congrArg star hc
  rw [R,hc,hd,div_eq_iff hn]
  simp only [c,star_sub,star_one,star_star]
  linear_combination hm

/-- With χ = e^{-iωx}+r e^{iωx}, translating the cut by d changes
the reflected amplitude by a round-trip phase. -/
def response (r : ℂ) (w d : ℝ) := r * wave (-2*w) d

theorem move {w : ℝ} (hw : 0 < w) (r : ℂ) (d : ℝ) :
    response r w (d+π/(2*w)) = -response r w d ∧
    response r w (d+π/w) = response r w d := by
  have h : (w:ℂ) ≠ 0 := by exact_mod_cast hw.ne'
  have e : wave (-2*w) (π/(2*w)) = -1 := by
    unfold wave
    push_cast
    rw [show (π:ℂ)/(2*w)*(-2*w*I) = -(π*I) by field_simp]
    rw [Complex.exp_neg,Complex.exp_pi_mul_I]
    norm_num
  have add (x y : ℝ) : wave (-2*w) (x+y) = wave (-2*w) x*wave (-2*w) y := by
    rw [wave,ofReal_add,add_mul,Complex.exp_add]; rfl
  have eq : π/w = π/(2*w)+π/(2*w) := by field_simp; ring
  rw [response,response,response,eq,add,add,add,e]
  simp

theorem local_cut {A B : ℝ} (h : (A:ℂ)+B*I ≠ 0) (w d : ℝ) (r : ℂ) :
    boundary A B (wave (-w) d) (r*wave w d) ↔ r = response (R A B) w d := by
  have e : wave (-2*w) d * wave w d = wave (-w) d := by
    unfold wave
    rw [← Complex.exp_add]
    push_cast
    congr 1
    ring
  rw [solve h,response,← e,← mul_assoc, mul_left_inj' (by
    rw [wave]; exact Complex.exp_ne_zero _)]

open Filter Topology in
theorem no_limit {w : ℝ} (hw : 0 < w) {r : ℂ} (hr : ‖r‖ = 1) (z : ℂ) :
    ¬ Tendsto (response r w) atBot (𝓝 z) := by
  intro ht
  have hs : Tendsto (fun d : ℝ => d+π/(2*w)) atBot atBot := by
    apply tendsto_atBot.2
    intro k
    exact (eventually_le_atBot (k-π/(2*w))).mono fun x hx => by linarith
  have hu := ht.comp hs
  have he : (response r w) ∘ (fun d : ℝ => d+π/(2*w)) =
      fun d => -response r w d := funext fun d => (move hw r d).1
  rw [he] at hu
  have hz := tendsto_nhds_unique hu ht.neg
  have hz₀ : z = 0 := by linear_combination (norm := ring) (1/2:ℂ)*hz
  have hm : Tendsto (fun _ : ℝ => (1:ℝ)) atBot (𝓝 ‖z‖) := by
    simpa [response,norm_mul,unit_wave,hr] using ht.norm
  have ha := tendsto_nhds_unique hm tendsto_const_nhds
  simp [hz₀] at ha

end Entropic.VolumeCut
