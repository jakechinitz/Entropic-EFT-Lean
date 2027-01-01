/- Adapted from emad-ii/physics, b073039c750e2f1dab7c817eacd229f091495a7a.
Copyright (c) 2026 Emad Mostaque. MIT license in third_party/emad-physics/LICENSE. -/
import Entropic.Lorentzian.Geometry
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! C03-07, C06-11. Static areal-radius curvature is an input.
The vacuum equation forces the radial coefficient and constant lapse offset. -/
namespace Entropic.Lorentzian.Static
noncomputable section
open FieldTheory.Cartan FieldTheory.Cartan.Contractions

def lorentzMetric (i j : Idx) : ℝ := if i = j then lorentzSign i else 0

def Vacuum (H : ℝ) (R : Curvature) : Prop :=
  ∀ i j, curvatureRicci R i j = 3*H^2 * lorentzMetric i j
/-- Sectional curvatures of the 01, 0A, 1A and 23 planes, A = 2,3. -/
def radial (a b c d : ℝ) : Curvature := fun i j k l =>
  let K := if i = 0 ∨ j = 0 then (if i = 1 ∨ j = 1 then a else b)
           else if i = 1 ∨ j = 1 then c else d
  K * (lorentzMetric i k * lorentzMetric j l - lorentzMetric i l * lorentzMetric j k)

theorem trace_radial (a b c d : ℝ) (i j : Idx) :
    curvatureRicci (radial a b c d) i j =
      (if i = 0 then a + 2*b else if i = 1 then a + 2*c else b+c+d) *
        lorentzMetric i j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [curvatureRicci, radial, Fin.sum_univ_four, lorentzMetric, FieldTheory.Cartan.lorentzSign] <;> ring

/-- One free tidal component survives at fixed scale. -/
theorem radial_iff (H a b c d : ℝ) :
    Vacuum H (radial a b c d) ↔ a = d ∧ b = c ∧ 2*c+d = 3*H^2 := by
  constructor
  · intro h
    have x := h 0 0
    have y := h 1 1
    have z := h 2 2
    norm_num [trace_radial, lorentzMetric, FieldTheory.Cartan.lorentzSign] at x y z
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨rfl,rfl,e⟩ i j
    rw [trace_radial]
    congr 1
    split_ifs <;> linarith
/-- In areal radius, write the static metric as
−exp(2δ) f dt² + dr²/f + r² dΩ². The 01 curvature A is left free.
The argument u is f' and b is δ'. -/
def staticShape (A r f u b : ℝ) : Curvature :=
  radial A (-u/(2*r) - f*b/r) (-u/(2*r)) ((1-f)/r^2)

theorem static_iff {r f : ℝ} (hr : 0 < r) (hf : 0 < f) (A u b H : ℝ) :
    Vacuum H (staticShape A r f u b) ↔
      A = (1-f)/r^2 ∧ b = 0 ∧ 1-f-r*u = 3*H^2*r^2 := by
  rw [staticShape, radial_iff]
  apply and_congr_right
  intro _
  apply and_congr
  · rw [sub_eq_self, div_eq_zero_iff, mul_eq_zero]
    simp [hr.ne',hf.ne']
  · have id : 2*(-u/(2*r)) + (1-f)/r^2 = (1-f-r*u)/r^2 := by
      field_simp
      ring
    rw [id, div_eq_iff (pow_ne_zero 2 hr.ne')]

def profile (H M r : ℝ) := 1 - 2*M/r - H^2*r^2

private theorem integrate_static {H q : ℝ} {I : Set ℝ}
    (op : IsOpen I) (conn : IsPreconnected I)
    {f δ : ℝ → ℝ} (pos : ∀ r ∈ I, 0 < r)
    (df : DifferentiableOn ℝ f I) (dδ : DifferentiableOn ℝ δ I)
    (data : ∀ r ∈ I, deriv δ r = 0 ∧ 1-f r-r*deriv f r = 3*H^2*r^2 + q^2/r^2) :
    ∃ M c : ℝ, ∀ r ∈ I, f r = profile H M r + q^2/r^2 ∧ δ r = c := by
  let m (r : ℝ) := (r*(1-f r-H^2*r^2) + q^2/r)/2
  have d (r : ℝ) (hr : r ∈ I) : HasDerivAt m 0 r := by
    have h := (df.differentiableAt (op.mem_nhds hr)).hasDerivAt
    have g := (((hasDerivAt_id' r).mul (((hasDerivAt_const r (1:ℝ)).sub h).sub
      (((hasDerivAt_id' r).pow 2).const_mul (H^2)))).add
      ((hasDerivAt_const r (q^2)).div (hasDerivAt_id' r) (pos r hr).ne')).div_const 2
    convert g using 1
    dsimp
    rw [zero_mul, zero_sub (q^2*1), mul_one (q^2), neg_div]
    linarith [(data r hr).2]
  obtain ⟨M,e⟩ := op.exists_is_const_of_deriv_eq_zero conn
    (show DifferentiableOn ℝ m I from fun r hr => (d r hr).differentiableAt.differentiableWithinAt)
    (fun r hr => (d r hr).deriv)
  obtain ⟨c,b⟩ := op.exists_is_const_of_deriv_eq_zero conn dδ (fun r hr => (data r hr).1)
  refine ⟨M,c,fun r hr => ⟨?_,b r hr⟩⟩
  rw [← e r hr]
  unfold m profile
  have hrpos := pos r hr
  field_simp
  ring

/-- The curvature assumption in the vacuum equation is explicit.
Mass M is geometrical, GM_phys/c² in the conventions of BlackHole. -/
theorem kottler {H : ℝ} {I : Set ℝ} (op : IsOpen I) (conn : IsPreconnected I)
    {A f δ : ℝ → ℝ} (chart : ∀ r ∈ I, 0 < r ∧ 0 < f r)
    (df : DifferentiableOn ℝ f I) (dδ : DifferentiableOn ℝ δ I)
    (vac : ∀ r ∈ I, Vacuum H (staticShape (A r) r (f r) (deriv f r) (deriv δ r))) :
    ∃ M c : ℝ, ∀ r ∈ I, f r = profile H M r ∧ δ r = c := by
  have data (r : ℝ) (hr : r ∈ I) : deriv δ r = 0 ∧ 1-f r-r*deriv f r = 3*H^2*r^2 :=
    ((static_iff (chart r hr).1 (chart r hr).2 _ _ _ H).mp (vac r hr)).2
  simpa using integrate_static (H := H) (q := 0) op conn (fun r hr => (chart r hr).1)
    df dδ (by simpa using data)

/-- For a nonempty exterior both integration constants are unique. -/
theorem schwarzschild {I : Set ℝ} (op : IsOpen I) (conn : IsPreconnected I)
    (ne : I.Nonempty) {A f δ : ℝ → ℝ} (chart : ∀ r ∈ I, 0 < r ∧ 0 < f r)
    (df : DifferentiableOn ℝ f I) (dδ : DifferentiableOn ℝ δ I)
    (vac : ∀ r ∈ I, Vacuum 0 (staticShape (A r) r (f r) (deriv f r) (deriv δ r))) :
    ∃! p : ℝ × ℝ, ∀ r ∈ I, f r = 1 - 2*p.1/r ∧ δ r = p.2 := by
  obtain ⟨M,c,h⟩ := kottler op conn chart df dδ vac
  have e : ∀ r ∈ I, f r = 1 - 2*M/r ∧ δ r = c := by simpa [profile] using h
  refine ⟨(M,c),e,?_⟩
  rintro ⟨m,b⟩ hb
  obtain ⟨r,hr⟩ := ne
  have a : 1 - 2*m/r = 1 - 2*M/r := (hb r hr).1.symm.trans (e r hr).1
  have nz := (chart r hr).1.ne'
  field_simp at a
  exact Prod.ext (by dsimp; linarith) ((hb r hr).2.symm.trans (e r hr).2)

end
end Entropic.Lorentzian.Static
