import Entropic.SlabDetector

/-! A two-interval experiment without any measurement at the midpoint. -/
noncomputable section
namespace Entropic.SlabWitness
open SlabBounds SlabFlight SlabChoice SlabLoss SlabDetector FiniteModel Real
variable {a b η : ℝ}

theorem first (h : Box a b) (g : ℕ → ℂ) :
    (run (flyU a b) (flyV a b) g source 1).z = ((1-2*change a b 1 : ℝ) : ℂ) := by
  obtain ⟨hn,hv⟩ := flight h 1
  have he : ‖flyU a b‖^2 - ‖flyV a b‖^2 = 1 - 2*change a b 1 := by
    unfold flyU flyV
    linarith
  simp [run,source,step,he]

theorem coherent_second (h : Box a b) :
    prob₀ (run (flyU a b) (flyV a b) (fun _ => 1) source 2) < 0.84 := by
  rw [(remembers h 2).1]
  have hw := (swing_box h).1
  have hp := transition h
  have hsq : sin (angle a b)^2 < 0.19 := by
    rw [change,one_mul] at hp
    nlinarith [hp.2,sq_nonneg (sin (angle a b))]
  have hc : 0.81 < cos (angle a b)^2 := by linarith [sin_sq_add_cos_sq (angle a b)]
  have he : change a b (↑(2:ℕ)) = 4*change a b 1*cos (angle a b)^2 := by
    simp only [change,Nat.cast_ofNat,one_mul,sin_two_mul]
    ring
  rw [he]
  nlinarith [hp.1]

theorem recorded_second (h : Box a b) (g : ℕ → ℂ) (hg : ‖g 0‖ ≤ 1/250) :
    0.86 < prob₀ (run (flyU a b) (flyV a b) g source 2) := by
  let s := run (flyU a b) (flyV a b) g source 1
  have he : s.z = ((1-2*change a b 1 : ℝ) : ℂ) := first h g
  obtain ⟨hn,hv⟩ := flight h 1
  have hk : ‖flyU a b‖^2 - ‖flyV a b‖^2 = 1 - 2*change a b 1 := by
    unfold flyU flyV
    linarith
  have hc : ‖s.c‖ ≤ 1/250 := by
    have hc := coherence source (fly_bounds h).1 hg
    simpa only [s,run,source,norm_one,norm_zero,add_zero,mul_one] using hc
  let t := flyU a b * star (flyV a b)*s.c + flyV a b * star (flyU a b)*star s.c
  have ht : ‖t‖ ≤ 1/250 := by
    unfold t
    apply (norm_add_le _ _).trans
    simp only [norm_mul,norm_star]
    linarith [mul_le_mul_of_nonneg_right (cross (fly_bounds h).1) (norm_nonneg s.c)]
  have ht' := (abs_le.mp ((Complex.abs_re_le_norm t).trans ht)).1
  have hw : 0.86 < 1 - 2*change a b 1 := by linarith [(transition h).2]
  change 0.86 < prob₀ (step (flyU a b) (flyV a b) (g 1) s)
  have hw' : (step (flyU a b) (flyV a b) (g 1) s).z =
      (((1-2*change a b 1)^2 : ℝ) : ℂ) + t := by
    simp only [step,hk,he,Complex.ofReal_pow,add_assoc,t]
    rw [sq]
  rw [prob₀,hw',Complex.add_re,Complex.ofReal_re]
  nlinarith

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- Disjoint predictions using only the first renewal's visibility bound. -/
theorem separates (h : ClosureStationary η) (hb : Box a b)
    (R : ℕ → Active η E F) :
    let detect := fun g => prob₀ (run (flyU a b) (flyV a b) g source 2)
    detect (fun _ => 1) + 0.02 < detect (fun n => mark (R n)) := by
  have ht := recorded_second hb (fun n => mark (R n)) (visibility h (R 0)).le
  dsimp only
  linarith [coherent_second hb]

end Entropic.SlabWitness
