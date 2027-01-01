import Entropic.Foundations.Helicity

noncomputable section
namespace Entropic.Foundations.Bose
open Propagation
variable {ι : Type}

theorem strong_continuity (ω : ι → ℝ) (ψ : Space ι) :
    Continuous (fun t : ℝ => unitary ω t ψ) := by
  classical
  have base (φ : Core ι) : Continuous (fun t : ℝ => unitary ω t (embed φ)) := by
    induction φ using Finsupp.induction_linear with
    | zero => simp; exact continuous_const
    | add a b ha hb => simpa only [map_add] using! ha.add hb
    | single n c =>
      have s : Finsupp.single n c = c • ket n := by simp [ket]
      simp only [s,map_smul,unitary_ket]
      have e : Continuous (fun t : ℝ => phase ω t n) := by unfold phase evolution; fun_prop
      exact (continuous_const (y := c)).smul (e.smul (continuous_const (y := embed (ket n))))
  rw [continuous_iff_continuousAt]
  intro t
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨φ,hφ⟩ := complete_domain.exists_dist_lt ψ (by positivity : 0 < ε/3)
  obtain ⟨δ,hδ,k⟩ := Metric.continuousAt_iff.mp ((base φ).continuousAt (x := t))
    (ε/3) (by positivity)
  refine ⟨δ,hδ,fun s hs => ?_⟩
  have a := (unitary ω s).isometry.dist_eq ψ (embed φ)
  have b := (unitary ω t).isometry.dist_eq ψ (embed φ)
  have u := dist_triangle (unitary ω s ψ) (unitary ω s (embed φ)) (unitary ω t ψ)
  have v := dist_triangle (unitary ω s (embed φ)) (unitary ω t (embed φ)) (unitary ω t ψ)
  rw [dist_comm (unitary ω t (embed φ)) (unitary ω t ψ)] at v
  have w : dist (unitary ω s (embed φ)) (unitary ω t (embed φ)) < ε/3 := k hs
  change dist (unitary ω s ψ) (unitary ω t ψ) < ε
  linarith

theorem derivative_on_core [DecidableEq ι] (ω : ι → ℝ) (ψ : Core ι) :
    HasDerivAt (fun t : ℝ => unitary ω t (embed ψ))
      ((-Complex.I) • embed (ham ω ψ)) 0 := by
  induction ψ using Finsupp.induction_linear with
  | zero =>
    simp only [map_zero,smul_zero]
    exact hasDerivAt_const _ _
  | add a b ha hb => simpa only [map_add,smul_add] using! ha.add hb
  | single n c =>
    have s : Finsupp.single n c = c • ket n := by simp [ket]
    simp only [s,map_smul,unitary_ket,ham_ket]
    have d : HasDerivAt (fun t : ℝ => phase ω t n) (-(energy ω n:ℂ) * Complex.I) 0 := by
      simpa [phase,evolution] using time_generator (energy ω n) 0
    have e := (d.smul_const (embed (ket n))).const_smul c
    convert e using 1
    all_goals simp only [smul_smul]; congr 1; ring

end Entropic.Foundations.Bose
