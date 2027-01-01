import Entropic.Propagation.Time
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! Uniqueness at fixed spatial momentum. Agreement on positive Euclidean
times suffices in the analytic right half-plane with continuous boundary values. -/
noncomputable section
namespace Entropic.Propagation
open Filter Topology

def right : Set ℂ := {z | 0 < z.re}
def closedRight : Set ℂ := {z | 0 ≤ z.re}

theorem continuation_unique (E Z : ℝ) (F : ℂ → ℂ)
    (ha : AnalyticOnNhd ℂ F right) (hc : ContinuousOn F closedRight)
    (he : ∀ t : ℝ, 0 < t → F t = cov E Z t) (s : ℝ) :
    F (Complex.I * s) = weight E Z * evolution E (Complex.I * s) := by
  let g : ℂ → ℂ := fun z => weight E Z * evolution E z
  have ag : AnalyticOnNhd ℂ g Set.univ := by
    intro z _
    exact analyticAt_const.mul ((analyticAt_const.mul analyticAt_id).cexp)
  have co : Convex ℝ right := by
    intro x hx y hy a b h₁ h₂ h₃
    change 0 < x.re at hx
    change 0 < y.re at hy
    change 0 < (a • x + b • y).re
    simp [Complex.real_smul]
    rcases h₁.eq_or_lt with rfl|h
    · simpa [show b = 1 by linarith] using hy
    exact add_pos_of_pos_of_nonneg (mul_pos h hx) (mul_nonneg h₂ hy.le)
  have freq : ∃ᶠ z in 𝓝[≠] (1 : ℂ), F z = g z := by
    intro no
    have lim : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] 1) (𝓝[≠] 1) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · simpa using (Complex.continuous_ofReal.tendsto (1:ℝ)).mono_left
          (nhdsWithin_le_nhds (s := Set.Ioi 1))
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact fun h => (ne_of_gt (show 1 < t from ht)) (by change (t : ℂ) = 1 at h; exact_mod_cast h)
    have ev : ∀ᶠ t : ℝ in 𝓝[>] 1, 1 < t := self_mem_nhdsWithin
    obtain ⟨t,h,hne⟩ := (ev.and (lim.eventually no)).exists
    have ht : 0 < t := lt_trans zero_lt_one h
    exact hne ((he t ht).trans (cov_transfer E Z ht.le))
  have eq := ha.eqOn_of_preconnected_of_frequently_eq (ag.mono (Set.subset_univ right))
    co.isPreconnected (show (1 : ℂ) ∈ right by simp [right]) freq
  let z := Complex.I * (s : ℂ)
  have zr : z.re = 0 := by simp [z]
  have cl : z ∈ closure right := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    refine ⟨z + ↑(ε/2 : ℝ),?_,?_⟩
    · simp [right,zr,hε]
    · rw [dist_self_add_right,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
      linarith
  have sub : closure right ⊆ closedRight :=
    closure_minimal (fun z h => show 0 ≤ z.re from le_of_lt (show 0 < z.re from h)) (isClosed_le continuous_const Complex.continuous_re)
  have : NeBot (𝓝[right] z) := mem_closure_iff_nhdsWithin_neBot.mp cl
  have tf : Tendsto F (𝓝[right] z) (𝓝 (F z)) :=
    (hc z (sub cl)).mono (Set.Subset.trans subset_closure sub)
  have tg : Tendsto g (𝓝[right] z) (𝓝 (g z)) :=
    (ag z (Set.mem_univ _)).continuousAt.continuousWithinAt
  have fg : F =ᶠ[𝓝[right] z] g := by
    filter_upwards [self_mem_nhdsWithin] with w hw using eq hw
  exact tendsto_nhds_unique (tf.congr' fg) tg

end Entropic.Propagation
