import Entropic.Propagation.Edge

/-! Exact line averages on the ten retained edge types. After Schur reduction
the four weight-three rows are independent eliminated variables. The
weight-four row has zero Hessian. The retained edges are the four unit edges
and six pair diagonals. The midpoint phases are already in Kred. -/
noncomputable section
namespace Entropic.Propagation
open Lorentzian.Symbol Filter Topology

def diagLine (k : V) (h : S) (i : I) := h.val i i * Real.sinc (k i / 2)
def pairAmp (h : S) (i j : I) := h.val i i + 2 * h.val i j + h.val j j

def line (k : V) (h : S) : S :=
  ⟨fun i j => if i = j then diagLine k h i else
    (pairAmp h i j * Real.sinc ((k i + k j) / 2) - diagLine k h i - diagLine k h j) / 2, by
    intro i j
    by_cases e : i = j
    · rw [e]
    simp only [e,Ne.symm e,ite_false,pairAmp]
    rw [h.property i j,add_comm (k i) (k j)]
    ring⟩

theorem unit_line (k : V) (h : S) (i : I) :
    (line k h).val i i = h.val i i * Real.sinc (k i / 2) := by simp [line,diagLine]

theorem pair_line (k : V) (h : S) {i j : I} (ne : i ≠ j) :
    pairAmp (line k h) i j = pairAmp h i j * Real.sinc ((k i + k j) / 2) := by
  simp [line,pairAmp,ne]; ring

theorem line_zero (h : S) : line 0 h = h := by
  apply Subtype.ext
  funext i j
  by_cases e : i = j
  · simp [line,diagLine,e]
  simp [line,diagLine,e,pairAmp]; ring

theorem line_limit (k : V) (h : S) (i j : I) :
    Tendsto (fun ε : ℝ => (line (ε • k) h).val i j) (𝓝[≠] 0) (𝓝 (h.val i j)) := by
  have c : Continuous (fun ε : ℝ => (line (ε • k) h).val i j) := by
    have := Real.continuous_sinc
    by_cases e : i = j <;> simp only [line,e,ite_true,ite_false,diagLine,Pi.smul_apply,smul_eq_mul] <;> fun_prop
  simpa only [zero_smul,line_zero] using (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))

def lineAction (ε : ℝ) (k : V) (h : S) := action ε k (line (ε • k) h)

theorem line_action_limit (L : EntryLimit) (k : V) (h : S) :
    Tendsto (fun ε => lineAction ε k h) (𝓝[≠] 0) (𝓝 (ReggeGraviton.FP k h.val)) := by
  rw [← ReggeGraviton.KEH_quad k h.val h.property]
  unfold lineAction action
  refine tendsto_finsetSum _ fun c _ => tendsto_finsetSum _ fun d _ => ?_
  have t : Tendsto (fun ε : ℝ => (ReggeGraviton.Kred (ε • k) c d / (ε : ℂ)^2).re)
      (𝓝[≠] 0) (𝓝 (ReggeGraviton.KEH k c d)) := (Complex.continuous_re.tendsto _).comp (L k c d)
  have lim (a : Fin 10) := line_limit k h (ReggeGraviton.symIdx a).1 (ReggeGraviton.symIdx a).2
  exact ((lim c).mul t).mul (lim d)

def lineContinued (ε : ℝ) (p : V) (h g : S) :=
  wick fun s => lineAction ε (momentum s p) (field s (h-g)) -
    lineAction ε (momentum s p) (field s (h+g))

theorem line_continued_limit (L : EntryLimit) (p : V) (h g : S) :
    Tendsto (fun ε => lineContinued ε p h g) (𝓝[≠] 0)
      (𝓝 (inner sign (metricEinstein p h).val g.val)) := by
  have z (s : ℝ) (x : S) := line_action_limit L (momentum s p) (field s x)
  have t (s : ℝ) := (z s (h-g)).sub (z s (h+g))
  rw [pairing,← wick_B]
  have b (s : ℝ) : B (wt s) p h.val g.val =
      ReggeGraviton.FP (momentum s p) (field s (h-g)).val -
      ReggeGraviton.FP (momentum s p) (field s (h+g)).val := by
    rw [← B_polar,← rescale_B,← rescale_B,B_one,B_one]; ring
  simp only [b]
  exact ((((tendsto_const_nhds.mul (t 0)).sub (tendsto_const_nhds.mul (t 1))).add
    (tendsto_const_nhds.mul (t 2))).sub (t 3)).div_const 36

end Entropic.Propagation
