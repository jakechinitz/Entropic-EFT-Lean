import Entropic.Foundations.Exchange

/-! Insert the difference-clock samples into the original lattice axes.
Both tensor indices and the momentum are pulled back. Orthogonality is
used only on the limiting Fierz-Pauli form. -/
noncomputable section
namespace Entropic.Foundations.Exchange
open Lorentzian.Symbol ReggeGraviton Propagation Filter Topology

def r := Real.sqrt 2 / 2
theorem rr : r^2 = 1/2 := by norm_num [r,div_pow]
def back (v : V) : V := ![r*(v 0+v 1),r*(v 1-v 0),v 2,v 3]

theorem aligned (q : V) : back (adapted q) = q := by
  funext i
  fin_cases i <;> norm_num [back,adapted,r] <;> field_simp <;> ring

theorem orthogonal (a b : V) :
    ∑ i, back a i * back b i = ∑ i, a i * b i := by
  norm_num [back,Fin.sum_univ_four]
  linear_combination 2*(a 0*b 0 + a 1*b 1)*rr

theorem norm (a : V) : ∑ i, (back a i)^2 = ∑ i, (a i)^2 := by
  simp only [sq]; exact orthogonal a a

def pull (h : S) : S :=
  ⟨fun i j => back (fun l => back (h.val l) j) i, by
    intro i j
    have s := h.property
    change ∀ i j, h.val i j = h.val j i at s
    fin_cases i <;> fin_cases j <;> norm_num [back]
    all_goals simp only [s 1 0,s 2 0,s 2 1,s 3 0,s 3 1,s 3 2,true_or]
    all_goals left; ring
    ⟩

theorem trace_eq (h : S) : ∑ i, (pull h).val i i = ∑ i, h.val i i := by
  norm_num [pull,back,Fin.sum_univ_four]
  linear_combination 2*(h.val 0 0 + h.val 1 1)*rr

theorem frobenius (h : S) :
    ∑ i, ∑ j, (pull h).val i j ^ 2 = ∑ i, ∑ j, h.val i j ^ 2 := by
  rw [Finset.sum_comm]
  simp only [pull,norm]
  rw [Finset.sum_comm]
  simp only [norm]

def contract (k : V) (h : S) : V := fun l => ∑ i, k i * h.val i l

theorem contracted (k : V) (h : S) : contract (back k) (pull h) = back (contract k h) := by
  funext j
  unfold contract
  simp only [pull,orthogonal]
  fin_cases j <;> norm_num [back,Fin.sum_univ_four] <;> ring

theorem double (k : V) (h : S) :
    ∑ i, ∑ j, k i * h.val i j * k j = ∑ j, contract k h j * k j := by
  rw [Finset.sum_comm]
  simp only [contract,Finset.sum_mul]

theorem covariant (k : V) (h : S) : FP (back k) (pull h).val = FP k h.val := by
  unfold FP
  rw [norm,frobenius,trace_eq,double,double]
  change -(1/4) * _ * _ + (1/2) * (∑ l, (contract (back k) (pull h) l)^2) -
    _ * _ * _ + _ * _ * _ = _
  rw [contracted,norm,orthogonal]
  rfl

def sampled (ε : ℝ) (p : V) (h g : S) :=
  wick fun s => lineAction ε (back (momentum s p)) (pull (field s (h-g))) -
    lineAction ε (back (momentum s p)) (pull (field s (h+g)))

theorem sample (p : V) (h g : S) :
    Tendsto (fun ε => sampled ε p h g) (𝓝[≠] 0)
      (𝓝 (Propagation.inner sign (metricEinstein p h).val g.val)) := by
  have z (s : ℝ) (x : S) := line_action_limit regular_limit
    (back (momentum s p)) (pull (field s x))
  simp only [covariant] at z
  have t (s : ℝ) := (z s (h-g)).sub (z s (h+g))
  rw [pairing,← wick_B]
  have b (s : ℝ) : B (wt s) p h.val g.val =
      FP (momentum s p) (field s (h-g)).val - FP (momentum s p) (field s (h+g)).val := by
    rw [← B_polar,← rescale_B,← rescale_B,B_one,B_one]; ring
  simp only [b]
  exact ((((tendsto_const_nhds.mul (t 0)).sub (tendsto_const_nhds.mul (t 1))).add
    (tendsto_const_nhds.mul (t 2))).sub (t 3)).div_const 36

theorem difference_equation (p : V) (h : S) :
    (∀ g, Tendsto (fun ε => sampled ε p h g) (𝓝[≠] 0) (𝓝 0)) ↔
      metricEinstein p h = 0 := by
  rw [← separates]
  constructor
  · exact fun e g => tendsto_nhds_unique (sample p h g) (e g)
  · intro e g; simpa only [e g] using sample p h g

end Entropic.Foundations.Exchange
