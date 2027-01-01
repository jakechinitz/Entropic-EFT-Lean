import Entropic.Propagation.Rotation
import Mathlib.Algebra.BigOperators.Field

noncomputable section
namespace Entropic.Propagation
open Lorentzian.Symbol

theorem sign_sq (j : I) : sign j * sign j = 1 := by unfold sign; split <;> norm_num

theorem Drev (p : V) (h : S) (j : I) :
    div p (rev h) j = D sign p h.val j - p j * tr sign h.val / 2 := by
  change (∑ i, sign i * p i * (h.val i j - eta i j * tr sign h.val / 2)) = _
  simp only [mul_sub,Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_eq_single j]
  · unfold eta; rw [ite_eq_left rfl]; linear_combination p j * tr sign h.val / 2 * sign_sq j
  · intro i _ e; simp [eta,e]
  · simp

theorem dotrev (p : V) (h : S) :
    dot p (div p (rev h)) = dd sign p h.val - q sign p * tr sign h.val / 2 := by
  simp only [dot,Drev,mul_sub,Finset.sum_sub_distrib,dd,q,Finset.sum_mul,Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem symbol_entry (p : V) (h : S) (i j : I) :
    (metricEinstein p h).val i j =
    q sign p * h.val i j - p i * D sign p h.val j - p j * D sign p h.val i +
    p i * p j * tr sign h.val - eta i j * (q sign p * tr sign h.val - dd sign p h.val) := by
  change q sign p * (h.val i j - eta i j * tr sign h.val / 2) -
    (p i * div p (rev h) j + p j * div p (rev h) i - eta i j * dot p (div p (rev h))) = _
  rw [dotrev,Drev,Drev]; ring

theorem pairing (p : V) (h g : S) :
    inner sign (metricEinstein p h).val g.val = B sign p h.val g.val := by
  have x : (∑ i, ∑ j, sign i * sign j * (p i * D sign p h.val j) * g.val i j) =
      crossD sign p h.val g.val := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    change _ = _ * (∑ i, sign i * p i * g.val i j)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have y : (∑ i, ∑ j, sign i * sign j * (p j * D sign p h.val i) * g.val i j) =
      crossD sign p h.val g.val := by
    rw [← x,Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [g.property i j]; ring
  have z (a : ℝ) : (∑ i, ∑ j, sign i * sign j * (eta i j * a) * g.val i j) =
      a * tr sign g.val := by
    rw [tr,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp only [eta,ite_true,sign_sq]; ring
    · intro j _ e; simp [eta,Ne.symm e]
    · simp
  have t : (∑ i, ∑ j, sign i * sign j * (p i * p j * tr sign h.val) * g.val i j) =
      dd sign p g.val * tr sign h.val := by
    rw [Finset.sum_comm]
    simp only [dd,D,Finset.mul_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have m : (∑ i, ∑ j, sign i * sign j * (q sign p * h.val i j) * g.val i j) =
      q sign p * inner sign h.val g.val := by
    simp only [inner,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  unfold inner
  simp only [symbol_entry,
    mul_sub,mul_add,sub_mul,add_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  rw [x,y,t,m,z,z,B]; ring

def normSq (h : S) := ∑ i, ∑ j, h.val i j ^ 2

theorem normSq_zero {h : S} (e : normSq h = 0) : h = 0 := by
  apply Subtype.ext
  funext i j
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
    Finset.sum_nonneg (fun j _ => sq_nonneg (h.val i j)))).mp e i (Finset.mem_univ _)
  have hij := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
    sq_nonneg (h.val i j))).mp hi j (Finset.mem_univ _)
  exact sq_eq_zero_iff.mp hij

theorem separates (h : S) : (∀ g : S, inner sign h.val g.val = 0) ↔ h = 0 := by
  constructor
  · intro e
    let g : S := ⟨fun i j => sign i * sign j * h.val i j, by
      intro i j; dsimp only; rw [h.property i j,mul_comm (sign i)]⟩
    apply normSq_zero
    rw [← e g]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    change _ = _ * (sign i * sign j * h.val i j)
    calc
      _ = (sign i * sign i) * (sign j * sign j) * h.val i j ^ 2 := by rw [sign_sq,sign_sq,one_mul,one_mul]
      _ = _ := by ring
  · rintro rfl g; simp [inner]

end Entropic.Propagation
