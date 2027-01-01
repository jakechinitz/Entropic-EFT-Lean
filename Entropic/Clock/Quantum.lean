import Entropic.Clock.Reflection
import Entropic.Clock.Gap
import Entropic.Propagation.Time

/-! Spectral continuation in units of two slabs. E = -log(r²) is fixed
by the transfer. No uniqueness claim for interpolation of discrete data. -/
noncomputable section
namespace Entropic.Clock.Slab
open Propagation
variable {K : Kernel}
abbrev Pair := ℂ × ℂ
def propagateC (K : Kernel) (z : ℂ) (v : Pair) : Pair :=
  (v.1,evolution (gap K) z * v.2)
def insertC (K : Kernel) (v : Pair) : Pair :=
  (variance K*v.2, v.1 + asym K*v.2)
def stateC (K : Kernel) : List ℂ → Pair
  | [] => (0,1)
  | z::zs => insertC K (propagateC K z (stateC K zs))
def squaredNorm (K : Kernel) (v : Pair) := ‖v.1‖^2 + variance K*‖v.2‖^2
def realTime (K : Kernel) (t : ℝ) := propagateC K (Complex.I*t)
def quantum (K : Kernel) (ts : List ℝ) :=
  (stateC K (ts.map fun t => Complex.I*t)).1

theorem unitary (K : Kernel) (t : ℝ) (v : Pair) :
    squaredNorm K (realTime K t v) = squaredNorm K v := by
  simp [squaredNorm,realTime,propagateC,unitary_time]

theorem group (K : Kernel) (s t : ℝ) (v : Pair) :
    realTime K (s+t) v = realTime K s (realTime K t v) := by
  simp [realTime,propagateC,mul_add,evolution_add,mul_assoc]

theorem norm_faithful (h : Indefinite K) (v : Pair) : squaredNorm K v = 0 ↔ v = 0 := by
  have p := variance_pos h
  constructor
  · intro e
    obtain ⟨a,b⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (mul_nonneg p.le (sq_nonneg _))).mp e
    exact Prod.ext (norm_eq_zero.mp (sq_eq_zero_iff.mp a))
      (norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp b).resolve_left p.ne')))
  rintro rfl; simp [squaredNorm]

theorem phase_steps (h : Indefinite K) (n : ℕ) :
    evolution (gap K) (n:ℂ) = ((ratio K ^ (2*n) : ℝ) : ℂ) := by
  have e : Real.exp (-gap K * n) = ratio K ^ (2*n) := by
    rw [gap,neg_neg,mul_comm,Real.exp_nat_mul,Real.exp_log (attenuation h).1,pow_mul]
  rw [← e,evolution]; push_cast; rfl

theorem analytic_samples (h : Indefinite K) (ns : List ℕ) :
    stateC K (ns.map fun n : ℕ => (n:ℂ)) =
      (((coordinates K (ns.map (2*·))).1 : ℂ), ((coordinates K (ns.map (2*·))).2 : ℂ)) := by
  induction ns with
  | nil => simp [stateC,coordinates]
  | cons n ns ih =>
    simp only [List.map_cons,stateC,ih,propagateC,insertC,phase_steps h,coordinates,
      Complex.ofReal_mul,Complex.ofReal_add]

theorem reconstruct (h : Indefinite K) (ns : List ℕ) :
    (stateC K (ns.map fun n : ℕ => (n:ℂ))).1 = (moment K (ns.map (2*·)) : ℂ) := by
  rw [analytic_samples h,all_moments h]

theorem wightman (K : Kernel) (t : ℝ) :
    quantum K [t] = (variance K:ℂ) * evolution (gap K) (Complex.I * t) := by
  simp [quantum,stateC,insertC,propagateC]

theorem generator (K : Kernel) (t : ℝ) :
    HasDerivAt (fun u => quantum K [u]) (-(gap K : ℂ) * Complex.I * quantum K [t]) t := by
  simp only [wightman]
  convert (time_generator (gap K) t).const_mul (variance K:ℂ) using 1
  ring

def Z (K : Kernel) := (2 * gap K * variance K)⁻¹
theorem mode_match (h : Indefinite K) (n : ℕ) :
    corr K (2*n) = cov (gap K) (Z K) n := by
  have p := (gap_positive h).ne'
  have q := (variance_pos h).ne'
  rw [paired_decay h,cov,abs_of_nonneg (Nat.cast_nonneg _),weight,Z]
  field_simp

end Entropic.Clock.Slab
