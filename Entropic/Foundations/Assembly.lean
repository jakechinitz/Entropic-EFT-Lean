import Entropic.Foundations.Hessian
import Entropic.ReggeGraviton.Identify
import Entropic.ReggeGraviton.Schur

/-! The actual symbol assembled with real derivatives in place of the
integer table. Keep the existing edge-incidence and midpoint conventions. -/
noncomputable section
namespace Entropic.Foundations.Kuhn
open ReggeGraviton Filter Topology

def geomA (c d : E) (q : Fin 4 → ℝ) :=
  ∑ x : Idx, (localH x.2.1 x.2.2 : ℂ) * ec (typ x.1 x.2.1) c *
    ec (typ x.1 x.2.2) d * phase q (dA x.1 x.2.1 x.2.2)

def geomB (c : E) (j : Fin 4) (q : Fin 4 → ℝ) :=
  ∑ x : Idx, (if typ x.1 x.2.2 = body j then
    (localH x.2.1 x.2.2 : ℂ) * ec (typ x.1 x.2.1) c else 0) * phase q (dB x.1 x.2.1 x.2.2)

def symbol (q : Fin 4 → ℝ) : Matrix E E ℂ := fun c d =>
  geomA c d q + 2 * ∑ j, geomB c j q * (starRingEnd ℂ) (geomB d j q)

theorem hz_real (e f : E) : (hz e f : ℂ) = 48 * localH e f := by
  exact_mod_cast (hessian_table e f).symm

theorem geomA_eq (c d : E) (q : Fin 4 → ℝ) : geomA c d q = KA c d q := by
  rw [KA,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have eq (a b : V4) (k : ℤ) : GA c d a b k = k * ec a c * ec b d := by
    unfold GA; split <;> simp_all
  simp only [cA,eq,Int.cast_mul,hz_real]
  ring

theorem geomB_eq (c : E) (j : Fin 4) (q : Fin 4 → ℝ) : geomB c j q = KB c j q := by
  rw [KB,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have eq (a b : V4) (k : ℤ) : GB c j a b k = if b = body j then k * ec a c else 0 := by
    unfold GB; split <;> simp_all
  simp only [cB,eq,apply_ite (Int.cast : ℤ → ℂ),Int.cast_mul,hz_real,Int.cast_zero]
  split <;> ring

theorem assembled : symbol = Kred := by
  funext q
  unfold symbol Kred
  simp only [geomA_eq,geomB_eq]
  rfl

theorem geometric_limit (k : Fin 4 → ℝ) (c d : E) :
    Tendsto (fun ε : ℝ => symbol (ε • k) c d / (ε:ℂ)^2) (𝓝[≠] 0) (𝓝 (KEH k c d : ℂ)) := by
  rw [assembled]; exact symbol_limit k c d

end Entropic.Foundations.Kuhn
