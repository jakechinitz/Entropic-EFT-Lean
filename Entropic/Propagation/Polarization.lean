import Entropic.Propagation.Equation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Global temporal gauge on the nonzero null cone. -/
noncomputable section
namespace Entropic.Propagation
open Lorentzian.Symbol LinearMap

def temporal (h : S) := ∀ j, h.val 0 j = 0
def TT (p : V) (h : S) := temporal h ∧ tr sign h.val = 0 ∧ ∀ j, D sign p h.val j = 0

theorem null_time {p : V} (hp : p ≠ 0) (e : dot p p = 0) : p 0 ≠ 0 := by
  intro z
  norm_num [dot,Fin.sum_univ_four,sign,z] at e
  apply hp
  funext i
  change p i = 0
  fin_cases i
  · exact z
  all_goals norm_num; nlinarith [sq_nonneg (p 1),sq_nonneg (p 2),sq_nonneg (p 3)]

theorem unique_temporal {p : V} (ht : p 0 ≠ 0) (h : S) :
    ∃! a : V, temporal (h + metricGauge p a) := by
  let b := -h.val 0 0 / (2 * p 0)
  let a : V := fun j => -(h.val 0 j + p j * b) / p 0
  have a0 : a 0 = b := by unfold a b; field_simp; ring
  have sol : temporal (h + metricGauge p a) := by
    intro j
    change h.val 0 j + (metricGauge p a).val 0 j = 0
    rw [metricGauge_apply,a0]
    change h.val 0 j + (p 0 * (-(h.val 0 j + p j * b) / p 0) + p j * b) = 0
    field_simp; ring
  refine ⟨a,sol,?_⟩
  intro c hc
  have diff (j : I) : p 0 * (c j - a j) + p j * (c 0 - a 0) = 0 := by
    have u := hc j
    have v := sol j
    simp only [Submodule.coe_add,Pi.add_apply,metricGauge_apply] at u v
    linear_combination u - v
  have eq : c 0 = a 0 := by
    apply sub_eq_zero.mp
    apply mul_left_cancel₀ ht
    linear_combination (diff 0) / 2
  funext j
  apply sub_eq_zero.mp
  apply mul_left_cancel₀ ht
  simpa [eq] using diff j

theorem TT_eigen {p : V} {h : S} (t : TT p h) :
    metricEinstein p h = dot p p • h := by
  apply Subtype.ext
  funext i j
  rw [symbol_entry]
  change _ = q sign p * h.val i j
  simp [t.2.1,dd,t.2.2]

theorem temporal_solution {p : V} (hp : p ≠ 0) (e : dot p p = 0) {h : S} (t : temporal h) :
    metricEinstein p h = 0 ↔ TT p h := by
  constructor
  · intro sol
    have m : rev h ∈ ker (einstein p) := sol
    rw [on_shell hp e,mem_ker] at m
    have eq (j : I) : D sign p h.val j - p j * tr sign h.val / 2 = 0 := by
      rw [← Drev,m]; rfl
    have d0 : D sign p h.val 0 = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [h.property i 0,t,mul_zero]
    have trace0 : tr sign h.val = 0 := by
      apply (mul_eq_zero.mp (show p 0 * tr sign h.val = 0 by linarith [eq 0])).resolve_left
      exact null_time hp e
    exact ⟨t,trace0,fun j => by simpa [trace0] using eq j⟩
  · intro tt; rw [TT_eigen tt,e,zero_smul]

theorem unique_TT {p : V} (hp : p ≠ 0) (e : dot p p = 0) {h : S}
    (sol : metricEinstein p h = 0) : ∃! a : V, TT p (h + metricGauge p a) := by
  obtain ⟨a,ha,uniq⟩ := unique_temporal (null_time hp e) h
  refine ⟨a,(temporal_solution hp e ha).mp ?_, fun b hb => uniq b hb.1⟩
  have z : metricEinstein p (metricGauge p a) = 0 := metric_gauge_le p ⟨a,rfl⟩
  rw [map_add,sol,z,add_zero]

theorem temporal_norm {h : S} (t : temporal h) :
    inner sign h.val h.val = normSq h := by
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases a : i = 0
  · simp [a,t _]
  by_cases b : j = 0
  · rw [b,h.property i 0,t]; ring
  simp [sign,a,b,pow_two]

theorem norm_positive {h : S} (hn : h ≠ 0) : 0 < normSq h := by
  exact lt_of_le_of_ne (Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => sq_nonneg (h.val i j)) (fun eq => hn (normSq_zero eq.symm))

end Entropic.Propagation
