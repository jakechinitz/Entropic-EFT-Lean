import Entropic.Foundations.Slicing
import Entropic.Foundations.Assembly
import Entropic.Foundations.Selection
import Entropic.Propagation

/-! The difference clock x₀−x₁. Axis exchange acts on every entry of
the actual reduced symbol at arbitrary lattice momentum. -/
noncomputable section
namespace Entropic.Foundations.Exchange
open ReggeGraviton Lorentzian.Symbol
set_option maxRecDepth 20000
set_option maxHeartbeats 1500000

def flip (v : V4) : V4 := (v.2.1,v.1,v.2.2.1,v.2.2.2)
def axis (i : Fin 4) : Fin 4 := ![1,0,2,3] i
def component (i : Fin 10) : Fin 10 := ![4,1,5,6,0,2,3,7,8,9] i
def cell (p : Fin 24) : Fin 24 := ![6,7,8,9,10,11,0,1,2,3,4,5,14,15,12,13,17,16,20,21,18,19,23,22] p
def reflected (q : V) : V := q ∘ axis

theorem is_mirror (x : V4) : Slicing.mirror (Slicing.difference 0 1) x = flip x := by
  norm_num [Slicing.mirror,Slicing.height,Slicing.difference,unit,flip,Prod.ext_iff]

theorem cell_inv : ∀ p, cell (cell p) = p := by decide +kernel
theorem axis_inv : ∀ i, axis (axis i) = i := by decide +kernel
def reindex : Idx ≃ Idx := Equiv.prodCongr (⟨cell,cell,cell_inv,cell_inv⟩ : Fin 24 ≃ Fin 24) (Equiv.refl _)
def axes : Fin 4 ≃ Fin 4 := ⟨axis,axis,axis_inv,axis_inv⟩

theorem entries : ∀ p e, typ (cell p) e = flip (typ p e) ∧ base (cell p) e = flip (base p e) := by
  decide +kernel
theorem metric : ∀ p e c, ec (typ (cell p) e) (component c) = ec (typ p e) c := by decide +kernel
theorem diagonal : ∀ p e j, typ (cell p) e = body (axis j) ↔ typ p e = body j := by decide +kernel

attribute [local irreducible] typ base cell component axis hz

theorem phase_eq (q : V) (v : V4) : phase (reflected q) (flip v) = phase q v := by
  have f : ∀ i, comp (flip v) i = comp v (axis i) := by
    intro i
    unfold axis
    fin_cases i <;> rfl
  simp only [phase,dotH,reflected,Function.comp_apply,f]
  rw [show (∑ i, q (axis i) * comp v (axis i)) = ∑ i, q i * comp v i from
    Equiv.sum_comp axes (fun i => q i * comp v i)]

theorem a_eq (q : V) (c d : Fin 10) :
    KA (component c) (component d) (reflected q) = KA c d q := by
  unfold KA
  congr 1
  rw [← Equiv.sum_comp reindex]
  refine Finset.sum_congr rfl fun ⟨p,e,f⟩ _ => ?_
  have a : dA (cell p) e f = flip (dA p e f) := by
    rw [dA,(entries p e).1,(entries p e).2,(entries p f).1,(entries p f).2]
    rfl
  simp only [reindex,Equiv.prodCongr_apply,Equiv.coe_fn_mk,Prod.map_apply,Equiv.refl_apply,cA,GA,metric,a,phase_eq]

theorem b_eq (q : V) (c : Fin 10) (j : Fin 4) :
    KB (component c) (axis j) (reflected q) = KB c j q := by
  unfold KB
  congr 1
  rw [← Equiv.sum_comp reindex]
  refine Finset.sum_congr rfl fun ⟨p,e,f⟩ _ => ?_
  have a : dB (cell p) e f = flip (dB p e f) := by
    rw [dB,(entries p e).1,(entries p e).2,(entries p f).2]
    rfl
  simp only [reindex,Equiv.prodCongr_apply,Equiv.coe_fn_mk,Prod.map_apply,Equiv.refl_apply,cB,GB,metric,diagonal,a,phase_eq]

theorem exact_reflection (q : V) (c d : Fin 10) :
    Kred (reflected q) (component c) (component d) = Kred q c d := by
  unfold Kred
  rw [a_eq,← Equiv.sum_comp axes]
  simp only [axes,Equiv.coe_fn_mk,b_eq]

/-- Orthonormal coordinates with the first axis along the clock. -/
def adapted (q : V) : V := ![(q 0-q 1)/Real.sqrt 2,(q 0+q 1)/Real.sqrt 2,q 2,q 3]

theorem reflects_time (q : V) : adapted (reflected q) = Clock.flip 0 (adapted q) := by
  unfold reflected axis
  funext i; fin_cases i <;> norm_num [adapted,Clock.flip] <;> ring

theorem euclidean (q : V) : Clock.euclidean (adapted q) = Clock.euclidean q := by
  norm_num [Clock.euclidean,Fin.sum_univ_four,adapted,div_pow,Real.sq_sqrt]
  ring

theorem cone (q : V) :
    dot (adapted q) (adapted q) = Clock.euclidean q - (q 0 - q 1)^2 := by
  rw [← Clock.chosen_norm,Clock.continuedNorm,euclidean]
  norm_num [adapted,div_pow,Real.sq_sqrt]
  ring

theorem sector (q : V) (h : q ≠ 0) :
    Propagation.Sector (adapted q) := by
  apply Propagation.regge_sector
  intro e
  apply h
  have a := congrFun e 0
  have b := congrFun e 1
  norm_num [adapted,div_eq_zero_iff] at a b
  funext i
  fin_cases i
  · simp; linarith
  · simp; linarith
  · exact congrFun e 2
  · exact congrFun e 3

end Entropic.Foundations.Exchange
