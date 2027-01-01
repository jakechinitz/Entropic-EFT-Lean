import Entropic.Foundations.Variation

/-! Differentiating the actual angle-subtracted simplex action twice.
The constant assigned to each incident simplex is its own flat angle.
This makes its individual first variation vanish at the reference cell. -/
noncomputable section
namespace Entropic.Foundations.Kuhn
open Matrix Real Filter Topology

theorem nearby {A B : M} (h : Shape A) (b : Direction B) :
    ∀ᶠ x in 𝓝 (0:ℝ), Shape (path A B x) := by
  have hc : Continuous (path A B) := by unfold path; fun_prop
  have z : path A B 0 = A := by simp [path]
  have hu : ContinuousAt (fun x => dual (path A B x)) 0 :=
    (dual_cont (A := path A B 0) (by rw [z]; exact h.unit)).comp hc.continuousAt
  have g (i j : F) : ContinuousAt (fun x => gram (path A B x) i j) 0 :=
    (continuous_apply j.castSucc).continuousAt.comp ((continuous_apply i.castSucc).continuousAt.comp hu)
  have pos : ∀ᶠ x in 𝓝 (0:ℝ), ∀ i, 0 < gram (path A B x) i i :=
    eventually_all.mpr fun i => (g i i).eventually (Ioi_mem_nhds (by simpa only [z] using h.normal i))
  have ms : ∀ᶠ x in 𝓝 (0:ℝ), ∀ i j, i ≠ j → 0 <
      gram (path A B x) i i * gram (path A B x) j j - gram (path A B x) i j ^ 2 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases e : i = j
    · simp [e]
    have u := ((g i i).mul (g j j)).sub ((g i j).pow 2)
    exact (u.eventually (Ioi_mem_nhds (by simpa only [Pi.mul_apply,Pi.sub_apply,Pi.pow_apply,z] using h.minor i j e))).mono fun _ q _ => q
  have neg : ∀ᶠ x in 𝓝 (0:ℝ), (path A B x).det < 0 :=
    hc.matrix_det.continuousAt.eventually (Iio_mem_nhds (by simpa only [z] using h.neg))
  filter_upwards [pos,ms,neg] with x u v w
  refine ⟨?_,fun i => ?_,fun i => ?_,w,u,v⟩
  · simp [path,h.symm,b.symm]
  · simp [path,h.diag,b.diag]
  · simp [path,h.border,b.border]

def fst (t : E) : F := ⟨(pair t).1.val % 5, Nat.mod_lt _ (by decide)⟩
def snd (t : E) : F := ⟨(pair t).2.val % 5, Nat.mod_lt _ (by decide)⟩

theorem endpoints : ∀ t : E, (fst t).castSucc = (pair t).1 ∧ (snd t).castSucc = (pair t).2 ∧
    fst t ≠ snd t ∧
    (pick (fst t) (snd t) 0,pick (fst t) (snd t) 1) = pair (face t).1 ∧
    (pick (fst t) (snd t) 1,pick (fst t) (snd t) 2) = pair (face t).2.1 ∧
    (pick (fst t) (snd t) 0,pick (fst t) (snd t) 2) = pair (face t).2.2 := by
  decide +kernel

theorem triangle_eq (t e : E) (x : ℝ) :
    triangle (cm e x) (fst t) (snd t) = triangleArea t e x := by
  obtain ⟨_,_,ne,a,b,c⟩ := endpoints t
  have r (u v : J) (k : E) (z : (u,v) = pair k) : cm e x u v = side e k x := by
    rw [← cm_side,← z]
  rw [triangle,ite_eq_right ne,sideA,sideB,sideC,r _ _ _ a,r _ _ _ b,r _ _ _ c]
  rfl

theorem angle_eq (t e : E) (x : ℝ) :
    Regge.theta (gram (cm e x)) (fst t) (snd t) = dihedral t e x := by
  obtain ⟨a,b,ne,_⟩ := endpoints t
  simp only [Regge.theta,ite_eq_right ne,gram,a,b,dihedral]

theorem pair_sum (g : F → F → ℝ) (sym : ∀ i j, g i j = g j i) (z : ∀ i, g i i = 0) :
    (∑ i, ∑ j, g i j) / 2 = ∑ t, g (fst t) (snd t) := by
  norm_num [Fin.sum_univ_succ,fst,snd,pair,z]
  rw [sym 1 0,sym 2 0,sym 3 0,sym 4 0,sym 2 1,sym 3 1,sym 4 1,sym 3 2,sym 4 2,sym 4 3]
  ring

def ref (i j : F) := Regge.theta (gram flat) i j
def gradient (A B : M) :=
  ∑ t, areaSlope A B (fst t) (snd t) * (ref (fst t) (snd t) - Regge.theta (gram A) (fst t) (snd t))

theorem theta_sym {A : M} (h : Shape A) (i j : F) :
    Regge.theta (gram A) i j = Regge.theta (gram A) j i := by
  by_cases e : i = j
  · rw [e]
  rw [Regge.theta,Regge.theta,ite_eq_right e,ite_eq_right (Ne.symm e),
    angle,angle,h.regular.symm i j,mul_comm (gram A i i)]

theorem grad_action {A B : M} (h : Shape A) (b : Direction B) :
    deriv (fun t : ℝ => simplexAction ref (A+t • B)) 0 = gradient A B := by
  rw [(simplex_variation h b ref).deriv]
  apply pair_sum
  · intro i j
    have p : pick i j = pick j i := by
      funext k; simp [pick,remaining,Bool.and_comm]
    have e : areaSlope A B i j = areaSlope A B j i := by
      by_cases ne : i = j
      · rw [ne]
      simp only [areaSlope,ne,Ne.symm ne,ite_false,sideA,sideB,sideC,p]
    rw [e,ref,ref,theta_sym flat_shape i j,theta_sym h i j]
  · intro i; simp [areaSlope]


theorem slope_smooth (B C : M) {i j : F} (ne : i ≠ j) :
    DifferentiableAt ℝ (fun s => areaSlope (path flat C s) B i j) 0 := by
  have p := heron_pos flat_shape ne
  have z : heron (sideA (path flat C 0) i j) (sideB (path flat C 0) i j)
      (sideC (path flat C 0) i j) ≠ 0 := by simpa [path] using p.ne'
  have d (a b : J) : DifferentiableAt ℝ (fun s => path flat C s a b) 0 := by
    simp only [path,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]; fun_prop
  simp only [areaSlope,ite_eq_right ne]
  apply DifferentiableAt.div
  · unfold dHeron sideA sideB sideC
    fun_prop
  · apply DifferentiableAt.const_mul
    refine DifferentiableAt.sqrt ?_ ?_
    · unfold heron sideA sideB sideC
      fun_prop
    exact z
  · simp only [path,zero_smul,add_zero]
    positivity

theorem mixed_derivative (e f : E) :
    HasDerivAt (fun s => deriv (fun t : ℝ =>
      simplexAction ref (cm f s + t • slopeM e)) 0) (localH e f) 0 := by
  have each (t : E) : HasDerivAt (fun s =>
      areaSlope (cm f s) (slopeM e) (fst t) (snd t) *
      (ref (fst t) (snd t) - Regge.theta (gram (cm f s)) (fst t) (snd t)))
      (-deriv (triangleArea t e) 0 * deriv (dihedral t f) 0) 0 := by
    have d : DifferentiableAt ℝ (fun s =>
        areaSlope (cm f s) (slopeM e) (fst t) (snd t)) 0 :=
      slope_smooth _ _ (endpoints t).2.2.1
    have r : ref (fst t) (snd t) = dihedral t f 0 := by
      rw [← angle_eq,ref,cm,zero_smul,add_zero]
    have a : deriv (triangleArea t e) 0 = areaSlope flat (slopeM e) (fst t) (snd t) := by
      rw [show triangleArea t e = (fun s => triangle (cm e s) (fst t) (snd t)) from
        funext fun x => (triangle_eq t e x).symm]
      exact (path_area flat_shape (slopeM e) (fst t) (snd t)).deriv
    have v := d.hasDerivAt.mul
      ((angle_variation t f).differentiableAt.hasDerivAt.const_sub (dihedral t f 0))
    simp only [sub_self,mul_zero,zero_add,mul_neg] at v
    simp only [angle_eq,r,a,neg_mul]
    have z : cm f 0 = flat := by simp [cm]
    rw [z] at v
    exact v
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun t _ => each t)
  apply h.congr_of_eventuallyEq
  filter_upwards [nearby flat_shape (edge_direction f)] with s hs
  exact grad_action hs (edge_direction e)

theorem action_hessian (e f : E) :
    48 * deriv (fun s => deriv (fun t : ℝ =>
      simplexAction ref (cm f s + t • slopeM e)) 0) 0 = (ReggeGraviton.hz e f : ℝ) := by
  rw [(mixed_derivative e f).deriv,hessian_table]

end Entropic.Foundations.Kuhn
