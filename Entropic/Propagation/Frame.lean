import Entropic.Propagation.Helicity

/-! An orthonormal transverse frame exists for every momentum. The two
spin-two amplitudes and four gauge amplitudes parametrize the entire
nonzero null kernel. -/
noncomputable section
namespace Entropic.Propagation
open Lorentzian.Symbol LinearMap Module

structure Frame (p u v : V) : Prop where
  t₁ : u 0 = 0
  t₂ : v 0 = 0
  p₁ : dot p u = 0
  p₂ : dot p v = 0
  uu : dot u u = 1
  vv : dot v v = 1
  uv : dot u v = 0

theorem dot_comm (u v : V) : dot u v = dot v u := by
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private def constraints (p u : V) : V →ₗ[ℝ] ℝ × ℝ × ℝ where
  toFun v := (v 0,dot p v,dot u v)
  map_add' v w := by simp [dot,mul_add,Finset.sum_add_distrib]
  map_smul' a v := by
    have s (x : V) : dot x (a • v) = a * dot x v := by
      simp only [dot,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    simp [s]

theorem normal_exists (p u : V) :
    ∃ v : V, v 0 = 0 ∧ dot p v = 0 ∧ dot u v = 0 ∧ dot v v = 1 := by
  let f := constraints p u
  have d : finrank ℝ V = 4 := by simp [V,I]
  have b : finrank ℝ (range f) ≤ 3 := by
    simpa [Module.finrank_prod] using (range f).finrank_le
  have pos : 0 < finrank ℝ (ker f) := by
    have r := f.finrank_range_add_finrank_ker
    omega
  let : Nontrivial (ker f) := finrank_pos_iff.mp pos
  obtain ⟨w,hw⟩ := exists_ne (0 : ker f)
  let v : V := w.val
  have eq : (v 0,dot p v,dot u v) = ((0,0,0) : ℝ × ℝ × ℝ) := w.property
  obtain ⟨a,c,e⟩ : v 0 = 0 ∧ dot p v = 0 ∧ dot u v = 0 := by simpa using eq
  have dp : 0 < dot v v := by
    have nz : dot v v ≠ 0 := fun z => null_time (p := v) (fun hv => hw (Subtype.ext hv)) z a
    apply lt_of_le_of_ne _ (Ne.symm nz)
    norm_num [dot,Fin.sum_univ_four,sign,a]
    nlinarith [sq_nonneg (v 1),sq_nonneg (v 2),sq_nonneg (v 3)]
  let k := Real.sqrt (dot v v)
  have kn : k ≠ 0 := (Real.sqrt_pos.mpr dp).ne'
  have kk : k^2 = dot v v := Real.sq_sqrt dp.le
  have s (x : V) : dot x (fun i => v i / k) = dot x v / k := by
    simp only [dot,Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  refine ⟨fun i => v i / k, by simp [a],by rw [s,c,zero_div],by rw [s,e,zero_div],?_⟩
  rw [s,dot_comm,s,← kk]; field_simp

theorem frame_exists (p : V) : ∃ u v, Frame p u v := by
  obtain ⟨u,a,b,_,c⟩ := normal_exists p p
  obtain ⟨v,d,e,g,h⟩ := normal_exists p u
  exact ⟨u,v,a,d,b,e,c,h,g⟩

theorem tensor_D (w u v : V) (a b : ℝ) (j : I) :
    D sign w (tensor u v a b).val j =
      a * (dot w u * u j - dot w v * v j) + b * (dot w u * v j + dot w v * u j) := by
  simp only [D,tensor,dot,Finset.sum_mul,mul_sub,mul_add,Finset.mul_sum,
    ← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem frame_TT {p u v : V} (f : Frame p u v) (a b : ℝ) : TT p (tensor u v a b) := by
  refine ⟨fun j => by simp [tensor,f.t₁,f.t₂],?_,fun j => by simp [tensor_D,f.p₁,f.p₂]⟩
  calc
    _ = a * (dot u u - dot v v) + b * (dot u v + dot v u) := by
      simp only [tr,tensor,dot,← Finset.sum_sub_distrib,← Finset.sum_add_distrib,Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    _ = 0 := by rw [f.uu,f.vv,dot_comm v u,f.uv]; ring

theorem tensor_coordinates {p u v : V} (f : Frame p u v) (a b : ℝ) (w : V) :
    dot w (D sign u (tensor u v a b).val) = a * dot w u + b * dot w v := by
  simp only [dot,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tensor_D,f.uu,f.uv]; ring


def modeMap {p u v : V} (e : dot p p = 0) (f : Frame p u v) :
    (V × ℝ × ℝ) →ₗ[ℝ] ker (metricEinstein p) where
  toFun x := ⟨tensor u v x.2.1 x.2.2 + metricGauge p x.1, by
    rw [mem_ker,map_add,TT_eigen (frame_TT f _ _),e,zero_smul,zero_add]
    exact metric_gauge_le p ⟨x.1,rfl⟩⟩
  map_add' x y := by
    apply Subtype.ext
    change tensor u v (x.2.1 + y.2.1) (x.2.2 + y.2.2) + metricGauge p (x.1+y.1) =
      (tensor u v x.2.1 x.2.2 + metricGauge p x.1) + (tensor u v y.2.1 y.2.2 + metricGauge p y.1)
    rw [map_add,add_add_add_comm (tensor u v x.2.1 x.2.2)]
    congr 1
    apply Subtype.ext
    funext i j
    simp only [tensor,Submodule.coe_add,Pi.add_apply]
    ring
  map_smul' a x := by
    apply Subtype.ext
    change tensor u v (a*x.2.1) (a*x.2.2) + metricGauge p (a • x.1) =
      a • (tensor u v x.2.1 x.2.2 + metricGauge p x.1)
    rw [map_smul,smul_add]
    congr 1
    apply Subtype.ext
    funext i j
    simp only [tensor,Submodule.coe_smul,Pi.smul_apply,smul_eq_mul]
    ring

private theorem temporal_shift {p : V} (ht : p 0 ≠ 0) {h : S} (s : temporal h)
    {w : V} (hw : temporal (h + metricGauge p w)) : w = 0 := by
  have t := unique_temporal ht h
  exact t.unique hw (by simpa using s)

theorem full_basis {p u v : V} (hp : p ≠ 0) (e : dot p p = 0) (f : Frame p u v) :
    Function.Bijective (modeMap e f) := by
  have d : finrank ℝ (V × ℝ × ℝ) = finrank ℝ (ker (metricEinstein p)) := by
    rw [(metric_count hp).1,ite_eq_left e]
    simp [Module.finrank_prod,V,I]
  have inj : Function.Injective (modeMap e f) := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨w,a,b⟩ eq
    have z : tensor u v a b + metricGauge p w = 0 :=
      congrArg (fun x : ker (metricEinstein p) => x.val) eq
    have w0 := temporal_shift (null_time hp e) (frame_TT f a b).1 (w := w)
      (by rw [z]; intro; rfl)
    rw [w0,map_zero,add_zero] at z
    have a0 := tensor_coordinates f a b u
    have b0 := tensor_coordinates f a b v
    rw [z,f.uu,f.uv] at a0
    rw [z,dot_comm v u,f.uv,f.vv] at b0
    have n (r : V) : dot r (D sign u (0 : S).val) = 0 := by simp [D,dot]
    rw [n] at a0 b0
    have za : a = 0 := by linarith
    have zb : b = 0 := by linarith
    rw [w0,za,zb]; rfl
  have iff := LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (K := ℝ) (V := V × ℝ × ℝ) (V₂ := ↥(ker (metricEinstein p))) (f := modeMap e f) d
  exact ⟨inj,iff.mp inj⟩

theorem all_directions {p u v : V} (hp : p ≠ 0) (e : dot p p = 0) (f : Frame p u v)
    {h : S} (t : TT p h) : ∃ a b, h = tensor u v a b := by
  have m : h ∈ ker (metricEinstein p) := (temporal_solution hp e t.1).mpr t
  obtain ⟨⟨w,a,b⟩,eq⟩ := (full_basis hp e f).2 ⟨h,m⟩
  have z : tensor u v a b + metricGauge p w = h :=
    congrArg (fun x : ker (metricEinstein p) => x.val) eq
  have w0 := temporal_shift (null_time hp e) (frame_TT f a b).1 (w := w) (by rw [z]; exact t.1)
  rw [w0,map_zero,add_zero] at z
  exact ⟨a,b,z.symm⟩

end Entropic.Propagation
