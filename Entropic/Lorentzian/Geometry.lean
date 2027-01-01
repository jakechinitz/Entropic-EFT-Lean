/- Adapted from emad-ii/physics, b073039c750e2f1dab7c817eacd229f091495a7a.
Copyright (c) 2026 Emad Mostaque. MIT license in third_party/emad-physics/LICENSE. -/
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.VectorField
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Local Lorentzian geometry for C11-46 and Appendix O.
The frame and connection live on an open chart. The field equation first
enters in FixedLambda.exchange, after the differential Bianchi proof. -/
namespace Entropic.Lorentzian
noncomputable section
set_option maxHeartbeats 2000000

namespace FieldTheory.Cartan
def lorentzSign (i : Fin 4) : ℝ := if i = 0 then -1 else 1
def curvatureRicci (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (a b : Fin 4) : ℝ :=
  ∑ i : Fin 4, lorentzSign i * R i a i b
def bianchiRow {D : ℕ} (K : Fin D → Fin D → Fin D → Fin D → ℝ)
    (a i j k : Fin D) : ℝ := K a i j k + K a j k i + K a k i j
end FieldTheory.Cartan

namespace FieldTheory.Cartan.Contractions

open scoped BigOperators
abbrev Idx := Fin 4
abbrev Curvature := Idx → Idx → Idx → Idx → ℝ
def sign (a : Idx) : ℝ := if a = 0 then -1 else 1
def mixedRicci (K : Curvature) (s a : Idx) : ℝ :=
  sign s * curvatureRicci K s a

def SkewLeft (K : Curvature) : Prop := ∀ a b i j, K a b i j = -K b a i j
def SkewRight (K : Curvature) : Prop := ∀ a b i j, K a b i j = -K a b j i
end FieldTheory.Cartan.Contractions

namespace FieldTheory.Projections

/-- `a,b` label the two form slots of the torsion difference.
The connection difference has its internal slots in positions `b,c`. -/
def solder {I : Type*} (χ : I → I → I → ℝ) (a b c : I) : ℝ :=
  χ a b c - χ b a c

noncomputable def contorsion {I : Type*} (t : I → I → I → ℝ) (a b c : I) : ℝ :=
  (t a b c - t b c a + t c a b) / 2

theorem contorsion_internal_skew {I : Type*} (t : I → I → I → ℝ)
    (skew : ∀ a b c, t a b c = -t b a c) (a b c : I) :
    contorsion t a b c = -contorsion t a c b := by
  unfold contorsion
  rw [skew a c b, skew c b a, skew b a c]
  ring

theorem solder_contorsion {I : Type*} (t : I → I → I → ℝ)
    (skew : ∀ a b c, t a b c = -t b a c) :
    solder (contorsion t) = t := by
  funext a b c
  unfold solder contorsion
  rw [skew b a c, skew a c b, skew c b a]
  ring

theorem contorsion_solder {I : Type*} (χ : I → I → I → ℝ)
    (skew : ∀ a b c, χ a b c = -χ a c b) :
    contorsion (solder χ) = χ := by
  funext a b c
  simp only [solder, contorsion]
  rw [skew b a c, skew c b a, skew a c b]
  ring
end FieldTheory.Projections

section
/-! The two vacuum equations use an invertible
moving frame on an open chart. The connection and
its first derivatives determine the curvature. -/
namespace FieldTheory.Cartan.FieldVacuum

open FieldTheory.Cartan.Contractions FieldTheory.Projections
open scoped BigOperators Topology
noncomputable section

abbrev Point := Idx → ℝ
abbrev Frame := Point → (Point ≃L[ℝ] Point)
abbrev Connection := Point → Idx → Idx → Idx → ℝ

/-- The columns of the inverse coframe are the moving tangent vectors. -/
def axis (E : Frame) (i : Idx) (x : Point) : Point := E x (Pi.single i 1)

def along (E : Frame) (i : Idx) (f : Point → ℝ) (x : Point) : ℝ :=
  fderiv ℝ f x (axis E i x)

/-- Structure coefficients of the Lie bracket of the two frame
fields, with the output index lowered in the Lorentz frame. -/
def bracket (E : Frame) (x : Point) (i j a : Idx) : ℝ :=
  sign a * ((E x).symm
    (fderiv ℝ (axis E j) x (axis E i x) -
     fderiv ℝ (axis E i) x (axis E j x))) a

private theorem bracket_skew (E : Frame) (x : Point) (i j a : Idx) :
    bracket E x i j a = -bracket E x j i a := by
  simp only [bracket, map_sub, Pi.sub_apply]
  ring

/-- Connection coefficients have all indices lowered:
Γᵢⱼₖ = ⟨∇ᵢEⱼ,Eₖ⟩. Since the frame metric is constant, metric
compatibility is precisely skewness in the last two slots. -/
def LorentzOn (U : Set Point) (Γ : Connection) : Prop :=
  ∀ x ∈ U, ∀ i j k, Γ x i j k = -Γ x i k j

/-- The moving-frame Koszul formula is the existing algebraic inverse of
the solder map applied to the bracket. -/
def levi (E : Frame) : Connection := fun x => contorsion (bracket E x)

theorem levi_lorentz (E : Frame) (U : Set Point) : LorentzOn U (levi E) :=
  fun x _ => contorsion_internal_skew _ (bracket_skew E x)

/-- T(Eᵢ,Eⱼ) = ∇ᵢEⱼ − ∇ⱼEᵢ − [Eᵢ,Eⱼ], with output index raised. -/
def torsion (E : Frame) (Γ : Connection) (x : Point) (a i j : Idx) : ℝ :=
  sign a * (solder (Γ x) i j a - bracket E x i j a)

theorem torsion_zero_iff (E : Frame) (Γ : Connection) (x : Point)
    (hΓ : ∀ i j k, Γ x i j k = -Γ x i k j) :
    torsion E Γ x = 0 ↔ Γ x = levi E x := by
  constructor
  · intro hz
    have h : solder (Γ x) = bracket E x := by
      funext i j a
      have hh := congrFun (congrFun (congrFun hz a) i) j
      change sign a * (_ - _) = 0 at hh
      have hn : sign a ≠ 0 := by unfold sign; split <;> norm_num
      exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hn)
    exact (contorsion_solder _ hΓ).symm.trans (congrArg contorsion h)
  · intro h
    funext a i j
    simp [torsion, h, levi, solder_contorsion _ (bracket_skew E x)]

/-- Lowered coefficients of R(Eᵢ,Eⱼ)E_b. The last term subtracts the
covariant derivative along [Eᵢ,Eⱼ]; it is essential in a moving frame. -/
def curvature (E : Frame) (Γ : Connection) (x : Point) (a b i j : Idx) : ℝ :=
  along E i (fun y => Γ y j b a) x - along E j (fun y => Γ y i b a) x +
  ∑ k, sign k * (Γ x j b k * Γ x i k a - Γ x i b k * Γ x j k a -
    bracket E x i j k * Γ x k b a)

theorem curvature_right (E : Frame) (Γ : Connection) (x : Point) :
    SkewRight (curvature E Γ x) := by
  intro a b i j
  unfold curvature
  simp_rw [bracket_skew E x j i]
  rw [neg_add, ← Finset.sum_neg_distrib]
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intro k _
    ring

private theorem along_skew (E : Frame) (Γ : Connection) {U : Set Point}
    (hU : IsOpen U) (hg : LorentzOn U Γ) {x : Point} (hx : x ∈ U)
    (k i a b : Idx) :
    along E k (fun y => Γ y i a b) x = -along E k (fun y => Γ y i b a) x := by
  have h : (fun y => Γ y i a b) =ᶠ[𝓝 x] -(fun y => Γ y i b a) :=
    Filter.mem_of_superset (hU.mem_nhds hx) (fun y hy => hg y hy i a b)
  unfold along
  rw [h.fderiv_eq, fderiv_neg]
  rfl

theorem curvature_left (E : Frame) (Γ : Connection) {U : Set Point}
    (hU : IsOpen U) (hg : LorentzOn U Γ) {x : Point} (hx : x ∈ U) :
    SkewLeft (curvature E Γ x) := by
  intro a b i j
  unfold curvature
  rw [along_skew E Γ hU hg hx i j b a, along_skew E Γ hU hg hx j i b a,
    neg_add, ← Finset.sum_neg_distrib]
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intro k _
    rw [hg x hx j b k, hg x hx i b k, hg x hx i k a, hg x hx j k a, hg x hx k b a]
    ring

/-- Curvature depends on the germ of the connection through its first derivatives.
The torsion equation therefore holds on an open patch in this argument. -/
theorem curvature_congr (E : Frame) {Γ Γ' : Connection} {U : Set Point}
    (hU : IsOpen U) (h : Set.EqOn Γ Γ' U) {x : Point} (hx : x ∈ U) :
    curvature E Γ x = curvature E Γ' x := by
  have germ := h.eventuallyEq_of_mem (hU.mem_nhds hx)
  have hd (k i a b : Idx) :
      along E k (fun y => Γ y i a b) x = along E k (fun y => Γ' y i a b) x := by
    unfold along
    exact congrArg (fun A : Point →L[ℝ] ℝ => A (axis E k x))
      ((germ.fun_comp (fun g => g i a b)).fderiv_eq (𝕜 := ℝ))
  funext a b i j
  simp only [curvature, hd, h hx]

end
end FieldTheory.Cartan.FieldVacuum
end
section
/-! The first Bianchi identity for the moving-frame curvature of the Levi-Civita connection in an open chart. The only second-order identity used is the Jacobi
identity for vector fields in the chart. -/
namespace FieldTheory.Cartan.FieldVacuum

open FieldTheory.Cartan.Contractions FieldTheory.Projections
open scoped BigOperators Topology ContDiff
noncomputable section

abbrev LB := VectorField.lieBracket ℝ (E := Point)

def raw (E : Frame) (i j : Idx) (x : Point) : Point :=
  (E x).symm (LB (axis E i) (axis E j) x)

private theorem lower (E : Frame) (x : Point) (i j a : Idx) :
    bracket E x i j a = sign a * raw E i j x a := rfl

private theorem expand_frame (E : Frame) (x v : Point) :
    ∑ n, ((E x).symm v) n • axis E n x = v := by
  calc
    _ = ∑ n, E x (Pi.single n (((E x).symm v) n)) := by
      apply Finset.sum_congr rfl
      intro n _
      rw [show Pi.single n (((E x).symm v) n) =
          (((E x).symm v) n) • (Pi.single n 1 : Point) by
            rw [← Pi.single_smul]; simp]
      exact ((E x).map_smul _ _).symm
    _ = _ := by rw [← map_sum, Finset.univ_sum_single, (E x).apply_symm_apply]

private theorem sum_bracket (V : Point → Point) (W : Idx → Point → Point)
    (x : Point) (hW : ∀ n, DifferentiableAt ℝ (W n) x) (s : Finset Idx) :
    LB V (∑ n ∈ s, W n) x = ∑ n ∈ s, LB V (W n) x := by
  induction s using Finset.induction_on with
  | empty => simp [LB, VectorField.lieBracket_zero_right]
  | @insert n s hn ih =>
    have hS : DifferentiableAt ℝ (∑ l ∈ s, W l) x := by
      rw [show (∑ l ∈ s, W l) = (fun y => ∑ l ∈ s, W l y) from funext fun _ => Finset.sum_apply ..]
      exact DifferentiableAt.fun_sum fun l _ => hW l
    have ha : LB V (W n + ∑ l ∈ s, W l) x =
        LB V (W n) x + LB V (∑ l ∈ s, W l) x :=
      VectorField.lieBracket_add_right (hW n) hS
    rw [Finset.sum_insert hn, Finset.sum_insert hn, ha, ih]

/-- Smoothness of the frame through the only two derivatives used below. -/
def RegularAt (E : Frame) (x : Point) : Prop :=
  (∀ i, ContDiffAt ℝ 2 (axis E i) x) ∧
  DifferentiableAt ℝ (fun y => (E y).symm.toContinuousLinearMap) x

private theorem draw (E : Frame) {x : Point} (hr : RegularAt E x) (i j a : Idx) :
    DifferentiableAt ℝ (fun y => raw E i j y a) x := by
  have h : ContDiffAt ℝ 1 (LB (axis E i) (axis E j)) x :=
    (hr.1 i).lieBracket_vectorField (hr.1 j) (by norm_num)
  exact differentiableAt_pi.mp (hr.2.clm_apply (h.differentiableAt (by norm_num))) a

private theorem nested_component (E : Frame) {x : Point} (hr : RegularAt E x)
    (i j k a : Idx) :
    ((E x).symm (LB (axis E i) (LB (axis E j) (axis E k)) x)) a =
      along E i (fun y => raw E j k y a) x +
      ∑ n, raw E j k x n * raw E i n x a := by
  let Z (n : Idx) (y : Point) := raw E j k y n • axis E n y
  have hZ (n : Idx) : DifferentiableAt ℝ (Z n) x :=
    (draw E hr j k n).smul ((hr.1 n).differentiableAt (by norm_num))
  have he : LB (axis E j) (axis E k) = ∑ n, Z n := by
    funext y
    rw [Finset.sum_apply]
    exact (expand_frame E y _).symm
  rw [he, sum_bracket _ _ _ hZ]
  have hz (n : Idx) :
      LB (axis E i) (Z n) x =
        along E i (fun y => raw E j k y n) x • axis E n x +
        raw E j k x n • LB (axis E i) (axis E n) x :=
    VectorField.lieBracket_smul_right (draw E hr j k n)
      ((hr.1 n).differentiableAt (by norm_num))
  simp only [hz, map_sum, map_add, map_smul, axis, ContinuousLinearEquiv.symm_apply_apply,
    Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib]
  simp [Pi.single_apply, mul_ite, raw, along, axis]

private theorem jacobi (E : Frame) {x : Point} (hr : RegularAt E x) (i j k a : Idx) :
    let pair := fun i j k => along E i (fun y => raw E j k y a) x +
      ∑ n, raw E j k x n * raw E i n x a
    pair i j k + pair j k i + pair k i j = 0 := by
  dsimp only
  rw [← nested_component E hr i j k a, ← nested_component E hr j k i a,
    ← nested_component E hr k i j a]
  let X := axis E
  have swap (u v : Idx) : LB (X u) (X v) = -LB (X v) (X u) :=
    funext fun _ => VectorField.lieBracket_swap
  have hh := VectorField.leibniz_identity_lieBracket (𝕜 := ℝ) (n := 2)
    (by simp) (hr.1 i) (hr.1 j) (hr.1 k)
  change LB (X i) (LB (X j) (X k)) x = LB (LB (X i) (X j)) (X k) x +
    LB (X j) (LB (X i) (X k)) x at hh
  have hs : LB (LB (X i) (X j)) (X k) x = -LB (X k) (LB (X i) (X j)) x :=
    VectorField.lieBracket_swap
  rw [hs, swap i k] at hh
  have hn (V W : Point → Point) : LB V (-W) x = -LB V W x := by
    simp [LB, VectorField.lieBracket_eq, fderiv_neg, sub_eq_add_neg, add_comm]
  rw [hn] at hh
  have ch := congrArg (fun v : Point => ((E x).symm v) a) hh
  simp only [map_add, map_neg, Pi.add_apply, Pi.neg_apply] at ch
  change ((E x).symm (LB (X i) (LB (X j) (X k)) x)) a + _ + _ = 0
  linarith

private theorem levi_differentiable (E : Frame) {x : Point} (hr : RegularAt E x)
    (i j k : Idx) : DifferentiableAt ℝ (fun y => levi E y i j k) x := by
  have hb (a b c : Idx) : DifferentiableAt ℝ (fun y => bracket E y a b c) x :=
    (draw E hr a b c).const_mul (sign c)
  change DifferentiableAt ℝ
    (fun y => (bracket E y i j k - bracket E y j k i + bracket E y k i j) / 2) x
  fun_prop (disch := apply hb)

private theorem levi_solder (E : Frame) (x : Point) (i j a : Idx) :
    levi E x i j a - levi E x j i a = bracket E x i j a :=
  congrFun (congrFun (congrFun
    (solder_contorsion _ (fun u v c => by
      simp only [bracket, map_sub, Pi.sub_apply]; ring)) i) j) a

private theorem derivative_solder (E : Frame) {x : Point} (hr : RegularAt E x)
    (l i j a : Idx) :
    along E l (fun y => levi E y i j a) x - along E l (fun y => levi E y j i a) x =
      sign a * along E l (fun y => raw E i j y a) x := by
  have h : (fun y => levi E y i j a) - (fun y => levi E y j i a) =
      (fun y => sign a * raw E i j y a) :=
    funext fun y => levi_solder E y i j a
  have d := congrArg (fun f : Point → ℝ => fderiv ℝ f x (axis E l x)) h
  simp only [fderiv_sub (levi_differentiable E hr i j a) (levi_differentiable E hr j i a),
    sub_apply, fderiv_const_mul (draw E hr i j a),
    smul_apply, smul_eq_mul] at d
  exact d

private theorem raised (E : Frame) (x : Point) (i j k : Idx) :
    sign k * bracket E x i j k = raw E i j x k := by
  rw [lower, ← mul_assoc]
  have h : sign k * sign k = 1 := by unfold sign; split <;> norm_num
  rw [h, one_mul]

/-- The first Bianchi identity for the curvature in the Q contraction
follows by reducing the cyclic sum of derivative and product
terms to the Jacobi identity for the frame vector fields. -/
theorem levi_bianchi (E : Frame) (x : Point)
    (hframe : ∀ i, ContDiffAt ℝ 2 (axis E i) x)
    (hdual : DifferentiableAt ℝ (fun y => (E y).symm.toContinuousLinearMap) x)
    (a i j k : Idx) : bianchiRow (curvature E (levi E) x) a i j k = 0 := by
  have hr : RegularAt E x := ⟨hframe, hdual⟩
  let G := levi E x
  let c := bracket E x
  have hG (i j a : Idx) : G i j a - G j i a = c i j a := levi_solder E x i j a
  have products (n : Idx) :
      sign n * (G k i n * G j n a - G j i n * G k n a - c j k n * G n i a) +
      sign n * (G i j n * G k n a - G k j n * G i n a - c k i n * G n j a) +
      sign n * (G j k n * G i n a - G i k n * G j n a - c i j n * G n k a) =
      sign a * (raw E j k x n * raw E i n x a + raw E k i x n * raw E j n x a +
        raw E i j x n * raw E k n x a) := by
    calc
      _ = sign n * c j k n * c i n a + sign n * c k i n * c j n a +
          sign n * c i j n * c k n a := by
            simp only [← hG]; ring
      _ = _ := by
        dsimp only [c]
        rw [raised, raised, raised, lower E x i n a, lower E x j n a, lower E x k n a]
        ring
  have sumprod := Finset.sum_congr (s₁ := Finset.univ) rfl (fun n _ => products n)
  rw [← Finset.mul_sum] at sumprod
  simp only [Finset.sum_add_distrib] at sumprod
  have h := jacobi E hr i j k a
  dsimp only at h
  have eq1 := derivative_solder E hr i j k a
  have eq2 := derivative_solder E hr j k i a
  have eq3 := derivative_solder E hr k i j a
  simp only [G, c] at sumprod
  unfold bianchiRow curvature
  linear_combination sumprod + eq1 + eq2 + eq3 + sign a * h
end
end FieldTheory.Cartan.FieldVacuum
end

open FieldTheory.Cartan FieldTheory.Cartan.Contractions FieldTheory.Cartan.FieldVacuum
namespace Single
structure Patch where
  E : Frame
  Γ : Connection
  U : Set Point

def regular (v : Patch) : Prop :=
  IsOpen v.U ∧ v.U.Nonempty ∧ LorentzOn v.U v.Γ ∧
  (∀ x ∈ v.U, ∀ i, ContDiffAt ℝ 2 (axis v.E i) x) ∧
  (∀ x ∈ v.U, DifferentiableAt ℝ (fun y => (v.E y).symm.toContinuousLinearMap) x)

def scalarCurvature (v : Patch) (x : Point) : ℝ :=
  ∑ i, mixedRicci (curvature v.E v.Γ x) i i
end Single

open Single
namespace TraceResponse
abbrev Tensor := Idx → Idx → ℝ
def tr (S : Tensor) := ∑ i, sign i * S i i
def Algebraic (K : Curvature) : Prop :=
  SkewLeft K ∧ SkewRight K ∧ (∀ a b i j, K a b i j = K i j a b) ∧
  ∀ a i j k, bianchiRow K a i j k = 0
private theorem exchange {K : Curvature} (l : SkewLeft K) (r : SkewRight K)
    (c : ∀ a i j k, bianchiRow K a i j k = 0) : Algebraic K := by
  refine ⟨l,r,?_,c⟩
  intro a b i j
  have p := c a b i j
  have q := c b a i j
  have u := c i j a b
  have v := c j i a b
  unfold bianchiRow at p q u v
  rw [l b a i j,r b i j a,l b j a i] at q
  rw [l i a b j,r a i b j,l i b j a,r b i j a] at u
  rw [l j i a b,l j a b i,r j b i a] at v
  linear_combination (p-q-u+v)/2

end TraceResponse

theorem PatchConnection.ofPatch {v : Patch} (g : regular v) (e : Set.EqOn v.Γ (levi v.E) v.U)
    {x : Point} (hx : x ∈ v.U) : TraceResponse.Algebraic (curvature v.E v.Γ x) := by
  refine TraceResponse.exchange (curvature_left v.E v.Γ g.1 g.2.2.1 hx)
    (curvature_right v.E v.Γ x) ?_
  rw [curvature_congr v.E g.1 e hx]
  exact levi_bianchi v.E x (g.2.2.2.1 x hx) (g.2.2.2.2 x hx)

namespace ConnectionIdentity
noncomputable section
open FieldTheory.Cartan FieldTheory.Cartan.Contractions FieldTheory.Cartan.FieldVacuum
open scoped Matrix Topology
open Filter
set_option maxHeartbeats 1900000

abbrev Mat4 := Matrix Idx Idx ℝ
def lie (X Y : Mat4) := X * Y - Y * X
def form (A : Idx → Mat4) (D : Idx → Idx → Mat4) (c : Idx → Idx → Point)
    (j k : Idx) : Mat4 :=
  D j k - D k j + lie (A j) (A k) - ∑ m, c j k m • A m

def dform (A : Idx → Mat4) (D : Idx → Idx → Mat4)
    (DD : Idx → Idx → Idx → Mat4) (c : Idx → Idx → Point)
    (dc : Idx → Idx → Idx → Point) (i j k : Idx) : Mat4 :=
  DD i j k - DD i k j + (lie (D i j) (A k) + lie (A j) (D i k)) -
    ∑ m, (dc i j k m • A m + c j k m • D i m)

def jac (c : Idx → Idx → Point) (dc : Idx → Idx → Idx → Point)
    (i j k n : Idx) := dc i j k n + ∑ m, c j k m * c i m n

def extD (A : Idx → Mat4) (F : Idx → Idx → Mat4) (dF : Idx → Idx → Idx → Mat4)
    (c : Idx → Idx → Point) (i j k : Idx) :=
  dF i j k + lie (A i) (F j k) + ∑ m, c j k m • F i m

private theorem regroup (A : Idx → Mat4) (D : Idx → Idx → Mat4)
    (DD : Idx → Idx → Idx → Mat4) (c : Idx → Idx → Point)
    (dc : Idx → Idx → Idx → Point) (i j k : Idx) :
    extD A (form A D c) (dform A D DD c dc) c i j k =
      DD i j k - DD i k j + (lie (D i j) (A k) + lie (A j) (D i k)) +
      lie (A i) (D j k - D k j + lie (A j) (A k)) -
      (∑ m, c j k m • D m i) - ∑ n, jac c dc i j k n • A n := by
  have ex : (∑ n, ∑ m, (c j k m * c i m n) • A n) =
      ∑ m, ∑ n, (c j k m * c i m n) • A n := Finset.sum_comm
  simp only [extD,dform,form,lie,jac,add_smul,Finset.sum_smul,smul_sub,smul_add,
    Finset.smul_sum,smul_smul,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    mul_sub,sub_mul,Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc,ex]
  abel

private theorem cyclic (A : Idx → Mat4) (D : Idx → Idx → Mat4)
    (DD : Idx → Idx → Idx → Mat4) (c : Idx → Idx → Point)
    (dc : Idx → Idx → Idx → Point)
    (comm : ∀ i j k, DD i j k - DD j i k = ∑ m, c i j m • D m k)
    (hc : ∀ i j k n, jac c dc i j k n + jac c dc j k i n + jac c dc k i j n = 0)
    (i j k : Idx) :
    let B := extD A (form A D c) (dform A D DD c dc) c
    B i j k + B j k i + B k i j = 0 := by
  have h : (∑ n, jac c dc i j k n • A n) + (∑ n, jac c dc j k i n • A n) +
      (∑ n, jac c dc k i j n • A n) = 0 := by
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun n _ => by rw [← add_smul,← add_smul,hc,zero_smul]
  dsimp only
  rw [regroup,regroup,regroup,← comm,← comm,← comm]
  unfold lie
  have anti : (∑ n, jac c dc i j k n • A n) =
      -((∑ n, jac c dc j k i n • A n) + (∑ n, jac c dc k i j n • A n)) := by
    rw [← add_eq_zero_iff_eq_neg,← add_assoc,h]
  rw [anti]
  noncomm_ring

/-- The first derivative exists near the event and has a derivative there.
No continuity of the second derivative is required. -/
def Twice (Γ : Connection) (x : Point) : Prop :=
  (∀ i a b, ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z => Γ z i a b) y) ∧
  ∀ i a b, DifferentiableAt ℝ (fderiv ℝ (fun y => Γ y i a b)) x

/-- The connection has first derivatives throughout the regular domain. Here its first derivative
is differentiable at x. -/
theorem ofLimit {v : Single.Patch} (g : Single.regular v) (e : Set.EqOn v.Γ (levi v.E) v.U)
    {x : Point} (hx : x ∈ v.U)
    (h : ∀ i a b, DifferentiableAt ℝ (fderiv ℝ (fun y => v.Γ y i a b)) x) : Twice v.Γ x := by
  refine ⟨fun i a b => ?_,h⟩
  filter_upwards [g.1.mem_nhds hx] with y hy
  have hr : FieldTheory.Cartan.FieldVacuum.RegularAt v.E y :=
    ⟨g.2.2.2.1 y hy,g.2.2.2.2 y hy⟩
  apply (FieldTheory.Cartan.FieldVacuum.levi_differentiable v.E hr i a b).congr_of_eventuallyEq
  filter_upwards [g.1.mem_nhds hy] with z hz
  rw [e hz]

def potential (Γ : Connection) (x : Point) (i : Idx) : Mat4 :=
  Matrix.of fun a b => sign a * Γ x i b a

def strength (E : Frame) (Γ : Connection) (x : Point) (i j : Idx) : Mat4 :=
  Matrix.of fun a b => sign a * curvature E Γ x a b i j

def coeff (E : Frame) (x : Point) (i j : Idx) := FieldTheory.Cartan.FieldVacuum.raw E i j x
def dcoeff (E : Frame) (x : Point) (i j k : Idx) : Point :=
  fun m => along E i (fun y => coeff E y j k m) x
def grad (E : Frame) (Γ : Connection) (x : Point) (i j : Idx) : Mat4 :=
  Matrix.of fun a b => along E i (fun y => potential Γ y j a b) x
def grad2 (E : Frame) (Γ : Connection) (x : Point) (i j k : Idx) : Mat4 :=
  Matrix.of fun a b => along E i (fun y => grad E Γ y j k a b) x
def rate (E : Frame) (Γ : Connection) (x : Point) (i j k : Idx) : Mat4 :=
  Matrix.of fun a b => along E i (fun y => strength E Γ y j k a b) x

private theorem sign_twice (a : Idx) (v : ℝ) : sign a * (sign a * v) = v := by
  unfold sign
  split <;> ring

private theorem along_const (E : Frame) (x : Point) (i a : Idx) (f : Point → ℝ) :
    along E i (fun y => sign a * f y) x = sign a * along E i f x := by
  unfold sign
  split <;> simp [along]

private theorem computed (E : Frame) (Γ : Connection) (x : Point) :
    strength E Γ x = form (potential Γ x) (grad E Γ x) (coeff E x) := by
  funext i j
  ext a b
  simp only [strength,form,grad,lie,Matrix.of_apply,Matrix.sub_apply,Matrix.add_apply,
    Matrix.mul_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,potential,along_const,
    curvature,coeff]
  rw [mul_add,Finset.mul_sum]
  rw [← Finset.sum_sub_distrib,add_sub_assoc,← Finset.sum_sub_distrib,mul_sub]
  congr 1
  apply Finset.sum_congr rfl
  intro m _
  change sign a * (sign m * (_ - sign m * FieldTheory.Cartan.FieldVacuum.raw E i j x m * _)) = _
  have h := sign_twice m (FieldTheory.Cartan.FieldVacuum.raw E i j x m)
  linear_combination -(sign a * Γ x m b a) * h

private theorem potential_limit (Γ : Connection) {x : Point} (t : Twice Γ x) (k a b : Idx) :
    DifferentiableAt ℝ (fderiv ℝ (fun y => potential Γ y k a b)) x := by
  have h := t.2 k b a
  simp only [potential,Matrix.of_apply,sign]
  split
  · simp only [neg_mul,one_mul]
    have e : fderiv ℝ (fun y => -Γ y k b a) = -fderiv ℝ (fun y => Γ y k b a) := by
      funext y
      rw [fderiv_fun_neg]
      rfl
    rw [e]
    exact h.neg
  · simpa using h

private theorem commutes (E : Frame) (Γ : Connection) {x : Point} (hr : FieldTheory.Cartan.FieldVacuum.RegularAt E x)
    (t : Twice Γ x) (i j k : Idx) :
    grad2 E Γ x i j k - grad2 E Γ x j i k =
      ∑ m, coeff E x i j m • grad E Γ x m k := by
  ext a b
  let f := fun y => potential Γ y k a b
  have h : DifferentiableAt ℝ (fderiv ℝ f) x := potential_limit Γ t k a b
  have near : ∀ᶠ y in 𝓝 x, HasFDerivAt f (fderiv ℝ f y) y := by
    filter_upwards [t.1 k b a] with y hy
    exact (hy.const_mul (sign a)).hasFDerivAt
  have sym := second_derivative_symmetric_of_eventually near h.hasFDerivAt (axis E i x) (axis E j x)
  have z : fderiv ℝ f x (VectorField.lieBracket ℝ (axis E i) (axis E j) x) =
      fderiv ℝ (fun y => fderiv ℝ f y (axis E j y)) x (axis E i x) -
      fderiv ℝ (fun y => fderiv ℝ f y (axis E i y)) x (axis E j x) := by
    rw [fderiv_clm_apply h ((hr.1 j).differentiableAt (by norm_num)),
        fderiv_clm_apply h ((hr.1 i).differentiableAt (by norm_num))]
    simp [VectorField.lieBracket,sym]
  rw [← FieldTheory.Cartan.FieldVacuum.expand_frame E x (VectorField.lieBracket ℝ (axis E i) (axis E j) x),map_sum] at z
  simp only [map_smul,smul_eq_mul] at z
  simp only [Matrix.sub_apply,Matrix.sum_apply,Matrix.smul_apply]
  exact z.symm

private theorem grad_diff (E : Frame) (Γ : Connection) {x : Point} (hr : FieldTheory.Cartan.FieldVacuum.RegularAt E x)
    (t : Twice Γ x) (j k a b : Idx) :
    DifferentiableAt ℝ (fun y => grad E Γ y j k a b) x := by
  exact (potential_limit Γ t k a b).clm_apply ((hr.1 j).differentiableAt (by norm_num))


private theorem da (E : Frame) (x : Point) (i : Idx)
    {f g : Point → ℝ} (a : DifferentiableAt ℝ f x) (b : DifferentiableAt ℝ g x) :
    along E i (fun y => f y + g y) x = along E i f x + along E i g x := by
  rw [along,fderiv_fun_add a b]; rfl
private theorem ds (E : Frame) (x : Point) (i : Idx)
    {f g : Point → ℝ} (a : DifferentiableAt ℝ f x) (b : DifferentiableAt ℝ g x) :
    along E i (fun y => f y - g y) x = along E i f x - along E i g x := by
  rw [along,fderiv_fun_sub a b]; rfl
private theorem dm (E : Frame) (x : Point) (i : Idx)
    {f g : Point → ℝ} (a : DifferentiableAt ℝ f x) (b : DifferentiableAt ℝ g x) :
    along E i (fun y => f y * g y) x = along E i f x * g x + f x * along E i g x := by
  simp only [along,fderiv_fun_mul a b,add_apply,
    smul_apply,smul_eq_mul]
  ring

private theorem dsum (E : Frame) (x : Point) (i : Idx)
    {f : Idx → Point → ℝ} (a : ∀ m, DifferentiableAt ℝ (f m) x) :
    along E i (fun y => ∑ m, f m y) x = ∑ m, along E i (f m) x := by
  simp only [along,fderiv_fun_sum (fun m _ => a m) (u := Finset.univ),
    sum_apply]

private theorem differentiates (E : Frame) (Γ : Connection) {x : Point}
    (hr : FieldTheory.Cartan.FieldVacuum.RegularAt E x) (t : Twice Γ x) (i j k a b : Idx) :
    DifferentiableAt ℝ (fun y => strength E Γ y j k a b) x ∧
    rate E Γ x i j k a b =
      dform (potential Γ x) (grad E Γ x) (grad2 E Γ x) (coeff E x) (dcoeff E x) i j k a b := by
  have p (u a b : Idx) : DifferentiableAt ℝ (fun y => potential Γ y u a b) x :=
    (t.1 u b a).self_of_nhds.const_mul _
  have c (u v m : Idx) : DifferentiableAt ℝ (fun y => coeff E y u v m) x :=
    FieldTheory.Cartan.FieldVacuum.draw E hr u v m
  have d := grad_diff E Γ hr t
  have m (u v : Idx) (n : Idx) := (p u a n).fun_mul (p v n b)
  have q (n : Idx) := (c j k n).fun_mul (p n a b)
  have M (u v : Idx) := DifferentiableAt.fun_sum (u := Finset.univ) (fun n _ => m u v n)
  have Q := DifferentiableAt.fun_sum (u := Finset.univ) (fun n _ => q n)
  simp only [rate,computed,form,dform,lie,Matrix.of_apply,Matrix.sub_apply,
    Matrix.add_apply,Matrix.mul_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  have D := (d j k a b).fun_sub (d k j a b)
  have H := (M j k).fun_sub (M k j)
  refine ⟨(D.fun_add H).fun_sub Q,?_⟩
  rw [ds E x i (D.fun_add H) Q,da E x i D H,ds E x i (d j k a b) (d k j a b),
    ds E x i (M j k) (M k j),dsum E x i (m j k),dsum E x i (m k j),dsum E x i q]
  simp only [dm E x i (p _ _ _) (p _ _ _),dm E x i (c _ _ _) (p _ _ _),
    Finset.sum_add_distrib,grad2,grad,dcoeff,Matrix.of_apply]
  abel


/-- Exterior covariant derivative in the moving frame, before cycling. -/
def row (E : Frame) (Γ : Connection) (x : Point) :=
  extD (potential Γ x) (strength E Γ x) (rate E Γ x) (coeff E x)

/-- No metric compatibility, torsion equation or Ricci equation enters
the moving-frame differential Bianchi identity. -/
theorem exterior {v : Single.Patch} (g : Single.regular v) {x : Point} (hx : x ∈ v.U)
    (t : Twice v.Γ x) (i j k : Idx) :
    row v.E v.Γ x i j k + row v.E v.Γ x j k i + row v.E v.Γ x k i j = 0 := by
  have hr : FieldTheory.Cartan.FieldVacuum.RegularAt v.E x :=
    ⟨g.2.2.2.1 x hx,g.2.2.2.2 x hx⟩
  have dr : rate v.E v.Γ x =
      dform (potential v.Γ x) (grad v.E v.Γ x) (grad2 v.E v.Γ x) (coeff v.E x) (dcoeff v.E x) := by
    funext i j k
    exact Matrix.ext fun a b => (differentiates v.E v.Γ hr t i j k a b).2
  unfold row
  rw [dr,computed]
  exact cyclic _ _ _ _ _ (commutes v.E v.Γ hr t)
    (fun e f g n => FieldTheory.Cartan.FieldVacuum.jacobi v.E hr e f g n) i j k

theorem curvature_diff {v : Single.Patch} (g : Single.regular v) {x : Point} (hx : x ∈ v.U)
    (t : Twice v.Γ x) (a b i j : Idx) :
    DifferentiableAt ℝ (fun y => curvature v.E v.Γ y a b i j) x := by
  have hr : FieldTheory.Cartan.FieldVacuum.RegularAt v.E x :=
    ⟨g.2.2.2.1 x hx,g.2.2.2.2 x hx⟩
  have h := (differentiates v.E v.Γ hr t 0 i j a b).1.const_mul (sign a)
  simpa only [strength, Matrix.of_apply,sign_twice] using h

/-- A lowered component of the uncycled expression. -/
theorem lowered {v : Single.Patch} (g : Single.regular v) {x : Point} (hx : x ∈ v.U)
    (e : Set.EqOn v.Γ (levi v.E) v.U) (i j k a b : Idx) :
    let R := curvature v.E v.Γ x
    sign a * row v.E v.Γ x i j k a b =
      along v.E i (fun y => curvature v.E v.Γ y a b j k) x -
        ∑ m, sign m * (v.Γ x i a m * R m b j k + v.Γ x i b m * R a m j k -
          (v.Γ x j k m - v.Γ x k j m) * R a b i m) := by
  dsimp only
  simp only [row,extD,rate,potential,strength,lie,Matrix.add_apply,Matrix.sub_apply,
    Matrix.of_apply,Matrix.mul_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    along_const,coeff]
  rw [mul_add,mul_add,sign_twice,← Finset.sum_sub_distrib,Finset.mul_sum,
    Finset.mul_sum,add_assoc,← Finset.sum_add_distrib,sub_eq_add_neg,← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro m _
  have hs : v.Γ x j k m - v.Γ x k j m =
      sign m * FieldTheory.Cartan.FieldVacuum.raw v.E j k x m := by
    rw [e hx]
    exact FieldTheory.Cartan.FieldVacuum.levi_solder v.E x j k m
  rw [hs,g.2.2.1 x hx i m a]
  unfold sign
  split <;> split <;> ring

end
end ConnectionIdentity

namespace CurvatureJet
noncomputable section
open Single FieldTheory.Cartan FieldTheory.Cartan.Contractions FieldTheory.Cartan.FieldVacuum
open TraceResponse (Algebraic Tensor)
open scoped Topology

def jet (E : Frame) (Γ : Connection) (x : Point) (e : Idx) : Curvature := fun a b i j =>
  along E e (fun y => curvature E Γ y a b i j) x -
  ∑ m, sign m * (Γ x e a m * curvature E Γ x m b i j +
    Γ x e b m * curvature E Γ x a m i j +
    Γ x e i m * curvature E Γ x a b m j +
    Γ x e j m * curvature E Γ x a b i m)

def adjust (R : Curvature) (G : Tensor) : Curvature := fun a b i j =>
  ∑ m, sign m * (G a m * R m b i j + G b m * R a m i j +
    G i m * R a b m j + G j m * R a b i m)

private theorem algebraic_adjust {R : Curvature} (r : Algebraic R) (G : Tensor) :
    Algebraic (adjust R G) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro a b i j
    unfold adjust
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro m _
    rw [r.1 m b,r.1 a m,r.1 a b m j,r.1 a b i m]
    ring
  · intro a b i j
    unfold adjust
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro m _
    rw [r.2.1 m b i j,r.2.1 a m i j,r.2.1 a b m j,r.2.1 a b i m]
    ring
  · intro a b i j
    unfold adjust
    apply Finset.sum_congr rfl
    intro m _
    rw [r.2.2.1 m b i j,r.2.2.1 a m i j,r.2.2.1 a b m j,r.2.2.1 a b i m]
    ring
  · intro a i j k
    unfold bianchiRow adjust
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro m _
    have c := r.2.2.2
    unfold bianchiRow at c
    linear_combination (sign m * G a m) * c m i j k + (sign m * G i m) * c a m j k +
      (sign m * G j m) * c a i m k + (sign m * G k m) * c a i j m

theorem algebraic_sub {R S : Curvature} (r : Algebraic R) (s : Algebraic S) :
    Algebraic (R - S) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro a b i j
    simp only [Pi.sub_apply]
    rw [r.1 a b i j,s.1 a b i j]
    ring
  · intro a b i j
    simp only [Pi.sub_apply]
    rw [r.2.1 a b i j,s.2.1 a b i j]
    ring
  · intro a b i j
    simp only [Pi.sub_apply]
    rw [r.2.2.1 a b i j,s.2.2.1 a b i j]
  · intro a i j k
    have p := r.2.2.2 a i j k
    have q := s.2.2.2 a i j k
    simp only [bianchiRow,Pi.sub_apply] at p q ⊢
    linear_combination p - q

def raw (R : Point → Curvature) (x v : Point) : Curvature :=
  fun a b i j => fderiv ℝ (fun y => R y a b i j) x v

private theorem algebraic_raw {R : Point → Curvature} {x : Point} (v : Point)
    (h : ∀ᶠ y in 𝓝 x, Algebraic (R y))
    (d : ∀ a b i j, DifferentiableAt ℝ (fun y => R y a b i j) x) :
    Algebraic (raw R x v) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro a b i j
    have he : (fun y => R y a b i j) =ᶠ[𝓝 x] (fun y => -R y b a i j) :=
      h.mono fun y hy => hy.1 a b i j
    unfold raw
    rw [he.fderiv_eq,fderiv_fun_neg]
    rfl
  · intro a b i j
    have he : (fun y => R y a b i j) =ᶠ[𝓝 x] (fun y => -R y a b j i) :=
      h.mono fun y hy => hy.2.1 a b i j
    unfold raw
    rw [he.fderiv_eq,fderiv_fun_neg]
    rfl
  · intro a b i j
    have he : (fun y => R y a b i j) =ᶠ[𝓝 x] (fun y => R y i j a b) :=
      h.mono fun y hy => hy.2.2.1 a b i j
    unfold raw
    rw [he.fderiv_eq]
  · intro a i j k
    have he : (fun y => R y a i j k + R y a j k i + R y a k i j) =ᶠ[𝓝 x] (fun _ => 0) :=
      h.mono fun y hy => hy.2.2.2 a i j k
    have p := he.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_fun_add (f := fun y => R y a i j k + R y a j k i) ((d a i j k).add (d a j k i)) (d a k i j),
      fderiv_fun_add (d a i j k) (d a j k i),fderiv_fun_const] at p
    exact congrArg (fun L : Point →L[ℝ] ℝ => L v) p

private theorem ricci_raw {R : Point → Curvature} {x : Point} (v : Point)
    (d : ∀ a b i j, DifferentiableAt ℝ (fun y => R y a b i j) x) (a b : Idx) :
    curvatureRicci (raw R x v) a b = fderiv ℝ (fun y => curvatureRicci (R y) a b) x v := by
  unfold curvatureRicci raw
  rw [fderiv_fun_sum (A := fun i y => FieldTheory.Cartan.lorentzSign i * R y i a i b)
    (fun i _ => (d i a i b).const_mul _),sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [fderiv_const_mul (d i a i b)]
  rfl

private theorem ricci_adjust (R : Curvature) {G : Tensor} (sk : ∀ i j, G i j = -G j i)
    (a b : Idx) :
    curvatureRicci (adjust R G) a b =
    ∑ m, sign m * (G a m * curvatureRicci R m b + G b m * curvatureRicci R a m) := by
  let L (s m : Idx) := sign s * sign m * G s m * R m a s b
  let P (s m : Idx) := sign m * (G a m * (sign s * R s m s b) + G b m * (sign s * R s a s m))
  calc
    _ = ∑ s, ∑ m, (L s m - L m s + P s m) := by
      unfold curvatureRicci adjust
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _
      unfold L P
      change sign s * _ = _
      rw [sk m s]
      ring
    _ = ∑ s, ∑ m, P s m := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [Finset.sum_comm (f := L), sub_self,zero_add]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro m _
      unfold curvatureRicci P
      simp only [← Finset.mul_sum,Finset.sum_add_distrib]
      rfl

end
end CurvatureJet

namespace CurvatureTransport
def defect (N : Idx → Curvature) (e i j a b : Idx) :=
  N e a b i j + N i a b j e + N j a b e i
end CurvatureTransport

namespace BianchiEvolution
noncomputable section
open Single ConnectionIdentity CurvatureJet CurvatureTransport
open FieldTheory.Cartan FieldTheory.Cartan.Contractions FieldTheory.Cartan.FieldVacuum
set_option maxHeartbeats 1200000

/-- Passing from exterior to tensor covariant derivatives. Torsion vanishes
because the connection is the one computed from the frame. -/
theorem bianchi {v : Patch} (g : regular v) (e : Set.EqOn v.Γ (levi v.E) v.U)
    {x : Point} (hx : x ∈ v.U) (t : Twice v.Γ x) (i j k a b : Idx) :
    defect (jet v.E v.Γ x) i j k a b = 0 := by
  have h := congrArg (fun M : Mat4 => sign a * M a b) (exterior g hx t i j k)
  simp only [Matrix.add_apply,Matrix.zero_apply,mul_zero,mul_add,lowered g hx e] at h
  unfold defect jet
  rw [← h]
  simp only [sub_eq_add_neg,← Finset.sum_neg_distrib]
  have regroup (x y z u v w : ℝ) :
      x + u + (y + v) + (z + w) = (x+y+z) + (u+v+w) := by ring
  rw [regroup,regroup]
  congr 1
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  rw [curvature_right v.E v.Γ x a b m k,curvature_right v.E v.Γ x a b m i,
    curvature_right v.E v.Γ x a b m j]
  ring

end
end BianchiEvolution

namespace HiddenConnection
open TraceResponse
def act (G T : Tensor) : Tensor := fun a b =>
  ∑ m, sign m * (G a m * T m b + G b m * T a m)

private theorem trace_act {G T : Tensor} (sk : ∀ i j, G i j = -G j i) :
    tr (act G T) = 0 := by
  have z (i : Idx) : G i i = 0 := by linarith [sk i i]
  norm_num [tr,act,sign,Fin.sum_univ_four,z,sk 1 0,sk 2 0,sk 3 0,sk 2 1,sk 3 1,sk 3 2]
  ring
end HiddenConnection

namespace CurvatureDynamics
open TraceResponse CurvatureJet
def Limit (p : Patch) (x : Point) :=
  ∀ i a b, DifferentiableAt ℝ (fderiv ℝ (fun y => p.Γ y i a b)) x

private theorem trace {v : Patch} (g : regular v) {x : Point} (hx : x ∈ v.U)
    (d : ∀ a b i j, DifferentiableAt ℝ (fun y => curvature v.E v.Γ y a b i j) x)
    (e : Idx) :
    along v.E e (scalarCurvature v) x = tr (curvatureRicci (jet v.E v.Γ x e)) := by
  have sk := g.2.2.1 x hx e
  let R := curvature v.E v.Γ
  let V := axis v.E e x
  have t : curvatureRicci (jet v.E v.Γ x e) =
      curvatureRicci (CurvatureJet.raw R x V) -
      HiddenConnection.act (v.Γ x e) (curvatureRicci (R x)) := by
    funext a b
    change curvatureRicci (CurvatureJet.raw R x V -
      CurvatureJet.adjust (R x) (v.Γ x e)) a b = _ - _
    rw [HiddenConnection.act,← CurvatureJet.ricci_adjust (R x) sk]
    simp only [curvatureRicci,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
  have diff (a : Idx) : DifferentiableAt ℝ (fun y => curvatureRicci (R y) a a) x :=
    DifferentiableAt.fun_sum fun m _ => (d m a m a).const_mul _
  have sub (A B : Tensor) : tr (A-B) = tr A - tr B := by
    simp only [tr,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
  rw [t,sub,HiddenConnection.trace_act sk,sub_zero]
  change fderiv ℝ (fun y => ∑ a, sign a * curvatureRicci (R y) a a) x V = _
  rw [fderiv_fun_sum (A := fun a y => sign a * curvatureRicci (R y) a a)
    (fun a _ => (diff a).const_mul _),sum_apply]
  apply Finset.sum_congr rfl
  intro a _
  rw [fderiv_const_mul (diff a),CurvatureJet.ricci_raw V d]
  rfl

end CurvatureDynamics

namespace Gravity
/-- Mixed components of G + ΛI. -/
def einsteinTensor (v : Patch) (H : ℝ) (x : Point) (s a : Idx) :=
  mixedRicci (curvature v.E v.Γ x) s a +
    if s = a then 3*H^2 - scalarCurvature v x / 2 else 0

end Gravity

def ExpandingCylinder.divergence (v : Single.Patch) (T : Point → Idx → Idx → ℝ) (p : Point) (j : Idx) :=
  ∑ i, (along v.E i (fun x => T x i j) p +
    ∑ k, (sign i * v.Γ p i k i * T p k j - sign k * v.Γ p i j k * T p i k))

namespace MetricTime
/-- The divergence of the mixed scalar term uses only its gradient.
Both connection contractions cancel identically for every connection. -/
theorem shift (v : Single.Patch) (T : Point → Idx → Idx → ℝ) (f : Point → ℝ)
    (p : Point) (j : Idx) (df : DifferentiableAt ℝ f p)
    (dt : ∀ i, DifferentiableAt ℝ (fun x => T x i j) p) :
    ExpandingCylinder.divergence v (fun x i k => (if i = k then f x else 0) + T x i k) p j =
      along v.E j f p + ExpandingCylinder.divergence v T p j := by
  have a (i : Idx) :
      along v.E i (fun x => (if i = j then f x else 0) + T x i j) p =
      (if i = j then along v.E j f p else 0) + along v.E i (fun x => T x i j) p := by
    by_cases h : i = j
    · subst i
      simp only [ite_true,along]
      rw [(df.hasFDerivAt.fun_add (dt j).hasFDerivAt).fderiv]
      rfl
    simp [h]
  have b (i : Idx) :
      ∑ k, (sign i * v.Γ p i k i * ((if k = j then f p else 0) + T p k j) -
        sign k * v.Γ p i j k * ((if i = k then f p else 0) + T p i k)) =
      ∑ k, (sign i * v.Γ p i k i * T p k j - sign k * v.Γ p i j k * T p i k) := by
    simp [mul_add,mul_ite,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  simp only [ExpandingCylinder.divergence,a,b,add_assoc]
  rw [Finset.sum_add_distrib]
  simp

end MetricTime

namespace FixedLambda
noncomputable section
open Single ConnectionIdentity CurvatureJet CurvatureTransport CurvatureDynamics
open FieldTheory.Cartan FieldTheory.Cartan.Contractions FieldTheory.Cartan.FieldVacuum
open ExpandingCylinder (divergence)
open Gravity (einsteinTensor)
open scoped Topology
set_option maxHeartbeats 1600000
/-- One local geometry with its Levi-Civita connection on a connected domain. The first derivative
of each connection coefficient is differentiable at every event. -/
structure Smooth (v : Patch) : Prop where
  reg : regular v
  levi : Set.EqOn v.Γ (levi v.E) v.U
  limit : ∀ x ∈ v.U, Limit v x
  conn : IsPreconnected v.U

/-- Einstein’s equation with source T and a cosmological function l on the domain of v. -/
def Sourced (v : Patch) (l : Point → ℝ) (T : Point → Idx → Idx → ℝ) : Prop :=
  ∀ x ∈ v.U, ∀ i j, einsteinTensor v 0 x i j + (if i = j then l x else 0) = T x i j

/-- The divergence of Ricci is half the rate of its trace. -/
private theorem contracted (N : Idx → Curvature) (alg : ∀ e, TraceResponse.Algebraic (N e))
    (cyc : ∀ e i j a b, defect N e i j a b = 0) (b : Idx) :
    2 * ∑ e, sign e * curvatureRicci (N e) e b = ∑ a, sign a * curvatureRicci (N b) a a := by
  have key : ∑ e, ∑ a, sign e * sign a * defect N b e a e a = 0 := by simp [cyc]
  have p (e a : Idx) : N e e a a b = - N e a e a b := (alg e).1 e a a b
  have q (e a : Idx) : N a e a b e = - N a e a e b := (alg a).2.1 e a b e
  simp only [defect,p,q,mul_add,Finset.sum_add_distrib] at key
  have x : ∑ e, ∑ a, sign e * sign a * N b e a e a = ∑ a, sign a * curvatureRicci (N b) a a := by
    rw [Finset.sum_comm]
    simp only [curvatureRicci,Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun e _ => ?_
    change _ = sign a * (sign e * _); ring
  have y : ∑ e, ∑ a, sign e * sign a * -N e a e a b = -∑ e, sign e * curvatureRicci (N e) e b := by
    simp only [curvatureRicci,Finset.mul_sum,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun a _ => ?_
    change _ = -(sign e * (sign a * _)); ring
  have z : ∑ e, ∑ a, sign e * sign a * -N a e a e b = -∑ e, sign e * curvatureRicci (N e) e b := by
    rw [Finset.sum_comm]
    simp only [curvatureRicci,Finset.mul_sum,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun a _ => ?_
    change _ = -(sign e * (sign a * _)); ring
  rw [x,y,z] at key
  linarith

private theorem flat {E : Frame} {f : Point → ℝ} {x : Point} (h : ∀ b, along E b f x = 0) :
    fderiv ℝ f x = 0 := by
  have z : (fderiv ℝ f x).comp (E x).toContinuousLinearMap = 0 := by
    apply ContinuousLinearMap.coe_injective
    refine (Pi.basisFun ℝ Idx).ext fun b => ?_
    simpa [Pi.basisFun_apply,along,FieldVacuum.axis] using h b
  ext y
  simpa using congrArg (fun T : Point →L[ℝ] ℝ => T ((E x).symm y)) z

private theorem ricci_diff {v : Patch} (g : regular v) {x : Point} (hx : x ∈ v.U)
    (t : Limit v x) (lev : Set.EqOn v.Γ (levi v.E) v.U) (a b : Idx) :
    DifferentiableAt ℝ (fun y => curvatureRicci (curvature v.E v.Γ y) a b) x :=
  DifferentiableAt.fun_sum fun m _ => (curvature_diff g hx (ofLimit g lev hx t) m a m b).const_mul _

private theorem scalar_diff {v : Patch} (g : regular v) {x : Point} (hx : x ∈ v.U)
    (t : Limit v x) (lev : Set.EqOn v.Γ (levi v.E) v.U) :
    DifferentiableAt ℝ (fun y => (-1/2) * scalarCurvature v y) x :=
  (show DifferentiableAt ℝ (scalarCurvature v) x from
    DifferentiableAt.fun_sum fun a _ => (ricci_diff g hx t lev a a).const_mul _).const_mul _

private theorem split (v : Patch) (i k : Idx) : (fun y => einsteinTensor v 0 y i k) = fun y =>
    (if i = k then (-1/2) * scalarCurvature v y else 0) +
      sign i * curvatureRicci (curvature v.E v.Γ y) i k := by
  funext y
  simp only [einsteinTensor,mixedRicci]
  split <;> ring

private theorem einstein_diff {v : Patch} (g : regular v) {x : Point} (hx : x ∈ v.U)
    (t : Limit v x) (lev : Set.EqOn v.Γ (levi v.E) v.U) (i k : Idx) :
    DifferentiableAt ℝ (fun y => einsteinTensor v 0 y i k) x := by
  rw [split]
  refine DifferentiableAt.fun_add ?_ ((ricci_diff g hx t lev i k).const_mul _)
  by_cases h : i = k
  · simpa only [h,ite_true] using scalar_diff g hx t lev
  · simp only [h,ite_false]; exact differentiableAt_const _

/-- The Einstein tensor has zero covariant divergence before any field equation is imposed. -/
theorem conserved {v : Patch} (g : regular v) (lev : Set.EqOn v.Γ (levi v.E) v.U)
    {x : Point} (hx : x ∈ v.U) (t : Limit v x) (j : Idx) :
    divergence v (einsteinTensor v 0) x j = 0 := by
  have w := ofLimit g lev hx t
  have d := curvature_diff g hx w
  have alg : ∀ᶠ y in 𝓝 x, TraceResponse.Algebraic (curvature v.E v.Γ y) :=
    (show ∀ᶠ y in 𝓝 x, y ∈ v.U from g.1.mem_nhds hx).mono
      fun _ hy => PatchConnection.ofPatch g lev hy
  have sk (e : Idx) : ∀ i k, v.Γ x e i k = -v.Γ x e k i := g.2.2.1 x hx e
  let ρ : Idx → Idx → Point → ℝ := fun a b y => curvatureRicci (curvature v.E v.Γ y) a b
  have dr (a b : Idx) : DifferentiableAt ℝ (ρ a b) x := ricci_diff g hx t lev a b
  have form (e : Idx) : jet v.E v.Γ x e =
      CurvatureJet.raw (curvature v.E v.Γ) x (FieldVacuum.axis v.E e x) -
      CurvatureJet.adjust (curvature v.E v.Γ x) (v.Γ x e) := rfl
  have algJ (e : Idx) : TraceResponse.Algebraic (jet v.E v.Γ x e) := by
    rw [form]
    exact CurvatureJet.algebraic_sub (CurvatureJet.algebraic_raw _ alg d)
      (CurvatureJet.algebraic_adjust alg.self_of_nhds _)
  have ric (e a b : Idx) : curvatureRicci (jet v.E v.Γ x e) a b = along v.E e (ρ a b) x -
      ∑ m, sign m * (v.Γ x e a m * ρ m b x + v.Γ x e b m * ρ a m x) := by
    have sub (A B : Curvature) : curvatureRicci (A-B) a b =
        curvatureRicci A a b - curvatureRicci B a b := by
      simp only [curvatureRicci,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
    rw [form,sub,CurvatureJet.ricci_raw _ d,CurvatureJet.ricci_adjust _ (sk e)]
    rfl
  have c := contracted _ algJ (BianchiEvolution.bianchi g lev hx w) j
  have tr : ∑ a, sign a * curvatureRicci (jet v.E v.Γ x j) a a =
      along v.E j (scalarCurvature v) x := (CurvatureDynamics.trace g hx d j).symm
  rw [tr] at c
  let f : Point → ℝ := fun y => (-1/2) * scalarCurvature v y
  have df : DifferentiableAt ℝ f x := scalar_diff g hx t lev
  have ds : DifferentiableAt ℝ (scalarCurvature v) x :=
    DifferentiableAt.fun_sum fun a _ => (dr a a).const_mul _
  have da : along v.E j f x = (-1/2) * along v.E j (scalarCurvature v) x := by
    simp only [along,f,fderiv_const_mul ds]; rfl
  have eq : einsteinTensor v 0 = fun y i k => (if i = k then f y else 0) + sign i * ρ i k y := by
    funext y i k
    exact congrFun (split v i k) y
  have sh := MetricTime.shift v (fun y i k => sign i * ρ i k y) f x j df
    fun i => (dr i j).const_mul _
  rw [eq,sh,da]
  have b : divergence v (fun y i k => sign i * ρ i k y) x j =
      ∑ e, sign e * curvatureRicci (jet v.E v.Γ x e) e j := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ric,mul_sub,sub_eq_add_neg,Finset.mul_sum,← Finset.sum_neg_distrib]
    congr 1
    · simp only [along,fderiv_const_mul (dr i j)]; rfl
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [sk i k i]; ring
  rw [b]
  linarith

/-- With a differentiable source T, its covariant divergence is the rate of the cosmological
function along the frame. -/
theorem exchange {v : Patch} (s : Smooth v) {l : Point → ℝ} {T : Point → Idx → Idx → ℝ}
    (eq : Sourced v l T) {x : Point} (hx : x ∈ v.U)
    (dT : ∀ i j, DifferentiableAt ℝ (fun y => T y i j) x) (j : Idx) :
    DifferentiableAt ℝ l x ∧ divergence v T x j = along v.E j l x := by
  have near : ∀ᶠ y in 𝓝 x, y ∈ v.U := s.reg.1.mem_nhds hx
  have dG (i k : Idx) := einstein_diff s.reg hx (s.limit x hx) s.levi i k
  have dl : DifferentiableAt ℝ l x := ((dT 0 0).fun_sub (dG 0 0)).congr_of_eventuallyEq
    (near.mono fun y hy => by
      change l y = T y 0 0 - einsteinTensor v 0 y 0 0
      rw [← eq y hy 0 0]; simp)
  refine ⟨dl,?_⟩
  have e (i k : Idx) : (fun y => T y i k) =ᶠ[𝓝 x]
      (fun y => (if i = k then l y else 0) + einsteinTensor v 0 y i k) :=
    near.mono fun y hy => by change T y i k = _; rw [← eq y hy i k,add_comm]
  have sh := MetricTime.shift v (einsteinTensor v 0) l x j dl (fun i => dG i j)
  rw [conserved s.reg s.levi hx (s.limit x hx),add_zero] at sh
  rw [← sh]
  simp only [divergence,along]
  refine Finset.sum_congr rfl fun i _ => ?_
  have at_x (i k : Idx) : T x i k = (if i = k then l x else 0) + einsteinTensor v 0 x i k :=
    (e i k).self_of_nhds
  rw [(e i j).fderiv_eq]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by rw [at_x k j,at_x i k]

/-- The cosmological function is constant exactly when the source is conserved. -/
theorem matter {v : Patch} (s : Smooth v) {l : Point → ℝ} {T : Point → Idx → Idx → ℝ}
    (eq : Sourced v l T) (dT : ∀ x ∈ v.U, ∀ i j, DifferentiableAt ℝ (fun y => T y i j) x) :
    (∃ c, ∀ x ∈ v.U, l x = c) ↔ ∀ x ∈ v.U, ∀ j, divergence v T x j = 0 := by
  constructor
  · rintro ⟨c,h⟩ x hx j
    rw [(exchange s eq hx (dT x hx) j).2]
    have n : l =ᶠ[𝓝 x] fun _ => c := Filter.mem_of_superset (s.reg.1.mem_nhds hx) h
    rw [along,n.fderiv_eq]; simp
  · intro h
    exact s.reg.1.exists_is_const_of_fderiv_eq_zero s.conn
      (fun x hx => (exchange s eq hx (dT x hx) 0).1.differentiableWithinAt)
      (fun x hx => flat fun j => by rw [← (exchange s eq hx (dT x hx) j).2,h x hx j])

end
end FixedLambda
end
end Entropic.Lorentzian
