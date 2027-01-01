/- Adapted from emad-ii/physics, b073039c750e2f1dab7c817eacd229f091495a7a.
Copyright (c) 2026 Emad Mostaque. MIT license in third_party/emad-physics/LICENSE. -/
import Entropic.Lorentzian.Geometry
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! Curvature at one event. Samples use the same tetrad. Ricci must be
supplied, or fixed independently by a vacuum equation. -/
namespace Entropic.Lorentzian
open FieldTheory.Cartan FieldTheory.Cartan.Contractions
namespace PatchConnection
def P : Fin 6 → Idx × Idx := ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]

private theorem pairs {K L : Curvature} (kl : SkewLeft K) (kr : SkewRight K)
    (ll : SkewLeft L) (lr : SkewRight L)
    (h : ∀ p q, K (P p).1 (P p).2 (P q).1 (P q).2 = L (P p).1 (P p).2 (P q).1 (P q).2) : K = L := by
  have ex : ∀ a b : Idx, a < b → ∃ p, P p = (a,b) := by decide
  have right (a b : Idx) (s : a < b) (i j : Idx) : K a b i j = L a b i j := by
    obtain ⟨p,hp⟩ := ex a b s
    have g (i j : Idx) (t : i < j) : K a b i j = L a b i j := by
      obtain ⟨q,hq⟩ := ex i j t
      simpa [hp,hq] using h p q
    rcases lt_trichotomy i j with t | t | t
    · exact g i j t
    · subst t; linarith [kr a b i i,lr a b i i]
    · rw [kr,lr,g j i t]
  funext a b i j
  rcases lt_trichotomy a b with s | s | s
  · exact right a b s i j
  · subst s; linarith [kl a a i j,ll a a i j]
  · rw [kl,ll,right b a s]

end PatchConnection
namespace TidalSample
noncomputable section
open TraceResponse (Tensor Algebraic)
open FieldTheory.Cartan FieldTheory.Cartan.Contractions
open scoped Matrix
set_option maxHeartbeats 2200000

abbrev Values := Fin 10 → ℝ

def slope (R : Curvature) (n i j : Idx) := R i 0 j n + R i n j 0

def sample (R : Curvature) : Values :=
  ![R 1 0 1 0, R 1 0 2 0, R 1 0 3 0, R 2 0 2 0, R 2 0 3 0,
    slope R 1 2 2, slope R 1 2 3, slope R 2 3 3, slope R 2 3 1, slope R 3 1 1]

private theorem kernel {R : Curvature} (h : Algebraic R)
    (c : curvatureRicci R = 0) (v : sample R = 0) : R = 0 := by
  obtain ⟨l,r,p,b⟩ := h
  have z (a i j : Idx) : R a a i j = 0 := by linarith only [l a a i j]
  have w (a k i : Idx) : R a k i i = 0 := by linarith only [r a k i i]
  have flip (a k i j : Idx) : R k a j i = R a k i j := by rw [l,r,neg_neg]
  have A (a k : Idx) : curvatureRicci R a k = 0 := congrFun (congrFun c a) k
  have B (i : Fin 10) : sample R i = 0 := congrFun v i
  have a00 := A 0 0; have a01 := A 0 1; have a02 := A 0 2; have a03 := A 0 3
  have a11 := A 1 1; have a12 := A 1 2; have a13 := A 1 3
  have a22 := A 2 2; have a23 := A 2 3; have a33 := A 3 3
  norm_num [curvatureRicci,Fin.sum_univ_four,FieldTheory.Cartan.lorentzSign,z,w]
    at a00 a01 a02 a03 a11 a12 a13 a22 a23 a33
  have e11 : R 1 0 1 0 = 0 := B 0
  have e12 : R 1 0 2 0 = 0 := B 1
  have e13 : R 1 0 3 0 = 0 := B 2
  have e22 : R 2 0 2 0 = 0 := B 3
  have e23 : R 2 0 3 0 = 0 := B 4
  have u : R 2 0 2 1 + R 2 1 2 0 = 0 := B 5
  have t : R 2 0 3 1 + R 2 1 3 0 = 0 := B 6
  have m : R 3 0 3 2 + R 3 2 3 0 = 0 := B 7
  have n : R 3 0 1 2 + R 3 2 1 0 = 0 := B 8
  have o : R 1 0 1 3 + R 1 3 1 0 = 0 := B 9
  have j := b 0 1 2 3
  unfold bianchiRow at j
  rw [r 0 2 3 1] at j
  rw [flip 0 1 0 1] at e11
  rw [flip 0 1 0 2] at e12
  rw [flip 0 1 0 3] at e13
  rw [flip 0 2 0 2] at e22
  rw [flip 0 2 0 3] at e23
  rw [p 2 1,flip 0 2 1 2] at u
  rw [p 2 1,flip 0 2 1 3,flip 0 3 1 2] at t
  rw [p 3 2,flip 0 3 2 3] at m
  rw [p 3 2,l 3 0,flip 0 1 2 3] at n
  rw [p 1 3,l 1 0] at o
  rw [flip 0 1 0 1,flip 0 2 0 2,flip 0 3 0 3] at a00
  rw [flip 0 2 1 2,flip 0 3 1 3] at a01
  rw [l 1 0,flip 0 3 2 3] at a02
  rw [l 1 0,l 2 0] at a03
  rw [flip 1 2 1 2,flip 1 3 1 3] at a11
  rw [flip 1 3 2 3] at a12
  rw [l 2 1] at a13
  rw [flip 2 3 2 3] at a22
  have s : ∀ x y : Fin 6, R (PatchConnection.P x).1 (PatchConnection.P x).2
      (PatchConnection.P y).1 (PatchConnection.P y).2 = 0 := by
    intro x y
    wlog hxy : x ≤ y generalizing x y
    · rw [p]; exact this y x (le_of_not_ge hxy)
    fin_cases x <;> fin_cases y <;>
      norm_num at hxy <;> norm_num [PatchConnection.P] <;>
      linarith only [a00,a01,a02,a03,a11,a12,a13,a22,a23,a33,e11,e12,e13,e22,e23,u,t,m,n,o,j]
  exact PatchConnection.pairs l r (by intro a k i q; simp) (by intro a k i q; simp) s

/-- The twenty independent measurements determine every component. -/
theorem complete {R S : Curvature} (r : Algebraic R) (s : Algebraic S) :
    curvatureRicci R = curvatureRicci S ∧ sample R = sample S ↔ R = S := by
  constructor
  · rintro ⟨c,v⟩
    apply sub_eq_zero.mp
    refine kernel (CurvatureJet.algebraic_sub r s) ?_ ?_
    · have e : curvatureRicci (R-S) = curvatureRicci R - curvatureRicci S := by
        funext i j
        simp only [curvatureRicci,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
      rw [e,c,sub_self]
    have e : sample (R-S) = sample R - sample S := by
      funext i
      fin_cases i <;> norm_num [sample,slope] <;> ring
    rw [e,v,sub_self]
  · rintro rfl; exact ⟨rfl,rfl⟩


/-- Upper triangular coordinates in the plane order 01, 02, 03, 12, 13, 23.
The two mixed entries with thirds come from the 0123 cyclic identity. -/
def blocks (C : Tensor) (v : Values) : Fin 6 → Fin 6 → ℝ :=
  let a := v 7/2 - C 0 2
  let b := -(v 9/2)
  let c := (v 6 + 2*v 8)/3
  let d := v 5/2
  let e := (2*v 6 + v 8)/3
  let f := v 9/2 - C 0 3
  let g := (v 6 - v 8)/3
  let h := C 0 1 - v 5/2
  let k := v 7/2
  let u := C 0 0 - v 0 - v 3
  let x := (C 1 1 + C 2 2 - C 3 3 - C 0 0)/2 + v 0 + v 3
  let y := (C 1 1 - C 2 2 + C 3 3 + C 0 0)/2 - v 3
  let z := (-C 1 1 + C 2 2 + C 3 3 + C 0 0)/2 - v 0
  ![![v 0, v 1, v 2, a, b, c],
    ![v 1, v 3, v 4, d, e, f],
    ![v 2, v 4, u, g, h, k],
    ![a, d, g, x, v 4 + C 2 3, -v 2 - C 1 3],
    ![b, e, h, v 4 + C 2 3, y, v 1 + C 1 2],
    ![c, f, k, -v 2 - C 1 3, v 1 + C 1 2, z]]

def plane : Idx → Idx → Fin 6 :=
  ![![0,0,1,2], ![0,0,3,4], ![1,3,0,5], ![2,4,5,0]]

def orientation (i j : Idx) : ℝ :=
  if i < j then 1 else if j < i then -1 else 0

/-- Construct an algebraic curvature tensor with the given Ricci tensor and ten tidal measurements.
-/
def decode (C : Tensor) (v : Values) : Curvature := fun i j k l =>
  (orientation i j * orientation k l) * blocks C v (plane i j) (plane k l)

-- The cyclic sum is a four-form once pair exchange and skew hold.
private theorem cyclic {R : Curvature} (l : SkewLeft R) (r : SkewRight R)
    (p : ∀ a b c d, R a b c d = R c d a b) (base : bianchiRow R 0 1 2 3 = 0)
    (a b c d : Idx) : bianchiRow R a b c d = 0 := by
  induction n : 3*a.val + 2*b.val + c.val using Nat.strong_induction_on
      generalizing a b c d with
  | h n ih =>
    have h₁ : bianchiRow R a b c d = -bianchiRow R b a c d := by
      unfold bianchiRow
      rw [l a b,p a c,l d b,p a d,r b c a d]
      ring
    rcases lt_trichotomy a b with ab | ab | ab
    case inr.inl => subst b; linarith only [h₁]
    case inr.inr =>
      change b.val < a.val at ab
      rw [h₁,ih (3*b.val+2*a.val+c.val) (by omega) b a c d rfl,neg_zero]
    have h₂ : bianchiRow R a b c d = -bianchiRow R a c b d := by
      unfold bianchiRow
      rw [r a b c d,r a c d b,r a d b c]
      ring
    rcases lt_trichotomy b c with bc | bc | bc
    case inr.inl => subst c; linarith only [h₂]
    case inr.inr =>
      change c.val < b.val at bc
      rw [h₂,ih (3*a.val+2*c.val+b.val) (by omega) a c b d rfl,neg_zero]
    have h₃ : bianchiRow R a b c d = -bianchiRow R a b d c := by
      unfold bianchiRow
      rw [r a b c d,r a c d b,r a d b c]
      ring
    rcases lt_trichotomy c d with cd | cd | cd
    case inr.inl => subst d; linarith only [h₃]
    case inr.inr =>
      change d.val < c.val at cd
      rw [h₃,ih (3*a.val+2*b.val+d.val) (by omega) a b d c rfl,neg_zero]
    have sorted : ∀ i j k l : Idx, i < j → j < k → k < l →
        i = 0 ∧ j = 1 ∧ k = 2 ∧ l = 3 := by decide
    obtain ⟨rfl,rfl,rfl,rfl⟩ := sorted a b c d ab bc cd
    exact base

private theorem valid (C : Tensor) (v : Values) : Algebraic (decode C v) := by
  have s : ∀ i j, plane i j = plane j i := by decide
  have q (i j : Idx) : orientation i j = -orientation j i := by
    rcases lt_trichotomy i j with e|e|e
    · simp [orientation,e,not_lt.mpr e.le]
    · simp [orientation,e]
    · simp [orientation,e,not_lt.mpr e.le]
  have l : SkewLeft (decode C v) := by
    intro i j k m
    rw [decode,decode,s i j,q i j,neg_mul,neg_mul]
  have r : SkewRight (decode C v) := by
    intro i j k m
    rw [decode,decode,s k m,q k m,mul_neg,neg_mul]
  have p (i j k m : Idx) : decode C v i j k m = decode C v k m i j := by
    have f (a b : Fin 6) : blocks C v a b = blocks C v b a := by
      fin_cases a <;> fin_cases b <;> rfl
    rw [decode,decode,mul_comm (orientation i j),f]
  refine ⟨l,r,p,cyclic l r p ?_⟩
  norm_num [bianchiRow,decode,orientation,plane,blocks]
  ring

/-- At the algebraic level every symmetric Ricci tensor allows every choice of the ten tidal
measurements. -/
theorem realize (C : Tensor) (v : Values) (h : ∀ i j, C i j = C j i) :
    Algebraic (decode C v) ∧ curvatureRicci (decode C v) = C ∧ sample (decode C v) = v := by
  refine ⟨valid C v,?_,?_⟩
  · funext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [curvatureRicci,FieldTheory.Cartan.lorentzSign,Fin.sum_univ_four,
        decode,orientation,plane,blocks,h 1 0,h 2 0,h 3 0,h 2 1,h 3 1,h 3 2] <;> ring
  · funext i
    fin_cases i <;> norm_num [sample,slope,decode,orientation,plane,blocks] <;> ring

theorem recover {R : Curvature} (r : Algebraic R) : decode (curvatureRicci R) (sample R) = R := by
  have s (a b : Idx) : curvatureRicci R a b = curvatureRicci R b a := by
    unfold curvatureRicci
    exact Finset.sum_congr rfl fun i _ => by rw [r.2.2.1 i a i b]
  obtain ⟨v,c,t⟩ := realize _ (sample R) s
  exact (complete v r).mp ⟨c,t⟩


/-- Finite boosts in one coordinate direction. The last five readings
use transverse axes, which stay fixed by that boost. -/
def screen (R : Curvature) (s : ℝ) (n i j : Idx) : ℝ :=
  Real.cosh s ^ 2 * R i 0 j 0 + Real.sinh s * Real.cosh s * slope R n i j +
    Real.sinh s ^ 2 * R i n j n

def finite (R : Curvature) (s : ℝ) : Values :=
  ![R 1 0 1 0, R 1 0 2 0, R 1 0 3 0, R 2 0 2 0, R 2 0 3 0,
    screen R s 1 2 2, screen R s 1 2 3, screen R s 2 3 3,
    screen R s 2 3 1, screen R s 3 1 1]

open Real
/-- Ricci and the five rest entries determine the even part of each transverse measurement. One
boost gives the remaining odd part. -/
theorem single {R S : Curvature} (r : Algebraic R) (q : Algebraic S)
    (c : curvatureRicci R = curvatureRicci S) {s : ℝ} (hs : s ≠ 0) :
    finite R s = finite S s ↔ R = S := by
  constructor
  · intro e
    have a : R 1 0 1 0 = S 1 0 1 0 := congrFun e 0
    have b : R 1 0 2 0 = S 1 0 2 0 := congrFun e 1
    have d : R 1 0 3 0 = S 1 0 3 0 := congrFun e 2
    have f : R 2 0 2 0 = S 2 0 2 0 := congrFun e 3
    have g : R 2 0 3 0 = S 2 0 3 0 := congrFun e 4
    have p : R 3 0 3 0 = S 3 0 3 0 ∧ R 3 0 1 0 = S 3 0 1 0 ∧
        R 2 1 2 1 = S 2 1 2 1 ∧ R 2 1 3 1 = S 2 1 3 1 ∧ R 3 2 3 2 = S 3 2 3 2 ∧
        R 3 2 1 2 = S 3 2 1 2 ∧ R 1 3 1 3 = S 1 3 1 3 := by
      rw [← recover r,← recover q,c]
      norm_num [decode,TidalSample.blocks,TidalSample.orientation,
        TidalSample.plane,sample,a,b,d,f,g]
    obtain ⟨p0,p1,p2,p3,p4,p5,p6⟩ := p
    have t (A M N D : ℝ) :
        cosh s ^ 2 * A + sinh s * cosh s * M + sinh s ^ 2 * D =
        cosh s ^ 2 * A + sinh s * cosh s * N + sinh s ^ 2 * D ↔ M = N := by
      have z : sinh s*cosh s ≠ 0 := mul_ne_zero (Real.sinh_ne_zero.mpr hs) (Real.cosh_pos s).ne'
      simp only [add_left_inj,add_right_inj,mul_right_inj' z]
    apply (TidalSample.complete r q).mp
    refine ⟨c,?_⟩
    have j := congrFun e 5; have k := congrFun e 6; have l := congrFun e 7
    have m := congrFun e 8; have n := congrFun e 9
    norm_num [finite,screen,a,f,g,p0,p1,p2,p3,p4,p5,p6,t] at j k l m n
    simp only [sample,a,b,d,f,g,j,k,l,m,n]
  · rintro rfl; rfl

/-- On a smooth Levi-Civita patch the decoder recovers actual frame curvature. -/
theorem patch {v : Single.Patch} (g : FixedLambda.Smooth v)
    {x : FieldVacuum.Point} (hx : x ∈ v.U) :
    let R := FieldVacuum.curvature v.E v.Γ x
    decode (curvatureRicci R) (sample R) = R :=
  recover (PatchConnection.ofPatch g.reg g.levi hx)

end
end TidalSample
end Entropic.Lorentzian
