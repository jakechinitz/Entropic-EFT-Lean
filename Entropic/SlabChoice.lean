import Entropic.SlabFlight
import Entropic.SlabLoss

/-! Q.11 and H.15 with an explicit choice of register cut and cadence. -/
noncomputable section
namespace Entropic.SlabChoice
open GraphRecord SlabBounds SlabFlight SlabLoss FiniteModel RenewalAlphabet ClosureRoot
open Finset Filter Topology
open scoped InnerProductSpace
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {η a b : ℝ}

def amp (η : ℝ) (n : ℕ) (i : Residual n) := Real.sqrt (prob η n i)

/-- Each record need only have the specified Schmidt form. The bases
and their alignment may change arbitrarily from step to step. -/
structure Active (η : ℝ) (E F : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] where
  small : Residual 5 → E
  large : Residual 8 → E
  left : Residual 5 → F
  right : Residual 8 → F
  hs : Orthonormal ℂ small
  hl : Orthonormal ℂ large
  hx : Orthonormal ℂ left
  hy : Orthonormal ℂ right
  γ : ℂ
  calibration : γ = overlap small large left right (amp η 5) (amp η 8)

theorem weights (η : ℝ) (n : ℕ) (i : Residual n) : amp η n i ^ 2 = prob η n i := by
  have hz := Z_pos η
  exact Real.sq_sqrt (by unfold prob; positivity)

def mark (R : Active η E F) :=
  R.γ

theorem visibility (h : ClosureStationary η) (R : Active η E F) : ‖mark R‖ < 1/250 := by
  rw [mark,R.calibration]
  refine five_eight h R.hs R.hx R.hl R.hy ?_ (weights η 8)
  simp_rw [weights]
  exact normalized η 5

def flyU (a b : ℝ) := u (axis a b) (1*angle a b)
def flyV (a b : ℝ) := v (off a b) (1*angle a b)

theorem fly_bounds (hb : Box a b) :
    ‖flyU a b‖^2 + ‖flyV a b‖^2 = 1 ∧ 0.05 < ‖flyV a b‖^2 ∧ ‖flyV a b‖^2 < 0.07 := by
  have H := flight hb 1
  unfold flyU flyV
  exact ⟨H.1,by rw [H.2]; exact transition hb⟩

/-- Reset after each H.15 interval with independent fresh factors,
tracing both sides of the auxiliary cut for the geometry observable. -/
theorem active_limit (h : ClosureStationary η) (hb : Box a b)
    (R : ℕ → Active η E F) (s : Data) :
    (∀ n, size (run (flyU a b) (flyV a b) (fun i => mark (R i)) s n) ≤ 0.91^n * size s) ∧
    Tendsto (fun n => size (run (flyU a b) (flyV a b) (fun i => mark (R i)) s n))
      atTop (𝓝 0) :=
  relax s (fly_bounds hb).1 (fly_bounds hb).2 (fun i => (visibility h (R i)).le)

/-- Even seven residual registers have insufficient rank to hide the
difference. No hypothesis about their probability spectrum is needed. -/
theorem shortfall {I : Type*} [Fintype I] (h : ClosureStationary η)
    (hi : Fintype.card I ≤ 105^7)
    {l : I → E} {x : I → F} {r : Residual 8 → E} {y : Residual 8 → F}
    (hl : Orthonormal ℂ l) (hx : Orthonormal ℂ x)
    (hr : Orthonormal ℂ r) (hy : Orthonormal ℂ y)
    {c : I → ℝ} (hc : ∑ i, c i ^ 2 = 1) :
    ‖overlap l r x y c (amp η 8)‖ < 1 := by
  have he := rank_cap hl hx hr hy hc (by positivity : 0 ≤ (2/147:ℝ)^8)
    (fun j => (weights η 8 j).le.trans (diffuse h 8 j))
  have hk : (Fintype.card I:ℝ) ≤ 105^7 := by exact_mod_cast hi
  nlinarith

theorem split (η : ℝ) {m n : ℕ} (z : Residual (m+n)) :
    prob η (m+n) z =
    prob η m (fun i => z.1 (Fin.castAdd n i),fun i => z.2 (Fin.castAdd n i)) *
    prob η n (fun i => z.1 (Fin.natAdd m i),fun i => z.2 (Fin.natAdd m i)) := by
  simp only [prob,cost,Fin.sum_univ_add,pow_add,Nat.cast_add]
  rw [add_div,mul_add,Real.exp_add]
  ring

/-- A common eight-slot preparation realizes unit overlap if the inactive
slots are allowed as spectators and the two sets of Schmidt frames agree. -/
theorem common {l : Residual 8 → E} {x : Residual 8 → F}
    (hl : Orthonormal ℂ l) (hx : Orthonormal ℂ x) (η : ℝ) :
    overlap l l x x (amp η 8) (amp η 8) = 1 := by
  classical
  unfold overlap
  have e (i : Residual 8) :
      ∑ j, (amp η 8 j : ℂ) * (⟪l j,l i⟫_ℂ * ⟪x j,x i⟫_ℂ) = amp η 8 i := by
    rw [sum_eq_single i]
    · simp [inner_self_eq_norm_sq_to_K,hl.1 i,hx.1 i]
    · intro j _ hji
      simp [hl.2 hji]
    · simp
  simp_rw [e,← sq,← Complex.ofReal_pow,weights]
  rw [← Complex.ofReal_sum,normalized,Complex.ofReal_one]

end Entropic.SlabChoice
