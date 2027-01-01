import Entropic.QuietRenewal
import Entropic.RenewalMass
import Mathlib.Analysis.InnerProductSpace.Orthonormal

/-! Common cut between the renewed registers and their purifiers.
Schmidt coordinates may be chosen separately on the two branches. -/
noncomputable section
namespace Entropic.GraphRecord
open Finset FiniteModel ClosureRoot RenewalAlphabet RenewalRate Real
open scoped InnerProductSpace
variable {E F I J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [Fintype I] [Fintype J]

/-- Inner product of two purifications in their own Schmidt bases. -/
def overlap (u : I → E) (v : J → E) (x : I → F) (y : J → F)
    (a : I → ℝ) (b : J → ℝ) : ℂ :=
  ∑ i, (a i : ℂ) * ∑ j, (b j : ℂ) * (⟪v j,u i⟫_ℂ * ⟪y j,x i⟫_ℂ)

theorem row (u : E) (x : F) (hu : ‖u‖ = 1) (hx : ‖x‖ = 1)
    {v : J → E} {y : J → F} (hv : Orthonormal ℂ v) (hy : Orthonormal ℂ y)
    (b : J → ℝ) {B : ℝ} (hB : 0 ≤ B) (hb : ∀ j, |b j| ≤ B) :
    ‖∑ j, (b j : ℂ) * (⟪v j,u⟫_ℂ * ⟪y j,x⟫_ℂ)‖ ≤ B := by
  have H := hv.sum_inner_products_le (s := univ) u
  have G := hy.sum_inner_products_le (s := univ) x
  rw [hu,one_pow] at H
  rw [hx,one_pow] at G
  apply (norm_sum_le _ _).trans
  apply le_trans (b := B * ∑ j, ‖⟪v j,u⟫_ℂ‖ * ‖⟪y j,x⟫_ℂ‖)
  · rw [mul_sum]
    apply sum_le_sum
    intro j _
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hb _) (by positivity)
  · have h := sum_mul_sq_le_sq_mul_sq univ (fun j => ‖⟪v j,u⟫_ℂ‖) (fun j => ‖⟪y j,x⟫_ℂ‖)
    have ht := h.trans (mul_le_mul H G (by positivity) zero_le_one)
    exact mul_le_of_le_one_right hB (by nlinarith)

/-- A short Schmidt expansion bounds visibility against a diffuse one. -/
theorem rank_cap {u : I → E} {x : I → F} {v : J → E} {y : J → F}
    (hu : Orthonormal ℂ u) (hx : Orthonormal ℂ x)
    (hv : Orthonormal ℂ v) (hy : Orthonormal ℂ y)
    {a : I → ℝ} {b : J → ℝ} (ha : ∑ i, a i ^ 2 = 1)
    {P : ℝ} (hp : 0 ≤ P) (hb : ∀ j, b j ^ 2 ≤ P) :
    ‖overlap u v x y a b‖ ^ 2 ≤ Fintype.card I * P := by
  have h : ‖overlap u v x y a b‖ ≤ (∑ i, |a i|)*√P := by
    unfold overlap
    apply (norm_sum_le _ _).trans
    rw [sum_mul]
    apply sum_le_sum
    intro i _
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      (row _ _ (hu.1 i) (hx.1 i) hv hy b (sqrt_nonneg _) (fun j => by
        simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt (hb j))) (abs_nonneg _)
  have hh := sum_mul_sq_le_sq_mul_sq univ (fun i => |a i|) (fun _ => (1:ℝ))
  simp only [mul_one,sq_abs,ha,one_pow,sum_const,card_univ,nsmul_eq_mul,one_mul] at hh
  apply (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
  rw [mul_pow,Real.sq_sqrt hp]
  exact mul_le_mul_of_nonneg_right hh hp

/-- Q.11 places the Gibbs weight of 16 microstates on each residual state. -/
abbrev Residual (n : ℕ) := (Fin n → Fin 35) × (Fin n → Fin 3)

def prob (η : ℝ) (n : ℕ) (z : Residual n) :=
  (16:ℝ)^n * (Real.exp (-η * ((cost z.1:ℝ)/3)) / Z η ^ n)

theorem card (n : ℕ) : Fintype.card (Residual n) = 105^n := by
  simp [Residual]
  rw [← mul_pow]
  rfl

theorem normalized (η : ℝ) (n : ℕ) : ∑ z, prob η n z = 1 := by
  have he := RenewalMass.normalized η n
  simp only [Fintype.sum_prod_type, sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,← mul_sum,Nat.cast_pow,Nat.cast_ofNat,StationaryFactor.base,
    ← Real.exp_nat_mul] at he
  simp only [Residual,prob,Fintype.sum_prod_type,sum_const,card_univ,Fintype.card_fun,
    Fintype.card_fin,nsmul_eq_mul,← mul_sum,Nat.cast_pow,Nat.cast_ofNat]
  rw [← mul_assoc,← mul_pow,show (16:ℝ)*3 = 48 by norm_num]
  have e (k : ℕ) : -η*((k:ℝ)/3) = k*(-η/3) := by ring
  simp_rw [e]
  exact he

theorem diffuse {η : ℝ} (h : ClosureStationary η) (n : ℕ) (z : Residual n) :
    prob η n z ≤ (2/147:ℝ)^n := by
  obtain ⟨j,_,he⟩ := shell_index z.1
  rw [prob,he]
  push_cast
  have hh := mul_le_mul_of_nonneg_left (atom_le h n j) (show 0 ≤ (16:ℝ)^n by positivity)
  rw [← mul_pow,show (16:ℝ)*(1/1176) = 2/147 by norm_num] at hh
  exact hh

theorem five_eight {η : ℝ} (h : ClosureStationary η)
    {u : Residual 5 → E} {x : Residual 5 → F}
    {v : Residual 8 → E} {y : Residual 8 → F}
    (hu : Orthonormal ℂ u) (hx : Orthonormal ℂ x)
    (hv : Orthonormal ℂ v) (hy : Orthonormal ℂ y)
    {a : Residual 5 → ℝ} {b : Residual 8 → ℝ}
    (ha : ∑ i, a i ^ 2 = 1) (hb : ∀ j, b j ^ 2 = prob η 8 j) :
    ‖overlap u v x y a b‖ < 1/250 := by
  have hh := rank_cap hu hx hv hy ha (by positivity : 0 ≤ (2/147:ℝ)^8)
    (fun j => (hb j).le.trans (diffuse h 8 j))
  rw [card] at hh
  push_cast at hh
  nlinarith

end Entropic.GraphRecord
