import Entropic.Clock.Moments

/-! Reflection on time strings of centered boundary insertions. For
site reflection, even a transfer with a negative eigenvalue works.
Moving the reflecting plane by half a layer tests a different form. -/
noncomputable section
namespace Entropic.Clock.Slab
open Foundations.Transfer
open scoped ComplexConjugate
variable {K : Kernel}

theorem move_insert (K : Kernel) (x y : State) :
    inner K (insert K x) y = inner K x (insert K y) := by
  simp [inner,insert,dot]; ring

theorem swap_time (h : Indefinite K) (n : ℕ) (l r : List ℕ) :
    inner K (evolve K n (run K l)) (run K r) = inner K (run K l) (evolve K n (run K r)) := by
  simp only [expand h,realize_evolve h,norm_formula h]; ring

theorem reflection (h : Indefinite K) (l r : List ℕ) (n : ℕ) :
    moment K (l.reverse ++ n::r) = inner K (run K l) (evolve K n (run K r)) := by
  induction l generalizing n r with
  | nil =>
    simp only [List.reverse_nil,List.nil_append,moment,run,source]
    rw [move_insert]; rfl
  | cons m l ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,ih]
    conv_rhs => rw [run,move_insert]
    exact (swap_time h m l (n::r)).symm

abbrev Word := ℕ × List ℕ
def reflected (K : Kernel) (x y : Word) : ℂ :=
  moment K (x.2.reverse ++ (x.1+y.1)::y.2)
def left (K : Kernel) (x : Word) := (coordinates K x.2).1
def right (K : Kernel) (x : Word) := ratio K ^ x.1 * (coordinates K x.2).2

theorem factor (h : Indefinite K) (x y : Word) :
    reflected K x y = ((left K x * left K y + variance K * right K x * right K y : ℝ) : ℂ) := by
  simp only [reflected,reflection h,expand h,realize_evolve h,norm_formula h,left,right,pow_add]
  congr 1; ring

theorem positive (h : Indefinite K) : Positive (reflected K) := by
  intro n x z
  let a (f : Word → ℝ) := ∑ i, z i * (f (x i) : ℂ)
  have e : form (reflected K) x z =
      conj (a (left K)) * a (left K) + (variance K : ℂ) * (conj (a (right K)) * a (right K)) := by
    unfold a form
    rw [map_sum,map_sum,Finset.sum_mul,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [factor h]
    simp only [map_mul,Complex.conj_ofReal,Complex.ofReal_add,Complex.ofReal_mul]
    ring
  have norm (z : ℂ) : conj z * z = ((z.re^2 + z.im^2 : ℝ) : ℂ) := by
    apply Complex.ext <;> simp only [Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im] <;> ring
  rw [e,norm,norm,← Complex.ofReal_mul,← Complex.ofReal_add,Complex.ofReal_re,Complex.ofReal_im]
  have p := variance_pos h
  exact ⟨by positivity,rfl⟩

theorem marked (h : Indefinite K) (g : ℝ) {η : ℝ} (e : 8*η < 49) :
    Positive (decorated 21 (markWeight g η) (reflected K)) :=
  (marked_criterion g e _).mpr (positive h)

end Entropic.Clock.Slab
