import Entropic.Clock.Slab
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Bridge from Q.11b angular packets to the finite transfer. An angle
for a nonincident simplex is zero. Simplex costs include volume and any
log fugacity with its sign. -/
noncomputable section
namespace Entropic.Clock.Angular
open Real Slab
variable {H C : Type} [Fintype H] [Fintype C]

def budget (spatial : Bool) := if spatial then π else 2*π
def channels (spatial : Bool) : ℕ := if spatial then 1 else 3

def packet (b target : ℝ) (θ : C → ℝ) :=
  Real.exp (b*target) * ∏ c, Real.exp (-b * θ c)

def weight (b : ℝ) (side : H → Bool) (θ : H → C → ℝ) (cost : C → ℝ) :=
  (∏ h, (packet b (budget (side h)) (θ h)) ^ channels (side h)) *
  ∏ c, Real.exp (-cost c)

theorem packet_eq (b target : ℝ) (θ : C → ℝ) :
    packet b target θ = Real.exp (b*(target - ∑ c, θ c)) := by
  rw [packet,← Real.exp_sum,← Finset.mul_sum,← Real.exp_add]
  congr 1; ring

theorem weight_eq (b : ℝ) (side : H → Bool) (θ : H → C → ℝ) (cost : C → ℝ) :
    weight b side θ cost = Real.exp (b * ∑ h, (channels (side h):ℝ) *
      (budget (side h) - ∑ c, θ h c) - ∑ c, cost c) := by
  simp only [weight,packet_eq,← Real.exp_nat_mul,← Real.exp_sum,← Real.exp_add,
    Finset.sum_neg_distrib,sub_eq_add_neg]
  congr 1
  rw [Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

def localCost (b : ℝ) (side : H → Bool) (θ : H → C → ℝ) (cost : C → ℝ) (c : C) :=
  -b * (∑ h, (channels (side h):ℝ)*θ h c) - cost c

def typed (f : C → Bool) (x y : ℝ) (c : C) := if f c then x else y
def number (f : C → Bool) (v : Bool) := (Finset.univ.filter fun c => f c = v).card

theorem total (f : C → Bool) (x y : ℝ) :
    ∑ c, typed f x y c = (number f true:ℝ)*x + (number f false:ℝ)*y := by
  have e (c : C) : typed f x y c =
      (if f c = true then x else 0) + (if f c = false then y else 0) := by
    cases q : f c <;> simp [typed,q]
  simp only [e,Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,number]

def parameters (b x y : ℝ) : Couplings := ⟨b*π,6*b*π,x,y⟩

theorem from_packets (b : ℝ) (side : H → Bool) (θ : H → C → ℝ) (cost : C → ℝ)
    (kind : C → Bool) (x y : ℝ) (r m : ℕ)
    (geo : ∀ c, localCost b side θ cost c = typed kind x y c)
    (hs : number side true = 20+6*r) (hm : number side false = 40+4*r+4*m)
    (hx : number kind true = 10+3*r) (hy : number kind false = 10+2*m) :
    weight b side θ cost = Real.exp (logWeight (parameters b x y) r m) := by
  have e (h : H) : (channels (side h):ℝ) * budget (side h) = typed side π (6*π) h := by
    cases q : side h <;> norm_num [channels,budget,typed,q]
    ring
  have l : ∑ c, localCost b side θ cost c = ∑ c, typed kind x y c :=
    Finset.sum_congr rfl (fun c _ => geo c)
  simp only [localCost,Finset.sum_sub_distrib,← Finset.mul_sum,total,hx,hy] at l
  rw [weight_eq]
  congr 1
  simp only [mul_sub,Finset.sum_sub_distrib,e,total,hs,hm,logWeight,parameters]
  simp only [Finset.mul_sum] at l ⊢
  simp only [neg_mul,Finset.sum_neg_distrib] at l
  rw [Finset.sum_comm (f := fun h c => b*((channels (side h):ℝ)*θ h c))]
  push_cast at l ⊢
  linear_combination l

end Entropic.Clock.Angular
