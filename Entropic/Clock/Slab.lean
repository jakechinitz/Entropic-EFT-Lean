import Entropic.Foundations.Decoration
import Mathlib.Tactic.LinearCombination

/-! Two boundary types in the finite staircase plus one-move cutoff.
The finite orbit inventory is checked separately in tools/clock_slabs.py.
Every label used on the boundary is held fixed in the marked version. -/
noncomputable section
namespace Entropic.Clock.Slab
open Real

structure Kernel where
  a : ℝ
  b : ℝ
  d : ℝ

def det (K : Kernel) := K.a * K.d - K.b^2
def quad (K : Kernel) (x y : ℝ) := K.a*x^2 + 2*K.b*x*y + K.d*y^2

structure Indefinite (K : Kernel) : Prop where
  a : 0 < K.a
  b : 0 < K.b
  d : 0 < K.d
  sign : det K < 0

/-- After absorbing the simplex angle sums, volume costs and fugacities,
the coefficients multiply the spatial half-turns, mixed full-turns,
and the two types of simplices. -/
structure Couplings where
  spatial : ℝ
  mixed : ℝ
  s41 : ℝ
  s32 : ℝ

/-- r counts refined boundaries. m=0 for a seed and m=1 for a move. -/
def logWeight (g : Couplings) (r m : ℝ) :=
  (20+6*r)*g.spatial + (40+4*r+4*m)*g.mixed +
  (10+3*r)*g.s41 + (10+2*m)*g.s32

def base (g : Couplings) := Real.exp (logWeight g 0 0)
def tilt (g : Couplings) := Real.exp (6*g.spatial + 4*g.mixed + 3*g.s41)
def move (g : Couplings) := Real.exp (4*g.mixed + 2*g.s32)

theorem factors (g : Couplings) (r m : ℕ) :
    Real.exp (logWeight g r m) = base g * tilt g ^ r * move g ^ m := by
  rw [base,tilt,move,← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add]
  congr 1; unfold logWeight; ring

inductive Scheme where
  | marked
  | quotient

/-- The sum of reciprocal stabilizer orders for a fixed size.
Here each pair is (stabilizer order, number of classes). -/
def mass (l : List (ℕ × ℕ)) : ℝ := (l.map fun p => (p.2:ℝ)/p.1).sum

def counts (s : Scheme) (r : ℕ) : ℝ × ℝ :=
  match s, r with
  | .marked, 0 => (120,1800)
  | .marked, 1 => (120,1872)
  | .marked, _ => (120,1944)
  | .quotient, 0 => (mass [(1,1)],mass [(1,12),(2,3)])
  | .quotient, 1 => (mass [(1,4),(2,1)],mass [(1,56),(2,12),(4,2)])
  | .quotient, _ => (mass [(1,5)],mass [(1,75),(2,6)])

def sumWeight (s : Scheme) (g : Couplings) (r : ℕ) :=
  (counts s r).1 * Real.exp (logWeight g r 0) + (counts s r).2 * Real.exp (logWeight g r 1)

def reduced (s : Scheme) (u : ℝ) : Kernel :=
  ⟨(counts s 0).1 + (counts s 0).2*u,
   (counts s 1).1 + (counts s 1).2*u,
   (counts s 2).1 + (counts s 2).2*u⟩

theorem marked_det (u : ℝ) : det (reduced .marked u) = -(72*u)^2 := by
  norm_num [det,reduced,counts]; ring

theorem quotient_det (u : ℝ) :
    det (reduced .quotient u) = -(61 + 1668*u + 11413*u^2)/4 := by
  norm_num [det,reduced,counts,mass]; ring

theorem signs (s : Scheme) {u : ℝ} (hu : 0 < u) : Indefinite (reduced s u) := by
  cases s
  · constructor
    · norm_num [reduced,counts]; positivity
    · norm_num [reduced,counts]; positivity
    · norm_num [reduced,counts]; positivity
    rw [marked_det]; exact neg_neg_of_pos (by positivity)
  · constructor
    · norm_num [reduced,counts,mass]; positivity
    · norm_num [reduced,counts,mass]; positivity
    · norm_num [reduced,counts,mass]; positivity
    rw [quotient_det,neg_div]; exact neg_neg_of_pos (by positivity)

/-- Common normalization and arbitrary independent positive boundary
factors, including sqrt of the two boundary automorphism orders. -/
def scale (z x y : ℝ) (K : Kernel) : Kernel :=
  ⟨z*x^2*K.a,z*x*y*K.b,z*y^2*K.d⟩
def kernel (s : Scheme) (g : Couplings) (x y : ℝ) : Kernel :=
  ⟨x^2*sumWeight s g 0,x*y*sumWeight s g 1,y^2*sumWeight s g 2⟩

theorem reduce (s : Scheme) (g : Couplings) (x y : ℝ) :
    kernel s g x y = scale (base g) x (y * tilt g) (reduced s (move g)) := by
  have h (r : ℕ) : sumWeight s g r = base g * tilt g ^ r *
      ((counts s r).1 + (counts s r).2 * move g) := by
    unfold sumWeight
    have a := factors g r 0
    have b := factors g r 1
    simp only [Nat.cast_zero,pow_zero,Nat.cast_one,pow_one] at a b
    rw [a,b]; ring
  simp only [kernel,h,scale,reduced]
  congr 1 <;> ring

theorem native (s : Scheme) (g : Couplings) {x y : ℝ} (p : 0 < x) (q : 0 < y) :
    Indefinite (kernel s g x y) := by
  rw [reduce]
  have t : 0 < y * tilt g := mul_pos q (Real.exp_pos _)
  have z : 0 < base g := Real.exp_pos _
  obtain ⟨a,b,d,n⟩ := signs s (u := move g) (Real.exp_pos _)
  constructor
  · exact mul_pos (by positivity) a
  · exact mul_pos (by positivity) b
  · exact mul_pos (by positivity) d
  have e (K : Kernel) (w r t : ℝ) : det (scale w r t K) = (w*r*t)^2 * det K := by
    unfold det scale; ring
  rw [e]; exact mul_neg_of_pos_of_neg (by positivity) n

theorem one_step {K : Kernel} (h : Indefinite K) : quad K K.b (-K.a) < 0 := by
  rw [show quad K K.b (-K.a) = K.a * det K by unfold quad det; ring]
  exact mul_neg_of_pos_of_neg h.a h.sign

end Entropic.Clock.Slab
