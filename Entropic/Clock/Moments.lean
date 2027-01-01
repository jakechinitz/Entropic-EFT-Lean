import Entropic.Clock.Correlations

/-! The complete ordered moment recursion of the two-dimensional model.
The basis consists of the vacuum and the centered boundary insertion.
Its metric is diag(1,variance). -/
noncomputable section
namespace Entropic.Clock.Slab
variable {K : Kernel}

def realize (K : Kernel) (u v : ℝ) := u • ground K + v • source K

theorem read (h : Indefinite K) (u v : ℝ) : eval K (realize K u v) = u := by
  have eq (x y : State) (a b : ℝ) :
      eval K (a • x + b • y) = a * eval K x + b * eval K y := by
    simp [eval,dot]; ring
  have e : eval K (ground K) = 1 := div_self (size_pos h).ne'
  rw [realize,eq,e,centered h]; ring

theorem realize_insert (K : Kernel) (u v : ℝ) :
    insert K (realize K u v) = realize K (variance K*v) (u+asym K*v) := by
  have e (x y : State) : insert K (u • x + v • y) = u • insert K x + v • insert K y := by
    ext <;> simp [insert] <;> ring
  rw [realize,realize,e,source,binary]
  ext <;> simp <;> ring

theorem evolution_linear (K : Kernel) (n : ℕ) (u v : ℝ) (x y : State) :
    evolve K n (u • x + v • y) = u • evolve K n x + v • evolve K n y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [evolve,ih]
    ext <;> simp [applyK] <;> ring

theorem realize_evolve (h : Indefinite K) (n : ℕ) (u v : ℝ) :
    evolve K n (realize K u v) = realize K u (ratio K ^ n * v) := by
  rw [realize,realize,evolution_linear,stationary h,source_time h,smul_smul,mul_comm v]

def coordinates (K : Kernel) : List ℕ → State
  | [] => (0,1)
  | n::ns =>
    let w := coordinates K ns
    (variance K*(ratio K ^ n*w.2), w.1 + asym K*(ratio K ^ n*w.2))

theorem expand (h : Indefinite K) (ns : List ℕ) :
    run K ns = realize K (coordinates K ns).1 (coordinates K ns).2 := by
  induction ns with
  | nil => simp [run,coordinates,realize]
  | cons n ns ih => rw [run,ih,realize_evolve h,realize_insert]; rfl

theorem all_moments (h : Indefinite K) (ns : List ℕ) :
    moment K ns = (coordinates K ns).1 := by rw [moment,expand h,read h]

theorem three (h : Indefinite K) (m n : ℕ) :
    moment K [m,n] = asym K * corr K (m+n) := by
  rw [all_moments h,decay h,pow_add]; simp [coordinates]; ring

theorem four (h : Indefinite K) (l m n : ℕ) :
    moment K [l,m,n] = corr K l * corr K n + (asym K)^2 * corr K (l+m+n) := by
  simp only [all_moments h,coordinates,decay h,pow_add]; ring

/-- The normalized inner product on the two boundary amplitudes. -/
def inner (K : Kernel) (v w : State) := dot v w / size K

theorem symmetric (K : Kernel) (x y : State) : inner K (applyK K x) y = inner K x (applyK K y) := by
  simp [inner,dot,applyK]; ring

theorem norm_formula (h : Indefinite K) (u v a b : ℝ) :
    inner K (realize K u v) (realize K a b) = u*a + variance K*v*b := by
  have l := read h a b
  have r := read h (variance K*b) (a+asym K*b)
  rw [← realize_insert] at r
  have e (y : State) :
      inner K (realize K u v) y = u*eval K y + v*eval K (insert K y) := by
    simp [inner,realize,eval,dot,source,insert]; ring
  rw [e,l,r]; ring

end Entropic.Clock.Slab
