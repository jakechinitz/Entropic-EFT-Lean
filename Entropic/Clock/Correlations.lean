import Entropic.Clock.Spectrum

/-! Centered occupation of the refined boundary. These are transfer
matrix correlators with ground-state boundary conditions. No Gaussian
measure or oscillator algebra occurs in their definition. -/
noncomputable section
namespace Entropic.Clock.Slab
variable {K : Kernel}
def size (K : Kernel) := dot (ground K) (ground K)
def eval (K : Kernel) (v : State) := dot (ground K) v / size K
def occupation (v : State) : State := (0,v.2)
def mean (K : Kernel) := eval K (occupation (ground K))
def variance (K : Kernel) := mean K * (1-mean K)
def asym (K : Kernel) := 1-2*mean K
def insert (K : Kernel) (v : State) : State := (-mean K*v.1,(1-mean K)*v.2)
def source (K : Kernel) := insert K (ground K)
def corr (K : Kernel) (n : ℕ) := eval K (insert K (evolve K n (source K)))

theorem size_eq (K : Kernel) : size K = K.b^2 + t K^2 := by simp [size,dot,ground,sq]
theorem size_pos (h : Indefinite K) : 0 < size K := by
  rw [size_eq]; exact add_pos (sq_pos_of_pos h.b) (sq_pos_of_pos (t_pos h))

theorem mean_eq (K : Kernel) : mean K = t K ^2 / size K := by
  simp [mean,eval,occupation,dot,ground,sq]

theorem mean_bounds (h : Indefinite K) : 0 < mean K ∧ mean K < 1 := by
  rw [mean_eq]
  refine ⟨div_pos (sq_pos_of_pos (t_pos h)) (size_pos h),(div_lt_one (size_pos h)).mpr ?_⟩
  rw [size_eq]; linarith [sq_pos_of_pos h.b]

theorem variance_pos (h : Indefinite K) : 0 < variance K :=
  mul_pos (mean_bounds h).1 (sub_pos.mpr (mean_bounds h).2)

theorem source_eq (h : Indefinite K) :
    source K = (K.b*t K/size K) • excited K := by
  have p := (size_pos h).ne'
  ext <;> simp [source,insert,ground,mean_eq,excited] <;> field_simp
  all_goals rw [size_eq]; ring

theorem source_time (h : Indefinite K) (n : ℕ) :
    evolve K n (source K) = (ratio K)^n • source K := by
  rw [source_eq h,propagate (excitation_eigen K),smul_smul,ratio,mul_comm]

theorem centered (h : Indefinite K) : eval K (source K) = 0 := by
  rw [source_eq h]
  simp [eval,ground,excited,dot,(size_pos h).ne']
  ring

theorem equal_time (h : Indefinite K) : eval K (insert K (source K)) = variance K := by
  have p := (size_pos h).ne'
  simp only [eval,source,insert,dot,ground,variance,mean_eq]
  field_simp
  rw [size_eq]; ring

theorem decay (h : Indefinite K) (n : ℕ) : corr K n = variance K * ratio K ^ n := by
  rw [corr,source_time h,← equal_time h]
  simp only [eval,insert,dot,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem anticorrelation (h : Indefinite K) : corr K 1 < 0 := by
  rw [decay h,pow_one]; exact mul_neg_of_pos_of_neg (variance_pos h) (ratio_bounds h).2

theorem paired_decay (h : Indefinite K) (n : ℕ) :
    corr K (2*n) = variance K * Real.exp (-gap K * n) := by
  rw [decay h,pow_mul,gap,neg_neg,mul_comm (Real.log _),Real.exp_nat_mul,
    Real.exp_log (attenuation h).1]

/-- Any number of ordered insertions, given by successive time gaps. -/
def run (K : Kernel) : List ℕ → State
  | [] => source K
  | n::ns => insert K (evolve K n (run K ns))
def moment (K : Kernel) (gaps : List ℕ) := eval K (run K gaps)

theorem two (K : Kernel) (n : ℕ) : moment K [n] = corr K n := rfl

theorem binary (K : Kernel) (v : State) :
    insert K (insert K v) = variance K • v + asym K • insert K v := by
  ext <;> simp [insert,variance,asym] <;> ring

theorem collapse (K : Kernel) (ns : List ℕ) :
    moment K (0::0::ns) = variance K * moment K ns + asym K * moment K (0::ns) := by
  simp only [moment,run,evolve,binary,eval,dot,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem non_gaussian (h : Indefinite K) :
    ¬ (moment K [0,0] = 0 ∧ moment K [0,0,0] = 3 * variance K ^ 2) := by
  rintro ⟨a,b⟩
  rw [collapse K [0],two,decay h,pow_zero,mul_one,a,mul_zero,add_zero] at b
  nlinarith [sq_pos_of_pos (variance_pos h)]

end Entropic.Clock.Slab
