import Entropic.Foundations.Dynamics
import Entropic.Propagation

/-! Two helicity labels per nonzero momentum in a discrete collection.
The scalar field amplitude is normalized to the TT Hessian. -/
noncomputable section
namespace Entropic.Foundations.Bose
open Lorentzian.Symbol Propagation MeasureTheory Filter Topology
open scoped InnerProductSpace

variable {ι : Type} [DecidableEq ι]

def fieldOp (w : Spectrum ι) (Z : ℝ) (i : ι) : Core ι →ₗ[ℂ] Core ι :=
  (Real.sqrt (weight (w.freq i) Z) : ℂ) • (create i + lower i)

def source (w : Spectrum ι) (Z : ℝ) (i : ι) :=
  embed (fieldOp w Z i (vacuum ι))

theorem source_eq (w : Spectrum ι) (Z : ℝ) (i : ι) :
    source w Z i = (Real.sqrt (weight (w.freq i) Z) : ℂ) • embed (ket (step i)) := by
  simp only [source,fieldOp,LinearMap.smul_apply,LinearMap.add_apply,vacuum_create,vacuum_lower,add_zero,map_smul]

theorem heat_ket (w : Spectrum ι) {s : ℝ} (hs : 0 ≤ s) (n : Occ ι) :
    heat w s hs (embed (ket n)) =
      (Real.exp (-energy w.freq n * s) : ℂ) • embed (ket n) := by
  apply lp.ext
  funext m
  change (Real.exp (-energy w.freq m * s) : ℂ) * (embed (ket n)) m =
    (Real.exp (-energy w.freq n * s) : ℂ) * (embed (ket n)) m
  rw [embed_apply]
  by_cases e : n = m
  · rw [e]
  simp [ket,e]

omit [DecidableEq ι] in
theorem heat_smul (w : Spectrum ι) {s : ℝ} (hs : 0 ≤ s) (z : ℂ) (ψ : Space ι) :
    heat w s hs (z • ψ) = z • heat w s hs ψ := by
  apply lp.ext
  funext n
  change (Real.exp (-energy w.freq n * s) : ℂ) * (z * ψ n) =
    z * ((Real.exp (-energy w.freq n * s) : ℂ) * ψ n)
  ring

def twoPoint (w : Spectrum ι) (Z : ℝ) (i j : ι) (t : ℝ) :=
  ⟪source w Z i,heat w |t| (abs_nonneg t) (source w Z j)⟫_ℂ

theorem two_point (w : Spectrum ι) {Z : ℝ} (hz : 0 < Z) (i j : ι) (t : ℝ) :
    twoPoint w Z i j t = if i = j then (cov (w.freq i) Z t : ℂ) else 0 := by
  rw [twoPoint,source_eq,source_eq,heat_smul,heat_ket,inner_smul_left,
    inner_smul_right,inner_smul_right,orthogonal,Complex.conj_ofReal,energy_step]
  by_cases e : i = j
  · subst j
    simp only [ite_true,mul_one,cov,Complex.ofReal_mul]
    rw [← mul_assoc,← pow_two,← Complex.ofReal_pow,
      Real.sq_sqrt (weight_positive (w.pos i) hz).le]
  have ne : step i ≠ step j := by
    intro h
    have d := congrArg (fun v : Occ ι => v i) h
    simp [step,e] at d
  simp [e,ne]

structure Momenta (K : Type) where
  p : K → V
  nonzero : ∀ k, p k ≠ 0
  null : ∀ k, dot (p k) (p k) = 0
  positive : ∀ k, 0 < p k 0
  distinct : Function.Injective p

variable {K : Type} [DecidableEq K]

def gravitons (P : Momenta K) : Spectrum (K × Bool) where
  freq a := |P.p a.1 0|
  pos a := abs_pos.mpr (null_time (P.nonzero a.1) (P.null a.1))

/-- Equality with the actual prior lattice theorem, for any nonzero
real TT polarization used to fix the field normalization. -/
theorem vacuum_from_lattice (P : Momenta K) (k : K) (b : Bool)
    {h : S} (tt : TT (P.p k) h) (hn : h ≠ 0) (ω : ℝ) :
    Tendsto (fun ε => (((-4 * Propagation.action ε (frequency (P.p k) ω) h)⁻¹ : ℝ) : ℂ))
      (𝓝[≠] 0) (𝓝 (∫ t : ℝ, twoPoint (gravitons P) (normSq h) (k,b) (k,b) t *
        Complex.exp (-(ω * Complex.I * t)))) := by
  simp only [two_point _ (norm_positive hn),ite_true]
  exact regge_covariance (P.nonzero k) (P.null k) tt hn ω

end Entropic.Foundations.Bose
