import Entropic.RenewalAlphabet

/-! Any rational probability at the stationary parameter has a denominator
dividing the number of top-shell records. No choice of a numerical tolerance. -/
noncomputable section
namespace Entropic.RenewalOdds
open RenewalAlphabet Polynomial Finset

variable {Ω : Type} [Fintype Ω] {x : ℝ}

def mass (k : Ω → ℕ) (s : Finset Ω) (y : ℝ) := ∑ z ∈ s, y^k z

theorem odds_all {s : Finset Ω} {a b : ℕ} {k : Ω → ℕ}
    (hx : Transcendental ℤ x)
    (eq : (b:ℝ) * mass k s x = (a:ℝ) * mass k univ x) :
    (∀ j, b * (s.filter (fun z => k z = j)).card =
      a * (univ.filter (fun z => k z = j)).card) ∧
    ∀ y : ℝ, (b:ℝ)*mass k s y = (a:ℝ)*mass k univ y := by
  have he : C (b:ℤ) * enumerator k s = C (a:ℤ) * enumerator k univ := by
    apply (transcendental_iff_injective.mp hx)
    simpa [enumerator, mass, map_sum] using eq
  constructor
  · intro j
    have h := congrArg (fun p : ℤ[X] => p.coeff j) he
    simp only [coeff_C_mul,coeff_count] at h
    exact_mod_cast h
  · intro y
    have h := congrArg (aeval y : ℤ[X] →ₐ[ℤ] ℝ) he
    simpa [enumerator,mass,map_sum] using h

/-- Thus the probability a/b in lowest terms requires b|d^n. -/
theorem denominator {a b n d : ℕ} (hx : Transcendental ℤ x)
    (cop : Nat.Coprime b a) (s : Finset (Block n d))
    (eq : (b:ℝ)*mass (fun z => cost z.1) s x =
      (a:ℝ)*mass (fun z : Block n d => cost z.1) univ x) : b ∣ d^n := by
  have h := (odds_all hx eq).1 (n*170)
  rw [top_count] at h
  exact cop.dvd_of_dvd_mul_left ⟨_, h.symm⟩

/-- The same deterministic partition works at every temperature if
it works exactly at any transcendental base. -/
theorem robust {A : Type} [Fintype A] [DecidableEq A] (hx : Transcendental ℤ x)
    {k : Ω → ℕ} {f : Ω → A} (h : Fair k x f) (y : ℝ) : Fair k y f := by
  intro a
  have h₀ : (Fintype.card A:ℝ) * mass k (univ.filter (fun z => f z = a)) x =
      ((1:ℕ):ℝ)*mass k univ x := by simpa [mass] using h a
  simpa [mass] using (odds_all hx h₀).2 y

/-- Even decoders chosen after seeing the calibration cannot improve
their exactly fair alphabet by pooling multiple slots. -/
theorem exact_bits {n b : ℕ} (hx : Transcendental ℤ x) :
    ((∃ f : Block n 48 → Fin (2^b), Fair (fun z => cost z.1) x f) ↔ b ≤ 4*n) ∧
    ((∃ f : Block n 24 → Fin (2^b), Fair (fun z => cost z.1) x f) ↔ b ≤ 3*n) := by
  exact ⟨bits hx (t := 4) (r := 3) (by decide) (by decide),
    bits hx (t := 3) (r := 3) (by decide) (by decide)⟩

end Entropic.RenewalOdds
