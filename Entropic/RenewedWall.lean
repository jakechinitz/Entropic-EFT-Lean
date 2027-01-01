import Entropic.ExactRenewal
import Entropic.WaveWords
import Mathlib.Data.ZMod.Basic

/-! A test coupling, not a consequence of renewal alone.
Units are detector sectors. There are q sectors in one turn. -/
noncomputable section
namespace Entropic.RenewedWall
open RenewalAlphabet StationaryFactor FiniteModel

def phase (x : ℝ) (b : ℕ → ℤ) : ℕ → ℝ
  | 0 => x
  | n+1 => 2*phase x b n + b n

/-- The fractional part after a reflection is completely unaffected
by the renewal. It is a phase observable at q times the base frequency. -/
theorem fine (x : ℝ) (b : ℕ → ℤ) (n : ℕ) :
    Int.fract (phase x b n) = Int.fract (2^n*x) := by
  induction n with
  | zero => simp [phase]
  | succ n ih =>
    rw [phase, Int.fract_add_intCast, pow_succ', mul_assoc]
    have step (y : ℝ) : Int.fract (2*y) = Int.fract (2*Int.fract y) := by
      conv_lhs =>
        rw [show 2*y = 2*Int.fract y + (↑(2*⌊y⌋:ℤ) : ℝ) by
          unfold Int.fract; push_cast; ring]
      exact Int.fract_add_intCast _ _
    rw [step, ih, ← step]

variable {q : ℕ} [NeZero q]

def sector (q : ℕ) (x : ℝ) : ZMod q := (⌊x⌋ : ℤ)

def carry (q : ℕ) (x : ℝ) (i : ℕ) : ZMod q :=
  (⌊2*Int.fract (2^i*x)⌋ : ℤ)

omit [NeZero q] in
/-- Detector recurrence from the continuous phase law. -/
theorem update (x : ℝ) (b : ℕ → ℤ) (i : ℕ) :
    sector q (phase x b (i+1)) =
    2*sector q (phase x b i) + carry q x i + (b i : ZMod q) := by
  have he (y : ℝ) : ⌊2*y⌋ = ⌊2*Int.fract y⌋ + 2*⌊y⌋ := by
    conv_lhs =>
      rw [show 2*y = 2*Int.fract y + (↑(2*⌊y⌋:ℤ) : ℝ) by
        unfold Int.fract; push_cast; ring]
    rw [Int.floor_add_intCast]
  unfold sector carry
  rw [phase, Int.floor_add_intCast, he, fine]
  push_cast
  ring

abbrev Word (q n : ℕ) := Fin n → ZMod q
variable {n : ℕ}

def stream (w : Word q n) (i : ℕ) : ℤ :=
  if h : i < n then ((w ⟨i,h⟩).val : ℤ) else 0

theorem stream_at (w : Word q n) (i : Fin n) : (stream w i : ZMod q) = w i := by
  simp [stream, i.isLt]

def observe (x : ℝ) (w : Word q n) : Word q n :=
  fun i => sector q (phase x (stream w) (i.val+1))

/-- For every initial phase, each observed word has exactly one
driving word. Inversion uses only the previous recorded sector. -/
theorem bijective (x : ℝ) : Function.Bijective (observe (n := n) (q := q) x) := by
  apply Finite.injective_iff_bijective.mp
  intro b c eq
  funext i
  have prev : sector q (phase x (stream b) i.val) =
      sector q (phase x (stream c) i.val) := by
    obtain ⟨i,hi⟩ := i
    cases i with
    | zero => rfl
    | succ i => exact congrFun eq ⟨i,by omega⟩
  have hi := congrFun eq i
  unfold observe at hi
  rw [update,update,prev,stream_at,stream_at] at hi
  exact add_left_cancel hi

theorem fair_sector {d : ℕ} {y : ℝ} (x : ℝ)
    {f : Block n d → Word q n} (hf : Fair (fun z => cost z.1) y f) :
    Fair (fun z => cost z.1) y (observe x ∘ f) := by
  intro w
  obtain ⟨u,rfl⟩ := (bijective x).surjective w
  simpa only [Function.comp_apply,(bijective x).injective.eq_iff] using hf u

/-- An exact word of n q-sector marks for every incident phase is
possible precisely at the native alphabet divisibility threshold. -/
theorem sector_capacity {η : ℝ} (h : ClosureStationary η) (n d : ℕ) :
    (∃ f : Block n d → Word q n, ∀ x : ℝ,
      Fair (fun z => cost z.1) (base η) (observe x ∘ f)) ↔ q^n ∣ d^n := by
  have he := ExactRenewal.alphabet h n d (Word q n)
  rw [show Fintype.card (Word q n) = q^n by simp [Word,ZMod.card]] at he
  constructor
  · rintro ⟨f,hf⟩
    exact he.mp ⟨_,hf 0⟩
  · intro hd
    obtain ⟨f,hf⟩ := he.mpr hd
    exact ⟨f,fun x => fair_sector x hf⟩

/-- Zero and one third of a sector stay distinguishable even if
every recorded word has the identical uniform law. -/
theorem fine_split (b c : ℕ → ℤ) (n : ℕ) :
    Int.fract (phase 0 b n) ≠ Int.fract (phase (1/3) c n) := by
  rw [fine,fine,mul_zero,Int.fract_zero]
  intro h
  have e : (2:ℝ)^n = 3 * ↑⌊(2:ℝ)^n*(1/3)⌋ := by unfold Int.fract at h; linarith
  have h3 : (3:ℤ) ∣ 2^n := ⟨_, by exact_mod_cast e⟩
  exact (by decide : ¬ (3:ℤ) ∣ 2) ((by norm_num; decide : Prime (3:ℤ)).dvd_of_dvd_pow h3)

end Entropic.RenewedWall
