import Entropic.SlabChoice

/-! Compare the two continuation laws in exactly the same detector. -/
noncomputable section
namespace Entropic.SlabDetector
open SlabFlight SlabBounds SlabChoice SlabLoss FiniteModel Filter Topology

def source : Data := ⟨1,0⟩
def prob₀ (s : Data) : ℝ := (1+s.z.re)/2
def pure (w t : ℂ) : Data := ⟨w*star w - t*star t, -2*w*t⟩

theorem first_column (u v w t : ℂ) :
    step u v 1 (pure w t) = pure (u*w-v*star t) (u*t+v*star w) := by
  have h (x : ℂ) : (↑(‖x‖^2 : ℝ) : ℂ) = x * star x := by
    rw [Complex.sq_norm,Complex.star_def,Complex.mul_conj]
  simp only [step,pure,Complex.ofReal_sub,h,star_mul,star_ofNat,
    star_add,star_sub,star_neg,star_star]
  congr 1 <;> ring

theorem pure_value {w t : ℂ} (h : ‖w‖^2+‖t‖^2 = 1) :
    prob₀ (pure w t) = 1 - ‖t‖^2 := by
  simp only [prob₀,pure,Complex.star_def,Complex.mul_conj,
    Complex.sub_re,Complex.ofReal_re,← Complex.sq_norm]
  linarith

variable {a b : ℝ}

theorem repeat_flight (hb : Box a b) (n : ℕ) :
    run (flyU a b) (flyV a b) (fun _ => 1) source n =
    pure (u (axis a b) (n*angle a b)) (v (off a b) (n*angle a b)) := by
  induction n with
  | zero =>
    simp [run,source,pure,u,v,show (⟨1,0⟩:ℂ) = 1 from rfl,
      show (⟨0,0⟩:ℂ) = 0 from rfl]
  | succ n ih =>
    have h := compose (axes hb).1 (1*angle a b) (n*angle a b)
    rw [run,ih,first_column,flyU,flyV,h.1,h.2,Nat.cast_succ,
      add_comm (n:ℝ) 1,add_mul]

theorem remembers (hb : Box a b) (n : ℕ) :
    let s := run (flyU a b) (flyV a b) (fun _ => 1) source n
    prob₀ s = 1-change a b n ∧ 0.6247 ≤ prob₀ s := by
  obtain ⟨hn,hv⟩ := flight hb n
  dsimp only
  rw [repeat_flight hb,pure_value hn,hv]
  exact ⟨rfl,coherent_memory hb n⟩

theorem readout (s : Data) : |prob₀ s-1/2| ≤ size s/2 := by
  have ht := Complex.abs_re_le_norm s.z
  unfold prob₀ size
  rw [show (1+s.z.re)/2-1/2 = s.z.re/2 by ring,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith [norm_nonneg s.c]

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] {η : ℝ}

theorem settles (h : ClosureStationary η) (hb : Box a b)
    (R : ℕ → Active η E F) (s : Data) :
    let path := run (flyU a b) (flyV a b) (fun n => mark (R n)) s
    (∀ n, |prob₀ (path n)-1/2| ≤ 0.91^n * size s/2) ∧
    Tendsto (fun n => prob₀ (path n)) atTop (𝓝 (1/2)) := by
  obtain ⟨he,hl⟩ := active_limit h hb R s
  refine ⟨fun n => (readout _).trans (by gcongr; exact he n),?_⟩
  have hu := hl.div_const 2
  rw [zero_div] at hu
  have hc := tendsto_const_nhds (f := (atTop : Filter ℕ)) (x := (1/2:ℝ))
  have h₁ := hc.sub hu
  have h₂ := hc.add hu
  rw [sub_zero] at h₁
  rw [add_zero] at h₂
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le h₁ h₂
  · intro n
    exact sub_le_comm.mp (by linarith [(abs_le.mp (readout
      (run (flyU a b) (flyV a b) (fun n => mark (R n)) s n))).1])
  · intro n
    exact sub_le_iff_le_add'.mp (abs_le.mp (readout _)).2

end Entropic.SlabDetector
