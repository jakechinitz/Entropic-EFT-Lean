import Entropic.Clock.Global
import Entropic.Clock.Normal
import Entropic.Clock.Realization

/-! From observed bundles to an unoriented proper-time functional.
Fixing one directed tick and its origin removes the remaining freedom. -/
noncomputable section
namespace Entropic.Clock

theorem oriented {X C : Type} {cell : C → V → X} {data : C → Bundles} {T U : X → ℤ}
    (t : Atlas cell data T) (u : Atlas cell data U)
    (root : C) (cover : ∀ x, ∃ c i, cell c i = x)
    (connected : ∀ c, Relation.ReflTransGen (join cell T U) root c)
    (x y : X) (origin : U x = T x) (forward : T x < T y) (same : U x < U y) : U = T := by
  obtain ⟨s,a,b,h⟩ := global_rigidity t u root cover connected
  funext z
  have r := h x
  have q := h y
  rw [h z]
  rcases b with rfl|rfl <;> simp only [one_mul,neg_one_mul] at * <;> omega

namespace Metric

theorem unique_normal {s : V → Bool} (p : proper s) (a : ℝ)
    {v : Vec} (h : tangent v) (u : dt s v = 1) :
    form s a (normal s) ≤ form s a v ∧
    (form s a v = form s a (normal s) ↔ v = normal s) := by
  rw [normal_length p a,decomposition p a h,u]
  simp only [one_mul,one_pow,mul_one]
  have z := Finset.sum_nonneg (s := Finset.univ) (fun i _ => sq_nonneg (v i - normal s i))
  constructor
  · linarith
  constructor
  · intro e
    by_contra ne
    have pos := base_pos (v := v - normal s) (sub_ne_zero.mpr ne)
    simp only [Pi.sub_apply] at pos
    linarith
  rintro rfl; simp

/-- The time-squared functional is read directly from any one-channel
anchor. This uses no coordinate order on the two sides. -/
def decoded (N : Bundles) (i j : V) (v : Vec) := (dt (decode N i j) v)^2

theorem observable {N : Bundles} {s : V → Bool} (f : fits N s)
    {i j k : V} (d : distinct i j k) (z : N i j k = 1)
    {v : Vec} (h : tangent v) : decoded N i j v = dt s v^2 := by
  have e (m : V) := recovery f d z m
  unfold decoded
  cases b : s i
  · have r : decode N i j = fun m => !(s m) := by
      funext m
      apply Bool.eq_iff_iff.mpr
      rw [e,b]; simp
    rw [r,flip s h,neg_sq]
  have r : decode N i j = s := by
    funext m; apply Bool.eq_iff_iff.mpr; rw [e,b]
  rw [r]

theorem time_form {N : Bundles} {T : V → ℤ} (c : Chart N T)
    {i j k : V} (d : distinct i j k) (z : N i j k = 1) {v : Vec} (h : tangent v) :
    form c.side (-7) v = form c.side 7 v - 14 * decoded N i j v ∧
    (decoded N i j v = 0 → v ≠ 0 → 0 < form c.side (-7) v) ∧
    form c.side (-7) (normal c.side) < 0 := by
  rw [observable c.reads d z h]
  refine ⟨by linarith [rank_one c.side h],fun e n => spatial _ _ h n (sq_eq_zero_iff.mp e),?_⟩
  rcases causal (s := c.side) c.both with e|e <;> linarith

end Metric
end Entropic.Clock
