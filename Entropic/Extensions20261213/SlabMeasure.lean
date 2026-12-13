import Mathlib

/-!
# Algebra of the finite slab-measure audit (research note of 12 December 2026)

* `conditional`: a common positive factor on all histories of one geometry cancels in conditional ratios.
* `seed_cone`: the seed strata of the triangle-only family give `(b − a)² = 5(a − 1)²`.
* `no_hinge_direction`: the five independent rows of the hinge-only Jacobian together with the tangent cone relation
  leave no nonzero direction.

Inputs, not formalized: the enumeration of 7,968 labelled slabs, the incidence histograms and the implicit-function
and compactness steps. Source: `02 Research/CDT angular normalization 2026-12-12/MEASURE_AUDIT.md`.
-/

namespace Entropic.Extensions20261213.SlabMeasure

/-- A common tilt of all histories at fixed geometry cancels in conditional ratios. -/
theorem conditional (a b t : ℝ) (h : t ≠ 0) :
    (t*a)/(t*b) = a/b := by
  exact mul_div_mul_left a b h

/-- In the triangle-only model the seed strata imply an exact cone relation. -/
theorem seed_cone (a b c : ℝ) (h : 3*a+b+c=5)
    (k : 2*a^2+b^2+2*a*c=5) :
    (b-a)^2 = 5*(a-1)^2 := by
  have p := congrArg (fun x : ℝ => 2*a*x) h
  change 2*a*(3*a+b+c) = 2*a*5 at p
  linarith only [p,k]

/-- The five independent rows of the hinge-only Jacobian, divided by 24.
The remaining linear null direction fails the tangent cone relation. -/
theorem no_hinge_direction (x y z u v w : ℝ)
    (h0 : 100*x+60*y+30*z+10*u=0)
    (h1 : 1470*x+1160*y+490*z+160*u+20*v=0)
    (h2 : 105*x+67*y+33*z+13*u+2*v=0)
    (h3 : 1634*x+1267*y+576*z+215*u+48*v+4*w=0)
    (h5 : 1804*x+1380*y+668*z+276*u+76*v+8*w=0)
    (cone : (z-2*u+v)^2=5*(x+y+z+u)^2) :
    x=0 ∧ y=0 ∧ z=0 ∧ u=0 ∧ v=0 ∧ w=0 := by
  have a : x+y+z+u=0 := by linarith only [h0,h1,h2,h3,h5]
  rw [a] at cone
  have b : z-2*u+v=0 := by
    have h : (z-2*u+v)*(z-2*u+v)=0 := by linarith only [cone]
    exact (mul_eq_zero.mp h).elim id id
  exact ⟨by linarith only [h0,h1,h2,h3,h5,b], by linarith only [h0,h1,h2,h3,h5,b],
    by linarith only [h0,h1,h2,h3,h5,b], by linarith only [h0,h1,h2,h3,h5,b],
    by linarith only [h0,h1,h2,h3,h5,b], by linarith only [h0,h1,h2,h3,h5,b]⟩

end Entropic.Extensions20261213.SlabMeasure
