# From the regular Regge kernel to free Lorentzian modes

**What is assumed.** The Regge weight on a regular lattice, which is a discrete form of Einstein gravity, with a chosen
time direction and continuation. Given these, the continuum modes follow. That flat-lattice Regge calculus has the
standard weak-field limit is known since Roček and Williams (1981, 1984). These proofs formalize that step for the
branch used in the manuscript. They do not derive the Regge weight from the capacity cells, and the sampled webs are not
regular lattices.

The calculation uses the regular Freudenthal–Kuhn branch, with 24 flat path simplices per hypercube. It starts with the integer simplex Hessian in `ReggeGraviton.Data`, whose independent derivation is now in [Graviton foundations](GRAVITON_FOUNDATIONS.md). Frequencies and momenta use units with wave speed one.

## What the proofs do

1. **Length variation.** `Propagation.edge_response` differentiates the actual length integral for a fixed straight segment in both real quadratures of a complex plane wave. For amplitude a given by the contraction of the metric with two edge vectors, length ℓ > 0 and phase advance r, the derivative is a exp(ir/2) sinc(r/2)/(2ℓ). This includes r = 0. `edge_map` checks the contraction against the integer edge table.
2. **Short-edge coordinates.** Unit edges determine the four diagonal amplitudes. Each pair diagonal then determines one off-diagonal amplitude. `unit_line` and `pair_line` reproduce the exact sinc factors on all ten retained edges. Their phases already occur in the lattice kernel. The four body directions are independent variables eliminated by the Schur complement. The hyperdiagonal has a zero Hessian row. The proof passes the momentum-dependent change of coordinates through the *scaled* entrywise limit. A small unscaled error alone would be insufficient.
3. **Quadratic continuation.** The existing `Kred_schur` and `symbol_limit` identify the reduced kernel and its leading Euclidean coefficient. For each real symmetric amplitude we use its real quadratic form. The difference of the forms on h−g and h+g polarizes it with normalization −4. Scale the time component of the covector and each covariant time index of the perturbation by s. The leading coefficient is cubic or lower in s², with three contracted pairs. Evaluating that polynomial at s² = −1 gives (100 f(0) − 75 f(1) + 12 f(2) − f(3))/36, with f indexed by s. This is exact for the continuum coefficient. The finite-spacing expression is a combination of four real samples.
4. **Einstein equation and physical modes.** `regge_equation` identifies stationarity against all tests with the metric Einstein equation, for both short-edge maps. At each nonzero momentum `regge_sector` gives dimension six on the null cone and four elsewhere. Dividing by metric gauge gives two and zero respectively. `regge_TT` fixes a unique temporal, transverse and traceless representative at nonzero null momentum. Its norm is strictly positive for a nonzero representative. `frame_exists` constructs an orthonormal transverse frame in every direction. `regge_helicities` gives the unique decomposition into two tensor and four gauge amplitudes in such a frame. `spin_two` and `circular` exhibit the helicities as phases exp(±2iθ).
5. **Propagation.** At fixed nonzero spatial momentum of magnitude E and squared polarization norm Z, the Euclidean TT coefficient is Z(E²+ω²) and its continuation is Z(E²−ω²). `regge_covariance` identifies the reciprocal of the restricted Euclidean coefficient with the transform of exp(−E|τ|)/(2EZ). The reflected form factors as a positive weight times an absolute square for any finite family of complex test amplitudes at nonnegative times. Continuing the same exponential gives a norm-preserving phase with energy E. `continuation_unique` shows that every extension analytic in the right half-plane and continuous on its closure gives this boundary value. The positive-time response built from the two time orderings has transform 1/[Z(E²−z²)] for Im z > 0. The shifted poles lie at ±E−iδ for δ > 0.

## Scope

This closes the straight-segment variation in C09-61 and the quadratic equation on one specified regular branch of C09-62. The choice of a time axis, continuation to negative squared time scale, overall kinetic sign and retarded boundary condition are explicit. The result does not show that the native decorated ensemble selects them. The reciprocal is taken **after restricting to a single TT polarization**. The calculation does not invert a full finite-spacing transfer operator.

The centrally subdivided and sheared lattices, general histories, microscopic transfer positivity, dressing by capacity degrees of freedom, nonlinear dynamics, absolute Newton normalization and a quantum graviton Fock space remain outside this result. Zero momentum is excluded from the polarization count. The causal support statement concerns time at fixed momentum. Spatial light-cone support requires an additional argument.

## Reproduction

With the pinned toolchain and Mathlib cache, run `lake build Entropic.Propagation`, `lake env lean scripts/PropagationAudit.lean` and `python tools/scan_sources.py`. The focused audit checks the theorem dependencies for nonstandard axioms and resolves all Propagation citations in the ledger.
