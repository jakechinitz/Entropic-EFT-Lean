# Matching the occupied ring to the finite-count color action

The primitive adjoint multiplier, the equal-transfer clock and the common quadratic cone fix a conditional electric and magnetic normalization. At that normalization the occupied ring and the finite-count construction admit the same smallest integer count, **14**, from different inequalities. Matching through fourth order then determines the pinning and the overall ring scale uniquely for one occupied copy. This is a relation between two candidate realizations. The equality of their small-field actions is a matching choice, and both inequalities use the same quadratic coefficient.

## Which coupling is fixed?

Use the central Brownian incidence law of I.8 with $h=(2/3)\log(14/13)$, the equal-transfer clock $r=a_t/d=4\sqrt2/3$, and the temporal heat kernel $K_{4h}$. Before imposing a common speed, the electric heat convolution fixes $a_t\kappa_E=2h$ if it is the isolated electric step. The spatial ring scale $J$ can still vary freely. In the continuous Hamiltonian convention of I.7a, imposing $4d^2\kappa_E\kappa_M=1$ then gives

$$
d\kappa_E=2h/r=0.05240225,\qquad d\kappa_M=r/(8h)=4.770788,\qquad
g^2=16h/(\sqrt3 r)=0.24203562 .
$$

This recovers I.2's graph coordinate under the stated identification. An independent check uses the spatial heat action $-\log K_{6h}$ over one interval. Its curvature gives $a_t\kappa_M=8.662550$ when inserted as a magnetic generator. Together with the isolated electric generator this would give $c=0.98130$ in the continuous Hamiltonian formula. The finite product and the sum of the generators have different matching conditions.

The rest of this note uses the **finite-step action**. Write $\mathcal K_t=\langle C_2\rangle_t/8$ for the positive curvature of $-\log K_t$, with weights $d_R^2\exp(-tC_R/2)$ on triality-zero representations. I.4 and I.5 give

$$
\beta_E=\tfrac83\mathcal K_{4h}=13.16049157,\quad
\beta=\beta_M=\tfrac{3r^2}{16}\beta_E=8.77366105,\quad
g_{\rm quad}^2=\frac{8}{3\sqrt{\beta_E\beta}}=0.24816598.
$$

Here the magnetic coefficient follows from isotropy. Using both heat curvatures at this fixed clock instead would give $\sqrt{8.662550/8.773661}=0.99365$ for the quadratic speed. Neither test independently predicts exact equality of the two speeds.

## The ring remains isolated at weak pinning

Let $\vartheta>0$. In each adjoint eigenphase $\phi$ the six-site matrix is a twisted free cycle Laplacian plus $\vartheta I-\vartheta|0\rangle\langle0|$. Let $b$ be the lowest eigenvalue of the free twisted Laplacian. A free plane wave has anchor probability $1/6$, so $e_0(\phi)\le b+5\vartheta/6$. Comparing with the ground state's own Rayleigh quotient gives anchor probability at least $1/6$. The plane-wave bound $b\le2-\sqrt3$ holds over the full flux range. Deleting the anchor gives a five-site Dirichlet path. Interlacing bounds the second eigenvalue below by $2+\vartheta-\sqrt3$. Thus all eight lowest orbitals together have separation at least $J\vartheta/6$ from the others for every link configuration. The anchor frame of I.7a stays nonsingular. This extends the finite-pinning construction to the range used below.

## A second slot inequality

Write $u=\cos\phi$, $F(s)=sD_5(\vartheta+s)-2D_4(\vartheta+s)=2u$ with $D_4,D_5$ of I.7a. Set $s_+=s(1)$, $A=F'(s_+)$ and $B=F''(s_+)$ at fixed $\vartheta$. For $y=1-u$,

$$
s_+-s(u)=\frac{2}{A}\left[y+\frac{B}{A^2}y^2+O(y^3)\right].
$$

Take the spatial action $S_{\rm ring}=a_t E_\vartheta$ with $a_t J=\beta A/16$. For $U=e^{iX}$ put $T=\operatorname{Tr}_{\bf3}X^2$ and $\delta=1-\chi_8/8$. The adjoint angles satisfy $\sum\phi^2=6T$, $\sum\phi^4=9T^2$. Consequently

$$
S_{\rm ring}=\frac{3\beta}{8}T-\frac{3\beta}{64}(1-\eta)T^2+O(X^6),
\qquad \eta=\frac{6B}{A^2}.
$$

I.6 gives $S_M=-M\log(1-\beta\delta/M)$ and hence $\eta_M=3\beta/(2M)$. Equality at quartic order requires $\eta=\eta_M$.

At zero flux let $x=\vartheta+s_+$. The resolvent equation gives

$$
\vartheta=x-\frac{2(x^2-2)}{x(x^2-3)},\qquad
\eta(x)=\frac{12x^2(x^2-3)(5x^6-19x^4+17x^2+21)}
{(x^2-1)^2(x^6-4x^4+3x^2+12)^2}.
$$

For $x>2$, $\vartheta$ increases from zero to infinity and $\eta$ decreases from $35/36$ to zero. The check expands the numerators and denominators of $d\vartheta/dx$ and $-d\eta/dx$ in $x-2$ and verifies nonnegative coefficients with positive values on this interval. Therefore a positive pinning exists uniquely at fixed count precisely when

$$
M>\frac{54\beta}{35}=13.53651 .
$$

Independently of how this inequality is derived, the Bell-return probability bound of I.6 gives $M\ge\beta/c_R=13.86929$. The two lower bounds agree on the smallest integer. Higher counts also admit a pinning solution. In particular the ring calculation alone does not select minimum allocation. The spatial heat kernel has $\eta_{\rm heat}=1+8b_{6h}/\mathcal K_{6h}=0.99615$ from the I.5 character moments. It exceeds $35/36$, ruling out an exact fourth-order match to that alternative by a single positive pinned ring.

## Parameter values and the one-loop scope

For the minimal 14 slots the solution has $\vartheta=0.3326154311$, $a_tJ=20.30131274$ and $dJ=10.76639693$. Six symmetry-related copies require one sixth of this $J$ each. The result for the strength is per spatial plaquette after summing copies.

The appropriate transfer for the comparison is the symmetric product of the two half auxiliary-potential steps around the I.7a covariant electric step, with Gauss projection. On the occupied sector these factors intertwine separately to multiplication by $e^{-S_{\rm ring}/2}$ and heat convolution with time $4h$. The unmodified electric construction in the strong-pinning limit does not justify using the ordinary derivative at $\vartheta\simeq0.33$. The continuous-time Hamiltonian and the symmetric product also have different finite-step corrections.

For the common perturbative scaling of I.5 the free propagator and vertices through degree four coincide. The pure-gauge one-loop two-point matching therefore carries over in the occupied sector. Using the paper's existing loop integrals gives $\Delta\beta_M=-0.04542296$ and $\alpha_{\overline{\rm MS}}^{-1}(1/d)=47.59453$. This value is inherited from the same matched two-point function. It supplies no independent evidence for the physical strong coupling. With the adjusted $\beta_M=8.72823808$ the quartic match at the adjusted action gives $\vartheta=0.35520339$ and $dJ=10.75668495$. Changing the ring shape along with the counterterm affects higher orders.

The sixth-order actions differ. For $X=\epsilon\,\mathrm{diag}(1,-1,0)/2$ and $\epsilon\,\mathrm{diag}(1,1,-2)/(2\sqrt3)$ the tree-level differences $(S_{\rm ring}-S_M)/\epsilon^6$ approach 0.00108804 and 0.00171024. The two constructions can thus differ in higher-order or finite-flux observables.

The physical choice of the common clock, closure record, minimum count, auxiliary sector and electric dynamics still requires microscopic input. The numerical values refer to pure gauge fields. Dynamical quarks, scale matching and the electromagnetic charge normalization require separate calculations.

## Verification

Run `python -B coupling.py` with NumPy, SymPy and mpmath. The calculation checks the derivative signs symbolically, sums the projective character moments at two cutoffs, tests 1,001 fluxes per solution, and compares independent high-precision six-site eigenvalues on two Cartan rays. The output is in `coupling_check_2026-12-14.txt`. No new one-loop integrals were evaluated. The argument has not been independently reviewed or verified in Lean.
