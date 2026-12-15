# Curvature matching for the occupied hexagon of I.7a

The finite ring admits an exact choice of its energy scale at any pinning strength $\vartheta\ge4$. It matches the quadratic Wilson coefficient and leaves a relative error of order $\vartheta^{-6}$ uniformly in the holonomy. The comparison in I.7a uses the leading asymptotic scale and has order $\vartheta^{-2}$. The target magnetic coupling remains an input.

## Scalar branch

Write $u=\cos\phi$, $s(u)=2-e_\vartheta(\phi)$, $x=\vartheta+s$, and use the scalar Schur complement of I.7a,

$$
D(x)=x^5-4x^3+3x,\qquad
F(s)=sD(x)-2(x^4-3x^2+1)=2u.
$$

The occupied branch has $0<s\le S=2/(\vartheta-2)$. The five-site path adjacency $A$ and the two endpoint couplings $b=(1,0,0,0,e^{i\phi})^T$ give $F(s)-2u=D(x)[s-b^\dagger(xI-A)^{-1}b]$. Thus at every point of this branch

$$
F'(s)=D(x)[1+b^\dagger(xI-A)^{-2}b]\ge D(\vartheta),\qquad
F''(s)=10x^4-48x^2+18+s(20x^3-24x)>0 .
$$

The latter is increasing on $[0,S]$. Hence $s'(u)=2/F'(s(u))>0$ decreases with $u$. Put $s_+=s(1)$, $s_-=s(-1)$ and $A_+=F'(s_+)$. At zero flux $e_\vartheta''(0)=2/A_+$, with derivatives here taken in $\phi$.

## Finite-strength Wilson estimate

For one occupied adjoint ring per hexagon set **$J=\kappa_M A_+/16$**. With six symmetry-related copies use one sixth of that value per copy. For $u<1$ the ratio of the scalar cost to its tangent in $1-u$ is

$$
R(u)=\frac{A_+[s_+-s(u)]}{2(1-u)}
    =\frac{1}{1-u}\int_u^1\frac{s'(v)}{s'(1)}\,dv .
$$

It lies between one and $R(-1)$. Taylor expansion of $F$ at $s_+$ gives

$$
R(u)-1=\frac{F''(\xi)[s_+-s(u)]^2}{4(1-u)}
\le\frac{F''(S)}{D(\vartheta)^2}(1-u).
$$

The action error therefore starts at fourth order in small flux. Summing the nonnegative costs of the eight adjoint phases gives

$$
\kappa_M\delta(U)\le E_\vartheta(U)\le(1+\epsilon_\vartheta)\kappa_M\delta(U),\qquad
\epsilon_\vartheta=\frac{A_+(s_+-s_-)}4-1
\le\frac{2F''(S)}{D(\vartheta)^2}.
$$

The upper bound is sharp with the exact $\epsilon_\vartheta$: the fundamental representative $\mathrm{diag}(-1,-1,1)$ has only zero and $\pi$ phases in the adjoint, with both present. Since $s_+-s_-=4/F'(\zeta)$, the exact excess is asymptotic to $20/\vartheta^6$. At finite pinning the correction to $J$ itself can be substantial.

| $\vartheta$ | $J/J_{\rm I.7a}$ | Maximum relative magnetic error |
|---:|---:|---:|
| 4 | 1.58180 | 0.29554% |
| 6 | 1.23756 | 0.03391% |
| 8 | 1.12976 | 0.00667% |
| 12 | 1.05648 | 0.000631% |

## Graph size

On each finite graph with the same electric term, the reduced Hamiltonians satisfy $H_W\le H_g\le(1+\epsilon_\vartheta)H_W$ as quadratic forms. The min–max principle gives the same relative comparison for ordered eigenvalues on the physical space, with constants independent of the number of hexagons. A relative eigenvalue estimate alone gives no relative gap estimate after subtracting the vacuum.

For an absolute estimate put $B=(9/8)N_p\kappa_M\epsilon_\vartheta$. The potential difference lies between zero and $B I$, so each eigenvalue shift lies in $[0,B]$ and every excitation energy relative to the ground changes by at most $B$. In fixed energy units, the sufficient condition $N_p\kappa_M/\vartheta^6\to0$ makes these errors vanish along a growing graph sequence. For the full occupied construction the auxiliary separation $J(\vartheta-2)$ per copy must also exceed the energy range of interest. These estimates compare two regulators graph by graph. They neither prove the continuum limit of the Wilson theory nor determine its mass gap.

## Charged conjugate pair

For compact $U(1)$ take two independent copies of the scalar ring, one occupied orbital of charge $+1$ and one of charge $-1$, with conjugate links. The anchor overlap never vanishes by the I.7a separation estimate. Projecting the anchor onto the lowest orbital and normalizing gives a global smooth vector $w$. The other copy has vector $\bar w$. The anchor gauge phases cancel on the product, and

$$
\langle w\otimes\bar w,d(w\otimes\bar w)\rangle
=\langle w,dw\rangle+\overline{\langle w,dw\rangle}=0.
$$

With the I.7a projector connection on both copies the ground line is parallel. The gauge Hamiltonian restricts exactly to the electric Laplacian plus a magnetic energy $2J[s_+-s(\cos\phi)]$. Choosing $J=\kappa_M A_+/4$ for each of the two copies gives the same relative bound against $\kappa_M(1-\cos\phi)$. The auxiliary gap is at least $J(\vartheta-2)$. This construction assumes the charged records, their occupation, the link degrees of freedom and the electric connection. It leaves the native record selection, electromagnetic coupling and Coulomb phase open.

## Checks

The accompanying Python script uses rational root brackets for $u=\pm1$ and direct diagonalization of the six-site twisted matrix at 257 fluxes for each of nine pinning strengths. It checks the separation, anchor overlap and the cost bounds. The analytical argument has not been formalized in Lean.
