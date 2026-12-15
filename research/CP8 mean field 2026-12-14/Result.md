# Appendix S.9 — Global transition in product mean field

For the ferromagnetic CP⁸ fidelity model on a connected periodic four-dimensional cubic lattice, **every ordered product-measure minimizer is uniform with one preferred complex line**. The transition occurs at $\kappa=4.9069075545$ with a jump of $0.4147597590$ in the normalized squared order parameter. The value $11.25$ marks the loss of local stability of the disordered solution. The November 9 Hexagon connection audit computed the crossing within the uniaxial family. The argument below removes both the uniformity and eigenvalue assumptions and excludes competing minima.

## Reduction to a single field

Write $N=9$, $K=8\kappa>0$, $P=zz^\dagger$, and $Q_x=\langle P_x\rangle-I/N$. Relative to the disordered state the product free energy is

$$
\sum_x [D(\rho_x\Vert\mu)-K\,\mathrm{tr}(Q_x^2)/2]
+\frac{\kappa}{2}\sum_{\langle xy\rangle}\mathrm{tr}(Q_x-Q_y)^2 ,
$$

where $\mu$ is the uniform projective probability measure. A uniform single-site minimizer saturates the lower bound, and equality requires identical $Q_x$ throughout. Completing the square in a traceless Hermitian field $H$ and minimizing over $\rho$ gives

$$
F_K(H)=\mathrm{tr}(H^2)/(2K)-\log\int e^{\mathrm{tr}(HP)}d\mu .
$$

The minimizing density is uniquely proportional to the exponential and $H=KQ$. The quadratic term ensures existence of a minimum.

## Why only one high eigenvalue survives

Diagonalize $H$ with eigenvalues $h_i$. Then $x_i=|z_i|^2$ is uniform on the simplex before tilting. Brackets below include the exponential tilt. Holding $x_i+x_j$ and the other coordinates fixed, integrate the derivative of $x_i x_j e^{(h_i-h_j)x_i}$ over $x_i$. The endpoint terms vanish, giving

$$
\langle x_i-x_j\rangle=(h_i-h_j)\langle x_i x_j\rangle .
$$

At stationarity each unequal pair therefore has $\langle x_i x_j\rangle=1/K$. Three distinct eigenvalues are impossible. For $h_i>h_j>h_k$, the same integration with spectator $x_i$ gives
$\langle x_i(x_j-x_k)\rangle=(h_j-h_k)\langle x_ix_jx_k\rangle>0$, contradicting the equal pair moments.

If two high eigenvalues $h_i=h_j>h_k$ occur, the spectator identity gives $\langle x_ix_j\rangle>1/K$. Conditional uniform splitting of the equal pair gives $\langle(x_i-x_j)^2\rangle=2\langle x_i x_j\rangle$. The curvature along the diagonal split $(+1,-1)$ is $2/K-2\langle x_i x_j\rangle<0$. Thus an ordered minimum has precisely one high eigenvalue.

## Global crossing

Set $H=t(P_1-I/N)$ for a rank-one projector and $t>0$. Write $M(t)=\sum_{n\ge0}t^n/(N)_n$ with rising factorial, $p=M'/M$ and $s=(Np-1)/(N-1)$. Then

$$
F_K(t)=\frac{N-1}{2NK}t^2+t/N-\log M(t),\qquad
F'_K(t)=\frac{N-1}{N}(t/K-s).
$$

There are at most two positive stationary points. Indeed the coefficients of $M(t)(s/t-1/K)$ are

$$
\frac{1}{(N)_n}\left[\frac{n+1}{(N+n)(N+n+1)}-\frac1K\right].
$$

The fraction increases then decreases, so the positive coefficients form a single finite block. Divide the series by $t^b$ for the last positive index $b$ and differentiate. The resulting coefficients have at most one sign change from positive to negative. Dividing again by the power of the first negative term makes this derivative expression decreasing, hence it has at most one positive zero. Rolle's theorem gives the two-root bound. An empty positive block yields no positive root.

At stationarity $K=t/s$. Equality with $F_K(0)=0$ requires $t(p+1/N)/2-\log M(t)=0$. The accompanying decimal calculation gives opposite signs at 25 and 26 and locates the root at $25.28111182894$. Here $K/8=4.906907554499336$, $s=0.644018446143422$, and the ordered radial curvature has positive factor $1-Ks'=0.447664$. The origin also has positive curvature since $K<90$. The two-root bound leaves only the intervening maximum and this ordered minimum. Both minima are global. At each fixed nonzero field $F_K$ decreases strictly with $K$, while $F_K(0)=0$, so the coexistence coupling is unique.

Run `python -B check.py` to reproduce the numerical part. This result concerns product measures. Correlations can shift the lattice transition. The calculation leaves the Coulomb phase and photon propagation open.
