# Can the existing renewal clock give independent fermion records?

The C.8 count assigns one complete four-label renewal per pair of cells per tick. I.8 specifies how independence follows once separate readings and their marginal rates have been given. This leaves the assignment of individual clocks to fermion modes open. I.9 supplies an occupation flag and a conditional one-particle directional attenuation. The following tests use these distinctions. They concern Euclidean return amplitudes. They do not impose a choice of clock on the theory.

## 1. An exact free transfer forces rank at most one in a shared Poisson event

Fix a star and its $g$ directional modes, including spin and any color. Consider a number-preserving free mark, with one-particle Hermitian contraction $B$ on this space. The vacuum has multiplier one and $n$ excitations have multiplier $\wedge^n B$. This covers erasing any subspace as well as partial real attenuation. On the hole sublattice the reference vacuum is the filled local state. Draw marks independently and identically per event. Write $D=I-B\ge0$ and assume $\mathbb E D=sI$ to reproduce the I.9 one-particle rule.

At unit rate the averaged Poisson amplitude has generator $G_n=I-\mathbb E[\wedge^n B]$ in the $n$-excitation sector. The exterior square gives the exact identity

$$
G_2=2sI-\mathbb E[\wedge^2 D].
$$

The eigenvalues of $\wedge^2 D$ are products of pairs of nonnegative eigenvalues of $D$. Hence exact free additivity $G_2=2sI$ forces $\operatorname{rank}D\le1$ almost surely. Conversely, at rank at most one every term of degree two or higher vanishes in the exterior-power expansion, so $G_n=nsI$ for every $n$. This also proves the trace bounds $gs\le1$ for positive $B$ and $gs\le2$ for signed Hermitian contractions. A random rank-one record in a uniformly selected direction saturates either bound. For single-mode selection in a fixed basis, ordinary Poisson splitting gives each mode only $1/g$ of the cell rate.

The obstruction persists for independent Poisson stars with overlapping one-particle subspaces in a single particle sector. Extend each $D_b$ by zero off its star. The two-particle deficit is a sum of positive semidefinite operators $\sum_b\lambda_b\mathbb E[\wedge^2 D_b]$ and cannot cancel across stars. This argument is for free marks. The [separate full-space bound](Record%20bound.md) allows more general event contractions.

## 2. Which count controls the bound after closure?

Use the positive common-layer transfer of I.8 with one layer of duration $a_t$, prior means $\rho_x=a_t r_x$ and site heat factors $A_x$. Insert scalar count markers $z_x$ for the events on that layer. The electric factors commute because they are functions of link Casimirs. In a diagonal matrix element with Gauss projection and the magnetic half-factors included in the outside vector, the normalized generating function has the form

$$
F(z)=
\frac{\int d\mu(a)\exp[\sum_x\rho_x(z_xa_x-1)]}
     {\int d\mu(a)\exp[\sum_x\rho_x(a_x-1)]}
=\mathbb E_*\exp[-\sum_x(1-z_x)\Lambda_x],\qquad \Lambda_x=\rho_x a_x .
$$

Here $0\le a_x\le1$ are simultaneous eigenvalues of the heat factors. The positive measure includes the remaining electric factor. The star denotes normalization after weighting by the denominator integrand. In particular counts are conditionally independent Poisson variables given the possibly correlated intensities, with $\bar N_x=\mathbb E_*\Lambda_x$. This is a single reflected layer with a common outside state, without an assumption of independent layers.

On the two extreme half-filled states used in the full-space bound, suppose the unmarked state has scalar return 1 and the other has fixed scalar return $k_x\in[-1,1]$ per event, independent of the gauge variables and other events. This holds for the proposed occupation-number marks, including the determinant on the fully occupied star. The log cost in this matrix element obeys

$$
-\log F(k)\ \le\ \sum_x(1-k_x)\bar N_x
\ \le\ 2\sum_x\bar N_x .
$$

The first inequality is Jensen's inequality. The last factor is one for positive returns. Exact factorization into a free Wilson damping times the gauge transfer would require log cost $gs\sum_x\bar N_x$ when the realized means in that reference specify the I.9 clock. Thus the same bound applies. A prior five times the realized rate provides no factor of five here. This comparison requires the same reference in the rate calibration and the ratio. Gauge-dependent noncommuting matter insertions or a changed reference need a new calculation.

## 3. A fluctuating shared intensity can spoil even a rank-one construction

For an isolated marked star, retain the mixed count law above and assume the same independent mark distribution at each count, independent of the hidden intensity. The one- and two-particle multipliers satisfy

$$
T_1=\mathbb E_*e^{-s\Lambda} I,\qquad
T_2=\mathbb E_*e^{-\Lambda G_2}
\ \succeq\ \mathbb E_*e^{-2s\Lambda} I .
$$

Consequently $T_2-\wedge^2 T_1\succeq\operatorname{Var}_*(e^{-s\Lambda})I$. For $s>0$ and nonconstant $\Lambda$ this is strictly positive. At fixed intensity, rank-one events remove the pair discrepancy exactly. A common fluctuating intensity couples the modes again after averaging. This is a statement about the isolated marked star. It does not assume a global diagonalization of overlapping matter projectors.

For this mixture $\operatorname{Var}(N)=\bar N+\operatorname{Var}_*(\Lambda)$. I.8's reported layer variance-to-mean ratio near 1.25 is consistent with substantial mixing. Its numerical value belongs to that calculation and cannot be transferred untested to a different matter vacuum.

## 4. What the result decides

The stated clock data do not independently select the Wilson value for speed matching. For one spin doublet, $g=6$, even the signed bound at $R=0.2732$ gives $r_W\le0.0911$, below the exact necessary cutoff $1/8$ and the improved speed target near $0.168$. With three colors $g=18$ the bound is $0.0304$. The cutoff is the optional one in I.9. No claim follows against a different cutoff or a dynamical, interacting mechanism.

The alternatives have distinct costs. Extra independent mode processes need specified rates and a rule for how closure acts on them. Coherent Hamiltonian propagation between renewals can supply a quadratic generator with a separate input. The literal shared record already defines an interacting candidate. For attenuation $B=(1-s)I$ its single-star generator is $\lambda[1-(1-s)^N]$ for excitation number $N$. The exact two-excitation energy shift relative to two independent excitations is $-\lambda s^2$. Whether this interacting dynamics has an effective Wilson mass in a filled state requires analyzing that state. The free response numbers cannot decide it.

## Reproduction

Run `python -B clock_test.py`. The checks use exact finite subset counting at $g=6,18$, a synthetic two-state heat spectrum with prior mean five and realized mean one, and a correlated two-site example. No lattice simulation is used. These diagnostics test the identities. The arguments above have not been verified in Lean.

Local sources are the full paper, C.8, H.8, I.5, I.8 and I.9, and the 15 November files `positive_layered_2026-11-15/PROPOSED_TEXT_2026-11-15.txt` and `count_law_2026-11-15/COUNT_LAW_AND_INDEPENDENCE_2026-11-15.txt` under the native color running project.
