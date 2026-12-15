# Shared directional renewal in a filled sea

**Result.** In a homogeneous, symmetry-preserving Slater approximation with the I.9 improved spinor, the shared renewal does not generate enough splitting to put every extra fermion branch above $1/d$. The energy argument below covers all strengths $0\le s\le1$, $0.2683\le R\le0.2732$, $0\le m\le0.00225$, and either one or three colors. Here $d=c=1$, $t=3/4$ and the largest mass corresponds to $m/t=0.003$. The criterion $1/d$ is the paper's optional regulator test. This result concerns the self-consistent one-body spectrum in the specified variational family. It does not bound the true many-body excitation gap.

## Model and exact expectation in the trial states

Use fixed flat links, zero bare Wilson term, one flavor, the improved hopping of I.9 and a common Poisson mark of rate $2R$ per star. The interaction on a star is $2R[1-(1-s)^X]$. As in the [record calculation](Record%20bound.md), $X$ counts directional particles on A stars and directional holes on B stars. The star label here refers to the sublattice occupied by the four neighbors. Particle-hole recording and a Poisson amplitude average are assumptions. The second value of $R$ is a rate sensitivity check only.

Take number-conserving Slater states at half filling, invariant under translations and color rotations. On the three directional components times spin, take the particle covariance on A and the missing-electron covariance on B to have the form

$$
C=uP+w(I-P),\qquad P_{ij}=\sigma_i\sigma_j/3,\qquad
\mathrm{rank}(P)=2,\quad \mathrm{rank}(I-P)=4 .
$$

The stars use the same $u,w$ and the covariance is the identity in color times this matrix. These are the spin-half and spin-three-halves components of a vector times a spin doublet. All bounds below refer to this class. Independent Bernoulli occupations in the covariance eigenbasis give the exact expectation

$$
p=\langle(1-s)^X\rangle=(1-su)^{2N_c}(1-sw)^{4N_c}.
$$

The energy contribution per primitive pair is $4R(1-p)$. Differentiating in the two blocks gives coefficients in Wilson units

$$
a=Rs\,p/(1-su),\qquad b=Rs\,p/(1-sw)
$$

with the corresponding polynomial values at vanishing denominators. Their ratio generally differs from one. A single scalar Wilson term would miss the spin splitting.

In the bare massless filled sea the bipartite Hamiltonian has diagonal occupied blocks $I/2$ away from zero modes, a set of zero volume in the integral. Thus the first derivative about that sea is $a=b=Rs(1-s/2)^{6N_c-1}$. Complete recording suppresses the one-color coefficient by $1/32$ and the three-color coefficient by $1/131072$. This is an expectation in the reference sea.

## Self-consistent bands

With $V=\sum_j n_j e^{ik\cdot n_j}$, let $L=(\sqrt3/2)V\otimes I_2$ be the map into the star. Then $L^\dagger L=(W/2)I_2$. On A the added field is $2L^T[aP+b(I-P)]\bar L$, and on B it is $-2L^\dagger[aP+b(I-P)]L$. At the extra momentum of the [record calculation](Record%20bound.md), $W=8$ and the improved hopping is $5/6$ times the original. The A-side zero singular vector is killed by $P\bar L$ because $Q^\dagger$ is proportional there to $\sigma\cdot\bar V$. The corresponding B-side vector is killed by $PL$. Thus the extra one-body branch has energy **$m+8b$**. Meeting the cutoff requires $b\ge(1-m)/8\ge3991/32000$.

For numerical iteration, fill the two negative bands, recompute the covariances and update $a,b$. At $R=0.2683$, $m=0.00225$, the $32^3$ grid gives the following estimates.

| Colors sharing a mark | Strength | $a$ | $b$ | $m+8b$ |
|---:|---:|---:|---:|---:|
| 1 | 1 | 0.02132 | 0.01900 | 0.1543 |
| 1 | 1/3 | 0.05357 | 0.05146 | 0.4140 |
| 3 | 1 | 0.00000223 | 0.00000222 | 0.00227 |
| 3 | 1/9 | 0.01295 | 0.01287 | 0.1052 |

Starting from zero and from the full bare field gives the same values within $10^{-8}$ on the tested grids. The direct six-dimensional covariance agrees with energy derivatives to $6\times10^{-16}$ on the small test. For a scalar trial Wilson field $z$, the filled states have the required block form by tetrahedral symmetry. Explicitly, the vector-spin covariance commutes with the tetrahedral double group. The two spin-three-halves doublets under proper tetrahedral rotations are exchanged by time reversal. Equivalently the scalar-field occupied block is $(I-M(M^2+QQ^\dagger)^{-1/2})/2$ on A. In its star average the scalar part is diagonal and isotropic, and the spin part is antisymmetric in the two vector indices by time reversal. The only invariant contraction of that antisymmetric tensor with spin is proportional to $i\epsilon_{ijk}\sigma_k$. B holes give the same matrix by conjugating the port phases and reversing the spin vector. In particular $0\le u,w\le1/2$ in these scalar-field trial states.

## Energy exclusion covering the entire interval of strengths

Let $n=2u+4w$. Drop the constant $4R/N_c$ from the energy per primitive pair per color. Denote the remaining functional by $E=E_{\rm bare}-(4R/N_c)p$. Write

$$
D(z)=12z-\langle E_+(z)+E_-(z)\rangle_k ,
$$

where the positive band energies use trial mass $m+zW$. The variational principle gives $E_{\rm bare}\ge D(z)-4zn$, with equality for the sea filled in this trial field. Indeed the added particle-and-hole number term has expectation $4zn$ per pair per color and its hole constant is $12z$.

For one color, a putative passing state obeys

$$
\frac{3991}{32000}\le b=Rs(1-su)^2(1-sw)^3 .
$$

The product on the right after removing $Rs$ must exceed $0.85^5$. The arithmetic-geometric mean inequality gives $s(2u+3w)<0.75$, hence $sn<1$. At fixed $n$, the product is maximized at $u=0$ because the logarithmic derivative along $w=(n-2u)/4$ is nonpositive for $sn<1$. Thus $b\le Rs(1-sn/4)^3$. Also $p\le(1-sn/6)^6$. This supplies the lower bound

$$
E\ge\max_z[D(z)-4zn]-4R(1-sn/6)^6.
$$

For an upper bound on the true minimum within the class, fill a scalar trial field $y$. The chord of $\log(1-sx)$ on $[0,1/2]$ gives $p\ge(1-s/2)^{2n}$. Minimizing $yn+R\exp(-hn)$ over real $n$, with $h=-2\log(1-s/2)$, yields

$$
E_{\min}\le D(y)-\frac{4y}{h}[1+\log(Rh/y)].
$$

For three colors, $b\le Rs\exp[-s(6u+11w)]$. A passing state would have $n\le(4/11)\log(Rs/(3991/32000))/s<0.30$, using the maximum at $s=1$. Already $D(0.32)-4(0.32)(0.30)-4R/3>D(0.02)$ by the enclosures below. This excludes it as a minimizer.

### Numerical enclosures

The checks use bounds on the infinite-volume integrals, rather than a fixed point search. Lower bounds for $D$ at $z=(0.15,0.18,0.23,0.32)$ are $(-1.018,-0.916,-0.781,-0.613)$. Upper bounds at $y=(0.02,0.035,0.05)$ are $(-1.792,-1.656,-1.536)$. Monotonicity of the scalar band energies in $m$ allows the extreme masses to be used.

For reproducibility, choose the periodic gauge with relative phases $1,e^{ik_1},e^{ik_2},e^{ik_3}$. The long-hop phase becomes the product of all four phases times the inverse cube of the corresponding phase. For $Q=-i\sigma\cdot q$ and $M=m+zW$, the band sum is

$$
S=\sqrt{2(A+\sqrt{M^4+2M^2|q|^2+|q\cdot q|^2})},\qquad A=M^2+|q|^2 .
$$

It equals half the trace norm of the Bloch Hamiltonian. The sum of the operator-norm amplitudes of its harmonics times squared frequency is bounded by $3+9z$. The short and long bond pieces give $(3/4)(3\cdot3/4+21/12)=3$, and the six Wilson cosines give $9z$. On a uniform $N^3$ mesh let $\epsilon=\pi^2(3+9z)/(3N^2)$. Averaging a harmonic on a centered cell changes it by at most $\pi^2|\ell|^2/(6N^2)$ for frequency $\ell$. Convexity of the half trace norm and its Lipschitz constant two in operator norm give $\langle S\rangle\ge S_{\rm mesh}-\epsilon$. Periodic trilinear interpolation of the matrix, followed by convexity and integration, gives $\langle S\rangle\le S_{\rm mesh}+2\epsilon$. The mean interpolation error per harmonic is at most $\pi^2|\ell|^2/(3N^2)$ by the one-dimensional second derivative remainder summed over coordinates.

The verification uses $N=64$, $\pi^2<10$ and an extra $10^{-9}$ for rounding. It obtains sine and cosine by four half-angle steps and integer rotations at scale $10^{18}$. The cosine half-angle derivative is at most one, and the final sine derivative is below three. The first rotation error is below $3\times10^{-17}$, giving complex phase errors below $3\times10^{-15}$ over 64 rotations. Perturbing the original matrix by these errors changes its half trace norm by less than $10^{-12}$. Both integer square-root floors together change the band sum by less than $3/(4000\cdot10^{18})$ by $\sqrt{x+\delta}-\sqrt x\le\sqrt\delta$.

For one color, strengths below 0.456 fail directly. On each interval of width 0.001 above that, the script uses the upper strength for the prefactor in the necessary bound on $b$ and the lower strength for its damping factor. The lower energy bound uses the lower strength and larger rate, the upper energy bound the upper strength and smaller rate. On each linear piece of the lower envelope calculation the bound is concave in $n$, so checking endpoints and line intersections suffices. Rational bounds on the logarithms use the positive series for $-\log(1-x)$ with a geometric tail and the positive inverse hyperbolic tangent series for the second logarithm. The minimum verified separation exceeds **0.015** per primitive pair. Hence no state passing the cutoff in this class minimizes the energy.

### Reproduction and limits

Run `python -B sea.py` and `python -B sea_bound.py` here. The first uses NumPy. The second uses standard-library integer and rational arithmetic. The proof and code have not been independently reviewed or formalized in Lean. The energy claim excludes a mechanism in this trial family. The exact interacting spectrum, states with pairing or broken symmetries, other renewal laws, dynamical gauge fluctuations and a physical choice of cutoff remain separate questions.
