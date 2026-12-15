# Appendix S.7 — The full diamond determinant misses the common speed

For the gapped complex scalar of S.4 on the infinite product of the diamond lattice and discrete time, take spatial bond length one, temporal spacing $a^2=32/9$, a common hopping $0<r=t/m<1/6$, straight link integrals and zero bare gauge stiffness. The full determinant gives

$$
0<c_{\rm ind}^2=Z_B/Z_E<0.9
$$

throughout this interval. At $r=0.14$ the speed lies between **0.2427569 and 0.2427570**, in units of the I.2 clock. The isolated cycles of S.7 gave a squared speed of 0.0305873. Including all loops raises it to roughly 0.058931. Tuning this single hopping cannot reach unity.

This concerns the quadratic background response. Existence of a propagating photon requires additional phase and dynamical information. The result leaves the constrained projective model, the charged fermions, anisotropic hopping and extra bare stiffness open.

## Coefficients

For a rooted closed walk of length $L$, let $B$ be the squared norm of the three spatial oriented areas and $E$ the sum of the three squared space-time areas, in physical coordinates. The log determinant gives each walk weight $r^L/L$ by S.4. Differentiating the constant-field flux twice gives these squared areas. Tetrahedral symmetry and time reversal make the quadratic tensors isotropic within each sector and remove mixed terms. The common factor of three and site density cancel in the ratio. All derivatives used here converge absolutely since there are at most $6^L$ walks and each area is $O(L^2)$.

Use $2p$ spatial steps and $2q$ time steps. The four unit tetrahedral vectors $d_i$ obey $d_i\cdot d_j=-1/3$ for distinct labels. Alternation between the two diamond sublattices and closure force equal outward and inward counts $n_i$ for each direction. The only linear relation among the four vectors is their zero sum, and both sets of counts sum to $p$. Thus

$$
S_p=\sum_{\sum n_i=p}{p\choose n_1,n_2,n_3,n_4}^2,\qquad
W_{pq}=S_p\frac{(2p+2q)!}{(2p)!\,q!^2}
$$

count spatial walks and complete walks respectively. Conditional on counts, the two spatial lists are independent uniform permutations. Set $u_i=n_i/p$, $\mu=\sum u_i d_i$, and let $C$ be the covariance of a draw with probabilities $u_i$. Direct expansion using the tetrahedral dot products gives

$$
V=\mathrm{tr} C=1-|\mu|^2=\tfrac83 e_2(u),\qquad
D=V^2-\mathrm{tr}(C^2)=\tfrac{32}3 e_3(u),
$$

where $e_j$ is the elementary symmetric polynomial. In particular $D\le 2V^2/3\le 2/3$.

The conditional moments are

$$
\langle B\rangle_n=\frac{p^3D}{6(p-1)},\qquad
\langle E\rangle_n=q a^2\frac{2p}{2p+1}
\left[\frac{p+1}{3}V+\frac{1-V}{2}\right].
$$

Both vanish at $p=0$ and the magnetic term vanishes for $p<3$.

**Spatial area.** Write the alternating steps as $\mu+A_i,-\mu-B_i$ with centered lists. In twice the area vector, the terms linear in $\mu$ cancel by zero sums. Each single-list term $\sum_{i<j}A_i\times A_j$ has mean square $p^2D/6$. Indeed each pair has mean square $g=pD/(p-1)$ by sampling without replacement. Disjoint pairs give zero by exchange symmetry. The three pairwise dot products within a triple have expectations $-g/(p-2),+g/(p-2),-g/(p-2)$ by the zero sum. This gives $\binom p2 g-2\binom p3g/(p-2)$ for $p\ge3$. The cross-list term has sign matrix $M_{ij}=1$ for $i\le j$ and $-1$ otherwise, up to overall sign. With $P=I-\mathbf1\mathbf1^T/p$, each list has covariance blocks $pP_{ij}C/(p-1)$. Independence gives cross-list mean square $(p/(p-1))^2D\|PMP\|_F^2$ with $\|PMP\|_F^2=(p^2-1)/3$. All three terms are uncorrelated by independence and centering. Adding and dividing by four gives the formula.

**Mixed area.** Write $x_0,\ldots,x_{2p}$ for the spatial positions including the repeated endpoint. Time steps occupy these $m=2p+1$ gaps in a uniform weak composition. For two distinct labeled time steps the probability of any ordered pair of different gaps is $1/[m(m+1)]$, and that of each equal-gap pair is twice this, by uniform interleaving. Balanced time signs then give mean squared area $2qa^2\sum_{i<j}|x_i-x_j|^2/[m(m+1)]$. For separation $\ell$ set $b=\lfloor\ell/2\rfloor$, $c=\lceil\ell/2\rceil$. Sampling without replacement gives expected squared distance

$$
[b(p-b)+c(p-c)]V/(p-1)+{\bf1}_{\ell\ {\rm odd}}(1-V).
$$

Summing with multiplicity $m-\ell$ gives the mixed formula. At $p=1$ the path is a single out-and-back and the first term is zero.

## Bound at every order

Let $b_p$ and $e_p$ denote the count-averaged magnetic moment and mixed moment per time pair. Then $b_p\le p^3/[9(p-1)]$. For $p\ge2$, $\bar V_p=(4/3)(1-4S_{p-1}/S_p)$ by removing a matched pair in $\sum_i n_i^2$. The sequence $S_p$ is log convex since it is the $p$th moment of $|\sum_{i=1}^4 e^{i\theta_i}|^2$ for independent uniform phases. Thus $7=S_2/S_1\le S_p/S_{p-1}\le16$. Consequently $\bar V_p\ge4/7$, whence $e_p\ge(128/189)(p+1)$.

At fixed $p+q$ compare each $W_{pq}b_p$ for $p\ge3$ to an electric contribution of the same length.

* If $q\ge p/2$, divide by $W_{pq}q e_p$. The ratio is at most $(21/64)p^2/(p^2-1)\le189/512$.
* If $q<p/2$, divide by $W_{p-1,q+1}(q+1)e_{p-1}$. The ratio is $(S_p/S_{p-1})(q+1)b_p/[2p(2p-1)e_{p-1}]$. For $p=3,4,5$ the maxima are $3/22,5/36,99/532$ from the finite sums. For $p\ge6$ the ratio is bounded by

$$
\frac{21}{128}\,\frac{p}{p-1}\,4\,\frac{2p}{2p-1}\,\frac{q+1}{p}
\le\frac{21}{128}\frac65\,4\,\frac{12}{11}\frac7{12}=\frac{441}{880}.
$$

Each electric term is used at most once in each case. The sum of the two bounds is below 0.9. Positive walk weights preserve the inequality for every allowed hopping. A spatial hexagon ensures strict positivity.

## Reproduction

Run `python -B check.py` in this directory. It independently enumerates every closed rooted walk through length ten by spatial and time step counts. It also sums the moment formulas through length 240 using exact rational arithmetic. For the first omitted length $m=242$, a common tail bound for either sum is $12m^3(6r)^m/[1-(6r)^2(1+2/m)^3]$ from the area bound $aL^2$ per component and the decreasing ratio of successive even-length bounds. At $r=0.14$ the tail is below $2.92\times10^{-10}$. The script verifies both speed endpoints by rational comparison. The all-hopping argument above is analytic and has not been formalized in Lean.
