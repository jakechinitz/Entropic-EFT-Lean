# Occupied rings with the ordinary electric energy

**Claim.** On a fixed finite graph of simple hexagons the I.7a adjoint construction and the conjugate charged pair recover their respective Wilson Hamiltonians at strong pinning with the ordinary link Laplacian. The projector connection in I.7a enforces an exact invariant sector at finite pinning. Omitting it allows transitions out of the occupied sector. The following estimate controls those transitions and the induced scalar potential. It assumes the same auxiliary occupation and ring Hamiltonians, a fixed number of copies per face, fixed positive $\kappa_E,\kappa_M$ and the [curvature-matched choice of $J$](Result.md).

Let $y=1/\vartheta$, $\mathcal V f=f\Psi$, $\Pi=\mathcal V\mathcal V^\dagger$, and $Q=1-\Pi$. Write

$$
H_0=\kappa_E\sum_{e,a}X_{ea}^\dagger X_{ea}+\sum_p H_{{\rm aux},p},\qquad
G(U)=\sum_{e,a}\|X_{ea}\Psi(U)\|^2,\qquad C_0=\kappa_E G(I).
$$

The index $p$ includes copies. The gauge-covariant normalized section $\Psi$ is the product of the filled real determinants of I.7a, or of conjugate charge pairs. Each factor has zero Berry connection in its anchor frame. The neutral conjugate pair counts as one factor here. This gives the exact compression

$$
\mathcal V^\dagger (H_0-C_0)\mathcal V
= H_g+\kappa_E[G(U)-G(I)].
$$

The scalar $C_0$ is a calculable choice of energy origin for the fixed graph. Excitation energies are independent of this choice. An absolute vacuum energy coupled to gravity requires separate treatment.

## Electric scalar term

For a filled orbital space with spectral projector $P$, the squared derivative orthogonal to the determinant line is $\tfrac12\operatorname{Tr}(XP)^2$. This follows by differentiating the Slater determinant, which gives one occupied-to-empty replacement in each term. The metric adds for tensor products. In the conjugate pair the parallel phases cancel and the two metrics add. Thus $G$ is a sum of single-ring expressions even on shared links.

The one-body projector is the Riesz projection of $D-yA(U)$ near zero, where $D=I-P_{\rm anc}$ and $A$ is the covariant cycle adjacency. On the contour $|z|=1/2$, $\|(z-D)^{-1}\|\le2$ and $\|A\|\le2$. The convergent geometric series for $|y|<1/4$ and its first two link derivatives are uniform in the links on each smaller disk. Both first and second derivatives of $P$ and of the anchor section are $O(y)$ since the order-zero objects are constant.

The coefficient of $y^n$ in $\operatorname{Tr}(XP)^2$ consists of closed walks of length $n$ with a derivative on the same edge in each of two segments. A walk missing an edge lies in a tree. After summing over the generator index its contribution is invariant under gauge transformations, so setting the tree links to identity removes every link dependence. A walk using all six edges at length six goes once around the cycle and cannot use the differentiated edge twice. Odd lengths vanish by bipartiteness. Consequently

$$
G(I)=O(N_p y^2),\qquad \|G-G(I)\|_\infty=O(N_p y^8).
$$

For a single adjoint copy, or a single charge-one orbital using the line metric, the leading difference is

$$
G_p(U)-G_p(I)=48\,C_2(R)\,[\dim R-\operatorname{Re}\chi_R(U_p)]\,y^8+O(y^{10}).
$$

Here $C_2({\rm adj})=3$ with fundamental trace normalization $1/2$, and $C_2=1$ for unit charge. The conjugate pair doubles the charge-one expression. For the coefficient calculation, a segment of length $l\ge1$ with $a$ anchor visits, counting both endpoints, has resolvent weight $(-1)^{a-1}\binom{l-1}{a-1}$ for $a\ge1$ and zero otherwise. This is the residue of $(-1)^lz^{-a}(z-1)^{-(l+1-a)}$. In the unit-charge trace, multiply the two segment weights by minus half the dot product of their oriented edge counts. Summation over starts, segments and steps gives weights $-24$ for each winding $\pm1$ at length eight. In a winding walk at length eight the marked edge occurs three times and another edge occurs once. Move the holonomy to that single unmarked edge by gauge transformation. The contracted generators on the marked edge then give the factor $C_2(R)$ with the same orientation signs. Walks of zero winding at this length miss an edge. The order-eight bound uses only the walk support argument.

## Coupling to excited orbitals

Let $H=H_0-C_0$, $A_0=\mathcal V^\dagger H\mathcal V$, $D_0=QHQ$ on the orthogonal complement and $L=QH\mathcal V$. Use the quadratic form restrictions on the gauge-invariant space. The occupied energy is nonnegative and the auxiliary separation obeys $\gamma=\min_p J_p(\vartheta-2)\asymp\kappa_M y^{-6}$. The bare electric form is nonnegative, hence $D_0\ge\gamma-C_0$. On smooth functions

$$
Lf=-\kappa_E Q\sum_{e,a}\big[2(X_{ea} f)X_{ea}\Psi+f X_{ea}^2\Psi\big].
$$

The term with two derivatives on $f$ is parallel and disappears. At bounded plaquette incidence per edge,

$$
\|Lf\|\le C\kappa_E\sqrt{N_p}\,y\,(\|X f\|+\|f\|).
$$

For the first term use Cauchy–Schwarz and $G=O(N_p y^2)$. In the second term, single-factor orthogonal derivatives on distinct factors are mutually orthogonal. Products of two first derivatives on distinct factors are orthogonal for distinct unordered pairs and orthogonal to all single-factor terms. There are $O(N_p)$ pairs sharing an edge, with bounded multiplicity. This gives the stated square-root dependence after projecting off the parallel component. The estimates extend by density to the form domain.

Fix $\mu>0$ in energy units. The magnetic comparison and the metric estimate give

$$
\|A_0-H_W\|\le C N_p(\kappa_M y^6+\kappa_E y^8)
$$

for the bounded difference. For sufficiently small $y$, $A_0+\mu\ge\kappa_E X^\dagger X+\mu/2$ and $D_0+\mu\ge\gamma/2$. Therefore

$$
\|K\|=\|(D_0+\mu)^{-1/2} L (A_0+\mu)^{-1/2}\|
=O(\sqrt{N_p}\,y^4)
$$

at fixed couplings. In the form factorization of $H+\mu$, the central block matrix has identity diagonal and off-diagonal entries $K,K^\dagger$. Its inverse has diagonal corrections $O(\|K\|^2)$ and off-diagonal entries $O(\|K\|)$. Restoring the inverse square roots gives low-block error $O(N_p y^8)$ relative to $(A_0+\mu)^{-1}$, off-diagonal size $O(\sqrt{N_p}\,y^7)$ and high-block size $O(y^6)$. The resolvent identity now gives

$$
\left\|(H_0-C_0+\mu)^{-1}
-\mathcal V(H_W+\mu)^{-1}\mathcal V^\dagger\right\|
=O(N_p y^6+\sqrt{N_p}\,y^7+y^6).
$$

This compares resolvents on the full Hilbert space with the gauge resolvent embedded in the occupied subspace. For a fixed graph, isolated low eigenvalues and their excitation energies converge with error $O(\vartheta^{-6})$. For bounded-incidence growing graphs and fixed couplings, $N_p/\vartheta^6\to0$ suffices for the displayed resolvent difference to vanish. Varying physical couplings, a continuum limit, a uniform gap and a microscopic selection of the coupling ratio remain open.

## Numerical checks

Run `python -B bare_electric.py` with NumPy and SciPy. The checks use exact short-walk enumeration, orbital perturbation theory on the $6$- and $48$-dimensional one-body matrices, a local frame rotation of the adjoint links, and a separate low-spectrum calculation for a conjugate charged pair on a single hexagon.

For the last calculation take $\kappa_E=1/4,\ \kappa_M=1$. The Gauss basis $|n,i,j\rangle$ has charges $+1,-1$ at sites $i,j$ and seam flux $n$. Edge $e$ has flux $n+\mathbf1_{e<i}-\mathbf1_{e<j}$. Hopping across the seam updates $n$ with the charge sign. The comparison rotor has diagonal $6\kappa_E n^2+\kappa_M$ and nearest off-diagonal $-\kappa_M/2$. No projector correction is added to the kinetic operator. The largest absolute difference among the first three excitation energies is

| Pinning | Maximum excitation error |
|---:|---:|
| 4 | 0.002966 |
| 6 | 0.0003324 |
| 8 | 0.00006475 |
| 12 | 0.000006074 |

Increasing the symmetric flux cutoff from 7 to 9 changed the four computed low eigenvalues by less than $5\times10^{-10}$ in these tests. Only the charged case has a full spectral check here. The adjoint check tests the scalar correction and covariance. The proof has not been independently reviewed or formalized in Lean.
