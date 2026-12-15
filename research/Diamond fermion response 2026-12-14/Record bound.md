# When can direction records supply a free Wilson term?

Appendix I.9 gives the one-particle rate $r_W=R s$, with $R=\lambda d/(2c)$ and illustrative values 0.2683 and 0.2732. The November 14 renewal note leaves the passage to a filled Fock space open. The following result concerns one specific passage, with a shared Poisson event at each cell. It places a limit on **exactly additive** Euclidean Wilson dynamics. No unique strength follows.

## Assumptions

* Use a finite periodic bipartite diamond lattice with four distinct neighbors per cell. One spin doublet, $N_c$ colors, and unrestricted fermionic occupation give $g=3(2N_c)$ directional modes per four-neighbor star. A single flavor suffices. Work at fixed links, including the zero-field case.
* Each cell has independent Poisson renewals of rate $\lambda$. Each event contributes one linear amplitude contraction $K_b$ on the full Fock space, $\|K_b\|\le1$. This includes a normalized return matrix element of a unitary with an auxiliary record. The mean amplitude is taken before extracting its generator. A common scalar normalization of the **averaged transfer** is allowed.
* These events alone supply the entire quadratic Wilson term up to a scalar on the whole Fock space. Other Hamiltonian terms can be supplied separately. The comparison assumes a Euclidean amplitude transfer. An inclusive dissipative channel, a generator for the one-particle sector alone, nonlinear conditioning per outcome, and a fitted low-energy effective Hamiltonian require separate arguments.

## The sign and the sharp rate limit

Let $D_b$ be the projection orthogonal to the symmetric combination of the four transported neighboring amplitudes, including spin and color identities. Its rank is $g$. Let $N_b=d\Gamma(D_b)$ denote the sum of its occupied fermion numbers. The spectrum is $0,1,\ldots,g$. Count particles on sublattice A and holes on B, with the sublattice referring to the **neighbors** of the central cell:

$$
X_b=N_b\quad (\text{neighbors A}),\qquad
X_b=gI-N_b\quad (\text{neighbors B}).
$$

The second expression follows from the canonical anticommutator, with conjugate modes for holes. It is gauge covariant and number conserving in the original variables. This is an explicit choice of what to record. It does not postulate that the state with B filled is the actual interacting vacuum.

Write $W_A,W_B$ for the Wilson operators on the two sublattices. The star sum is $W/2$ on either one by I.9. Hence, for $M$ cells,

$$
\sum_b X_b=\tfrac12 d\Gamma(W_A\oplus -W_B)+\tfrac{Mg}{2}I .
$$

This provides the opposite signs. The infinitesimal Poisson average has Euclidean generator $G=\lambda\sum_b(I-K_b)$ since the probability of two events is second order in time. Independent increments give $\exp(-uG)$ for duration $u$ even for overlapping stars.

Suppose $G=\lambda s\sum_b X_b+C I$. Compare the two half-filled product states with all A modes filled and B empty, or vice versa. Every $X_b$ has expectation $g$ in the first and zero in the second. These states have equal total charge and are local color singlets. Consequently the difference of the two expectations of $G$ is $\lambda s M g$. Each contraction can contribute at most $2\lambda$ to this difference, or $\lambda$ for a positive contraction. The scalar cancels. Thus

$$
\boxed{s\le 2/g \quad (\|K_b\|\le1),\qquad s\le1/g\quad (0\le K_b\le I).}
$$

Both bounds are sharp. Choose $K_b=I-sX_b$. Throughout the indicated range its spectrum lies in $[-1,1]$ or $[0,1]$ respectively. A second outcome $\sqrt{I-K_b^\dagger K_b}$ completes a two-outcome isometry. Retaining the return amplitude gives the desired positive Euclidean transfer after Poisson averaging. An event can have negative eigenvalues in the first case. This construction does not show that the substrate selects the return outcome or the particle-and-hole assignment.

## Exact cutoff test

Take $k$ with phases $k\cdot(n_j-n_0)=j\pi/2$ for $j=1,2,3$. The primitive translations are independent, so such a momentum exists and is distinct from zero. Up to a common factor the four phases are $(1,i,-1,-i)$. Their product must equal one after reinstating the common factor because the tetrahedral vectors sum to zero. Thus $z_j=e^{ik\cdot n_j}$ obey $z_j^4=-1$, $\sum_j z_j=\sum_j z_j^2=0$. The tetrahedral dot products give

$$
V\cdot V=\tfrac43\sum_j z_j^2-\tfrac13(\sum_j z_j)^2=0,\qquad
V^\dagger V=16/3,\qquad W=8 .
$$

The nearest-neighbor $Q$ therefore has rank one. Since $z_j^{-3}=-z_j$, the improved $Q_{\rm imp}=(5/6)Q$ also has rank one. With zero bare mass an extra branch has energy **exactly** $8r_W/d$ in I.9 units. This point is present on periodic grids divisible by four. It gives the necessary condition $r_W\ge1/8$ for the paper's optional cutoff $E_{\rm extra}\ge1/d$. The numerical search for the lightest extra branch gives the stronger estimate 0.1435. The weaker exact condition already decides this test.

| One shared renewal, one flavor | $g$ | Maximum $r_W$ for signed contractions | Maximum $r_W$ for positive contractions |
|---|---:|---:|---:|
| Spin doublet | 6 | 0.09107 | 0.04553 |
| Spin doublet with three colors | 18 | 0.03036 | 0.01518 |

The table uses the larger illustrative factor $R=0.2732$ with the Poisson law retained. The Poisson value $0.2683$ gives tighter bounds. The comparison does not extend the Poisson proof to a different stochastic clock. Both maxima miss the exact cutoff and the previously estimated improved photon-speed match near $r_W=0.168$ at $m/t=0.003$. The cutoff argument is independent of that electromagnetic fit. A lighter extra branch may still decouple in a continuum limit.

## What changes the conclusion

1. **One shared event on all occupied modes.** Applying the one-mode amplitude $1-s$ to every counted mode at that same event gives $K_b=(1-s)^{X_b}$. The Poisson generator is $\lambda[1-(1-s)^{X_b}]$. Two excitations cost $\lambda(2s-s^2)$, producing a deficit $\lambda s^2$ relative to additivity. The one-excitation rule survives, while the many-body theory acquires interactions. At full recording the response saturates after the first excitation.
2. **Mode-resolved events.** At rate $g\lambda$ per cell choose one of the $g$ modes uniformly and apply $I-s n_j$ for its particle or hole number. The mean generator is exactly $\lambda s X_b$ for all $0\le s\le1$. The averaged operator is basis independent. This changes the rate assumption. A parallel collection of independent clocks and a single shared renewal give different generators.
3. **Conditional scope.** The complete direction record of I.9 remains a valid single-particle rate calculation. Its use in the free many-body Hamiltonian requires an additional transfer prescription. The current direction-record and color data do not determine that prescription or force the coefficient for speed matching. The independent question for the microstructure is whether it records one joint event, independent mode events, or an amplitude with a different clock and contraction rule.

## Checks and provenance

Run `python -B record_bound.py`. The standard-library check tests the particle-hole transformation on all 256 occupation states of a four-port spin doublet with integer arithmetic, the number-operator annihilating polynomial, both sublattice Fourier symbols on a 27-cell-per-sublattice grid, the special extra mode, and the rate bounds. The proof is analytic and has not been formalized in Lean.

The starting assumptions come from Appendix I.9, the November 14 renewal-hop note and November 16 matter-record comparison under the native color running project. See [the Wilson comparison](Wilson%20comparison.md) for the conditional electromagnetic fit. No prior simulation or manuscript value was changed.
