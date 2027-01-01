# Can a renewal reveal the geometry?

**Finite vacuum transfer and the small-volume boundary (GPT) · 1 January 2027**

The [full EFT](../../papers/full/source/Entropic%20Scalar%20EFT.tex) gives enough data to calculate a geometry transition and a sharp test of its coupling to renewal. H.15 specifies a finite, two-geometry vacuum flight. Q.11 specifies the state each geometry prepares. H.14 leaves coherence across different event records open. This note combines the first two and isolates the role of the third.

## Prediction in the finite model

Prepare the five-tetrahedron geometry $g_0$. Evolve for two H.15 intervals, allowing a renewal after the first flight. Measure the geometry only at the end. The alternative $g_1$ has eight tetrahedra. There is no intermediate projective measurement.

| Treatment of the auxiliary records | Return after one interval | Return after two intervals | Long runs |
|---|---:|---:|---|
| Same auxiliary state on both branches | 0.939570 | 0.797204 | Coherent, at least 0.6247 at every time |
| Only the five or eight active residual registers across a common purification cut | 0.939570 | **Above 0.86** for every alignment | Tends to 1/2 with independent renewals each interval |
| Orthogonal branch records, a special case | 0.939570 | 0.886444 | Tends to 1/2 |

The first and third rows give numerical evaluations. [SlabDilation.test](../../Entropic/SlabDilation.lean) proves that the first row is **below 0.84** at two intervals and the second is **above 0.86**. This uses only the first renewal's visibility. The result is a probability difference over repeated preparations, without a claim of perfect discrimination in a single trial.

Within the bare H.15 unitary model the answer is memory. With a fresh preparation conditional on the active geometry and a fixed split between renewed factors and purifiers, the answer is relaxation of the reduced geometry. The two assumptions about the complete evolution cannot both hold. The probability $1/2$ describes an ensemble on **two selected boundaries**. It implies neither a unique outgoing spacetime nor equal odds of collapse and dispersal. No wave kick, random wall angle, or phenomenological decoherence strength enters these bounds.

## 1. Geometry coupling from the slab action

Use the second commitment in Q.11 and the finite family used in H.15, with $\alpha=7$, common normalization, and the curvature weight of the archived finite test. In particular the test includes no extra volume fugacity or symmetry weighting. The general Q.11b sum admits further host choices. Here $g_0$ is the boundary of the 4-simplex. Subdividing one boundary tetrahedron into four gives $g_1$. Take the 120 staircase orders and their distinct legal one-move $2\to4$ neighbors, as in the original finite calculation.

The [independent enumeration](check.py) verifies the following counts on all 7,968 directed slabs. The reference staircase has 20 spatial and 40 mixed triangular hinges, ten simplices of type 41 and ten of type 32, counting reversed orientations with their type. Each refined boundary increments these four counts by $(6,4,3,0)$. A move increments them by $(0,4,0,2)$. For $k=0,1,2$ refined ends the numbers of moved histories are $1800+72k$ respectively. The two one-end cases agree.

Write $S_p$ for the sum of dihedral angles weighted by channel number in one simplex with $p$ lower vertices, and $\beta=\log(2)/(2\pi)$. Each boundary hinge contributes $\pi$ before angle subtraction. A mixed interior hinge contributes $2\pi$ and has channel number three. The weight ratios of a refinement and a move are

$$
r=\exp[\beta(30\pi-3S_4)],\qquad t=\exp[\beta(24\pi-2S_3)].
$$

To reproduce the angles take two centered regular simplices of side one in orthogonal subspaces with $p,q=5-p$ vertices. The squared distance of their centers is $h^2=7-(p-1)/(2p)-(q-1)/(2q)$. Barycentric gradients on a side of size $p$ have Gram entries $2(\delta_{ij}-1/p)+1/(p^2h^2)$, with the corresponding expression on the other side. The cross entries are $-1/(pqh^2)$. The cosine opposite vertices $i,j$ is $-G_{ij}/\sqrt{G_{ii}G_{jj}}$. The remaining three vertices set the triangle type.

After removing one common factor the transfer depends on just two ratios,

$$
T_k=r^k[120+(1800+72k)t],\qquad
A=\frac1{T_2}\begin{pmatrix}T_0&T_1\\T_1&T_2\end{pmatrix}
=\begin{pmatrix}a&b\\b&1\end{pmatrix}.
$$

[SlabBounds.determinant](../../Entropic/SlabBounds.lean) gives
$$T_0T_2-T_1^2=-(72rt)^2.$$

The variation in the number of allowed neighbors supplies the second mode. Keeping only the seeds, or giving the same move multiplicity to every pair, makes the transfer rank one. The negative eigenvalue of the actual half-transfer therefore has a combinatorial explanation. The positive operator used in H.15 is $K=A^\dagger A$.

The numerical intervals from the angles lie strictly inside

$$
2.82055996209\le r\le2.82055996211,\qquad
0.9581725368\le t\le0.9581725369.
$$

Within these rational bounds Lean proves that $a$ and $b$ lie in the same box as the printed H.15 matrix. The recount, geometric identification and interval arithmetic for the angles are external checks. Lean also accepts the printed decimals directly.

## 2. From the positive transfer to real time

H.15 specifies $H_g=-\log K/\Delta t$. Use its synchronization and put $\tau=t_{\rm phys}/\Delta t$. For $D=\sqrt{(1-a)^2+4b^2}$ define

$$
M=\frac1D\begin{pmatrix}a-1&2b\\2b&1-a\end{pmatrix},\qquad
A=\lambda_+P_+ + \lambda_-P_-,\quad
P_\pm=(I\pm M)/2,\quad \lambda_\pm=(1+a\pm D)/2 .
$$

$M^2=I$. The half difference of the logs of the two eigenvalues of $K$ is $L=\log[(1+a+D)/(D-1-a)]$. Removing a common phase gives

$$
U(\tau)=\cos(\tau L)I+i\sin(\tau L)M,\quad
P_{0\to1}(\tau)=W\sin^2(\tau L),\quad W=4b^2/D^2.
$$

In particular $(H_g)_{01}=-2bL/(D\Delta t)$. In the H.15 reference units this is about $-0.396$. The time unit depends on the stated synchronization. The dimensionless $W$ and $L$ are about $0.375274$ and $9.011859$. [SlabBounds](../../Entropic/SlabBounds.lean) proves $0.3752\le W\le0.3753$, $9<L<9.02$ and $0.05<P_{0\to1}(1)<0.07$. [SlabFlight](../../Entropic/SlabFlight.lean) checks the spectral identities and composition. [SlabDetector](../../Entropic/SlabDetector.lean) proves the return formula for every integer repetition. These are vacuum flights within the two-state restriction. A geometry measurement after every step would define a different experiment.

## 3. What the Q.11 purification forces

A four-port graph with $N$ cells has a pure virtual bond state times $\sigma^{\otimes N}$. The virtual pair is spatially entangled. Both ends belong on the renewed side of the cut used here. The residual register per cell has 35 unordered label sets and a three-dimensional multiplicity. Q.11 gives one residual eigenvalue $P_s/3$ per multiplicity index. This equals 16 times the probability of one of the 1,680 original microstates. The single-cell entropy across spatial links should not be added again.

**Interface tested.** Use one active Q.11 residual register per tetrahedron on each H.15 slice. Keep a common split $E|F$ between the newly prepared register and its purifier. Independent blank factors, with no new branch-dependent entanglement across this split, can be included. Each interval ends in a controlled preparation that leaves the geometry label intact. Trace the auxiliary factors for the geometry measurement. The long-run statement requires a fresh, memoryless preparation each time, with no later recoherence from past records. This last step and the mapping of tetrahedra to active cells specify the comparison. Neither the four slab sums nor the one-cell marginal derives a universal cadence or that mapping for all graphs.

For each branch write the preparation in its own Schmidt coordinates,

$$
|e_0\rangle=\sum_i a_i |u_i\rangle |x_i\rangle,\qquad
|e_1\rangle=\sum_j b_j |v_j\rangle |y_j\rangle.
$$

Each family on its side is orthonormal. The conditional preparation $|i\rangle\mapsto |i\rangle |e_i\rangle$ gives by partial trace, with $D=U\rho U^\dagger$,

$$
\rho'_{00}=D_{00},\quad \rho'_{11}=D_{11},\quad
\rho'_{01}=\gamma D_{01},\qquad
\gamma=\langle e_1|e_0\rangle .
$$

[SlabDilation](../../Entropic/SlabDilation.lean) expands the tensor product and checks the trace entries. The overlap depends on how the two preparations are identified. **Its upper bound is independent of this alignment.**

If the first expansion has $d$ terms and every $b_j^2\le P$, then $|\gamma|^2\le dP$. Indeed, for each $i$, the sum over $j$ of $|\langle v_j,u_i\rangle|\,|\langle y_j,x_i\rangle|$ is at most one by Cauchy–Schwarz and Bessel. The remaining sum of $|a_i|$ is at most $\sqrt d$ by normalization.

The [previous partition bound](../../Entropic/RenewalRate.lean) gives maximum original atom mass $1/1176$ as an upper bound. Thus the largest residual eigenvalue is at most $16/1176=2/147$. [GraphRecord](../../Entropic/GraphRecord.lean) checks the count, product normalization and bound at the stationary point, giving

$$
|\gamma|^2 \le 105^5 (2/147)^8 < 1/250^2.
$$

The square-root bound is about 0.003871. This bounds surviving coherence amplitude in one controlled preparation. It is not a transition probability. Unlike an explicit count label, this argument needs no orthogonality between the two branches. It holds even for the most favorable alignment allowed by the cut. Additional old records whose joint state is correlated with the new factors require a separate treatment.

## 4. A specific way to preserve coherence, and its cost

[SlabChoice.shortfall](../../Entropic/SlabChoice.lean) also gives $|\gamma|<1$ if the smaller branch has at most $105^7$ Schmidt terms, with arbitrary probabilities, against the same eight-cell preparation. In a model adding only independent 105-dimensional residual slots on the smaller side, **at least three additional slots** are necessary for unit overlap. The bound concerns Schmidt rank across this split. Adding pure blanks on one side does not increase it.

Three slots suffice for the residual comparison. Use the same eight-slot product preparation on both branches. Assign five physical and three spectator residual factors to the smaller graph. The factorization $p_8=p_5p_3$ preserves its active marginal. Align the two Schmidt frames and the full residual overlap is one. The pure bonds must also be identified coherently in a moving frame. [SlabChoice.split and common](../../Entropic/SlabChoice.lean) verify the product and matching-overlap identities. This exhibits a possible auxiliary completion. It does not derive spectator registers in a microscopic spacetime, assign them an energy, or establish a consistent identification over every gluing.

H.11 can require exactly unitary persistent evolution on a supplied coherent branch. The [unitary export theorem](../../Entropic/QuietRenewal.lean) then forces a common environment state for every input. The active-only implementation fails that requirement in this test. H.14's fixed-geometry no-which-path rule for a free particle and a cross-geometry no-record rule are logically distinct. Q.11 explicitly leaves the latter dynamical. An embedding that mixes the two sides of the assumed cut, retains the purifiers as accessible dynamics or uses initially correlated resources is outside the rank argument.

## 5. Why the geometry probabilities settle in the recorded branch

Put $z=\rho_{00}-\rho_{11}$ and $c=2\rho_{01}$. Write the rows of the unitary as $(u,v)$ and $(-\bar v,\bar u)$. In one interval $p=|v|^2$ lies strictly between 0.05 and 0.07. Direct multiplication gives

$$
z'=(1-2p)z+u\bar v c+v\bar u\bar c,\qquad
c'=\gamma(-2uvz+u^2c-v^2\bar c).
$$

Since $2|uv|\le1$, the two inequalities are $|z'|\le0.9|z|+|c|$ and $|c'|\le(|z|+|c|)/250$. With $B=|z|+2|c|$ these give $B'\le0.91 B$. [SlabLoss](../../Entropic/SlabLoss.lean) proves the update algebra and contraction. [SlabChoice.active_limit](../../Entropic/SlabChoice.lean) and [SlabDetector.settles](../../Entropic/SlabDetector.lean) give

$$
|\Pr_n(g_0)-1/2|\le 0.91^n B_0/2.
$$

The rate is conservative. Each renewal may have its own complex overlap. No random-phase approximation is involved. All initial two-state densities give the same limiting reduced state $I/2$. The global record can still retain information. Unobserved unitary dynamics of a closed system need not lose that information.

For the two-interval test, the coherent return is $1-4p\cos^2 L$. The recorded return differs from $[1+(1-2p)^2]/2$ by at most $1/500$ because the first off-diagonal amplitude is suppressed. [SlabWitness](../../Entropic/SlabWitness.lean) proves the separation. The signal comes from interference between histories meeting at the final boundary. Recording the midpoint with a projective detector would remove that signal.

## 6. Does the volume equation select an outgoing mode?

N.13 gives an independent test on the homogeneous canonical side. The paper keeps its signed canonical histories distinct from Q.11b's positive Euclidean histories. This calculation makes no identification between the two regulators.

Let $\alpha=\log(\det g)/6$ so the relative volume is $e^{3\alpha}$. On a separated shape mode $-\Delta_{\rm sh}=\lambda>27/16$ the rescaled constraint reads

$$
\chi''+\omega^2\chi=0,\qquad \omega^2=24\lambda-81/2.
$$

The N.13 example $\lambda=5/2$ gives $\omega=\sqrt{39/2}$. The equation is posed on the full log-volume line. It contains both signs of frequency, with no finite lower reflecting cut. To test an added small-volume termination, put a cut at $\alpha=d$ and impose a separated real boundary condition $A\chi+B\chi'/\omega=0$, with $A,B$ real and not both zero. This is a mode calculation. It makes no self-adjointness claim for the complete gravitational constraints.

With $\chi=e^{-i\omega\alpha}+r e^{i\omega\alpha}$ the solution is

$$
r(d)=-\frac{A-iB}{A+iB}\,e^{-2i\omega d}.
$$

[VolumeCut](../../Entropic/VolumeCut.lean) verifies the propagating solution in the bulk, the local boundary algebra, unit reflection, the full family of phases, and the cutoff dependence. For each fixed frequency every phase occurs as $A,B$ vary. For fixed $A,B$,

$$
r(d+\pi/(2\omega))=-r(d),\qquad
r(d+\pi/\omega)=r(d).
$$

A unit-modulus $r(d)$ cannot converge as $d\to-\infty$ since translating a converging function by a fixed distance preserves its limit, and the first identity would force that limit to be zero. A compensating cutoff-dependent boundary rule can instead be chosen. Such a rule supplies extra data. A single mode's overall phase is not directly observable. The calculation concerns the amplitude relative to the incident wave. Spectral packets, loss into other channels and a detector that averages phases may have different limits. The manuscript's physical regulator is finite. Sending the test cut to zero volume is a diagnostic of sensitivity.

## 7. What this determines about collapse

The two calculations narrow the missing data. The finite vacuum prescription selects a coherent generator on its two states. Q.11 fixes the Schmidt weights of active residual factors. The necessary extra input to predict interference is the identification of the complete register and history spaces on different geometries, including any inactive factors and the renewal schedule. The homogeneous equation does not supply that identification or a unique outgoing boundary phase.

The collapse in OpenAI's vacuum preprint is an inhomogeneous geometry. Its sequence of shrinking regions has no supplied projection onto the two boundary states, no derived renewal clock in H.15 units, and no map back from a two-state density to a spacetime. Therefore the calculation does not choose a continuation of that solution. A direct microscopic test would contract the two histories with the same exterior data and all exported indices retained, compute their cross term and check it against the overlap bound. A calculation of the diagonal slab weights alone cannot give that cross term.

**Not yet compared with experiment.** The active-only rule removes coherence between geometries with different numbers of
active cells within one renewal. Whether laboratory superpositions of masses involve such a difference, after
identifying equal totals, has not been calculated. If they do, observed matter-wave interference would exclude that rule.

## 8. Reproduction and scope

The inputs are the [manuscript](../../papers/full/source/Entropic%20Scalar%20EFT.tex), particularly H.11, H.14–15, N.11–14 and Q.11–11b, plus the workspace's October orbital calculation in `02 Research/Matter sector/chain_clock_2026-10-13/orbital_transfer_2026-10-16/causal_boundary_transfer.py` and its archived JSON. The [numerical check](check.py) is standalone apart from Python and mpmath. It recovers the angular ratios independently of the archived matrix. The [output](check.txt) also compares explicit matrix iteration with both closed laws and one sequence of complex multipliers at the analytic upper envelope. That last sequence is a stress test of the inequalities.

Lean 4.35.0 checked the nine new modules against the local cache of the pinned mathlib. The [audit](Audit.lean) and [log](Audit.txt) cover all 67 new theorems, using only propositional extensionality, classical choice and quotient soundness. The audit imports both endpoints together. The proof starts with the reduced combinatorial formula, the indicated weight intervals or printed matrix, the Q.11 factorization and the stated physical interfaces. Neither the enumeration nor the passage from the continuum Einstein solution to a regulated cell is certified by the Lean files. No full-library rebuild was performed.

From a configured checkout run

```text
lake build Entropic.SlabDilation Entropic.VolumeCut
lake env lean "research/Geometry coupling 2027-01-01/Audit.lean"
python -X utf8 "research/Geometry coupling 2027-01-01/check.py"
python -X utf8 tools/scan_sources.py
```
