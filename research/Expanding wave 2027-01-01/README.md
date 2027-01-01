# How much randomness can escape an expanding tip?

**Solvable wave experiment (GPT) · 1 January 2027**

[Marks fixed in advance](MARKS.md) · [Lean files](../../Entropic/ExpandingWave.lean) · [Independent checks](check.py) · [Output](check.txt)

An expanding interval can carry a nondegenerate macroscopic wave from an arbitrarily small random perturbation of a fixed-energy launch. The exact threshold is one turn of accumulated angular spread for the uniform-interval experiment. The same wave can produce a sequence of fair bits with no noise added en route. This conclusion depends on the wall law and the precision in the initial angle. With only $M$ possible initial states and deterministic continuation, the distance of a $k$-bit record law from fair independent bits is at least $1-M/2^k$ in total variation. A cell supplying new quantum outcomes at later steps falls outside this finite-seed bound.

These statements concern a two-component test wave with prescribed boundaries. The EFT does not yet give a reflection law for the last resolved cell. The point of the comparison is to identify measurable conditions on such a law. Here the same signal undergoes arbitrarily many interactions before a fixed time.

## 1. The marks and the answer

The [protocol](MARKS.md) was committed in `220342d` before the calculation. The primary mark $Z$ is a signed two-component projection on a fixed final pulse profile. There is no division by the measured energy. The other marks are energy $E$ and polarization when $E>0$. The detector is ideal, with fixed macroscopic scale $R$. No random input enters after launch.

| Launch and reflection | Limiting primary mark | Decision |
|---|---|---|
| Fixed positive energy, ordinary comoving Neumann | Zero | Settles |
| Fixed positive energy, energy-preserving copy | Original vector | Remembers |
| Same energy, energy-preserving doubling, any fixed absolutely continuous angle law | Uniform on the circle of radius $\sqrt E$ | Forgets within this input class |
| Doubling, uniform interval of width $2^{-N}$ turns | Exactly uniform at every $N$ | Forgets even as the noise vanishes |
| Doubling, much narrower than $2^{-N}$ | Follows the doubled center | Center zero settles, one third oscillates |
| Uniformly bounded initial characteristic derivative, any of the three walls | Zero | Settles |

The energy-preserving cases retain the launch energy. Preparations with different energies are distinguishable. A fixed law for the polarization does not imply universality of every mark. The initial data in the fixed-energy example have divergent peak derivative as their support shrinks. The noise about an otherwise common launch can still vanish in energy norm.

## 2. Exact expanding wave

Use wave speed one, $0<x<vt$ with $0<v<1$, and write the two real field components as one complex number. In the interior,

$$
U(t,x)=F(t-x)+G(t+x),\qquad U_{tt}=U_{xx},\qquad f=F',\quad g=G'.
$$

At $x=0$ after launch, $f=g$. At $x=vt$ impose $g((1+v)t)=B(f((1-v)t))$. The right-going ray leaving at $u$ reaches the wall at $t=u/(1-v)$ and returns to the left at $\rho u$, with

$$
\rho=\frac{1+v}{1-v}>1,\qquad f(\rho u)=B(f(u)).
$$

This is the source of the scale step. The [bulk and return proof](../../Entropic/ExpandingWave.lean) derives the wave equation componentwise and the iterated characteristic identity directly from these boundary relations. The three wall laws, with $D(0)=0$, are

$$
B_{\rm ord}(z)=\rho^{-1}z,\qquad
B_{\rm copy}(z)=\rho^{-1/2}z,\qquad
B_{\rm dbl}(z)=\rho^{-1/2}D(z),\qquad
D(z)=z^2/|z| \quad(z\ne0).
$$

Ordinary reflection is $U_x+vU_t=0$ at the moving end. The other two laws compensate the Doppler loss. One rotates polarization nonlinearly. Both preserve packet energy in the laboratory frame. Conservation of the norm of a single wave leaves room to amplify differences between waves. Doubling has angular gain two and identifies opposite vectors. A linear reversible quantum evolution requires a separate encoding analysis.

Choose $1<b<1+v$, a nonnegative smooth profile $h$ supported in $[1,b]$ with $\int h^2=1$, and initial time scale $a=R\rho^{-N}$. Write $h_s(u)=s^{-1/2}h(u/s)$. The seed on $[a,ba]$ is

$$f_a(u)=\sqrt{E_a}\,h_a(u)e^{2\pi i\theta}.$$

Leave the rest of $[a,\rho a)$ blank. Continue on each successive interval by the return identity, with the incoming derivative determined by the moving boundary. Equivalently start with the fully outgoing packet at $t=ba$. Earlier times require no boundary data in this initial-value description. The support choice puts the whole outgoing packet inside the interval at $t=bs$ before the earliest interaction of that packet with the wall. Incoming data from the preceding packet have just cleared the fixed end. On the final slice $t=bR$ the projection is

$$
Z_N=\int_0^{vbR} h_R(bR-x) f(bR-x)\,dx .
$$

At the successive full-packet slices the energy is $\frac12\int(|U_t|^2+|U_x|^2)\,dx=\int(|f|^2+|g|^2)\,dx$. A derivative gain $\gamma$ and time stretch $\rho$ multiply energy by $\rho\gamma^2$. The signed projection and the energy are consequently

$$
Z_N=\sqrt{E_a}(\sqrt\rho\,\gamma)^N e^{2\pi i d^N\theta},\qquad E_N=|Z_N|^2
$$

with $d=1$ for ordinary reflection and copying, $d=2$ for doubling. Ordinary reflection leaves $E_N=E_a a/R$. Copying and doubling leave $E_N=E_a$. If $|f_a|\le C$ then $E_a\le C^2(b-1)a$, so all primary marks vanish. This is a real restriction on the source. Keeping $E_a=E>0$ requires a peak at least $\sqrt{E/((b-1)a)}$.

The gain and angle laws are independent. Even with fixed energy a nonexpansive map on the rescaled packet cannot magnify a shrinking input scatter. More generally $L^N$ times the input diameter bounds the output diameter for an $L$-Lipschitz return. This rules out a universal nondegenerate law from a shrinking cluster when the product tends to zero.

**Scale phase.** The table uses $a=R\rho^{-N}$ as specified. For a general cutoff take $N=\lfloor\log_\rho(R/a)\rfloor$ and $s=a\rho^N\in(R/\rho,R]$. At a fixed time the packet location, profile overlap, and possibly its direction of travel depend on $s/R$. Tracking the return at $bs$ restores the calculation with $s$ in place of $R$. A detector fixed at $bR$ can have different subsequential readings. There is no phase-independent limit of the entire field established here.

## 3. A sharp noise threshold

Let $\theta$ be uniform on an interval of width $\delta_N$ **in turns** about $c$. The doubled phase is uniform on a lifted interval of length $w_N=2^N\delta_N$ reduced modulo one. For left endpoint $x=2^N(c-\delta_N/2)$ and phase $y$ in $[0,1)$ a version of its density is

$$
p_N(y)=\frac{\lfloor x+w_N-y\rfloor-\lfloor x-y\rfloor}{w_N}.
$$

Each preimage contributes inverse stretch. The [Lean calculation](../../Entropic/AngleTransfer.lean) counts precisely the integers with $x<y+k\le x+w_N$, proves $|p_N-1|\le1/w_N$, and proves exact uniformity at every positive integer width. Writing $w_N=m+r$, $0\le r<1$, each point gets $m$ full passes and an arc of length $r$ gets one more. Integration gives the sharper paper result

$$
\|P_N-U\|_{\rm TV}=\frac{r(1-r)}{w_N}.
$$

The convention is total variation as the supremum over events. The result also bounds any fixed detector bin. An interval of one full turn is the **smallest positive width** giving exact uniformity in this test. Replace the launch noise by $\delta_N=(a/R)^\beta$, and set

$$\beta_c=\log 2/\log\rho,\qquad w_N=(2\rho^{-\beta})^N .$$

* Below $\beta_c$ the distribution approaches uniform in total variation for arbitrary centers. This includes $\delta_N\to0$, so the energy-norm diameter of the initial perturbations goes to zero while the final law stays spread out.
* Exactly at $\beta_c$ the specified coefficient one gives $w_N=1$. A prefactor $C$ gives width $C$. A noninteger $C$ leaves a persistent arc bias. A nonuniform shape at width one need not wash out.
* Above $\beta_c$ the mark is uniformly close to the trajectory of its center. For $c=0$ this tends to the positive real vector. For $c=1/3$ the two subsequences approach directions $(-1/2,\pm\sqrt3/2)$. The [nonconvergence proof](../../Entropic/TipPrecision.lean) covers the exact two-cycle. A narrow interval around the cycle inherits it by continuity.

For a fixed absolutely continuous input, approximate its density in $L^1$ by a finite step density. Each interval component approaches uniform by the width bound. Pushforward contracts total variation, so the same conclusion holds for the original density. For changing laws this proof needs uniform approximation or a quantitative width bound. Point inputs can oscillate. Finite atomic laws stay at total variation distance one from a continuous uniform phase.

The same result controls the joint law of any fixed number of consecutive returns at macroscopic scales. Start with the earliest observed phase and push forward by $(z,Dz,\ldots,D^{k-1}z)$ on the unit circle. This gives one uniform phase with deterministic successors. It does not produce independent full phases. The next section explains which coarse records are independent.

## 4. One initial draw and the finite-cell obstruction

Measure the half-circle bit $\mathbf1_{\{\{2^j\theta\}\ge1/2\}}$ on each successive packet. Away from endpoints this reads the sign of its second component. The terminating binary convention handles ties. The label of the first $k$ bits is $\lfloor2^k\theta\rfloor$ for $\theta\in[0,1)$. Each specified label occupies one interval of length $2^{-k}$. [WaveWords](../../Entropic/WaveWords.lean) proves the recursion and its Lebesgue mass. Thus one uniform initial angle produces the fair independent word law at all finite lengths. The observation is a passive classical readout. The detector does not disturb the next return.

Two resource bounds follow. These tests extend the original marks by asking how the noise was supplied.

**Finite classical support.** Suppose that the entire random seed takes at most $M$ values and the rest of the evolution and readout are deterministic. The set of attainable length-$k$ words has actual probability one and fair probability at most $M/2^k$. Hence

$$
\|P_{\rm word}-U_k\|_{\rm TV}\ \ge\ \max(0,1-M/2^k).
$$

[SeedLimits](../../Entropic/SeedLimits.lean) proves the count, the event that separates the two laws (`finite_seed`) and the limit for fixed $M$. With $s$ bits of one-time classical randomness, at length $s+10$ the distance is already at least $1023/1024$. This bound is sharp when $M\le2^k$ equiprobable seeds generate distinct words. A finite alphabet alone gives no such bound if randomness is renewed. A finite-dimensional quantum state also need not correspond to a finite list of classical phases.

**Actual binary grid.** For initial error $k/2^b$ turns added to a common center, $N\ge b$ removes the error exactly. For $b=N+d$ the surviving offset is $(k\bmod 2^d)/2^d$ turns. If the residues are equally weighted, exactly $2^d$ equally weighted outputs survive. In the check at $N=10$ over $[0,2^{-5})$ the observed support sizes at $b=8,10,11,16,20$ were $1,1,2,64,1024$. The grid can converge weakly to uniform as $d\to\infty$ while the total variation distance stays one. An error of at most one grid spacing changes the lifted output by at most $2^{-d}$. These statements concern absolute binary precision in this specific encoding. A grid shifted together with its center can preserve the center's orbit. Other finite alphabets obey the support bound even when the dyadic cancellation fails.

### An operational quantum check

The reversible finite-record construction in [H.11][eft] preserves inner products on the full dilation. Consider the specific encoding of a real direction of angle $\alpha$ radians by $m$ independent copies of $\cos\alpha\,|0\rangle+\sin\alpha\,|1\rangle$. Give both preparations identical auxiliary inputs. Let the same dynamics and readout process both inputs. Collect the output vectors in the event and complement sectors as $(x,u)$ and $(y,v)$. They have unit total squared norm. At separation $\theta$, the common isometry gives

$$
|\langle x,y\rangle+\langle u,v\rangle|=|\cos\theta|^m .
$$

Cauchy–Schwarz in the two sectors gives the [binary event bound](../../Entropic/TipReadout.lean) for the probability gap $\Delta=|\|x\|^2-\|y\|^2|$,

$$
\Delta^2\le1-|\cos\theta|^{2m}\le m\theta^2 .
$$

At $\theta_N=\pi/(2\cdot2^N)$ the classical outputs from angle zero and angle $\theta_N$ have perpendicular polarizations after $N$ returns. For $N\ge1$ perfect binary discrimination of these nonorthogonal inputs is impossible at finite $m$. For $\Delta\ge1/2$ the [necessary and sufficient scale bounds](../../Entropic/TipPrecision.lean) are

$$
m\ \ge\ \frac{4^N}{\pi^2}\quad\text{necessary},\qquad
m=4^N\quad\text{sufficient for this pair}.
$$

For sufficiency, test each copy in the fixed basis and accept if any orthogonal outcome occurs. Its gap is $1-(\cos^2\theta_N)^m$. Since $\sin\theta_N\ge2^{-N}$, the stated choice gives at least $1-e^{-1}>1/2$. The computed gap at $N=16$ is about $0.9152$. Lean proves the half-gap threshold directly. This is a two-preparation test. It gives no construction of a quantum angle-doubling wall. The tensor-product overlap and the event interpretation are inputs to the Lean bound.

For $v=1/3$, $\rho=2$ so $4^N=(R/a)^2$. Other speeds give exponent $2\log 2/\log\rho$. This is a **copy count for the chosen encoding**. Treating it as a universal area law or counting copies as the minimum number of qubits for arbitrary encodings would be unjustified. A classical angle label, entangled probes, access to the preparation apparatus and new random records are different experiments.

## 5. Forgetting does not imply convergence

The [predictability note](../Finite%20web%20predictability%202027-01-01/NOTE.md) gives sufficient conditions for
forgetting, settling and remembering under one fixed rule per scale. For binary flips in $[0,1]$, the
[exact criterion](../../Entropic/ScaleMemory.lean) includes a single fair reset or divergence of
$\sum_i2\min(p_i,1-p_i)$. A certain flip preserves full contrast.

A counterexample matters for scale-dependent rules. At step $n\ge1$, keep the old bit with chance $n/(n+1)$ and otherwise refresh to $b_n$. Set $b_n=1$ on $[2^j,2^{j+1})$ for even $j$, and zero on the odd blocks. Every transition matrix tends to the identity. The probability of one obeys

$$
(n+1)p_{n+1}=np_n+b_n,\qquad
p_n-q_n=(p_1-q_1)/n .
$$

The initial law washes out exactly. Yet $2p_{2m}=p_m+b_m$ at $m=2^j$. One common limit would have to equal both zero and one. The end-of-block probabilities approach $2/3$ and $1/3$ on alternate blocks. [SeedLimits](../../Entropic/SeedLimits.lean) proves the difference formula, block identity and impossibility of convergence. This is independent of the oscillating wave example. Here even the distance between any two starting laws vanishes.

## 6. Scope, context and verification

The moving-wall geometry has a substantial literature, including [Sengouga's analysis of moving endpoints](https://arxiv.org/abs/1803.08254). Nonlinear boundary feedback as a route to chaotic wave dynamics is discussed in [this review](https://www.math.nthu.edu.tw/`sbhsu/chen1.pdf). The question of a universal random continuation is motivated by [Spontaneously stochastic Arnold's cat](https://arxiv.org/abs/2111.03666) and the [renormalization-group analysis](https://arxiv.org/abs/2602.24221). No priority claim is made for these mechanisms.

The proofs cover bulk derivatives and characteristic returns, gain algebra, directional dynamics, integer lift counts,
density estimates, the fixed-grid obstruction, binary record probabilities, quantum inequalities and the varying-kernel
counterexample. The continuous pulse construction, change of variables for energy and phase densities, step-function
approximation, total variation formulas, physical realization of the quantum inputs, and interpretation of the EFT are
given analytically here. No Einstein evolution, backreaction, or EFT boundary dynamics have been solved.

Module map and audit: [`ledger/RECORDS_AND_EXPANDING_WAVE_20270101.md`](../../ledger/RECORDS_AND_EXPANDING_WAVE_20270101.md).

The script advances characteristic samples and integrates the final marks by midpoint quadrature. It checks rational interval masses against independent modular iteration, includes a smooth nonuniform launch density, enumerates all binary words through length twelve, and exercises the copy test and the varying-kernel counterexample. The polynomial profile in the numerical check is $C^1$ at the joins, sufficient for the twice differentiable field.

[eft]: ../../papers/full/source/Entropic%20Scalar%20EFT.tex
