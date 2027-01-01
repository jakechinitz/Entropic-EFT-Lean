# Exact renewal records and the outgoing wave

**Research note (GPT) · 1 January 2027**

The [EFT](../../papers/full/source/Entropic%20Scalar%20EFT.tex) specifies a distribution of fresh closure records and a separate evolution of the persistent geometry and defect. This calculation asks what randomness the first supplies and whether it can drive the second.

**The sharp result.** Use the calibrated Gibbs law on the 1,680 oriented states of an unpinned register. Take $n$ independent ticks. An ordinary deterministic function of the recorded labels that always returns one of $m$ equally probable answers exists exactly when

$$
\boxed{m\mid48^n.}
$$

The optimum for a fixed binary word is $4n$ independent fair bits. On the 840-state source with orientation omitted it is $3n$. The full 48-way symbol carries more alternatives than four bits. These bounds concern exact fixed-length readout from the classical labels, without another seed or an option to skip. They do not bound Shannon entropy, quantum measurement randomness or approximate fairness.

**Allow a skip.** The threshold is the Gibbs entropy, about 10.70451 bits per tick. Below it, the minimum skip probability goes to zero. Above it, that probability goes to one. For example, there is a deterministic decoder that returns $10n$ exactly fair bits when successful, with probability of skipping tending to zero. Its failure probability is minimal for every block length at the specified calibration. The construction needs access to the block and may involve substantial storage and computation.

**Couple the wave.** In one explicit test, every measured sector word is exactly uniform. A single extra bit at each encounter recovers the surviving incident phase to within $2^{-n}$ sectors after $n$ encounters. In the exact unitary branch of H.11 and P.8 the exported environment factors out of the persistent system, so applying the test coupling to that system requires a change in its channel. No gravitational continuation law is assumed.

## 1. Why the calibration matters

Appendices B.1–2, P.8–9 and Q.4 specify four distinguishable ports with distinct magnetic labels from $-3$ through $3$. The oriented ensemble has $2\cdot7\cdot6\cdot5\cdot4=1680$ states. Write

$$
k=3K^2=144-\left[(\textstyle\sum_i m_i)^2-\sum_i m_i^2\right],
\qquad x=e^{-\eta/3},\qquad p(z)=x^{k(z)}/Z .
$$

A *shell* consists of all records with the same total $k$. In one tick there are 35 unordered sets of labels, each carrying 24 port orders and two orientations. Order and orientation are uniform within each set at every temperature. Assign the rank of the port order from 0 to 23, then take twice this rank plus the orientation bit. This gives the 48-way output. Reduction modulo 16 gives four independent fair bits. If the orientation is unavailable use the rank modulo 8. These are functions of the recorded labels with a fixed port convention. They need not be readable by every observer.

The multiplicities in [FiniteModel](../../Entropic/FiniteModel.lean) are reproduced by [RenewalAlphabet.grouped](../../Entropic/RenewalAlphabet.lean) and an independent enumeration in [check.py](check.py).

| $3K^2$ | 122 | 134 | 142 | 146 | 152 | 154 | 158 | 162 | 164 | 166 | 170 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Oriented states | 96 | 96 | 96 | 288 | 192 | 144 | 384 | 192 | 48 | 96 | 48 |
| States per tag | 2 | 2 | 2 | 6 | 4 | 3 | 8 | 4 | 1 | 2 | 1 |

The hard direction allows **any** predetermined decoder, including one designed with perfect knowledge of $\eta_*$. Why couldn't such a decoder trade one rare record against several common ones and get more exactly fair bits?

At the [unique stationary point](../../Entropic/ClosureRoot.lean), $\eta>0$ and $\langle K^2\rangle=3/(2\eta)$. If $x$ were algebraic, the mean would be algebraic since it is a rational function of $x$ with rational coefficients. Consequently

$$
-\eta/3=-1/(2\langle K^2\rangle)
$$

would be algebraic and nonzero. [Hermite–Lindemann](https://encyclopediaofmath.org/wiki/Lindemann%E2%80%93Weierstrass_theorem) would make its exponential transcendental. This contradiction gives **transcendence of the exact Gibbs base**. The Lean proof uses [StationaryFactor](../../Entropic/StationaryFactor.lean), [ExactRenewal.stationary_trans](../../Entropic/ExactRenewal.lean) and mathlib's `Complex.transcendental_exp`. It uses no decimal approximation of $\eta_*$. [RenewalRetry.calibrated](../../Entropic/RenewalRetry.lean) includes the existing existence and uniqueness theorem.

For any event $S$ in a fixed block define the integer polynomial

$$F_S(X)=\sum_{z\in S} X^{\sum_{i=1}^n k(z_i)}.$$

If $S$ has rational probability $a/b$, then $bF_S(x)=aF_{\rm all}(x)$. Transcendence forces a polynomial identity. Equating coefficients shows that $S$ has the same fraction $a/b$ in every occupied shell. This also gives the same probability under every recalibration of the Gibbs parameter on the same code. In particular, the top shell has exactly $48^n$ records. In lowest terms $b$ must divide $48^n$. Conversely any division of the uniform tag into equal parts works, and a union of parts attains the corresponding fraction. This proves the alphabet criterion and the stronger rational-event restriction. See [RenewalOdds](../../Entropic/RenewalOdds.lean).

The result relies on independent redraws with a common stationary parameter and access to the indicated classical alternatives. It does not assert that all conditional laws after selecting an exceptional present record remain product laws. A single persistent orientation shared across ticks would also change the count. The oriented theorem uses P.9's independent draws on all 1,680 states.

## 2. The price of a fifth bit and the gain from waiting

Suppose a block may instead emit a skip flag. Let $C_j$ be the number of histories with total $k=122n+2j$ and put $p_j=e^{-\eta_*(122n+2j)/3}/Z^n$, the mass of one history there. For $m$ equally likely accepted outputs the optimal skip probability is

$$
\boxed{P_{\rm skip}^{\min}(n,m)=\sum_{j=0}^{24n}(C_j\bmod m)\,p_j.}
$$

To see this, apply the polynomial argument to the difference of the masses of two successful answers. Their counts agree separately in every shell. At most $\lfloor C_j/m\rfloor$ histories per answer can be used. Split the shell into complete batches of $m$, return the position in a complete batch, and skip the remainder. This attains the lower bound simultaneously in every shell. If no complete batch exists, acceptance has probability zero. Conditional fairness is meaningful when the probability of success is positive.

For one tick and $m=32$ only levels 154, 164 and 170 leave remainders, each of size 16. The exact fraction skipped is $16(x^{154}+x^{164}+x^{170})/Z$. The [numerical check](check.txt) uses integer convolutions for the $C_j$ and a decimal bisection for the Gibbs weights.

| Ticks | Fair bits on acceptance | Minimum skip probability |
|---:|---:|---:|
| 1 | 4 | 0 |
| 1 | 5 | 0.02558179 |
| 1 | 6 | 0.16379960 |
| 8 | 80 | 0.58266002 |
| 16 | 160 | 0.04194761 |
| 32 | 320 | 0.000103127 |
| 64 | 640 | $5.98046\times10^{-10}$ |

The apparent jump above four bits per tick comes from permission to skip rare records. If every block must give an answer, even the highest-energy shell must divide evenly. Requiring a fresh record at a predetermined time may rule out waiting. The one-tick entropy is about 10.70451 bits. A separate greedy five-bit readout with no skips had total variation error 0.00387749. That approximation has no optimality claim.

**Ten bits per tick in the large-block limit.** From the stationary bracket $\eta_*<0.03$ and the tangent bound $e^{-t}\ge1-t$,

$$
Z/e^{-\eta_*122/3}\ \ge\ 1680-16800\eta_*\ \ge\ 1176 .
$$

Every block atom has mass at most $1176^{-n}$. There are at most $24n+1$ shells and fewer than $2^{10n}$ skipped atoms in each. Hence

$$
P_{\rm skip}^{\min}(n,2^{10n})
\le(24n+1)(128/147)^n\longrightarrow0 .
$$

This bound is conservative. The table evaluates remainders directly. [RenewalRetry](../../Entropic/RenewalRetry.lean) proves the lower bound and construction on each shell. [RenewalRate](../../Entropic/RenewalRate.lean) proves the probability bound and limit. [BlockDecoder.ten_bits](../../Entropic/BlockDecoder.lean) assembles one deterministic decoder, proves exact equality of all accepted masses at every temperature, proves optimality at the stationary point and takes the limit. [RenewalMass](../../Entropic/RenewalMass.lean) connects the block normalization to the manuscript partition sum.

The construction is related to classical extraction by grouping equally probable words, as in [Seroussi and Weinberger](https://arxiv.org/abs/1412.2192). Here the obstruction to exact fairness between different shells is derived at one fixed, known parameter. Ten bits is an explicit achievable rate with skips.


## 3. The sharp rate is the manuscript's entropy

Let $H=\text{gshare}(\eta_*)=\log Z+\eta_*\langle K^2\rangle=\log Z+3/2$ in nats per tick. Put $L_n=P_{\rm skip}^{\min}(n,m_n)$ for a positive integer output size $m_n$. Then

* if $m_n\le e^{nR}$ with $R<H$, then $L_n\to0$,
* if $m_n\ge e^{nR}$ with $R>H$, then $L_n\to1$.

That the optimal rate equals the entropy is the standard result for an independent source. What is specific to this
theory is the value of $H$, the exact rule $m\mid48^n$ without skipping, and the shell formula for the smallest skip
probability.

Thus every strictly lower rate is attainable with vanishing skip probability, and every strictly higher rate forces the success probability to zero. In bits the boundary is $H/\log 2\simeq10.7045087$. For an attainable binary rate $r$ take $m_n=2^{\lfloor nr\rfloor}$. The inequalities can be applied with any strict intermediate rate to absorb rounding for large blocks. The limiting behavior exactly at the boundary is left open.

Here is the change of measure behind the two estimates. For a threshold $T$ define

$$
D_T(s)=sT+\log Z((1+s)\eta_*)-(1+s)\log Z(\eta_*).
$$

It vanishes at zero and $D'_T(0)=T-H$. If $s(-\log p_j-nT)\le0$, direct substitution bounds $p_j$ by $e^{nD_T(s)}$ times the atom at parameter $(1+s)\eta_*$. Those tilted atoms sum to one with their multiplicities.

Below capacity, take $R<T<H$ and a small positive $s$ with $D_T(s)<0$. Apply the change of measure to the heavy atoms $p_j\ge e^{-nT}$. The leftover light atoms are fewer than $m_n$ per shell. Consequently

$$
L_n\le e^{nD_T(s)}+(24n+1)e^{n(R-T)}.
$$

Above capacity take $T=R$ and a small negative $s$ with $D_R(s)<0$. Success requires $C_j\ge m_n$, hence $p_j\le1/C_j\le e^{-nR}$. The same estimate now gives

$$
1-L_n\le e^{nD_R(s)}.
$$

[RenewalTilt](../../Entropic/RenewalTilt.lean) proves the derivative, tilted comparison and normalization. [RenewalThreshold](../../Entropic/RenewalThreshold.lean) proves the exact optimum for arbitrary $m>0$, both inequalities and both limits. Its bounds on the remainder formula hold at any real $\eta$. Identification as the optimum at the specified calibration uses stationarity. Numerical values here and in the table are independent calculations, outside the symbolic proofs.

## 4. What if a cell exports only a scalar?

The answer changes with the data available to the observer.

| Data available after $n$ ticks | Exact guaranteed fair bits | With a skip option |
|---|---:|---|
| All oriented labels | $4n$ | Sharp rate $H/\log 2$ in the limit |
| Port order, no orientation, and unordered labels | $3n$ | Same shell construction with adjusted counts |
| Full history of unordered sets or of $K^2$ | 0 | One fair bit from any nonconstant dyadic scalar history |
| Only the sum of $K^2$ | 0 | Every record must be skipped for two or more fair answers |

**Why summation matters.** Every exactly fair accepted output has the same number of representatives in each total-energy shell. Reweight by any function of that sum, including a selection window, and the accepted alternatives remain equally likely whenever the conditioning is defined. If the decoder itself sees only the sum, it is constant on that shell. It cannot accept even once. For the ordered sequence without tags, the highest shell has a single unordered history repeated across all tags, so an always-answer decoder is forced to a single output. These are [ScalarRecord.reweight, total_blind and tag_blind](../../Entropic/ScalarRecord.lean). Conditioning on individual ticks or on a path-dependent event generally has different effects.

**Order restores a fair coin.** Fix an arbitrary common ranking for blocks of each length. On $2^r$ scalar readings, compare the first and second halves. If different, return the sign of their ordering. If equal, apply the same rule to one half. A single reading gives a skip. Exchanging unequal halves cancels their signed contributions. Equal halves carry the product weights of the shorter problem with each one-tick weight squared. Induction gives zero signed mean, with outcomes $-1,0,+1$ and zero precisely on constant words.

For any independent and identically distributed finite scalar law $p$, the skip probability is exactly

$$
\sum_a p(a)^{2^r}.
$$

This tends to zero if no atom has mass one. Among deterministic one-bit decoders required to be conditionally fair for **every** such law including point masses, this is optimal pointwise on words. Each constant word must be skipped, as witnessed by a law concentrated at that value. [DyadicCoin](../../Entropic/DyadicCoin.lean) proves these statements. Its finite ranking can be chosen independently of the probabilities. This optimality criterion is stronger than calibration at a single stationary law. It gives no lower bound on nonconstant words for a specially calibrated decoder.

Using the eleven scalar probabilities $p(k)=C_k x^k/Z$ with $C_k$ the one-tick multiplicity at level $k$, the computed skip probabilities for one bit are

| Readings | 2 | 4 | 8 | 16 |
|---|---:|---:|---:|---:|
| Skip probability | 0.126917 | 0.00356689 | $5.57190\times10^{-6}$ | $2.05392\times10^{-11}$ |

The [check](check.py) uses lexicographic order and verifies balance separately at each total energy through four readings. Both the extraction and the obstruction are sensitive to the observation protocol. A scalar trajectory, a scalar sum and a recorded microscopic trajectory are three distinct physical assumptions.

## 5. A sector detector can miss a perfectly readable memory

[RenewedWall](../../Entropic/RenewedWall.lean) adds a test coupling to the [expanding wave](../Expanding%20wave%202027-01-01/README.md). This changes the single-launch experiment. There are $q$ sectors per turn, the angle $x$ is in sectors and the interaction is

$$
x_{i+1}=2x_i+b_i,\qquad b_i\in\mathbb Z.
$$

An observer records $s_i=\lfloor x_i\rfloor\bmod q$ after each encounter. The fractional part is $\{2^i x_0\}$ regardless of the drive. Thus

$$
s_{i+1}=2s_i+\lfloor2\{2^i x_0\}\rfloor+b_i\pmod q.
$$

For each fixed incident phase, subtraction recovers each driving symbol modulo $q$ from the observed word. The map is a bijection. A uniform driving word gives *exactly* the same uniform sector-word distribution at every incident phase. With $n$ fresh labels, one per reflection, the sharp feasibility test for a deterministic block readout is $q^n\mid d^n$. For $q=16$ or $48$ and $d=48$ one can simply draw the tag at each tick and reduce it modulo $q$. The observer need not know the phase for the uniformity result.

Now split each sector in half. Let $h_i$ report the upper half after reflection $i+1$, beginning at $i=0$. Starting with $D_0=0$ set $D_{i+1}=2D_i+h_i$. [SectorMemory](../../Entropic/SectorMemory.lean) proves, for **every** integer drive,

$$
D_n=\left\lfloor 2^n u\right\rfloor,\qquad
0\le u-2^{-n}D_n<2^{-n},\qquad u=\{2x_0\}.
$$

All the extra bits coincide for two launches, even with different drives, exactly when their $u$ values coincide. The measurement recovers $x_0$ modulo half a sector. It loses the whole-sector label and the initial half-sector ambiguity. It is already enough to distinguish $0$ and $1/3$ of a sector at the first reflection. The sharp distinction between apparent forgetting and memory concerns a sequence of observations at fixed angular resolution. A single late snapshot need not give the same information. Exact sector kicks, an aligned detector and the doubling wall are essential assumptions.

## 6. Which record could gravity use?

The H.11 and P.8 coherent branch keeps a persistent system. Suppose fresh preparations are independent of that input, and tracing out the entire export leaves exactly $\rho\mapsto U\rho U^\dagger$ for every input. Write $Z_{ji}$ for the vector of all environment amplitudes accompanying persistent transition $i\to j$. On matrix units the reduced-channel hypothesis reads

$$
\langle Z_{lk},Z_{ji}\rangle=\overline{U_{lk}}U_{ji}.
$$

[QuietRenewal](../../Entropic/QuietRenewal.lean) proves that any nonzero such array has $Z_{ji}=U_{ji}e$ for one fixed unit vector $e$, including on every superposition. This follows by choosing one nonzero entry and showing that all residual vectors have zero norm. The exported transcript can have internal randomness. Conditioning on its outcomes cannot select between different outputs of this persistent channel for the same input. Agreement merely on diagonal input probabilities would leave the key off-diagonal conditions untested.

For a path-preserving two-branch record with equal priors, a yes/no test of the transcript that guesses the path with probability $p$ and remaining coherence magnitude $V$ satisfies $(2p-1)^2+V^2\le1$. This is the restricted two-path setting of `visibility_budget`. It gives a quantitative cost for a readable mark in that model.

Consequently a physical use of the driving law in §5 needs a specified interaction, an accessible record, and a channel for the outgoing degrees of freedom. The coherent branch alone supplies no stochastic selection of persistent geometries. The result leaves open initially correlated systems, other channels and what happens at a terminal cell. It predicts neither an Einstein continuation nor the absence of visible high curvature.

## 7. Reproducibility

The 89 new application theorems are in 15 Lean modules. These [base](Audit.lean), [decoder](DecoderAudit.lean), [rate](RateAudit.lean), [scalar](ScalarAudit.lean) and [wave](WaveAudit.lean) audit files print their axioms plus two dependencies. Each has a corresponding text log. The combined wave audit imports all four entry points. The proofs use at most propositional extensionality, classical choice and quotient soundness. Some existence proofs use finite equivalences chosen noncomputably. The Python checks use explicit choices.

The pinned mathlib already contained the analytic component of the Lindemann proof. [Compatibility files](../../Entropic/Lindemann/NOTICE) adapt the remaining proof by Yuyang Zhao and supporting results from [mathlib](https://github.com/leanprover-community/mathlib4) under the included [Apache 2.0 license](../../Entropic/Lindemann/LICENSE). The dependency revision is unchanged. A future update supplying these declarations should replace the compatibility import with the upstream module to avoid duplicate names.

Verification used Lean 4.35.0 with a local build cache of the pinned mathlib, checking the new modules and the audit files directly. It did not rebuild the entire library. In a configured checkout with its dependencies available, the focused commands from the repository root are

```text
lake build Entropic.DyadicCoin Entropic.RenewalThreshold Entropic.SectorMemory Entropic.QuietRenewal
lake env lean "research/Exact renewal 2027-01-01/Audit.lean"
lake env lean "research/Exact renewal 2027-01-01/DecoderAudit.lean"
lake env lean "research/Exact renewal 2027-01-01/RateAudit.lean"
lake env lean "research/Exact renewal 2027-01-01/ScalarAudit.lean"
lake env lean "research/Exact renewal 2027-01-01/WaveAudit.lean"
python "research/Exact renewal 2027-01-01/check.py"
python -X utf8 tools/scan_sources.py
```
