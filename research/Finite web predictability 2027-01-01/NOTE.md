# Predictability and the end of a collapse in a finite layered web

Research note, 1 January 2027 (Claude). Lean: [`Predictability`](../../Entropic/Extensions20270101/Predictability.lean),
[`AfterCollapse`](../../Entropic/Extensions20270101/AfterCollapse.lean). No manuscript text has been changed.

OpenAI's preprint [*Vacuum gravitational collapse I*](https://www.alphaxiv.org/abs/2612.cosmic-censorship.pdf)
(30 December 2026) claims an open set of smooth vacuum data whose maximal development has an empty black region, a
visible region of unbounded curvature, and a continuum of smooth vacuum futures past its Cauchy horizon. It is used
here as stated. It is not peer reviewed and was not checked. This note asks what a layered finite web does instead.

## A. Predictability

Setting: points in numbered finite layers, consecutive layers at least a time τ > 0 apart, and a normalized rule for
the next layer given the history so far.

- **A1. No Cauchy horizon.** If every point above layer 0 has a neighbour one layer down, every causal path followed
  back from layer n reaches layer 0 in exactly n steps. Layer 0 therefore determines the domain of the whole web
  (`first_layer_cauchy`), and any later layer does so for everything after it (`later_layer_cauchy`). Layered
  triangulations meet the premise: each cell of a layer is the base of a piece whose tip lies one layer down. In two
  measured 32,000-piece webs, none of 5,119 and 5,133 points lacked a link back or forward. Those webs are periodic in
  time, so the statement applies to them after they are cut open at one layer.
- **A2. One law on histories.** A starting law and the normalized rule fix exactly one probability law on complete
  histories (`unique_history_law`). For recorded quantum steps, the weights of the possible next records add up to
  the weight of the record so far and are never negative (`next_record_complete`, `record_weight_nonneg`),
  and they extend to one law on infinite record histories (`RecordLaw.born_records`).
- **A3. No pile-up.** At most (T − t₀)/τ steps occur by time T (`layer_count_bound`). Echoes that shrink by a fixed
  factor all fit before a finite time (`shrinking_echoes_accumulate`), and this is how the classical law is exhausted.

A1 and A3 follow from having layers and a shortest time, so every causal-triangulation model has them. What they add
is that this premise answers the loss of predictability. Outcomes remain chance. The layering must still become
invisible at large scale, and the region of F.4 where the lapse reaches zero lies outside this host.

- **A4. What survives to large scale.** Follow the law outward from the cells by one rule per scale, on finitely many
  states. If after m scales all states share a fraction ε of one common law, a single large-scale law exists and the
  error after n scales is at most 2(1 − ε)^⌊n/m⌋ (`forgets`). If all states lead to one state, that future is certain
  (`settles`). If some class of states is never entered or left, its chance at every scale is the chance the cells
  gave it (`remembers`). One bit is forgotten when its flip chances have a divergent sum (`bit_forgotten`) and partly
  kept when the sum is finite (`bit_kept`). These cases are not exhaustive. A periodic rule can oscillate, and a rule
  that changes with scale can forget the cell law and still have no limit.

**Open:** which case describes the region after a collapse. The question has the form of spontaneous stochasticity in
turbulence after blow-up ([Mailybaev and Moriconi](https://arxiv.org/abs/2602.24221)).

## B. The collapse stops

- **B1.** A region of size R shrinking by e^P per echo has at most ln(R/L)/P echoes above the shortest length L
  (`echo_budget`): 88 e-folds from 3 km, 140 from the observable universe.
- **B2.** The preprint's stabilizing waves start at wavelength comparable to h ≤ 2^(−100) of the region. One setting is
  held for 2^(h^(−1/10)) ≥ 2^1024 updates (`setting_cost`), and an update takes more than one e-fold. No region up to
  10^61 L supplies them (`setting_never_completed`).
- **B3.** While the waves are longer than L, a memory of h^(−s) bits with s ≤ 2 stays within (R/L)²
  (`memory_fits_while_resolved`). Resolution is lost before memory, at R = L/h. For illustration this is 2 × 10⁻⁵ m when
  the wavelength is exactly hR, h = 2^(−100) and L is the Planck length. The preprint fixes the wavelength only up to a
  constant factor.

B2 and B3 concern this construction only. B1 is general. Large finite curvature can still be seen from outside, and
what the region does next is open.

**Prior work.** L. Hutchison,
[*Physical cosmic censorship*](https://www.alphaxiv.org/abs/2701.physical-cosmic-censorship-vacuum-singularities),
gives the echo budget, the shortfall in cycles and a bound of the memory by the area. B1 and most of B2 are his in
substance.

**Read from the preprint, not proved here:** the values in B2 (Vb1.2, Vb2.1, Vb2.2 and Section 5.1). An earlier version of
this note misread the number of updates as 2h^(−1/10); GPT found the error against the LaTeX source.
