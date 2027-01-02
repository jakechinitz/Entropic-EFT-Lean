# Can one register return to an earlier layer?

Yes, under the record rules alone. One register can visit geometric layers 0, 1, 0 at three different vertices while consuming three fresh logical slots. Its history still grows at every tick. This is a counterexample to inferring geometric order from record order. Whether the physical host permits this routing remains open.

The Lean results are in [ExportOrder.lean](../Entropic/Clock/ExportOrder.lean) under `Entropic.Clock.ExportOrder`.

## What the register retains

For a fixed seed and fresh draws b₀, b₁, …, the P.9 export pairs are (seed, b₀), (b₀, b₁), (b₁, b₂), … . Slot i first appears at depth i+1. The results `fresh`, `retained`, `recover` and `depth_injective` establish non-reuse, recovery of every draw and distinct archive states at distinct depths. Equal label values are allowed. Each depth has only finitely many predecessors.

H.8 gives the product law on the fresh draws. Consecutive exported pairs share a label. P.8 fixes the direction of the reset by its fresh input and history output. P.9 bounds the recoverable past and gives the logical root. These statements refer to tick indices. None of the three specifies which geometric site hosts a tick.

## Two placements of exactly the same draws

Use the regular difference clock T(x) = x₀ − x₁, with two spectator coordinates set to zero. The first few positions are

| Visit | Straight | T | Alternating positive axes | T |
|---:|---|---:|---|---:|
| 0 | (0,0) | 0 | (0,0) | 0 |
| 1 | (1,0) | 1 | (1,0) | 1 |
| 2 | (2,0) | 2 | (1,1) | 0 |
| 3 | (3,0) | 3 | (2,1) | 1 |

The alternating path has coordinate sum n at visit n. It never repeats a vertex. Every step uses +e₀ or +e₁. Any fixed positive number of renewals may occur per visit, including three or more as motivated by J.10. `counterexample` compares both schedules for every fresh word. Any update that reads only the logical slot and export pair gives identical results on every prefix. Taking the update to multiply by the fresh-label weight preserves each finite product weight. The schedules are fixed independently of the draws.

This is a model of the label and record bookkeeping. The proof does not reconstruct the quantum dilation, the physical supply of fresh factors or a dynamical transport law. A site-dependent gate or a rule requiring a future-directed causal chain relative to T would add geometric input. C.8 calls a clock a causal chain. Applying that restriction requires identifying the register wires with causal links of the host.

## Does uniform direction help?

Translate the alternating path to start at every site. One translation witnesses the first positive axis edge at x. A translation starting at x − e₀ witnesses the second positive axis edge at x. `uniform_cover` and `coherent` prove coverage of the two active axes and consistent direction on every such traversal. This first construction imposes no site occupancy budget.

There is also a bounded example on the half-space x₀+x₁ ≥ 0. Start two families at x₀+x₁ = 0. One alternates +e₀, +e₁ and the other alternates +e₁, +e₀. At visit n the sum of the two coordinates equals n. Each family visits every site exactly once over the entire history. Together they cover both outgoing active edges at every site by consecutive visits. The first family through the origin still sees 0, 1, 0 under T. See `ray_rank`, `ray_step`, `one_visit` and `rooted_cover`. This bounds visits per site. The logical archive continues to grow. The half-space example has a root boundary and makes no claim of a full infinite-grid atlas on that restricted domain.

For any proposed integer clock, suppose the first edge crosses and the two-step diagonal returns to the initial level. Monotonicity would force all three heights equal. `no_orientation` proves the contradiction, independent of sign. On the regular grid these hypotheses come from `Grid.read_step` and `Grid.diagonal` with the two-axis mask. `Grid.allowed` and `Grid.pattern` provide the regular example. The clock itself can be unfolded throughout this example. The route bends.

## An equivalent test on possible outputs

Fix the route and a seed, with at least two available labels. Let τ(i) be the integer layer at tick i. The following are equivalent for unrestricted finite fresh words.

* `Ordered` means τ never decreases. Ties are allowed.
* `OldLocal` means changing only draws above any cut leaves all outgoing old labels at or below that cut unchanged.
* `ArchiveLocal` requires the same invariance for the entire archive through each such tick.
* `Separated` means that for each draw i strictly above an old output j, some possible word makes that draw and that old output unequal. A different word may witness each pair.

See `locality_iff`, `archive_iff` and `separated_iff`. A backward step from i to i+1 copies the upper draw into the lower old output on **every** word. Conversely, `copy_iff` proves that only the immediately following export must match a given draw on every word. All comparisons use finitely many coordinates. Full support on finite words suffices. One accidental match in a sample cannot establish a copy. Looking only at the reset present misses the old label.

For a direction-free diagnostic, collapse consecutive ticks in the same layer into a visit. With unit jumps, excluding an A, B, A triple anywhere forces the visit levels to be exactly t₀+n or t₀−n (`rigid`). One oriented crossing then picks the increasing order (`ordered_visits`). This test needs the identity of the layers two crossings apart. Unoriented crossing bits alone can hide a fold.

## Connection to the grid theorem

`agrees` takes a family of actual register routes, coverage of every signal edge by an ordered pair of ticks on a common route, and `Separated` on every route. It uses the unsigned bounds of `Grid.read_step`. With `next x k = x + Grid.axis k` the conclusion is exactly the agreement field of [Grid.Exports](../Entropic/Clock/Arrow.lean). A register can take many ticks between these endpoints. The second field, uniform direction along each axis, remains independent. The atlas, uniform signal pattern and spatial hyperdiagonal required by `Grid.arrow` remain in force.

The next physical test needs a register identifier, the predecessor link or ordered exports, and an unwrapped layer at each tick. On a periodic 40-slice host, a forward crossing from 39 to 0 lifts to 39 to 40. Compare consecutive renewals of the **same** register. Monte Carlo sweep order and correlations of layer volumes cannot identify these links. A finite trace can refute monotonicity on that run. Establishing it for the dynamics requires a rule for every allowed transition.

## Focused verification

The standalone module imports only `Init`. Run `lean -j1 -DwarningAsError=true Entropic/Clock/ExportOrder.lean` with the pinned toolchain. The regular grid results are existing dependencies of the interpretation above. The standalone check covers the generic agreement theorem. The full clock build and integrated audit use the commands in [NATIVE_CLOCK.md](NATIVE_CLOCK.md).
