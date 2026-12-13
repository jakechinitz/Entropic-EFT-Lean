# One weight per history, angular sewing and the export test: manuscript and formalization map

The full manuscript of 13 December 2026 adds one sentence to the second commitment (Section 1.1): a history has one
weight, the trace of the angular transfer carried by its entanglement bonds, and one full turn of that transfer is
the state of the bond. Section 23, the closure-status table, H.9a, H.10, Appendix Q (opening, Q.10, Q.11, Q.11b,
Q.12, Q.13) and J.12 are brought into agreement, and Q.11 gains the paragraph "Flat subdivision and the fixed-length
host". The compact and Microstructure CDT papers carry the matching statements.
`Entropic/Extensions20261213/` formalizes the mathematical statements.

## Statements of the manuscript

| Module | What is proved | Ledger |
|---|---|---|
| `SingleWeight` | for a scalar transfer on the half-bond, `K_h(2π) = I₂/2` is `2k(2π) = 1`, and with the semigroup law `k(θ) = e^{−θ ln2/(2π)}`; a factor `e^{λS}` beyond the bond trace has `λ = 0`; the slice factor `exp{X(3V − N₃ − 10)/6}` is one on `(5,5)` and `(6,8)` and changes the relative weight of middle slices `(11,27)`, `(10,27)` by `e^X`; `D T D` keeps the two-step kernel positive semidefinite and sews with interior measure `D C D`; two sequences of closed histories with different limiting `N₃₂/N₄₁` fix both simplex coefficients of the host weight | C15-80, C15-83, C10-117, C15-50 |
| `AngularSewing` | a departure `F(s+t)` that is a sum of `d` products and vanishes on an open interval of positive angles vanishes at every positive angle (`finite_seam`), through the triangular grid matrix (`extend`, `grid`, `rigidity`) | C15-81 |
| `VertexProbe` | three flat refinements with rows `(1,6,a)`, `(1,6,b)`, `(1,8,c)`, `a ≠ b`, force `X = u = z = 0`; eight positive numbers with equal first three power sums are all one | C15-82 |
| `Reconnection` | the curvature log weight in the count variables, `ln 2 [6N + (4 − U)P + (6 − V)Q]` (`bulk`); two normalized readings of one graph agree exactly when `2k(2π) = 1` | C10-117 |

Inputs that the Lean takes as given:

- the second commitment, and that a wedge acts on a half-bond as a scalar of its angle alone (port-number
  conservation, occupation exchange, the lattice Bisognano–Wichmann property of the bond vacuum);
- the identification of a hinge weight with a contraction over a cut of bounded dimension, and of the weights at hinge
  orders three, six and nine with the traces of powers of one positive transfer;
- the geometry: the five wedge angles of the `α = 7` host (0.389761, 1.491657; 1.069265, 1.239785, 1.548868) and the
  bound 0.022 rad on the approach to a full turn; the refinement areas 17.0097, 17.4343, 18.8133; `S₄₁ = 4.501339`,
  `S₃₂ = 6.030821` (`02 Research/Angular rule commitment 2026-12-13/host_check.py`, `vertex_check.py`);
- the matched pair of two-step histories (enumeration of 7,968 labelled slabs) and the two sequences of closed
  histories with limiting ratios 0.8198 and 0.7123 (`02 Research/CDT angular normalization 2026-12-12`).

Not formalized: the unbounded rank of the smooth cutoff factor (exact rational inequalities in the research note),
and the volume treatment, configuration space and Lorentzian continuation, which remain host data.

## Research notes of 12 and 13 December (not cited by the manuscript)

| Module | Content | Source note |
|---|---|---|
| `CapacityFilter` | `L (J + M)(M⁻¹ B) = 1` for an invertible departure `M`; rigidity from a bound on filtered outputs | CAPACITY_FILTER.md |
| `SlabMeasure` | cancellation of a common factor in conditional ratios; the seed cone relation; no nonzero hinge-only direction | MEASURE_AUDIT.md |
| `MatchedHistories` | two histories with vertex numbers 52 and 48 at equal simplex counts fix `6(L − G) = X`; role of a volume coefficient | MATCHED_HISTORIES.md |
| `LocalRatios` | affine dependence of order factors; `2⁶ = 64` for one vertex at equal simplex counts | LOCAL_RATIOS.md |
| `ClockMixture` | covariance bound for a mixture; the gap `p(1−p)(u−v)²` | CLOCK_INDEPENDENCE.md |
| `SourceCount` | one count per nat from a subdivision hypothesis; no common product split; the largest universal ratio that fits every shell obeys `r a = c` | Galaxy formation normalization 2026-12-13/RESULT.md |
| `ExportCount` | the count in native units (`2πMc/ħ` displaced nats and `gMc/(2πħ)` ladders per unit radius; `g/(2π)` ladders per committed bit per layer; mutual field flux `a₀Mc/2`; deep product and simple law); the export test: the source record is `ln 2` nats per radian of Compton phase, between 0.586 and 0.588 of the count `g/(2π)`; a one-bit cell exports `2π` times the count | Galactic response premise 2026-12-13/NOTE.md, EXPORT_TEST.md |

These modules carry no ledger row. Their physical identifications are stated in the notes and are not formalized. The
galactic count remains the postulate of N.8; `ExportCount` shows that the specified renewal does not export it.

## Verification

Lean 4.35.0 with the pinned Mathlib: each of the eleven modules builds with `lake build`; the axiom audit restricted
to `Entropic.Extensions20261213` reports 73 theorems and none with an axiom outside `propext`, `Classical.choice`,
`Quot.sound`; the source scan finds no `sorry`, `admit`, `native_decide` or axiom declaration; the twenty names added
to `scripts/CiteCheck.lean` resolve. The full library build and the complete audits are left to CI.
