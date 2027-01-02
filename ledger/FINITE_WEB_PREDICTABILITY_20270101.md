# Predictability of a layered finite web: research note and formalization map

These modules formalize a research note,
[`Finite web predictability 2027-01-01`](../research/Finite%20web%20predictability%202027-01-01/NOTE.md). The manuscript
is unchanged, so no row of [`LEDGER.md`](LEDGER.md) is added or edited.

| Note | Module | What is proved |
|---|---|---|
| A1 | `Predictability` | backward paths lower the layer one step at a time (`back_layer`), never run for ever (`no_endless_past`) and end in layer 0 (`inextendible_ends_at_start`, `exists_full_past`); the first layer determines the whole web (`first_layer_cauchy`), a later layer everything after it (`later_layer_cauchy`) |
| A2 | `Predictability` | exactly one law on complete histories (`unique_history_law`), from the Ionescu-Tulcea theorem in Mathlib |
| A2, quantum | `AfterCollapse` | record weights stay complete and nonnegative (`next_record_complete`, `record_weight_nonneg`) |
| A3 | `Predictability` | `layer_count_bound`, `finitely_many_layers`; the contrast `shrinking_echoes_accumulate` |
| A4 | `AfterCollapse` | `forgets`, `settles`, `remembers`, `remembers_limits`, `bit_forgotten`, `bit_kept` |
| B1 to B3 | `Predictability` | `echo_budget`; `setting_cost`, `setting_never_completed`; `memory_fits_while_resolved` |

Inputs that the Lean takes as given: the layering and the neighbour one layer down, the shortest time τ, the normalized
rule, the finite set of states in A4, and the update count, wavelength bound and minimum update length taken from OpenAI's preprint in B2.

Supporting modules:

| Module | What is proved |
|---|---|
| `WebHistory` | one law on complete histories from complete history-dependent rules |
| `RecordLaw` | one law on infinite record histories from a consistent record tree (`unique_records`), and from complete adaptive quantum instruments with Born weights (`born_records`) |
| `QuietRenewal`, `TipReadout` | if the persistent system evolves by an exact unitary, the exported record is the same for every input; bounds for telling two product states apart |

Not formalized: the preprint, the large-scale limit of the layering, and which outcome applies after a collapse. The cases of A4 are not exhaustive.
