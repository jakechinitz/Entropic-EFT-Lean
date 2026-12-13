# Three decisions for the next round

13 December 2026 · [Four-paper audit](AUDIT.md) · [Searchable crosswalk](INDEX.html)

**Start with the connection between the galaxy law and the primordial abundance.** It links two of the four research questions and sets the initial budget for a third. The most informative short calculation is to ask whether the microscopic rules fix the relative normalization before either effective law is imposed. The cheapest empirical check concerns the release labels. The strongest direct test of the gravity claim requires an instrument check first.

## 1 · Does the same microscopic rule set the galaxy scale and the formation budget?

For the audit only, separate three factors. Use the same epoch for the galaxy scale and H, and the bare pre-release mass convention for the abundance.

- A = a₀/(ε c H) measures the normalization of the equilibrium galaxy response.
- B = ε Mₘₐₓ/Mᵦ measures the cap per source. Use a common cap coefficient or its baryon-mass-weighted mean.
- s = Mcommitted/Mₘₐₓ measures the fraction actually filled at formation, using totals for the population.

Then (a₀/cH)(Ωc/Ωb)bare = A B s. The selected branch gives A = B = s = 1. The product by itself cannot identify the three factors. The present, depleted abundance and the helium-corrected formation abundance cannot be substituted directly.

**First calculation.** Hold the microscopic source, geometry, renewal and conserved charge fixed. Remove the assigned cap and matching target. Ask whether changing the stock carried per displaced unit of source entropy is possible while keeping the same *independently specified* microscopic transitions, energy accounting and exclusion rules. Trace the conversion from a source record to stock in physical mass units. A change of entropy units alone cannot be a physical alternative. A construction that simply changes the debit together with an assumed cap only demonstrates freedom in the effective bookkeeping.

**Decision.** A unique mapping would support the common coefficient. A reciprocal relation A B = 1 would already protect the product at full occupation, while leaving the absolute scale open. A free conversion or a missing transition leaves a physical premise. Stop there. A separate rate and occupation argument is required for s = 1. Rapid formation once a prescribed amount is written cannot select that amount.

Two plausible routes are exhausted. The November transfer audit found no appropriate collective mode in the tested record sector. O.15 acts trivially on already labelled sources, so that formation map supplies no later exchange. The recent angular proofs concern relative geometric weights. Reopen the collective mode calculation only for a specified coupling that acts on the missing degrees of freedom.

[Full §§15 and 20, N.8 and O.15](../../01%20Current%20Papers/Full/Entropic%20Scalar%20EFT.tex) · [November stopping result](../UV%20origin%20of%20carrier%20and%20thermal%20matching%202026-11-19/FORWARD_CHAIN_END_2026-11-20.txt) · [Counting conventions](../UV%20origin%20of%20carrier%20and%20thermal%20matching%202026-11-19/DENSITY_AND_ABUNDANCE_2026-11-19.txt) · [Formation versus exchange](../Grain%20independent%20audit%202026-11-19/FORMATION_OR_EXCHANGE_2026-11-20.txt)

## 2 · What physical record has to disappear to trigger release?

The release calculation prices lost progenitor information. O.10–O.12 specify a conditional entropy fraction for a chosen source label and retained observable. O.15 specifies ancestral blocks. The consequential choice is how to identify those blocks in the gas and stars. The empirical paper's illustrative label uncertainty widens the independent H₀ estimate from ±2.1 to ±5.3 km/s/Mpc. This affects the vacuum normalization, H₀ and the galaxy scale predicted from H₀.

**Archive check at the 17 km/s gate.** The saved files give the following particle-entry counts, summed over hosts without a claim that entries are globally unique.

| Host | Default | Grouped only | Longer lookback |
| --- | ---: | ---: | ---: |
| 0 | 1,103 | 699 | 1,103 |
| 1 | 2,358 | 1,622 | 2,358 |
| 2 | 1,652 | 979 | 1,652 |
| Total | 5,113 | 3,300 | 5,113 |

The grouped-only code removes 1,813 entries, or 35.5%. Its finest grid also retains two fitted hosts instead of three. The reported change in the release integral from 75.4–75.9 to 56.5–65.2 combines selection with the record definition. It cannot isolate a label effect. The longer-lookback variant retains equal counts and gives 81.7–82.9. Check particle IDs before claiming identical membership. The loader includes gas and stars, while the empirical text describes gas. The actual stellar contribution needs verification.

**First test.** Freeze hosts, particle IDs, masses, lookback, retention gate and spatial bins. Vary only the treatment of the ungrouped members, including a rotation of the arbitrary octant axes. Then vary membership separately. Require a physical rule for which groups count and convergence under changes of numerical resolution. Keep the cosmology target out of that choice. The local run folder contains the 48 group catalogues and lacks the particle snapshots needed by the original script. Recover the existing particle histories before considering new simulations.

[Code, lines 158–201](../Release%20zoom/kmix.py) · [Default](../Release%20zoom/kmix_v17.json) · [Grouped](../Release%20zoom/kmix_v17_grouped.json) · [Longer lookback](../Release%20zoom/kmix_v17_lb2.json) · [Integral summary](../Release%20zoom/kmix_summary.txt) · [Empirical discussion, lines 443–497 and 701–708](../../01%20Current%20Papers/Empirical%20Results/05_cosmology.tex)

## 3 · Can matter feel the same gravitational coupling as the geometry?

This has the highest stakes for emergent gravity. First require the held-source measurement on the selected α = 7 model to recover zero and a known interaction in a blinded finite-geometry control. Prespecify sufficient separation from the lattice and box scales, complete source coverage, duration dependence and enough power to distinguish the expected signal from zero. The α = 11.312 sub-edge archive cannot establish these conditions for α = 7. The exact two-state sign and normalization control already exists.

If the control fails, stop production on this observable. If it succeeds, a measurement on an equilibrated host can compare the matter coefficient with curvature response. Phase, tensor propagation and a common matter cone remain separate requirements. A successful instrument test alone supplies no gravity measurement.

[Full J.13–J.14](../../01%20Current%20Papers/Full/Entropic%20Scalar%20EFT.tex) · [Finite-duration benchmark](../../01%20Current%20Papers/Microstructure%20CDT/chapters/09_appendices.tex) · [Deferred force calculation](../../01%20Current%20Papers/Microstructure%20CDT/chapters/07_comparison.tex)

**Scope.** This is a prioritization of existing results and a count check on archived outputs. The rankings reflect scientific reach and cost. No physical premise was closed by this memo, and no new simulation or fit was run.
