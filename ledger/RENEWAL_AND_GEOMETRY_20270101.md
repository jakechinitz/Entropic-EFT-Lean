# Exact renewal and renewal across geometries: formalization map

These modules support two research notes, [`Exact renewal 2027-01-01`](../research/Exact%20renewal%202027-01-01/README.md)
and [`Geometry coupling 2027-01-01`](../research/Geometry%20coupling%202027-01-01/README.md). No manuscript text or ledger
row is changed. Developed by GPT, checked by Claude.

| Module | What is proved |
|---|---|
| `RenewalAlphabet`, `ExactRenewal`, `RenewalOdds`, `StationaryFactor` | from `n` independent closure records at the stationary calibration, `m` exactly equal outcomes without skipping exist exactly when `m` divides `48^n`; the Gibbs base is transcendental |
| `RenewalRetry`, `RenewalRate`, `RenewalMass`, `RenewalTilt`, `RenewalThreshold`, `BlockDecoder` | with skipping allowed, the best rate is the Gibbs entropy `gshare(η*)`; the smallest skip probability for every block length |
| `ScalarRecord`, `DyadicCoin` | a detector that sees only the summed scalar extracts no fair bit; the ordered scalar sequence does, with an optimal one-bit rule |
| `RenewedWall`, `SectorMemory` | in the expanding-wave example, uniform coarse readings can hide a phase that one extra bit per reflection recovers |
| `QuietRenewal` | if the persistent system evolves by an exact unitary, the exported record is the same for every input |
| `Lindemann/` | compatibility copy of Mathlib's Lindemann proof (Apache 2.0, see [`NOTICE`](../Entropic/Lindemann/NOTICE)); replace it when Mathlib is updated |
| `SlabBounds`, `SlabFlight`, `SlabDetector` | bounds on the two-geometry transfer of H.15 and its real-time return probability |
| `GraphRecord`, `SlabChoice`, `SlabDilation` | one renewal of only the active residual registers leaves at most 0.4% of the coherence amplitude between the five- and eight-cell geometries; at least three spectator registers are needed to keep all of it |
| `SlabLoss`, `SlabWitness` | with independent renewals the two-geometry probabilities tend to 1/2; coherent and recorded evolution give returns below 0.84 and above 0.86 after two intervals |
| `VolumeCut` | a real local boundary condition on the N.13 volume mode allows every reflection phase, with no zero-volume limit for a fixed rule |

Taken as given: independent closure records, the slab count and dihedral angles behind the H.15 matrix (recomputed in
`check.py`), one active register per tetrahedron, and a fresh preparation at every interval.

Open: which identification of registers between different geometries the theory selects. The return probabilities and the
1/2 limit concern two chosen boundary geometries and do not describe a collapse.

That the best rate equals the entropy holds for any independent source. The value of the entropy and the number 48 are
specific to this cell.
