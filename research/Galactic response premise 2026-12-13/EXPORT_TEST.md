# Does the renewal of a source export the galactic count?

13 December 2026. Claude, at Jake's request. Readings were fixed in `READINGS.md` before `export_test.py` was run.
No manuscript, registration or simulation was touched.

## Result: FAIL

The count the galactic branch needs is g/2 pi = 1.1809 nats per radian of the source's Compton phase (statement (S)
of `NOTE.md`). Nothing the specified transfer exports equals it.

| Export, per radian of the source's Compton phase | Value | Over the count |
|---|---|---|
| E1. Source record of P.3 (Stein exponent), every exclusion | ln 2 = 0.6931 | 0.587 |
| E2. Entropy deficit of the exported register, 28 exclusions | 0.675 to 0.715 | 0.572 to 0.605 |
| E3. Whole exported register, cell holding one committed bit | g = 7.4198 | 2 pi |
| E3. Whole exported register, cell holding one exclusion | 31.8 to 33.7 | 27 to 29 |
| E4. Electron: marked recurrences, one register each | 4.920 | 4.167 |
| E4. Electron: seven register determinants per recurrence | 34.44 | 29.17 |
| E5. Marked dilation of Q.9a, stable source | 0 | 0 |

Tolerance for PASS was 1.2 percent. The closest entries, the source record in its two forms, are 0.57 to 0.61 of the count.

## How each number follows

- The 1680-state ensemble at eta_* is rebuilt from the label rule: g = 7.41980002357, eta_* <K^2> = 3/2,
  ln Z = 5.91980. The 28 exclusion costs span 0.14933 to 0.15819 nats with mean 5.7353e-6 above ln(7/6), as in P.3.
- E1. A source of committed entropy dS has mass hbar dS / (c L_* ln 2) (Section 13.2), so its clock advances
  dS / ln 2 radians per update. Its history record grows by D(P_def || P_*) = dS per update (P.3, Law I of P.7a).
  The ratio is ln 2 for every source. This is the one-bit anchor read in time: one bit of record per radian.
- E3. H.8 replaces the closure register completely at each update and exports the old one whole. Per radian that is
  g divided by the committed bits the cell holds. It equals the count only for a cell holding 2 pi bits, 4.355 nats.
  The cell has no such quantity: its bond part is 4 ln 2 = 2.773, its residual entropy 4.647, ln Z 5.920,
  g 7.420. This is the INSERTED reading.
- E4. H.6 gives the electron one marked recurrence per (3/2) Z_e radians, 4.167 per turn, each built from seven
  register determinants e^{-g}.
- E5. The marked output of Q.9a has amplitude sqrt(E_A), which is zero while the source keeps its carrier.

## The one construction that returns the count

Advancing a register through one radian of its own angular transfer costs <-ln p>/2 pi = g/2 pi = 1.18090 nats
exactly (the Q.11 rule with entropy g in place of ln 2). So (S) reads: each radian of the source's clock turns one
register by one radian. The specified renewal does something else to the closure register. It replaces it whole at
each update, and in Q.11 the state a renewal prepares is the full-turn transfer, K_h(2 pi) = rho_h. The factor 2 pi
between E3 and the count is this difference between a full turn and one radian. A coordinate that turns by the
source's phase would have to be a different coordinate from the closure register, and that is the tilt coordinate
N.8 postulates. The test returns to N.8 and removes nothing from it.

## Three rates per radian of source phase

| Quantity | Nats per radian | Fixed by |
|---|---|---|
| History record of the source | ln 2 = 0.693 | Postulate II with the one-bit anchor (13.2, P.3) |
| Response ladders | g/2 pi = 1.181 | the postulated cell (N.8, O.3) |
| Displaced capacity-gradient nats | 2 pi = 6.283 | the gravity normalization, n_nat = g_b c / (2 G hbar) (N.8) |

The third over the first is 2 pi / ln 2 = 1/b, the inverse of the angular coefficient of Q.11. The second is fixed
by neither: ladders per record nat = g / (2 pi ln 2) = 1.7037 = epsilon / b.

## Reading

- (S) stays an exact restatement of epsilon. It is not what the transfer exports, and the word "record" in it
  cannot mean the history record of P.3.
- The galactic branch stays as N.8 states it: one postulated object, four properties, each continuous knob measured
  (f = 0.997 +- 0.012, q m = 0.991 +- 0.029, lambda q m = 0.997 +- 0.012, 0.85 < s < 1.39).
- A future attempt has a sharper target than in November: a rule under which a frame coordinate advances by the
  source's Compton phase while the closure register renews completely. The November stop rule applies to it.

## Not done

No SPARC refit. No Lean. The November notes were not re-derived. No cold check of this note by a fresh session.
