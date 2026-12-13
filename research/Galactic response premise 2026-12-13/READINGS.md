# Export test of the count: readings fixed before the run

13 December 2026, written before `export_test.py` was run.

## Claim under test

(S) of `../Galactic response premise 2026-12-13/NOTE.md`: a stable source leaves g/2 pi = 1.18090 nats of record
per radian of its Compton phase (one register, g = 7.41980 nats, per turn).

## What may be used

Only rules the full paper already states, with no added coefficient:

- H.8: each update replaces the closure register completely and exports the old register whole into history.
- P.3 and C.5: the source is the vacuum ensemble conditioned on an exclusion; its per-record cost is
  D(P_def || P_*) = -ln P_*(A).
- Section 13.2: kappa_m,UV = hbar / (c L_* ln 2), so a committed entropy dS has Compton phase dS / ln 2 radians per
  update of duration L_*/c.
- H.6 and H.9: the marked recurrence r = exp(-7 g), m_e c^2 = (3/2) E_raw, Z_e = 1.005308283809514.
- Q.9a: the marked dilation, amplitude sqrt(E_A).
- Q.11: the angular rule K_h(theta) = exp(-theta ln 2 / 2 pi), K_h(2 pi) = rho_h.

## Quantities, each per radian of the source's Compton phase

- E1. Stein record: D(P_def || P_*) per update over phase per update.
- E2. Entropy deficit of the exported register: H(P_*) - H(P_def).
- E3. Whole exported register of a source cell: H(P_def).
- E4. Marked recurrences of the electron, and register determinants per recurrence.
- E5. Marked-dilation output of a stable source.

## Readings

- PASS: one of E1 to E5 equals 1.18090 within 1.2 percent (the precision at which the Planck abundance measures the
  count, 7.38 +- 0.09 against 7.42) and no number outside the list above enters.
- FAIL: each differs from 1.18090 by more than 1.2 percent. Then the count of the galactic response is not what the
  renewal of a source exports, and (S) stays a restatement of epsilon.
- INSERTED: equality is reached only by choosing a number the rules above do not fix (for example the committed bits
  held by one cell). Then stop; the premise stays as N.8 states it.

Known when this was written: E1 follows from the mass map by algebra and equals ln 2 for every exclusion. The run
checks it on the 1680-state ensemble and computes E2 to E5.
