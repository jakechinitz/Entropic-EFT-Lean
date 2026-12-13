# The galactic response premise: where it stands, a cold check, and the count in native units

13 December 2026. Claude, at Jake's request ("reduce it to the single statement it depends on"). Research note.
No manuscript, registration or simulation was touched. Scripts: `cold_check.py`, `native_count.py`; outputs beside them.
Corrected later the same day (two errors, listed at the end). The export test proposed in section 4 was run: `EXPORT_TEST.md`.

## Verdict

1. This premise was already reduced, in November. `02 Research/UV origin of carrier and thermal matching 2026-11-19`
   holds about seventy registered checks by Claude, Codex and Gemini (19 to 26 November). Their end point, and the
   paper's own wording in N.8 ("The response cell as postulated"), is one object: one protected soft tilt coordinate
   per 1/eps displaced nats, shared by at least 600 to 1,620 registers, carrying the weights of the apparent horizon,
   with half a k_B T_H of mutual field energy per polarization. The same work showed that the microscopic rules as
   written do not produce it (ACTION_LEDGER, list A: twelve evaluations, all negative; FORWARD_CHAIN_END) and that
   no finite group of registers can produce the square root (ROOT_NEEDS_A_COLLECTIVE_MODE, Rellich).
2. Today's cold check reproduces the numbers that requirement rests on to five figures with independent code.
3. New today: the count has an exact form in the paper's own units. It is one register, g nats, per turn of the
   source's Compton clock. With equipartition at the horizon temperature that one statement gives the deep law,
   a_0 = eps c H and the abundance with no cell and no rigidity. It is a restatement of eps and a target for a
   derivation. It is not a derivation.
4. This premise does not close the way the angular rule does. The angular rule follows from a commitment the paper
   already makes. Here the transfer as written gives no record for a stable source (Q.9a), so closing it needs one
   added rule or the postulate stays as N.8 states it.

## 1. Cold check of the rigidity requirement

Model as stated in RULE_24 (19 November): a rigid frame of N registers is a linear rotor with inertia N eps and
well -kappa cos(theta), kappa = N eps x^2 (the summed Unruh grip in k_B T_H); occupation per polarization
n_s = -(1/2) d ln Z_th / dx at fixed N; cap eps x^2 n_s^2 (1 + n_s) = 1; abundance = 1.0024 n_s.
November computed n_s from finite differences of ln Z. Here n_s = (kappa/x)(<cos>_ground - <cos>_thermal) from
eigenvectors. Harmonic limit recovered to 4e-8; classical limit h(kappa) recovered.

| Grip kappa | 1 | 1.5 | 2 | 2.5 | 3 | 4 | 5 | 6 |
|---|---|---|---|---|---|---|---|---|
| Abundance, today | 11.3167 | 7.5251 | 6.2442 | 5.7291 | 5.5100 | 5.3755 | 5.3515 | 5.3474 |
| November | 11.3166 | 7.5250 | 6.2441 | 5.7291 | 5.5100 | 5.3755 | 5.3514 | 5.3474 |

- Planck ratio 5.364 +- 0.065. Grip needed: 3.12 at two sigma (November 3.1), 3.60 at one sigma. Ideal ladder 5.347.
- The one count the theory already has (horizon nats at uniform density resident in a two-ladder cell) gives
  kappa = 12 pi^2 / g^2 = 3/(g eps) = 2.151 before self-consistency and 2.354 after; response 0.936 to 0.955 of the
  ideal ladder; abundance 5.837, which is 7.3 sigma above Planck. November: 2.35, 5.84, +7.3. Confirmed.
- The exponential law and the equipartition-only ("simple") law differ by at most 0.0199 dex, at g_b = 6.96 a_0.
  November: 0.0199 at 7.0. Confirmed.

Reading: the requirement is real and quantitative. The theory's own register count misses it by a factor 1.33 in
grip, and that miss is the reason the ladder is postulated and not counted.

## 2. The count in native units

Inputs, all from the paper: displaced nats n_nat = g_b c / (2 G hbar) (N.8); count eps per displaced nat in the
deep regime, eps C_E(x) with the quantum ladder (O.3); half Theta per polarization ladder, Theta = hbar H / 2 pi (O.3);
Section 13.2, kappa_m,UV = hbar / (c L_* ln 2); Q.11, K_h(theta) = exp(-theta ln 2 / 2 pi).

Exact statements (checked in SI units for a proton, 1e6 and 6e10 solar masses):

- Displaced nats inside R: 2 pi M c R / hbar. This is the Bekenstein form, 2 pi nats per radian of the source's
  Compton phase phi = M c R / hbar.
- Polarization ladders inside R, count eps: **g R / lambda_C**, with lambda_C = h / (M c). One register's worth,
  g = 7.42, per Compton wavelength of radius. With the factor C_E the number is 0.843 of this at three MOND radii
  and 0.983 at thirty.
- As a flux: g M c^2 / h ladders cross every sphere per second. One register per Compton period, leaving at c.
- Per lattice layer and per committed bit: Section 13.2 makes one committed bit one radian of Compton phase per tick. The
  count is g / 2 pi = 1.1809 polarization ladders, or pi eps = 0.5904 two-ladder cells. The second number is the
  target Codex wrote on 20 November ("pi eps = 0.590 per layer") and no route model reached.
- **eps = (g / 2 pi) / (2 pi).** The numerator is the Q.11 angular rate for an object of entropy g (ln 2 / 2 pi for
  one binary channel). The denominator is the Unruh rate. Under Q.11 a full turn of one binary channel costs exactly
  one bit, so "one register per turn" reads: each bit of clock cost leaves g nats of record.
- Energy: half Theta per ladder with the count eps gives g_R g_obs = a_0 g_b exactly, the law
  nu = 1/2 + sqrt(1/4 + a_0/g_b), and a mutual-field energy flux a_0 M c / 2 = eps M c^2 H / 2 through every sphere in
  the deep regime (2.24e39 W for 6e10 solar masses). With the count eps C_E the same accounting holds identically for
  the exponential law.
- Cap: at most one unit per displaced nat gives Omega_c/Omega_b = (2 pi)^2 / g = 5.3207, 5.333 after the
  helium conversion. Read backwards, Planck measures the count: 7.38 +- 0.09 nats per turn against g = 7.42.
  The 44 ladder galaxies give 7.2 (5.2 to 9.7) from the fitted scale. A count of ln Z = 5.92 per turn would pass the
  galaxies and fail the abundance by twenty sigma.

So the count and the equipartition premise (P7 and P8 of PREMISE_LEDGER_BY_OBSERVABLE) are one statement:

> **(S)** A source leaves one register, g nats, of record per turn of its Compton clock, and the record leaves at c.
> Each record nat holds half a k_B T_H of mutual field energy.

What (S) carries: the deep-regime law, the value a_0 = eps c H, a_0(z) proportional to H(z) through Theta, and, with
the cap, the abundance. These are rows 1, 2 and 4 of the November ledger in its basis E. No frame, no inertia, no
grip and no participation number enter.

What (S) does not carry:
- The exponential shape near a_0 and the direction of stock exchange (rows 5 and 6). They need the quantum ladder,
  and with it the rigidity requirement of section 1. SPARC prefers the exponential law by 65 in chi-squared on the
  44 ladder galaxies; the registered reading in November was UNDECIDED.
- The source of the baryonic field in the restoring term (P2), the tie between occupation and enclosed stock (P3),
  the cap and its filling (P9; Astra's note of today shows "one unit per displaced nat" is not derived).
- Equipartition itself. It is the bulk equipartition of Padmanabhan, one degree of freedom per half k_B T at the
  temperature of the horizon that holds it, applied to record nats.

Status of (S): an identity-level restatement of eps. Any pure number can be rewritten; what makes this form worth
recording is that it uses only Section 13.2 and Q.11, that its pure number is g itself, and that it meets the November stop
rule ("a count is admitted only if it comes out as a pure number per displaced nat"). It carries no new evidence.
The transfer does not supply it: Q.9a gives zero marked output for a stable source (FORWARD_CHAIN_END, item 1), and
complete renewal (H.4, H.8) leaves no persisting coordinate.

## 3. What is shared with the gravity core

- The horizon weights (P1) and the two factors of 2 pi in eps rest on the Bisognano-Wichmann and de Sitter
  equilibrium property that the angular rule also takes as input (ledger note of 19 November; N.8, "Register
  energies from horizon equilibrium").
- The weight rule s = 1 uses the transverse projector that enters L_* and G_* (C.5, D.4). With the longitudinal
  projector G_* would be four times larger.
- Measured values of the continuous knobs, from the paper: f = 0.997 +- 0.012, 1.007 (+0.027 -0.023),
  0.99 (+0.07 -0.08); 0.85 < s < 1.39; q m = 0.991 +- 0.029; lambda q m = 0.997 +- 0.012. Not rerun here.

## 4. How this premise can close

- By commitment, as the angular rule can: no. No existing commitment implies a source record for a stable source.
- By one added rule: (S) is the smallest candidate found. The test proposed here was run with readings fixed first
  (`READINGS.md`, `EXPORT_TEST.md`). Result: FAIL. The renewal the paper specifies exports ln 2 nats of source record
  per radian of clock phase, 0.587 of the count, and one whole register per update, 2 pi times the count for a
  one-bit cell. (S) is therefore a rule the transfer does not contain, and "record" in (S) cannot mean the history
  record of P.3.
- By leaving N.8 as written: the postulate is explicit, every continuous knob is measured at 1 to 8 percent, and the
  miss of the theory's own count (section 1) is on record.
- The ladder tier (exponential shape, exchange direction) stays with the rigidity requirement in every case.

## Not done

SPARC fits were not rerun. The November notes were read, not re-derived, apart from the numbers in section 1.
No Lean. No cold check of this note by a fresh session.

## Corrections made later on 13 December

The first version is kept unchanged in `superseded/`.

1. Energy flux. The first version gave the mutual-field energy flux as a_0 M c. The mutual field energy density is
   g_R g_obs / 8 pi G (O.3), which in the deep regime is a_0 g_b / 8 pi G, so the flux is a_0 M c / 2. The script had
   the ratio written in as 1.0 and did not compute it. `native_count.py` now computes it: 0.5000 from half Theta per
   ladder, 0.49995 and 0.4999995 from the exponential law at 30 and 300 MOND radii.
2. Citation. The mass map kappa_m,UV = hbar / (c L_* ln 2) is Section 13.2, not C.5.

Neither correction changes the count identities, the cold check or the verdict.
