# Crater II and Antlia 2: Gaia DR4 proper motions and pericentres (7 December 2026)

Status: new orbit inputs. The preregistered stock versus LCDM comparison was not rerun.

## Why

`Crater II and Antlia 2 vs LCDM/PREREGISTRATION.md` (27 September 2026) fixed the orbits from Torrealba et al.
2019 proper motions: Crater II (-0.07, -0.11) and Antlia 2 (-0.095, +0.059) mas/yr. Both outcomes on the
scoreboard depend on how deep each satellite plunges: Crater II is where cuspy LCDM halos struggle, Antlia 2 is
where LCDM was favoured over the stock model by 50 to 140.

## Proper motions

Stars within 1.2 degrees (Crater II) and 2.5 degrees (Antlia 2), G below 20.3, parallax consistent with zero,
RUWE below 1.4, red-giant colour band at the satellite's distance. Mixture model in position (Plummer plus
uniform) and proper motion (members plus two-Gaussian foreground). Scripts `get.sh`, `pm.py`.

| Satellite | Release | Members | Systemic proper motion (mas/yr), statistical errors |
|---|---|---|---|
| Crater II | DR3 | 159 | (-0.060 +- 0.023, -0.105 +- 0.015) |
| Crater II | DR4 | 205 | (-0.056 +- 0.008, -0.110 +- 0.006) |
| Antlia 2 | DR3 | 355 | (-0.089 +- 0.011, +0.097 +- 0.012) |
| Antlia 2 | DR4 | 532 | (-0.091 +- 0.004, +0.097 +- 0.004) |

The Antlia 2 declination component is +0.097 in both releases against the +0.059 used in the preregistration,
a difference of 24 km/s at 132 kpc.

## Pericentres

Backward integration in the preregistration's LCDM Milky Way (Hernquist bulge, disk, NFW with M200 = 1.2e12 and
c = 10; static, no LMC), 1,500 draws over proper motion, distance and velocity. Systematic floor added to the
proper motion: 0.023 mas/yr for DR3, 0.010 assumed for DR4. Script `orbit.py`.

| Satellite | Input | Pericentre (kpc) | P(below 30 kpc) |
|---|---|---|---|
| Crater II | preregistration | 39.1 +6.0 -5.7 | 0.05 |
| Crater II | DR4 | 41.9 +4.0 -3.6 | 0.00 |
| Antlia 2 | preregistration | 35.5 +10.4 -8.8 | 0.27 |
| Antlia 2 | DR3, this work | 50.6 +14.2 -11.9 | 0.03 |
| Antlia 2 | DR4 | 50.7 +7.7 -6.8 | 0.00 |

With M200 = 0.9e12 the DR4 pericentres are 47.5 and 58.5 kpc.

## Reading

- Crater II: the orbit used before stands and is now tighter. A pericentre below 30 kpc is excluded in this
  potential.
- Antlia 2: the pericentre moves from about 36 to about 51 kpc. Tidal stripping is weaker than in every run of
  the preregistered grid, for both models. The published Antlia 2 scores (stock 3.48 km/s, LCDM favoured by 50
  to 140) therefore rest on an orbit the data no longer support.
- Which model gains is unknown until the N-body grid is rerun on the new orbits.

## Limits

- Static Milky Way without the LMC; `RESULTS_with_LMC.md` shows the LMC matters for these orbits.
- The DR4 systematic floor is an assumption.
- Distance errors: 1.1 kpc (Crater II) and 6 kpc (Antlia 2).
- The corrected Antlia 2 value was already available from DR3; DR4 tightens it by a factor of about three.
