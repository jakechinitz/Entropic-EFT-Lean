# The finite-speed matching condition in S.7 and I.9

The common leading logarithm survives a change of the spatial hopping that preserves one Dirac node and its slope. The finite part depends on that choice. This check uses the free filled bands of S.7 with unit Abelian charge, continuous Hamiltonian time and zero bare gauge stiffness. It applies the spatial prescription of I.9 to the Abelian probe as an additional control. Color fields and their interactions are absent.

## Matching test

At $m/t=0.003$, define $D=Z_E-Z_B/v^2$ in S.7 units with $v=1/\sqrt3$. A positive value places the induced mode below the fermion speed and a negative value places it above. For positive mass the gap stays open for every nonnegative Wilson coefficient. The band response is therefore continuous in that coefficient. The sign changes below locate numerical matches, without establishing uniqueness.

| Spatial prescription | $r_W/t$ | $D$ | $c_{\rm ind}/v$ |
|---|---:|---:|---:|
| S.7 nearest-neighbor | 0.100 | +0.11298 | 0.8121 |
| S.7 nearest-neighbor | 0.200 | +0.03622 | 0.9214 |
| S.7 nearest-neighbor | 0.300 | +0.00182 | 0.9956 |
| S.7 nearest-neighbor | 0.305 | +0.00053 | 0.9987 |
| S.7 nearest-neighbor | 0.309 | −0.00047 | 1.0011 |
| I.9 improved | 0.200 | +0.00944 | 0.9799 |
| I.9 improved | 0.223 | +0.00022 | 0.9995 |
| I.9 improved | 0.250 | −0.00866 | 1.0197 |
| I.9 improved, complete record | 0.35773 | −0.03194 | 1.0793 |
| I.9 improved, closure-conditioned | 0.36427 | −0.03296 | 1.0821 |
| I.9 improved, dispersion prescription | 0.38730 | −0.03629 | 1.0916 |

The I.9 convention sets $t=3/4$ in unit bond lengths. Dividing $0.2683$, $0.2732$ and $\sqrt{27/320}$ by $3/4$ gives the last three inputs. The speed ratio is dimensionless. The approximate improved match near $r_W/t=0.224$ corresponds to $r_W\simeq0.168$ in I.9 units. If the linear direction-record identification extends to this improved operator, that would require $s\simeq0.63$ using $0.2683s$, or $s\simeq0.61$ using $0.2732s$. The five-edge path still needs a microscopic record assignment. These inferred numbers are conditional targets, with no independent selection of either value.

The nearest-neighbor interpolation $r_W/t=0.3071$ was chosen after seeing the crossing. Holding it fixed, the speed ratios at $m/t=0.03,0.003,0.0003$ were approximately $0.9959,1.0000,1.0004$. Thus a fit at one mass gives no exact finite-mass identity. These comparisons use a single species and do not determine a physical electromagnetic or gravitational speed.

## Numerical checks

The script `wilson.py` uses all six orderings of each five-link path of I.9 with weight $-1/72$ each, alongside the short hop of weight $3/4$. It verifies each endpoint and the cancellation of mean oriented area. The current and contact vertices use the full broken paths. The original four S.7 response rows still reproduce at printed precision. With the complete-record coefficient, changing the probe from a body diagonal to a Cartesian direction and changing the momentum step gives 1.07926 in both tests. The longitudinal coefficient on that quadrature has magnitude $3.3\times10^{-7}$ or less. The scan uses four Gauss nodes per axis per shell box and the two closest bracketing S.7 points use five. The near-equality digits are illustrative. The estimates have no certified error bars.

For reproduction, run `python -B wilson.py` with NumPy in this directory. See [the response note](Result.md) for the limits, normalization and analytic argument. Before a manuscript claim about the physical theory, the record assignment, charged state, time normalization and any independent gauge stiffness require specification.
