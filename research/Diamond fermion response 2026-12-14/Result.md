# Appendix S.7 — Electric and magnetic response of the diamond spinor

The filled, free H.9a spinor induces the same leading logarithmic speed as its own Dirac cone. At a finite mass the two speeds differ appreciably. In the S.7 control at $m/t=0.3$ and $r_W/t=0.2$, the induced speed is about **0.793 of the Dirac speed** after taking the large-volume and long-wavelength limits numerically. Reducing the mass by three decades brings this ratio to about **0.939**. The finite difference between the two suitably scaled stiffnesses survives to the smallest masses tested.

## Definition

Use the paper's four bands, filled negative-energy sea, straight unit-charge bond transport and two-leg Wilson paths, with fixed $r_W>0$, continuous time, $a=t=1$ and no bare gauge action. The primitive volume is $1/4$. The reference $v=1/\sqrt3$ is the slope of the massless spinor at the zone center. It is independent of any identification with a gravitational clock. For the quadratic background action define $c_{\rm ind}^2=Z_B/Z_E$. A dynamical interpretation requires a deconfined gauge field and negligible additional kinetic terms.

## Infrared result

Take infinite volume first, expand at small frequency and wave number for each positive mass, then send $m\to0^+$. The Wilson mass is positive everywhere except the reciprocal origin at $m=0$, since all six cosine terms must attain one together. The squared Hamiltonian has diagonal blocks $M^2+QQ^\dagger$ and $M^2+Q^\dagger Q$. Thus every region separated from the origin stays gapped. There is one four-component light cone. Write $\alpha_i=\tau_x\otimes\sigma_i$ and $\beta=\tau_z\otimes I$. Near zero,

$$
h=v\boldsymbol\alpha\cdot\mathbf k+m\beta+O(k^2),\qquad
J_e=v\alpha_e+O(k+|q|).
$$

The current follows by differentiating the path phases. The two-field contact vertex and its momentum derivatives are bounded because the hops have finite range. The only logarithms come from $m/v\ll k\ll1$. In this shell take the massless projectors $(1\pm\boldsymbol\alpha\cdot\hat k)/2$. With $x=\hat k\cdot e$ and transverse probe direction $n$, the electric integrand from the band sum is

$$
\frac{2\cdot 2v^2(1-x^2)}{(2vk)^3}.
$$

Its angular average is $1/(3vk^3)$. For the static current term put $k_\pm=\mathbf k\pm qn/2$. The projector trace gives

$$
-2v\frac{1+\hat k_+\cdot\hat k_--2(e\cdot\hat k_+)(e\cdot\hat k_-)}
{|k_+|+|k_-|}.
$$

Writing $z=\hat k\cdot n$, its $q^2$ coefficient is $v[1+(1-2x^2)(1-2z^2)+(1-x^2)(1-z^2)]/(4k^3)$. The averages of $x^2,z^2,x^2z^2$ are $1/3,1/3,1/15$, giving $v/(3k^3)$.

For power counting, rescale the Hamiltonian by $vk$ and the probe by $k$ on each shell. The occupied and empty subspaces then have a uniform separation, even where two occupied bands coincide. The projector and interband denominator expansions are smooth in this rescaling. Errors in either $k^{-3}$ coefficient are relatively of order $k+m/(vk)$ in the shell, which integrate to bounded terms against $dk/k$. At $k\lesssim m/v$ rescale instead by $m$ to get a bounded integrated contribution. Hence with a fixed energy scale $\Lambda$,

$$
Z_E=\frac{\log(\Lambda/m)}{6\pi^2 v}+O(1),\qquad
Z_B=\frac{v\log(\Lambda/m)}{6\pi^2}+O(1),\qquad
\frac{c_{\rm ind}^2}{v^2}=1+O(1/\log(\Lambda/m)).
$$

This is the familiar single-Dirac-cone logarithm applied to this particular lattice Hamiltonian. The exact equality of finite parts would require additional physics. At zero mass the derivative expansion itself is singular.

## Numerical check

The original large change in the finite electric estimator has a simple origin. At the zone center $h=m\beta$, $J_e=v\alpha_e$, the summed interband strength is $2v^2$ and the gap is $2m$. This single momentum contributes $v^2/(2m^3 V)=2/(3m^3N^3)$ at $V=N^3/4$. For $m=0.3$ it supplies 0.914495 of 0.944778 at $N=3$ and 0.385802 of 0.429753 at $N=4$ (96.8% and 89.8%). This explains the strong grid dependence. The finer calculation retains the zone center on unshifted grids and checks against shifted grids.

For each directed path of displacement $D$ and matrix $T$, the positive-frequency spatial vertex at centered momentum $k$ uses $iT\exp(ik\cdot D)f(q)$, where $f(q)$ sums $(e\cdot s)\,\mathrm{sinc}(q\cdot s/2)\exp[iq\cdot(b+s/2-D/2)]$ over segments of displacement $s$ starting at $b$ relative to the path origin. Here $\mathrm{sinc}(u)=\sin(u)/u$. The contact term uses $-|f|^2$. Reverse hops are included. Both current and contact terms enter $K(q)$. Integrate the occupied-to-empty bubble with the two bands evaluated at $k\pm q/2$. Time reversal equates the two directed contributions after integration. Divide by the primitive volume. For the periodic cosine benchmark the extensive curvature is $VK(q)/2$.

The following estimates use nested reciprocal cubes, six Gauss nodes per axis per box. Extrapolate $[K(q)-K(0)]/q^2$ at $q/m=0.24,0.12,0.06$ quadratically in $q^2$. The subtraction removes a small quadrature residual since a uniform static field shifts the infinite-volume integration variable. These are numerical estimates, with digits rounded to reflect the checks below.

| $m/t$ | $Z_E$ | $Z_B$ | $c_{\rm ind}/v$ | $Z_E-3Z_B$ |
|---:|---:|---:|---:|---:|
| 0.3 | 0.07634 | 0.01600 | 0.793 | 0.02834 |
| 0.03 | 0.16739 | 0.04384 | 0.886 | 0.03586 |
| 0.003 | 0.23982 | 0.06786 | 0.921 | 0.03623 |
| 0.0003 | 0.30790 | 0.09056 | 0.939 | 0.03623 |

The last decade's electric and magnetic growth rates are both about 1.011 times their respective predicted logarithmic coefficients. The ratios approach unity slowly because the two logarithms grow together while the finite discrepancy is nearly constant.

This calculation leaves the physical vacuum, Wilson coefficient, charged lift, light masses, and clock relation unselected. It gives no prediction for physical alpha, and no demonstration of a photon pole or of universal propagation in the interacting theory.

## Reproduction and cross-checks

Run the scripts from this folder using Python and NumPy.

* `python -B response.py` reproduces the contact and current terms in all four S.7 rows to the printed precision, both quoted electric values, and a finite longitudinal cancellation below $10^{-12}$. At the main mass the ordinary periodic grids with 20, 32 and 48 points per axis give squared speed ratios 0.635420, 0.628964 and 0.628832.
* `python -B shells.py` compares four and six nodes per axis per box. Across all four masses, changing the order shifts the squared speed ratio by less than 0.00009. These are numerical consistency checks with the same vertices.
* `python -B controls.py` checks a shifted 48-cubed grid with a Cartesian transverse probe and a halved step. It gives 0.628831 for the squared ratio at the main mass. The longitudinal static coefficient on a 40-cubed grid has magnitude $3.74\times10^{-7}$ versus 0.0160 transverse. At the smallest mass a Cartesian probe with doubled step gives 0.882399 versus 0.882348. Subtraction at very small wave numbers limits the precision.

These checks do not supply rigorous numerical error bounds. The analytic reduction has not been formalized in Lean.
