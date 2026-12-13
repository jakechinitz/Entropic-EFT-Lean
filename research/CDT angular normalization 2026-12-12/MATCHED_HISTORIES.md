# Can the geometric corner rate be fixed independently of the reference cut?

12 December 2026. Research addendum to RECONNECTION.md. No change to the manuscripts, the Lean repository or the phase experiments.

## Conclusion

Two routes give β = ln 2/(2π) without inserting the reference-cut value into a geometric tensor. Both require a physical identification. The first compares relative weights on the same geometry ensemble. The second requires the entire continued, traced spatial hinge to be the Lorentzian curvature phase. The state and renewal rules alone still permit a separate scalar in the geometry measure.

The useful distinction is between the **coefficient of a pure Regge action** and the **rate in an individual microscopic wedge**. The matched pair fixes the former under an explicit condition. Two additional histories fix the latter if the only adjustable bulk term is one physical volume coefficient. Two independently selectable simplex weights remove this second inference. The conditional tests give the same scalar normalization as the passive bond, without specifying its value in advance. Equality of the complete microscopic operators requires a common channel and boundary metric.

## 1. Inputs kept separate

* The pre-normalization part of Q.11 and Q.11b gives an ordinary trace of two per channel, one channel on a spatial hinge and three on a mixed hinge at Euclidean α = 7. Packet isometries leave a scalar per simplex type. No flat-turn normalization is used here.
* Take only the form of the phase from H.9a, paragraph 5, before its Newton matching. A composition law on area and curvature selects a phase with an unknown coefficient. For the first comparison require its standard Euclidean Regge continuation to describe the relative microscopic weights. Use the same area unit, so the coefficient β multiplies deficit radians per channel.
* Compare individual marked closed histories, or strip known symmetry, source and sampling factors on both sides. Allow arbitrary factors depending on the two simplex counts in the first comparison. Exclude a relative vertex weight or other shape-dependent measure unless explicitly tested. The physical matching of these two descriptions does not follow from the combinatorics. An effective long-distance Regge limit alone would be insufficient.
* No use is made of a measured G, G₀=G*, the physical value of the channel area, the November unit-turn premise or the earlier mean-deficit normalization. The current code in corner_model.py sets β directly. Evaluating that code at its supplied value would not test this question.

## 2. A pair with identical simplex content

Join the cycles Cₘ and Cₙ. Their join is a three-sphere with m+n vertices and mn tetrahedra. Over four periodic time slices triangulate each tetrahedral prism by the same ordered staircase rule. This gives S¹ × S³ with N=4(m+n) vertices, P=8mn simplices of type (4,1) and Q=8mn of type (3,2), including time reversals.

Let H be the number of binary hinge channels and R the integrated channel-weighted deficit in turns. The exact formulas from the incidences are

    H = 6N + 4P + 6Q
    R = H − U P − V Q

where U and V are the two channel-weighted angle sums in turns per simplex. The check constructed the complexes, counted distinct triangles, checked two cofaces per tetrahedron and summed deficits hinge by hinge.

| Closed spatial construction | N | P | Q | H | R in turns |
|---|---:|---:|---:|---:|---:|
| C₄ * C₉ | 52 | 288 | 288 | 3192 | 158.7376954 |
| C₆ * C₆ | 48 | 288 | 288 | 3168 | 134.7376954 |
| First construction with one (2,8) move | 53 | 294 | 288 | 3222 | 161.7296586 |
| C₄ * C₁₀ | 56 | 320 | 320 | 3536 | 165.7085504 |

For the first pair, ΔH = ΔR = 24 exactly. This equality is a counting identity. It gives a nonzero comparison in which all simplex factors cancel. The two model predictions for the first-to-second weight ratio are

    binary trace × arbitrary simplex factors      2^24 = 16,777,216
    pure Euclidean Regge curvature × count factors exp(24 × 2πβ).

Equality forces 2πβ = ln 2. A 10% increase in β multiplies the geometric ratio by 5.27803 relative to the binary answer. A 10% decrease multiplies it by 0.189465. These are predictions in two deliberately selected mathematical examples, without observed frequencies or statistical significance. No assumption about typical configurations enters.

A relative vertex log weight XN on the geometric side changes the exact result to

    6(ln 2 − 2πβ) = X.

This is the unresolved measure ambiguity in its simplest form. At the count-action level the pair isolates κ₀+6Δ. It cannot fix Δ separately. A relative vertex term is outside the specified plain count model, but the state by itself does not forbid it.

## 3. Does the individual wedge have the same coefficient?

Write w = 2πβ_w for an unknown microscopic exponential rate in turns, g = 2πβ for the geometric coefficient just inferred, and L = ln 2. For the two log weights use

    microscopic     L H − w (UP+VQ) + simplex terms
    geometric       g (H−UP−VQ)     + simplex terms.

If the remaining difference consists of a common normalization and one physical volume term, then after the first pair fixes g=L the difference has the form

    constant + D(UP+VQ) + F(AP+BQ),

where D=g−w, F is the volume mismatch and (A,B)=(√53,√77)/96 in units of a⁴. The third and fourth histories relative to the first require

    6(DU+FA) = 0
    32[D(U+V)+F(A+B)] = 0.

UB−VA ≈ −0.0458953. Its sign also follows from U<4.502, V>6.030 and B/A=√(77/53)<1.21 using the angles bracketed in check.py. Thus D=F=0. For a 10% wedge shift, tuning the volume coefficient to restore the third history leaves an absolute log discrepancy of 1.34238 in the fourth. The same argument works if the only free weight is proportional to total simplex count, by setting A=B=1.

With two independent log fugacities s,t, the transformation

    w → w+d,   s → s+dU,   t → t+dV

leaves every microscopic history unchanged. Even perfect measurements cannot separate these parameters under that freedom. Q.11b explicitly discusses separate fugacities. A physical restriction on them must come from the chosen ensemble. A sampling window or tuned simulation parameter must be treated consistently. The extra histories change P and/or Q and are unavailable inside an exactly fixed (P,Q) ensemble.

Under a single volume term with the curvature part isolated, this route recovers the manuscript’s bare curvature values Δ=0.326138328034 and κ₀=2.20205311516. It gives no result for the tuned critical fugacity.

## 4. Local check using actual spatial hinges

For the independent geometric formulas see [Ambjørn, Jurkiewicz and Loll, Dynamically Triangulating Lorentzian Quantum Gravity, equations 12–17 and section 4](https://arxiv.org/pdf/hep-th/0105267#page=8). The source gives the geometry and Wick prescription. The following normalization argument is our application.

A spatial triangle belongs to two spatial tetrahedra in its slice. Each tetrahedron borders one future and one past four-simplex of type (4,1) or its reversal. Thus four such wedges meet the triangle, two on each side. Extra (3,2) wedges can occur. In the Lorentzian angle convention each (4,1) spatial wedge has real part π/2 and each (3,2) spatial wedge has real part zero. Each half therefore has total angle π+iη with real η. The full star has angle 2π+iχ, even when the boost χ is nonzero.

Continue the scalar exponential K(θ)=exp(−β_w θ)I₂ in its angle and retain the ordinary spatial binary trace. Then

    Tr K(2π+iχ) = [2 exp(−2πβ_w)] exp(−iβ_w χ).

If this **entire traced factor** is the unit-modulus curvature amplitude of H.9a, then β_w=ln 2/(2π). The half-star operator consequently obeys

    K(π+iη)† K(π+iη) = I₂/2.

Both singular values equal 1/√2, precisely those of the normalized bond reshaped across a cut. With the occupation exchange absorbed in the boundary frame this identifies the positive half-turn factor. The boost phase and the assignment of the microscopic boundary space require their own interpretation. This local route needs no exactly flat Euclidean hinge and no independent vertex comparison. Its geometric input is stronger than unitarity of the overall theory.

**Counterexample.** For any real rate the second factor alone is a unitary phase. Assign the first factor to a positive measure instead. On closed histories its product over spatial hinges is [2 exp(−2πβ_w)]^P. The phase composition law, passive state and ordinary sewing can all survive. This is precisely a simplex-count weight in the spatial sector. A unitary Lorentzian evolution of the whole system by itself does not imply unit modulus of each history or each traced internal tensor. This alternative violates the stronger whole-factor condition. It also violates the paper’s original full-turn rule if that rule is imposed independently.

The script checked 2,380 spatial half-stars in the four examples. For the separate geometric comparison it followed x=7 exp(iφ), 0≤φ≤π, where x is the mixed squared length in spatial units. The difference in geometric deficits in turns equals 8√((4x−1)/3) along this path, with maximum numerical error below 4×10⁻¹⁴ at 65 samples. The square root here is an area ratio, never a continued number of microscopic states. The Lorentzian mixed-area ratio differs from three. Q.11b explicitly reserves the mixed integer assignment for the Euclidean regulator. No Lorentzian mixed-channel Hilbert space is inferred.

## 5. What Lean and the scripts establish

* [MatchedHistories.lean](MatchedHistories.lean) proves the algebra of the matched pair with a possible vertex term, the rate with no vertex term, the two-equation volume test, the exact two-fugacity freedom and the local log-modulus implication. [Lean 4.35 checked all five statements](checks/matched_20261212_135018_447203/lean.txt) with propext, Classical.choice and Quot.sound. The source SHA256 is in the log. Run python -B verify_matched.py in this folder to repeat.
* [matched_check.py](matched_check.py) constructs the four examples and runs the incidence, geometric continuation, half-star and compensation tests. Run python -B matched_check.py using the standard library.
* The phase interpretation, the geometry of the joins, the enumerations, analytic continuation and the restrictions on the physical measure are outside the Lean proof. The local comparison gives an operator norm relation on the spatial binary channel. The matched comparison determines an action coefficient. Neither establishes a full microscopic Wick rotation, a phase of CDT, or an interacting Newton coefficient.

**Recommended claim.** Within a common bare Regge measure with fixed binary trace and no independent vertex reweighting, a finite relative-weight comparison fixes the coefficient of the Regge term. A separate assumption on the permitted simplex weights or the full continued hinge identifies that coefficient with the microscopic wedge rate. This sharpens the conditional derivation in Q.11 and leaves the physical measure as the remaining question.
