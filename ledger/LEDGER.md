# Master claims ledger (generated)

Status: pending unless marked. Kinds: A exact, B numeric, C premise-conditional, D data, E interpretive.

| ID | Kind | Diff | Title | Status |
|---|---|---|---|---|
| C01-01 | D | medium | Induced Newton scale value and sigma offset (headline) | proved: AppCDE.Gstar_value |
| C01-02 | B | medium | Muon and tau mass ratios (values and sigma) | partial: Spine.muRatio/tauRatio_bracket, AppCDE.Conditional.muon_sigma; tau σ data |
| C01-03 | B | easy | Shell-integer ratios before marked response | proved: Main.Core.shell_ratios (exact rationals and the 0.51%, 0.65% gaps) |
| C01-04 | B | medium | Routing-integer uniqueness audit | proved: Extensions20261115.ScaleChainTests.return_integer_unique (n = 7 alone within 2σ among integers n ≥ −200), Extensions20261115.ScaleChainTests.return_neighbours (n = 6, 8 at −2.41, +2.26σ), Extensions20261115.ScaleChainTests.return_absent (n = 0 at −16.4σ); n = 7 offset AppCDE.Gstar_value. CODATA G is an input |
| C01-05 | ? | easy | Farey-count test for the 2/7 tau weight | proved: (a) Main.Core.farey_count (43 rationals); (b) Extensions20261115.ScaleChainTests.second_shell_rational_unique, Extensions20261115.ScaleChainTests.second_shell_neighbours (candidate replaces the 2/7 of Z_τ2 only; 3/11 at −1.44σ, 3/10 at +1.32σ). PDG tau mass is an input |
| C01-06 | B | medium | Electron-anchored length: baseline and dressed | proved: AppCDE.L0_value, Lstar_value |
| C01-07 | B | medium | Marked-fiber weight zeta_* and dressing factors | proved: AppCDE.zeta_rat, Ze_bracket |
| C01-08 | A | easy | Closed form of G_* in terms of electron data | proved (existing): AppB.Gstar_closed_form |
| C01-09 | A | easy | Electron/Planck hierarchy | proved: AppCDE.electron_planck_ratio |
| C01-10 | A | easy | Dominant hierarchy e^{-14g} | proved: AppCDE.log_sq_ratio, anchor_expansion |
| C01-11 | D | easy | Planck-length match | proved: AppCDE.Lstar_planck |
| C01-12 | D | easy | Residual sizes before the marked vertex | partial: AppCDE.residuals (G and muon parts); tau part needs PDG input |
| C01-13 | B | easy | Galactic coefficient epsilon and a_0 | proved (existing): Spine.epsilon_bracket; EFT.Transverse.a0_closed |
| C01-14 | ? | easy | Dark-to-baryon ratio 1/epsilon and the a_0 relation | proved: Main.Core.abundance (1/ε ∈ (5.319, 5.322), a₀Ω_c/Ω_b = cH₀); 5.333 conversion is C13-97 |
| C01-15 | E | n | Eleven-candidate abundance test | premise (E) |
| C01-16 | D | n | Data comparisons stated in the introduction | data (D) |
| C01-17 | B | unknown | Geometric-route Newton coefficient | proved (B): AppQ.W.calibration_numbers (1.03002); at the computed m₄ = 2.3219 Extensions20261115.ChainConstant.calibration_23219 (G₀/G_* = 0.9975). The value of m₄ is a simulation result |
| C01-18 | A | hard | CDT weight at alpha = 7 | proved (counts): AppQ.alpha_seven, AppQ.cdt_asymmetry |
| C01-19 | A | easy | Seven-label alphabet and 1680-state count | proved (existing): EFT.UV.boundaryStates_card |
| C01-20 | ? | - | Exclusion audit of closure variance | partial: (a) C(7,3) = 35; (b) closure variance not formalized |
| C01-21 | A | dimension | SU(2) fusion structure and j_0 = 3/2 | partial: Main.Core.fusion_dimensions (dimension identities); decompositions via AppP.Spin.multiplicities, AppQ.W.spin1_pair |
| C01-22 | A | medium | Sharp matching projector | proved (ladder basis): AppP.Spin.minpoly_M, eigen_relations (kernel = J = 3 sector, Q ⪰ 0) |
| C01-23 | A | easy | Marked carrier dimension and ray space | proved: Main.Core.marked_carrier (9 = 1 + 3 + 5, product orthonormality) |
| C01-24 | A | easy | Admissibility kernel and closure-evidence stationarity | proved: Main.Core.evidence_derivative, Main.Core.gibbs_max_entropy |
| C01-25 | B | medium | Unique closure precision eta_* | proved (existing): ClosureRoot.stationary_bracket |
| C01-26 | E | easy | Local stiffness of the closed branch | premise (E) |
| C01-27 | ? | ln | Effective sharing entropy and ceiling | proved: Main.Core.sharing_ceiling (ln 1680 ∈ (7.426549067, 7.426549078), g < ln 1680) |
| C01-28 | A | medium | Memoryless renewal from full conditional entropy | proved: AppCDE.refresh_unique; EFT.Information.input_independent_unique; two-tick product law in a finite register: FiniteRenewal.consecutive_pair_count |
| C01-29 | A | easy | Fixed-epoch rescaling invariance | proved: AppCDE.entropy_unit |
| C01-30 | A | easy | Occupancy fraction identity | proved (existing): AppB.occupancy |
| C01-31 | ? | - | Lorentzian time dilation | proved (a): Main.Core.time_dilation; (b) not formalized |
| C01-32 | A | medium | Decoherent-histories probability rules | proved: Main.Core.decoherent_histories |
| C01-33 | A | medium | Born rule from additivity of norm-weights | proved: AppFG.Born.born |
| C01-34 | A | easy | Coherence factor under dilation | proved: Main.Core.dilation_coherence, AppH11.ptr_record |
| C01-35 | A | easy | Tetrahedral frame identity and 2/3 fraction | proved: AppCDE.frame_identity, transverse_fraction |
| C01-36 | C | easy | Edge-coupling chain | proved: AppCDE.Jbare_value, Jtree_value |
| C01-37 | C | easy | Horizon target sigma_* | proved (existing): AppB.sigma_star |
| C01-38 | A | easy | Return operator and Sigma_ret = 65/9 | proved: AppCDE.Sigma_ret |
| C01-39 | C | easy | Loop-dressed coupling and its values | proved: AppCDE.loop_values |
| C01-40 | B | easy | Sensitivity of J_ren to Sigma_ret | proved: AppCDE.Jren_sensitivity |
| C01-41 | B | unknown | Shell-target crossing | simulation output (not a theorem; reclassified in the second pass): numerical model output |
| C01-42 | C | medium | Continuum stiffness from the lattice action | proved: AppCDE.gammaQ_from_lattice |
| C01-43 | A | easy | Einstein-normalized stiffness | proved: AppCDE.gamma_from_gammaQ |
| C01-44 | A | hard | Static ADM reduction of Einstein-Hilbert to quadratic order | partial: Var.adm_reduction, adm_density_expansion, conformal_scalar_curvature (for compactly supported C² perturbations the linear term integrates to 0 and the quadratic term to ∫ 2(|∇ψ|² − 2∇φ·∇ψ), giving I^(2) = Var.I2); asymptotic falloff in place of compact support and the GHY term are not formalized |
| C01-45 | A | el | Field equations of the reduced action and Phi = Psi | proved: Var.two_potential_Φ, two_potential_Ψ, two_potential_newton, no_slip, I2_diag (Φ = Ψ from Δ(Φ − Ψ) = 0 and decay by the weak maximum principle Var.weak_max) |
| C01-46 | A | easy | Capacity action equals rescaled Newton action | proved: AppCDE.bridge_unique |
| C01-47 | A | easy | Covariant reduced-functional field equation | partial: Var.scalar_EL, scalar_static (static flat case: γΔS = λ + κχ and ΔδS = −(κ/γ)ρ); the covariant □ form on a general g_ref is not formalized |
| C01-48 | A | easy | Weak-field G from source equation plus bridge | proved: AppCDE.newton_from_bridge |
| C01-49 | C | easy | Green-matched source map | premise (C) |
| C01-50 | C | easy | G = c^3 L_*^2/hbar from the source-map identities | proved: AppCDE.G_over_Gstar |
| C01-51 | A | derivative | Point-source solution and inverse-square law | proved: AppCDE.point_source, newton_acceleration |
| C01-52 | A | easy | Schwarzschild radial scalar | proved: Main.Core.schwarzschild_scalar |
| C01-53 | C | easy | Mass-entropy map and running law | proved: AppCDE.mass_entropy_anchor |
| C01-54 | C | easy | Raw survival energy and tick calibration | proved: AppCDE.electron_tick |
| C01-55 | A | easy | State-weighted determinant | proved: AppCDE.fuglede_kadison |
| C01-56 | A | medium | Gaussian representation of the closure amplitude | partial: Main.Core.gaussian_representation_1d (one dimension; the 3D form is the product) |
| C01-57 | A | easy | Pair-return contraction and edge factor | proved: AppQ.return_contraction |
| C01-58 | B | easy | Subleading event energy difference | proved: AppCDE.event_energy_difference |
| C01-59 | A | unknown | Routing-block state count | not formalized (second pass, time-boxed: enumeration of the 56,800-state routing block not encoded) |
| C01-60 | C | easy | One-bit horizon area | proved: Main.Core.one_bit_area; premise (C) |
| C01-61 | C | hard | Exact lapse source | premise (C) |
| C01-62 | C | hard | PPN values of the Einstein parent | premise (C) |
| C01-63 | E | n | Three charged-lepton shells | premise (E) |
| C01-64 | B | medium | Continuous return and second-shell coefficients n = 7.03 ± 0.43, q = 0.287 ± 0.010 | Proved: Extensions20261115.ScaleChainTests.return_coefficient_fit, Extensions20261115.ScaleChainTests.second_shell_fit (brackets of the values selected by G, G ∓ σ and by m_τ, m_τ ∓ σ); monotonicity Extensions20261115.ScaleChainTests.Gn_mono, Extensions20261115.ScaleChainTests.tauQ_mono. CODATA and PDG values are inputs. |
| C02-01 | A | easy | Selector-projector idempotence and orthogonality | proved: Main.Galactic.selector_projector |
| C02-02 | A | easy | Nesting identity for child carriers | proved: Main.Galactic.nesting |
| C02-03 | A | easy | Haar volume of the two-phase cell | proved: Main.Galactic.haar_two_phase |
| C02-04 | C | easy | Acceleration scale from horizon loading | premise (C), restated as the horizon-thermal tilt mode with lever ℓ = g_share,eff c/H (premises: tilt-mode identification, horizon thermalization, lever; the lever coefficient is the one number); given the lever: RAR.tilt_frequency_sq (ω² = g/ℓ), RAR.gap_sq, RAR.gap_eq (x = √(g/a₀), a₀ = g_share,eff cH/4π²), RAR.unit_gap_iff, RAR.gap_tilt (director gap x√cos δ), RAR.excess_bounds, RAR.a0_times_abundance, RAR.local_mode_frozen (local director tilt has no occupation), RAR.coherence_length, RAR.gap_unruh; thermodynamic lever (premises: Unruh reading of the projected baryonic field by a static frame, oriented record of one nat): RAR.thermo_lever (κ = S/s), RAR.thermo_gap_sq, RAR.grip_free_energy, RAR.grip_stiffness, RAR.enthalpy_eq, RAR.closure_split (transverse pair carries 1 nat), RAR.entropy_window, RAR.one_bit_excluded, RAR.one_nat_allowed; a₀ formula as GalacticLaw.btfr_parameter_free |
| C02-05 | B | easy | Numerical value of a_0 with Planck H_0 | proved: Main.Galactic.a0_value (1.230–1.232·10⁻¹⁰); RAR comparison data |
| C02-06 | C | easy | Parameter-free acceleration-abundance relation | proved: Main.Galactic.acceleration_abundance, EFT.Audit.galactic_abundance_reciprocity |
| C02-07 | A | easy | Consistency of the two definitions of x_P | proved: Main.Galactic.x_consistency |
| C02-08 | A | easy | Bosonic cell free energy | proved: Main.Galactic.bose_cell |
| C02-09 | A | medium | Well-definedness and derivative of Q_⊥ | proved: Main.Galactic.qint_integrable, Main.Galactic.Qperp_deriv (improper integral finite, Q_⊥′ = n_B) |
| C02-10 | A | easy | Total auxiliary derivative identity | proved: Main.Galactic.Qperp_deriv |
| C02-11 | A | hard | Euler-Lagrange equations of the QUMOND-type action | partial: Var.carrier_Φ, carrier_Φb (both equations for every C² interpolating Q); the manuscript Q has Q′ = 1/(1 − e^{−z^{1/4}}) singular at z = 0 (Main.Galactic.Qperp_deriv), so the global statement needs ∇Φ_b ≠ 0 |
| C02-12 | A | easy | Excess (transverse) Poisson equation | partial: Var.carrier_excess (Δφ_⊥ = div[(Q′ − 1)∇Φ_b] for C² Q) with Q′ − 1 = n_B(z^{1/4}) for z > 0 by Main.Galactic.Qperp_deriv |
| C02-13 | A | medium | Spherical reduction to the exponential RAR | proved: GalacticLaw.gObs_thermal, AppKN.radial_divfree_zero |
| C02-14 | A | easy | Newtonian and deep limits of the RAR | proved: GalacticLaw.newtonian_limit, GalacticLaw.deep_limit, GalacticLaw.btfr_fourth_power |
| C02-15 | C | easy | Per-carrier response breaks reciprocity (scaling) | proved (given premise): GalacticLaw.percarrier_balance_iff |
| C02-16 | A | easy | Nematic invariance of the director current | proved: Main.Galactic.nematic_invariance |
| C02-17 | A | easy | Saddle-splay density is a divergence | proved: AppKN.saddle_splay |
| C02-18 | A | easy | Radial director values | proved (existing): Director.radial_selects_kappa |
| C02-19 | A | medium | Positivity of the director density 𝒮 | proved (adapted frame): Main.Galactic.director_density, sym_eigen_gap |
| C02-20 | A | medium | Null-Lagrangian property of s | proved via C02-17 (divergence); EL operator not formalized |
| C02-21 | A | easy | Variable-stiffness κ term reduces to a connection cross term | not formalized (integration by parts with variable stiffness) (second pass, time-boxed: s[ê] integration by parts with variable stiffness not formalized) |
| C02-22 | A | easy | Tilt expansion and coherence length | not formalized (tilt expansion) (second pass, time-boxed: O(δ⁴) tilt expansion of Q_⊥ not formalized) |
| C02-23 | A | easy | Midplane excess of the near-radial director | not formalized (midplane expansion) (second pass, time-boxed: approximate midplane estimate (≃), not a theorem) |
| C02-24 | A | hard | Momentum balance of joint-source excess forces | not formalized (field-space momentum balance) (second pass, time-boxed: field-space momentum balance needs decay estimates for φ_⊥ not formalized) |
| C02-25 | B | easy | Milky Way-LMC Plummer force numbers | simulation output (not a theorem; reclassified in the second pass): numerical model output |
| C02-26 | C | hard | Multi-carrier director: on-shell balance and defects (numerical) | premise (C) |
| C02-27 | D | n | Reflex velocity vs measured travel velocity | data (D) |
| C02-28 | D | n | Dwarf / satellite empirical comparisons | data (D) |
| C02-29 | A | easy | No-slip metric gives equal Newtonian-gauge potentials | proved: AppKN.no_slip_response |
| C02-30 | A | easy | CTP contact vanishes on the diagonal | proved (bilinearity, trivial): h_Δ = 0 ⇒ Γ = 0 |
| C02-31 | C | hard | Linear Ward identity from Bianchi; covariance condition | premise (C) |
| C02-32 | A | easy | Lensing density | proved: Main.Galactic.lensing_density |
| C02-33 | C | easy | Deep point-mass excess profile | proved: Main.Galactic.deep_excess_density; premise (C) |
| C02-34 | A | medium | Projected surface densities of the deep profile | proved: GalacticLaw.surface_density_deep, Main.Galactic.excess_surface_density |
| C02-35 | A | medium | Asymptotic deflection angle | proved: GalacticLaw.deflection_deep |
| C02-36 | A | easy | Cap radius for a point mass | proved: Main.Galactic.cap_radius |
| C02-37 | B | easy | Capacity budget C_R definitions and values | proved: Main.Galactic.budget_numbers (C_R ∈ (5.16, 5.17)), AppO.Num.budget_ratio (0.0455%) |
| C02-38 | D | n | Lensing likelihood values | data (D) |
| C02-39 | D | n | Milky Way resolved test (table and text) | data (D) |
| C02-40 | D | n | SPARC, DiskMass, NGC 6946, NGC 628 comparisons | data (D) |
| C02-41 | D | easy | Excess shape and halo-flattening statistics | data (D) |
| C02-42 | C | easy | Solar quadrupole vanishes at leading order | premise (C) |
| C02-43 | B | easy | Galactic tide magnitude vs Cassini | not formalized (second pass, time-boxed: stated-input solar-system numerics) |
| C02-44 | C | medium | Smoothed-descendant quadrupole coefficient | premise (C) |
| C02-45 | A | easy | Parallel and perpendicular response coefficients at the Sun | proved (identity): Main.Galactic.parallel_response; numerical values not formalized |
| C02-46 | B | easy | Minimum smoothing lengths from Cassini 2σ | not formalized (second pass, time-boxed: stated-input solar-system numerics) |
| C02-47 | A | easy | Wide-binary Jacobi radius and tidal corrections | not formalized (second pass, time-boxed: stated-input astrophysical numerics) |
| C02-48 | A | easy | Static susceptibility | proved: AppKN.bose_slope |
| C02-49 | A | easy | Causal two-pole response | proved: AppKN.two_pole_symbol, AppKN.causal_transport |
| C02-50 | A | easy | Fluctuation of the boost and cell-count thresholds | proved: Main.Galactic.boost_fluctuation |
| C02-51 | A | easy | Telegrapher equation: static limit | proved: Main.Galactic.telegrapher_static |
| C02-52 | C | easy | Transport parameters | proved: Main.Galactic.transport_parameters; premise (C) |
| C02-53 | A | easy | Fourier response and static normalization | proved: Main.Galactic.fourier_response |
| C02-54 | A | easy | Laplace poles are stable | proved: Main.Galactic.laplace_poles_stable |
| C02-55 | A | easy | Size of non-static corrections | proved (magnitudes): Main.Galactic.transport_magnitudes |
| C02-56 | B | easy | Megaparsec crossing time | proved: Main.Galactic.transport_magnitudes |
| C02-57 | B | easy | Bath cap equals total-to-baryon factor | proved: Main.Galactic.bath_cap |
| C02-58 | C | easy | Pre-release abundance value | proved (8 decimals): Main.Core.abundance and Main.Cosmo.epsilon_value; premise (C) |
| C02-59 | A | easy | Cosmic baryon fraction and branch value | proved: Main.Galactic.bath_cap (f_b ∈ (0.1581, 0.1583)); Planck comparison data |
| C02-60 | A | easy | Linear-lift bound and CLASH value | proved: Main.Galactic.linear_lift, Main.Galactic.clash_value |
| C02-61 | E | n | Hot-atmosphere factor definition | premise (E) |
| C02-62 | A | easy | Deep compression of a bounded source weight | proved (deep limit): Main.Galactic.deep_compression; g → ∞ limit is GalacticLaw.newtonian_limit |
| C02-63 | A | easy | Cap residual identity and range | proved (identity): Main.Galactic.cap_residual |
| C02-64 | A | easy | Source-weight inversion equation (well-posedness) | proved: Main.Galactic.source_inversion |
| C02-65 | B | easy | Bullet projection numbers | not formalized (second pass, time-boxed: stated-input astrophysical numerics) |
| C02-66 | E | n | Channel-weighted source and convergence map definitions | premise (E) |
| C02-67 | C | easy | Saturation demand at recombination | premise (C) |
| C02-68 | A | easy | Threshold for exceeding the cap | proved: Main.Galactic.cap_threshold |
| C02-69 | A | easy | Normalized occupancy | proved: Main.Galactic.occupancy |
| C02-70 | C | easy | Unit-timelike normalization of the coherent clock | proved: Main.Galactic.clock_normalization; premise (C) |
| C02-71 | A | hard | Constrained-scalar action: field equations and dust stress tensor | proved: Main.Galactic.dust_stress (algebra of the stress on X = ½) |
| C02-72 | C | easy | Plateau sound speed sign | premise (C) |
| C02-73 | D | n | Fit statistics of the cosmological model | data (D) |
| C02-74 | C | easy | Mass-weighted formation saturation | premise (C) |
| C02-75 | C | easy | Overlap of indistinguishable stream assignments | proved (remainder): AppO.identity_free_record; premise (C) |
| C02-76 | A | easy | Nine-state dilation is isometric | proved: Main.Galactic.nine_state_dilation, AppO.release_isometry |
| C02-77 | A | medium | Mixing fraction lies in [0,1] | proved: AppO.mixing_fraction |
| C02-78 | E | n | Release history convolution (definition) | premise (E) |
| C02-79 | A | easy | Capacity density and vacuum density: exchange identity | proved: Main.Galactic.release_exchange |
| C02-80 | C | easy | Bianconi area scaling | premise (C) |
| C02-81 | E | n | Interpretive / non-formalizable statements (grouped) | premise (E) |
| C03-01 | A | easy | Range of bounded capacity variable | proved: AppFG.capacity_fraction |
| C03-02 | C | medium | Static lapse rule N^2 = q | proved (existing): BlackHole.lapse_is_sqrt |
| C03-03 | A | easy | Multiplier action gives lambda = 0 | proved: AppFG.multiplier_zero |
| C03-04 | A | hard | Spherically reduced Einstein-Hilbert + GHY action | partial: AppFG.reduced_integrand, reduced_prefactor |
| C03-05 | A | hard | Misner-Sharp mass conservation | proved: AppFG.misner_sharp_conserved |
| C03-06 | A | easy | q_geo identity | proved (existing): EFT.Gravity.qgeo_from_misnerSharp |
| C03-07 | A | hard | Birkhoff: static vacuum gives Schwarzschild | partial: BlackHole.vacuum_iff_schwarzschild and Lorentzian.Static.schwarzschild for a static areal-radius curvature ansatz. General spherical staticity is open |
| C03-08 | A | easy | q_geo = N^2 on Schwarzschild | proved (existing): BlackHole.lapse_sq_eq_qgeo; AppFG.qgeo_inverse_metric |
| C03-09 | A | easy | Marginal sphere location | proved (existing): BlackHole.qS_sign |
| C03-10 | E | n | Domain postulate q_geo > 0 | premise (C): domain postulate |
| C03-11 | A | easy | Record-conditioned history weight normalization | proved: AppFG.Histories.conditional_normalized, softmax_form |
| C03-12 | C | easy | Coarse-graining of merged records | proved: AppFG.Histories.record_pushforward |
| C03-13 | A | easy | Detailed balance of the replacement kernel | proved: AppFG.Info.product_kernel_detailed_balance |
| C03-14 | C | hard | Primitivity and relative-entropy contraction of one-tick channel | withdrawn (domain, 31 Oct): the persistent sector's reduced channel is unitary by the H.11 renewal identity, so primitivity on the present register is replaced by the one-tick renewal H-theorem (C14-69) and case-by-case irreducibility of record-writing couplings (P.8) |
| C03-15 | A | hard | Uniqueness of the complete renewal channel | proved: AppFG.Histories.replacement_unique |
| C03-16 | A | easy | Heisenberg dual of the replacement channel | proved: AppFG.Histories.replacement_dual |
| C03-17 | A | easy | Off-diagonal damping by environment overlap | proved: AppFG.Histories.environment_overlap |
| C03-18 | C | hard | Retained-sector reconstruction (su(9), C^9, CP^8) | partial: fresh tangent metric = ¼ Fisher via AppP.Exp.fubini_study_expansion; su(9) generation and CP⁸ not formalized (Lie closure, quotient topology) |
| C03-19 | C | hard | Two-mark bridge generates su(81) | partial: Pass2.Bridge81.bridge_generates (complex form of the su(81) closure); real form not formalized |
| C03-20 | A | medium | History capacity non-reuse | proved (existing): HistoryCapacity.exact_export_bound, no_finite_archive; finite option: FiniteRenewal.window_count, FiniteRenewal.reading_periodic |
| C03-21 | A | medium | Maximum-path-entropy kernel | proved: Main.Cosmo.max_path_entropy |
| C03-22 | E | n | Tensor factorization of the cell space | premise (E) |
| C03-23 | A | easy | Capacity operators commute with geometric gauge action | proved: AppQ.capacity_commutes |
| C03-24 | A | medium | Frame lock unique up to phase (Schur) | proved: Pass2.Schur.lock_unique, phase_of_unitary (ladder Schur lemma `schur_ladder` for V₃; a lock commuting with the generators is c·W, |c| = 1 when unitary) |
| C03-25 | C | hard | V_3 unique zero-cost sector and unique J=3 minimum | premise (C) |
| C03-26 | A | hard | Maximal fusion map on coherent states | not formalized (coherent states) (second pass, time-boxed: SU(2) coherent states on tensor powers not formalized) |
| C03-27 | E | hard | Ferromagnetic Heisenberg order in d >= 3 | premise (E) |
| C03-28 | A | easy | Fresh closure state | proved: Main.Cosmo.fresh_norm |
| C03-29 | A | easy | Three perfect matchings of K_4 | proved: Main.Cosmo.k4_matchings |
| C03-30 | A | easy | State-weighted determinant of likelihood multiplication | proved: Main.Cosmo.channel_determinant |
| C03-31 | A | easy | Seven-channel determinant | proved: Main.Cosmo.channel_determinant |
| C03-32 | A | easy | Survival transfer and raw gap | proved: Main.Cosmo.survival_gap |
| C03-33 | C | hard | Gaussian projection parameter u and dilation factor | premise (C) |
| C03-34 | C | medium | Electron marked weight Z_e | premise (C) |
| C03-35 | C | easy | Dressed transverse identification E_e = (3/2) Z_e E_raw | premise (C) |
| C03-36 | C | easy | Update time tau_* | premise (C) |
| C03-37 | C | easy | Causal length L_* | premise (C) |
| C03-38 | B | easy | Rare-event correction size | proved: Main.Cosmo.rare_event, Main.Cosmo.rare_event_value (r ∈ (2.77, 2.78)·10⁻²³) |
| C03-39 | B | medium | Z_e - 1 value | proved: AppCDE.zeta_rat and Z_e bracket (1.0053082838, 1.0053082839) |
| C03-40 | C | easy | Lightest defect: I_t = 0, k = 7, Delta_7 = 0 | premise (C) |
| C03-41 | A | easy | Equivariant encoding dimension | proved: AppQ.encoded_counts, AppQ.encoded_cell (16·105 = 1680) |
| C03-42 | A | easy | Bond pairing preserves marginal, ln 2 per cut | proved: AppQ.Fock.separable_vs_coherent |
| C03-43 | A | easy | Angular rule replica trace and curvature weight | proved: AppQ.hinge_semigroup, hinge_trace, replica_traces |
| C03-44 | C | easy | Bare Einstein coefficient from angular rule | proved (C): the angular rule is forced by flat-subdivision invariance, Extensions20261119.AngularRule.flat_subdivision_fixes_rule, Extensions20261119.AngularRule.wrong_amplitude_weight, Extensions20261119.AngularRule.hinge_linear; on the causal host the hinge traces fix κ₀ + 6Δ = 2r ln 2, Extensions20261119.HostCount.einstein_coefficient, Extensions20261119.HostCount.six_ln_two. Premises: wedge factors are scalars of the angle alone; Regge identity; channel area A_ch; per-channel corner boost of the Lorentzian quantization of GR (Chandrasekaran 2026): Extensions20261126.CornerBoost.channel_boost_eq_rule |
| C03-45 | C | medium | Provisional G_0/G_* value | premise (C) |
| C03-46 | C | medium | Integer bundles with area ratio 1:3 give alpha = 7 | proved (C) in squared-area units. Premise: triangle area is proportional to its channel count. Clock.Metric.area_ratio gives the mixed Euclidean square length. Clock.Metric.formula, Clock.Metric.rank_one and Clock.Metric.time_form give the signed quadratic forms on a two-level simplex. Clock.Metric.sign_choice assumes fixed absolute mixed length and the existence of a negative direction. |
| C03-47 | A | medium | Intertwiner space dimensions 7 and 19 | partial: AppQ.W.intertwiner_counts (weight counts 7, 19) |
| C03-48 | C | medium | Static source check in quadratic constrained response | premise (C) |
| C03-49 | A | medium | Mass derivative of Omega(m) | not formalized (matrix square-root derivative) (second pass, time-boxed: derivative of the matrix square root √(D² + m²) not formalized) |
| C03-50 | E | n | Low-curvature effective action form | premise (E) |
| C03-51 | C | medium | CDT couplings at alpha = 7 | premise (C) |
| C03-52 | A | easy | Joint Gibbs measure; beta = 0 recovers host | proved: Main.Cosmo.beta_zero_marginal |
| C03-53 | B | medium | Single-cell checks g = 7.4198 and <K^2> = 3/(2 eta_*) = 50.223 | proved: ClosureRoot.gshare_bracket, AppP.Num.mean_closure_energy |
| C03-54 | A | medium | 1680 states / 210 label orbits | proved: AppIJ.sorted_orbits (210) |
| C03-55 | B | medium | Closure-sector vacuum admissibility 0.536 | not formalized (second pass, time-boxed: redraw-kernel stationary state numerics not certified) |
| C03-56 | A | hard | Spanning-tree entropy from Gaussian integration | not formalized (matrix-tree theorem) (second pass, time-boxed: as C10-72) |
| C03-57 | C | easy | Saturation mass m^2 = 2/g | premise (C) |
| C03-58 | D | n | Phase-tipping and stiffness estimates | data (D) |
| C03-59 | A | easy | Ensemble fracture: 48 components of 35 | proved (existing): AppCDE.MoveGraph.components, AppCDE.MoveGraph.pattern_classes, AppCDE.MoveGraph.sector_count (24 order patterns per orientation, 2·24·35 = 1680) |
| C03-60 | B | easy | Uniform collision fraction | proved: AppIJ.collision_benchmark (1 − 840/2401 = 1561/2401) |
| C03-61 | D | n | Compatibility measurements | data (D) |
| C03-62 | A | medium | Defect configurations: collisions and K^2 | proved: Main.Cosmo.defect_configs, AppP.Num.K2_floor |
| C03-63 | D | n | Defect experiment statistics | data (D) |
| C03-64 | A | medium | Locally rebalanced budget has no small-momentum pole | proved: Main.Cosmo.rebalanced_budget |
| C03-65 | C | hard | Committed-stock balance law | premise (C) |
| C03-66 | A | easy | Augmented-graph Kirchhoff identity and regional cancellation | proved: Main.Cosmo.kirchhoff_cancellation |
| C03-67 | A | easy | Zero mode of L_f | proved: Main.Cosmo.laplacian_constant |
| C03-68 | A | medium | Constant mode is the only zero mode on a connected slice | proved (edgewise): Main.Cosmo.laplacian_form, Main.Cosmo.laplacian_kernel; connectivity step standard |
| C03-69 | C | medium | Quadratic small-k dispersion | premise (C) |
| C03-70 | A | hard | Green function of conserved transport ~ 1/(4 pi D r) | not formalized (Green-function asymptotics) |
| C03-71 | A | easy | Cubic lattice symbol expansion | proved: Sweep.Alg.cubic_symbol (remainder ≤ 2∣w∣ Σ (7/4320)∣a k_i∣⁶), AppH10.cos_bound6 |
| C03-72 | A | easy | Diffusion constant D = w/a | proved: Main.Cosmo.diffusion_constant |
| C03-73 | A | hard | Lattice Green function with O(a^2/r^3) correction | not formalized (second pass, time-boxed: lattice Green function asymptotics need Fourier analysis on ℤ³ not in Mathlib) |
| C03-74 | B | hard | 128^3 periodic Laplacian fit | simulation output (not a theorem; reclassified in the second pass): numerics |
| C03-75 | A | hard | Mosco convergence implies Green-function convergence | not formalized (Mosco convergence) |
| C03-76 | A | hard | Newtonian potential solution and point-source profile | not formalized (Newtonian potential) (second pass, time-boxed: needs Δ(1/|x|) = −4πδ on ℝ³ (not in Mathlib)) |
| C03-77 | A | easy | Junction condition coefficient | proved: Main.Cosmo.junction_coefficient |
| C03-78 | B | easy | SI value of 8 pi G_*/c^2 | proved: Main.Cosmo.native_si |
| C03-79 | B | easy | Native mass unit m_* | proved: Main.Cosmo.native_si |
| C03-80 | A | easy | Native-unit junction equation | proved: Main.Cosmo.native_junction |
| C03-81 | D | n | Transport experiment measurements | data (D) |
| C03-82 | B | easy | Screening-length bound xi > 4.6 | simulation output (not a theorem; reclassified in the second pass): fit numerics |
| C03-83 | D | n | Smeared-source profile fit | data (D) |
| C03-84 | B | easy | Effective Green dimension | simulation output (not a theorem; reclassified in the second pass): fit numerics |
| C03-85 | A | easy | Joint partition function and effective action | proved: Main.Cosmo.effective_action |
| C03-86 | D | n | Phase-membership criteria and volume-pair data | data (D) |
| C03-87 | B | medium | G_* closed form and value | proved: AppCDE.Gstar_value, residuals |
| C03-88 | E | hard | Scale symmetry implies conformal symmetry (cited) | premise (E) |
| C03-89 | A | easy | Fixed-ratio volume matching (24.9 statement) | proved: Main.Cosmo.fixed_ratio |
| C03-90 | E | n | Critical-surface intersection requirement | premise (E) |
| C03-91 | D | n | Registered connected-host normalization | data (D) |
| C03-92 | A | easy | Vacuum-normalized capacity factor has zero bulk density | proved: Main.Cosmo.centered_density |
| C03-93 | A | easy | Extensive free energy | proved: Main.Cosmo.centered_density |
| C03-94 | A | easy | Energy-origin invariance | proved: Main.Cosmo.origin_invariance, AppIJ.origin_invariance |
| C03-95 | E | n | Gibbs-Duhem reading | premise (E) |
| C03-96 | A | easy | Uncentered term and volume displacement | proved: Main.Cosmo.volume_displacement |
| C03-97 | D | n | Volume-displacement measurement | data (D) |
| C03-98 | A | easy | CDT coupling displacement of the restored N_41 term | proved: Main.Cosmo.cdt_shift |
| C03-99 | C | medium | Critical-surface translation invariance | premise (C) |
| C03-100 | A | medium | Regge four-volumes of (4,1) and (3,2) simplices | not formalized (Cayley-Menger volumes) (second pass, time-boxed: the symbolic 6 × 6 Cayley–Menger determinants exceed the simp budget; the volumes check numerically) |
| C03-101 | A | easy | Nondegeneracy condition alpha > 7/12 | proved: Main.Cosmo.regge_nondegenerate |
| C03-102 | B | easy | Physical edge under face-wise lock | proved: Main.Cosmo.lock_edge |
| C03-103 | A | easy | Integrated volume operator | definition |
| C03-104 | A | medium | Certified floor K^2 >= 122/3 | proved: AppP.Num.K2_floor |
| C03-105 | A | easy | Volume-coupling density relation | proved: Main.Cosmo.volume_density |
| C03-106 | A | easy | Action-conjugate volume couplings | definition |
| C03-107 | A | easy | Volume-source displacement in (kappa_4, Delta) basis | proved: Main.Cosmo.coupling_displacement |
| C03-108 | A | easy | Isotropic point check alpha = 1 | proved: Main.Cosmo.isotropic_point |
| C03-109 | A | easy | Fixed-ratio compression | proved: Main.Cosmo.fixed_ratio |
| C03-110 | E | n | Geometric part of Z_V | premise (E) |
| C03-111 | B | easy | Regular-tetrahedron cell volume 1.91 L_*^3 | proved: Main.Cosmo.lock_edge |
| C03-112 | A | easy | Block volume coupling t_* is cutoff-independent | proved: Main.Cosmo.volume_density |
| C03-113 | A | easy | Zero equilibrium capacity cosmological term | proved: Main.Cosmo.zero_cap_density |
| C03-114 | A | hard | Gaussian KL divergence formula | partial: eigenvalue form Main.Cosmo.gaussian_kl_nonneg; Gaussian-measure KL not formalized |
| C03-115 | A | medium | Nonnegativity and equality case | proved: Main.Cosmo.gaussian_kl_nonneg |
| C03-116 | A | medium | Quadratic expansion | proved (scalar form): Main.Cosmo.gaussian_kl_quadratic |
| C03-117 | C | hard | Legendre-transform derivation of Gamma_rel | premise (C) |
| C03-118 | C | hard | Unimodular w = -1 | premise (C) |
| C03-119 | C | easy | Released stock fraction | premise (C) |
| C03-120 | C | medium | Effective-fluid w_eff < -1 during positive release | premise (C) |
| C03-121 | A | medium | eta_* stationarity condition | proved: Main.Core.evidence_derivative, ClosureRoot.stationary_unique |
| C03-122 | C | medium | Return self-energy Sigma_ret = 65/9 | premise (C) |
| C03-123 | C | easy | Matched G identity | premise (C) |
| C03-124 | E | n | Electron anchor maps | premise (E) |
| C03-125 | C | medium | Charged-lepton shell factors | premise (C) |
| C03-126 | C | easy | a_0 formula | premise (C) |
| C03-127 | C | medium | Carrier projector idempotence | premise (C) |
| C03-128 | D | n | Response-stock budget and lensing chi^2 | data (D) |
| C03-129 | C | easy | Bose occupation from cell Hamiltonian | premise (C) |
| C03-130 | D | n | Milky Way vertical potential comparisons | data (D) |
| C03-131 | D | n | Disk vertical dynamics comparisons | data (D) |
| C03-132 | D | n | Halo shape comparisons | data (D) |
| C03-133 | A | hard | No slip from scalar constraint | proved: Var.no_slip |
| C03-134 | A | easy | Transverse metric perturbation | proved: AppKN.no_slip_response |
| C03-135 | D | n | Cassini quadrupole bound on descendant smoothing | data (D) |
| C03-136 | C | medium | Telegrapher relation D/tau_0 = c^2 | premise (C) |
| C03-137 | A | easy | Volume-coupling summary row | proved: restatement of C03-92, C03-94, C03-96, C03-112 |
| C03-138 | C | medium | Composition-preserving drain | premise (C) |
| C03-139 | C | medium | Orientation lift mutual information | premise (C) |
| C03-140 | C | hard | Native lattice fermion spectra | premise (C) |
| C03-141 | C | hard | su(16) and su(4^N) generation | premise (C) |
| C03-142 | C | medium | Saturated phase X = 1/2 constraint stress | premise (C) |
| C03-143 | C | medium | Committed abundance 1/epsilon and 5.333 | premise (C) |
| C03-144 | C | medium | Formation threshold | premise (C) |
| C03-145 | A | easy | a_0 times abundance identity | proved: Main.Core.abundance |
| C03-146 | D | n | Post-fixation empirical tests | data (D) |
| C03-147 | D | n | Mixing-kernel fit | data (D) |
| C03-148 | B | easy | Diffuse source projection value | proved: Main.Cosmo.epsilon_value (0.187945 < ε < 0.187946) |
| C03-149 | B | easy | Cluster residual cap | proved: Main.Galactic.bath_cap, cap_residual, linear_lift |
| C03-150 | E | n | Three-component lensing map model | premise (E) |
| C03-151 | C | hard | Finite-network quasi-local algebra norm | premise (C) |
| C03-152 | A | medium | No-signaling of finite instruments | proved: Main.Cosmo.no_signaling |
| C03-153 | B | easy | History capacity numbers | corrected: AppP.Num.history_vs_desitter (ratio 3.0·10¹²⁰, not 10¹²¹) |
| C03-154 | B | easy | Late-time re-entry bound | proved: AppP.occupation_conserved, AppP.false_record_min, AppP.Num.thermal_thresholds |
| C03-155 | B | medium | Charged-lepton ratios | proved: Spine.muRatio_bracket, Spine.tauRatio_bracket, AppCDE.residuals |
| C03-156 | C | hard | Primitive color transfer t_8 = 13/14 | premise (C) |
| C03-157 | C | medium | Diamond color regulator | premise (C): the inversion completion derives the adjacency and loops; product time, transfer law, physical metric and host selection retain their stated assumptions (H.9a, I.2, I.5) |
| C03-158 | E | n | Lean validation count | premise (E) |
| C03-159 | D | n | Wide-binary and Solar predictions | data (D) |
| C03-160 | D | n | Tidal-dwarf boost | data (D) |
| C03-161 | D | n | Milky Way local excess density and DiskMass predictions | data (D) |
| C03-162 | B | easy | Hubble ratio at z = 2.3 | proved: Main.Cosmo.hubble_ratio |
| C03-163 | B | medium | RAR boost at z = 0 and z = 2.3 | not formalized (numerics) (second pass, time-boxed: stated-input cosmology numerics) |
| C03-164 | D | n | Hubble-tension reference values | data (D) |
| C03-165 | B | medium | MUSE redshift projection | not formalized (least-squares numerics) (second pass, time-boxed: least-squares fit over 112 cosmology points with square roots not encoded) |
| C03-166 | D | n | Release integral and fit parameters | data (D) |
| C03-167 | C | easy | Dark-energy falsifier sign rule | premise (C) |
| C03-168 | A | easy | De Sitter horizon entropy normalization | proved: Main.Cosmo.horizon_normalization |
| C03-169 | A | easy | Bulk route reproduces Poisson equation | proved: Main.Cosmo.bulk_poisson |
| C03-170 | E | hard | Horizon modular Einstein equation (cited) | premise (E) |
| C03-171 | C | hard | Gaussian functional bridge to Bianconi | premise (C) |
| C03-172 | A | easy | Cosmological entropy scaling | proved: Main.Cosmo.cosmological_entropy |
| C03-173 | D | n | Conclusion restatements | data (D) |
| C03-174 | C | medium | Projective color group | premise (C) |
| C03-175 | B | easy | Muon forward test: present offset and 5.35σ at tenfold precision | Proved: Extensions20261115.ScaleChainTests.muon_forward; present offset AppCDE.Conditional.muon_sigma. The experimental targets are cited inputs. |
| C03-176 | D | n | Forecast probabilities of the muon and tau tests under the Gaussian model | Numerical (normal distribution function); recomputed in 02 Research/Claude integration 2026-11-15; not formalized in Lean. |
| C04-01 | A | easy | ADM coefficient from Einstein-Hilbert coefficient | proved: AppB.adm_coefficient |
| C04-02 | A | easy | Canonical cell site density and four-volume | proved: AppB.cell_density |
| C04-03 | C | medium | gamma_Q and kappa/gamma exactness in the canonical discretization | premise (C): canonical discretization choice |
| C04-04 | A | easy | G_* closed form | proved: AppB.Gstar_closed_form, AppB.Lstar_pos |
| C04-05 | A | easy | Occupancy fraction identity and range | proved: AppB.occupancy |
| C04-06 | A | easy | Rescaling invariance | proved: AppB.rescaling_invariance |
| C04-07 | C | easy | Trace source reduces to mass density | proved: AppB.trace_source (algebra; physical reduction is premise) |
| C04-08 | B | easy | Raw sharing entropy value | proved: AppB.log_1680 |
| C04-09 | C | easy | Weak-field bridge and Newton closure | premise (C): weak-field bridge |
| C04-10 | A | easy | Orientation-doubled injective count | proved (existing): EFT.UV.boundaryStates_card, AppB.branch_counts |
| C04-11 | C | easy | j0 = 3/2 selection (B.1 statement) | premise (C): j0 selection statement (arithmetic in C04-67) |
| C04-12 | A | easy | Classical closure vector norm | proved: AppB.closure_norm |
| C04-13 | A | hard | K^2 as expectation of squared closure operator | partial: AppB.closure_expectation (abstract); full operator form deferred |
| C04-14 | A | easy | Mean nonclosure plus variance decomposition | proved (existing): EFT.UV.closure_decomposition |
| C04-15 | A | easy | Log-partition derivative | proved (existing): ClosureRoot.evidence_hasDerivAt; AppB.evidence_slope |
| C04-16 | A | easy | Stationarity equals closure relation | proved (existing): ClosureRoot.stationary_iff; AppB.Legacy.stationary_iff |
| C04-17 | A | medium | Second derivative of F | proved: AppB.evidence_second |
| C04-18 | A | easy | Spectrum bounds of K^2 on B | proved (existing): EFT.UV.spectrum_min/max, ClosureRoot.meanK2_bounds |
| C04-19 | A | easy | Stationary points confined to I | proved (existing): ClosureRoot.stationary_in_window; AppB.Legacy.stationary_le_cutoff' |
| C04-20 | A | medium | Popoviciu variance bound | proved: AppB.varK2_le |
| C04-21 | A | easy | Strict concavity on I | proved: AppB.concave_on_window |
| C04-22 | A | medium | Unique global maximum of F | proved (existing): ClosureRoot.evidence_unique_max; AppB.Legacy.uniqueEtaStar |
| C04-23 | B | medium | Numerical value of eta_* | proved (existing): ClosureRoot.stationary_bracket; AppB.Legacy.etaStarSpec |
| C04-24 | B | medium | Curvature at eta_* | proved: AppB.curvature_at_root, AppB.aUV_at_root |
| C04-25 | A | easy | K^2 spectrum with multiplicities | proved (existing): EFT.UV.mult_122..mult_170 (now kernel decide); EFT.UV.sum_by_level |
| C04-26 | A | easy | Finite-spectrum forms of Z and <K^2> | proved (existing): ClosureRoot.partition_eq, meanK2_eq; AppB.Legacy.Z_eq, meanK2_eq |
| C04-27 | A | easy | Derivative of the Gibbs mean | proved: AppB.mean_hasDerivAt |
| C04-28 | A | easy | Monotonicity of eta M on the window | proved (existing): ClosureRoot.N_strictMonoOn; AppB.Legacy.closureProduct_strictMonoOn' |
| C04-29 | B | medium | Effective sharing entropy value | proved (existing): ClosureRoot.gshare_bracket; AppB.Legacy.numericalSpine |
| C04-30 | B | medium | Closed-branch moments | proved: AppB.var_at_root, AppB.mean_at_root |
| C04-31 | A | easy | Closure-saturation product | proved (existing): EFT.UV.EtaStarSpec.closure_product |
| C04-32 | A | easy | Rooted reduction counts | proved: AppB.rooted_classes, AppB.rooted_microstates |
| C04-33 | B | hard | Induced-fraction benchmarks | simulation output (not a theorem; reclassified in the second pass): inputs (Y_r, toy/loc models, U(0)) not specified in text |
| C04-34 | A | medium | Fused-label information cap | proved: Sweep.Info.fused_label_cap, Sweep.Info.seven_label_cap (full-support marginals) |
| C04-35 | B | easy | Horizon target sigma_* | proved: AppB.sigma_star |
| C04-36 | A | hard | Clebsch-Gordan decomposition of the face space | partial: instances j₀ = 3/2 (Sweep.SpinPair.projector_split, AppP.Spin.multiplicities) and 1 (AppQ.W.spin1_pair); general Clebsch–Gordan not formalized |
| C04-37 | A | hard | Schur block decomposition of covariant Hessian | proved (j₀ = 3/2): Pass2.Pair.pair_commutant, covariant_hessian (H(p) = Σ_J (Z_J p² + r_J) P_J on V_{3/2} ⊗ V_{3/2}); general j₀ not formalized |
| C04-38 | A | easy | Pure-saddle stability criterion | proved: AppB.block_mass |
| C04-39 | A | easy | Dual generators obey su(2) | proved: Sweep.SpinPair.dual_commutator (su(2) relations for −(J^a)ᵀ), Sweep.SpinPair.dual_equivalent (spin-3/2 equivalence) |
| C04-40 | A | hard | Highest-weight and coherent-state fusion identity | partial: Sweep.SpinPair.top_state (j = 3/2: the top product state lies in V₃); coherent-state covariance not formalized |
| C04-41 | A | hard | Sharp matching Gram operator is the maximal projector | partial: at j₀ = 3/2, P₃ has rank 7 in the 16-dim space (Sweep.SpinPair.projector_split); the coherent-state integral is not formalized |
| C04-42 | A | easy | Contraction alternative count | proved: AppB.branch_counts, AppB.tuples_count_matches |
| C04-43 | A | medium | Finite-width mismatch spectrum | proved: AppB.Qf, Qf_eq, Qf_nonneg, Qf_zero_iff |
| C04-44 | A | medium | Transfer semigroup and sharp limit | proved (j₀ = 3/2): Sweep.SpinPair.transfer_formula, Sweep.SpinPair.transfer_semigroup, Sweep.SpinPair.transfer_limit |
| C04-45 | A | easy | Explicit j0 = 3/2 spectra | proved: AppB.Qf_three_halves |
| C04-46 | A | easy | Minimal-action homogeneous minimum | proved: AppB.homogeneous_minimum |
| C04-47 | A | easy | Orthogonal-block masses | proved: AppB.block_mass |
| C04-48 | A | easy | Mixed-J exclusion at fixed density | proved: AppB.mixed_exclusion, mixed_exclusion_pos |
| C04-49 | A | hard | Maximal-fusion blocking map unique | partial: AppQ.W.top_weight (weight 3N occurs once); uniqueness of equivariant coisometries needs Schur theory (not formalized) |
| C04-50 | A | hard | Coherent states under F_N | not formalized (SU(2) coherent states) (second pass, time-boxed: as C03-26) |
| C04-51 | A | hard | Equivariant lock propagates under maximal blocking | not formalized (second pass, time-boxed): needs the isotypic decomposition of V₃^{⊗N} and uniqueness of its top component for general N; the V_{3N} step is the ladder Schur lemma Pass2.Schur.schur_ladder |
| C04-52 | A | medium | All-pairs diagnostic Hamiltonian identity | proved: AppB.all_pairs |
| C04-53 | A | medium | Kernel and gap of H_N | partial: Sweep.Alg.heisenberg_gap (E_{3N} = 0, Δ_N = 3κN); top weight 3N has multiplicity one (AppQ.W.top_weight); ker H_N = V_{3N} needs sl₂ theory (not formalized) |
| C04-54 | A | medium | Coherent-data mismatch expectation | partial: Sweep.Alg.mismatch_asymptotic (j²(1 − cos θ) = j²θ²/2 + O(θ⁴)); the coherent-state expectation is not formalized |
| C04-55 | E | n | Angular width scaling | interpretive (E) |
| C04-56 | A | easy | Heisenberg form and primitive-pair costs | proved: AppB.Qf_heisenberg |
| C04-57 | A | easy | Spin-3 bond spectrum table | proved: AppB.bond_table |
| C04-58 | A | hard | Kernel of bond sum on connected graph | not formalized (graph kernel) (second pass, time-boxed: kernel of the Heisenberg-type bond sum on general graphs not formalized) |
| C04-59 | C | hard | Cited Heisenberg-ferromagnet theorems | premise (C): cited theorems |
| C04-60 | A | easy | Area renormalization factor | proved: AppB.ZA_one, ZA_tendsto_one; Spine.area_blocking |
| C04-61 | A | easy | Refinement witness scalings | proved: AppB.refinement_exponents |
| C04-62 | C | hard | Witness lies in cited semiclassical-continuum window | premise (C) |
| C04-63 | C | - | Hessian falsifier target ratios | premise (C) |
| C04-64 | A | easy | Isolated-face finite-s independence | proved: AppB.isolated_face |
| C04-65 | A | hard | Marked-space and complement decompositions | partial: instances s = 1 (AppQ.W.spin1_pair), j = 3/2 (Sweep.SpinPair.projector_split); label and dimension form Sweep.Alg.label_match, Sweep.Alg.label_dims |
| C04-66 | A | easy | Unique complement match theorem | proved (label form): Sweep.Alg.label_match, Sweep.Alg.label_dims |
| C04-67 | A | easy | Dimension form of the match | proved: AppB.dimension_match |
| C04-68 | C | - | s = 1 gives j0 = 3/2 and nine-dimensional complement | premise (C): s = 1 choice; arithmetic in C04-67 |
| C04-69 | A | easy | Complement isometry L | proved: AppB.complement_isometry |
| C04-70 | A | easy | Sharp pair map is an isometry | proved: AppB.sharp_pair_isometry |
| C04-71 | A | easy | General retained-output constraint | proved: AppB.retained_output |
| C04-72 | A | hard | Block-phase freedom of equivariant complement isometries | proved: Pass2.Schur.block_phases, block_commutant (in the ladder bases of the three blocks) |
| C04-73 | A | easy | Dilation weights and sharp limit | proved: Sweep.SpinPair.fixed_on_V3 ((I − T_s) on V_J is 1 − e^{−c_J s}), Sweep.SpinPair.dilation_weights |
| C04-74 | A | hard | Vector representation is spin one | proved: Sweep.Dirac.vector_spin_one |
| C04-75 | C | - | Conditional integer chain | premise (C) |
| C04-76 | C | - | Injectivity lemma and count | premise (C) |
| C04-77 | A | medium | Maximum entropy of uniform measure | proved: AppB.max_entropy |
| C04-78 | A | easy | B.5.1 branch state counts | proved: AppB.branch_counts |
| C04-79 | B | medium | B.5.1 effective entropies | partial: AppB.j32_constant, j32_eta, j32_entropy, log_1680; j=2,5,11,16 numerics deferred |
| C04-80 | B | easy | B.5.1 n*g column | partial: depends on C04-79 rows; 7-row from ClosureRoot.gshare_bracket |
| C04-81 | D | n | B.5.1 G_*/G column and span | data (D) |
| C04-82 | A | easy | B.5.2 counting-convention state counts | proved: AppB.counting_conventions |
| C04-83 | B | medium | B.5.2 effective entropies | proved: AppB.mean_rescale_invariant, entropy_rescale |
| C04-84 | D | n | B.5.2 G_*/G column | data (D) |
| C04-85 | D | n | B.5.2 muon ratio column | data (D) |
| C04-86 | B | medium | Prior-tilt sensitivities of g and G_* | not formalized (tilt numerics) (second pass, time-boxed: tilt numerics not certified) |
| C04-87 | B | medium | Prior-tilt sensitivity of muon ratio | not formalized (tilt numerics) (second pass, time-boxed: tilt numerics not certified) |
| C04-88 | D | n | Newton interval along the tilt | data (D) |
| C04-89 | D | n | Muon sensitivity scale | data (D) |
| C04-90 | A | medium | Parity-odd tilts have zero linear response | proved: AppB.parity_odd_zero |
| C04-91 | C | medium | Provenance chain has no continuous parameter | premise (C): provenance statement |
| C05-01 | A | easy | Tetrahedral face-normal frame identity | proved: AppCDE.frame_identity |
| C05-02 | A | easy | Transverse fraction 2/3 | proved: AppCDE.transverse_fraction |
| C05-03 | B | easy | Bare edge stiffness value | proved: AppCDE.Jbare_value |
| C05-04 | B | easy | Tree coupling on rooted z=4 graph | proved: AppCDE.Jtree_value (J/(z−1) is a definition) |
| C05-05 | B | easy | Horizon-capacity target sigma_* | proved (existing): AppB.sigma_star |
| C05-06 | B | easy | Shell values and shell increment | data (D): shell values external; arithmetic trivial |
| C05-07 | A | easy | Return operator trace Sigma_ret = 65/9 | proved: AppCDE.Sigma_ret, Psing_idem, Psing_trace |
| C05-08 | C | easy | Dyson-dressed coupling and loop factor | proved: AppCDE.loop_values (Dyson form is the premise) |
| C05-09 | E | n | Shell-target crossing near J_bare,cross ~ 0.019 | interpretive (E) |
| C05-10 | A | easy | Discrete variation: J L_diamond Q = s | proved: AppCDE.Lattice.gradient, stationary_iff, lap_regular |
| C05-11 | A | hard | Point-source response Q(0) = s G_tet(0)/J | not formalized (ℓ² inverse on the diamond lattice) |
| C05-12 | C | medium | Continuum stiffness gamma_Q from lattice form | proved: AppCDE.gammaQ_from_lattice (gradient expansion and ΔV₄ are premises) |
| C05-13 | A | easy | Entropy-field stiffness gamma | proved: AppCDE.gamma_from_gammaQ |
| C05-14 | B | easy | gamma in units of c^4/G_* | proved: AppCDE.hbar_c_over_L2, gamma_coefficient |
| C05-15 | A | easy | Isotropic defect partition ratio 6/7 and Delta S_def = ln(7/6) | proved: AppCDE.isotropic_defect |
| C05-16 | B | medium | Quenched vs annealed defect cost | proved: AppCDE.Defect.defect_costs, quenched_ge_annealed |
| C05-17 | A | easy | Exclusion sufficiency lemma (KL) | proved: AppCDE.exclusion_sufficiency |
| C05-18 | A | easy | Additivity of source for independent exclusions | proved: AppCDE.independent_costs_add |
| C05-19 | A | easy | Dihedral angle does not divide 360 degrees | proved: AppCDE.dihedral_not_divisor |
| C05-20 | A | hard | Diamond on-site Green function as Brillouin-zone integral | proved: DiamondGreen.greenDiamond_eq_integral (manuscript integral = walk series), DiamondGreen.integral_normSq_pow |
| C05-21 | A | hard | Joyce closed form for G_tet(0) | proved given cited input DiamondGreen.WatsonFCC (Watson 1939 fcc integral in AGM form): exact reduction DiamondGreen.dWalks_even, DiamondGreen.greenDiamond_eq (G_tet(0) = P_fcc/3), DiamondGreen.returnFCC_eq_integral, DiamondGreen.Gtet0_eq; the Γ form is not stated in Lean |
| C05-22 | B | medium | Numerical value of G_tet(0) | proved given cited input DiamondGreen.WatsonFCC (Watson 1939 fcc integral in AGM form): DiamondGreen.Gtet0_bounds (0.44822039438838 < G_tet(0) < 0.44822039438839); finiteness unconditional DiamondGreen.greenDiamond_lt_top |
| C05-23 | A | easy | Diamond bond frame identity | proved: AppCDE.frame_identity, d_dot, frame_sum_zero |
| C05-24 | A | easy | Local Green tensor and transverse projection 2/3 | proved: AppCDE.green_transverse |
| C05-25 | B | medium | Dimensionless source amplitude | proved given cited input DiamondGreen.WatsonFCC (Watson 1939 fcc integral in AGM form): AppCDE.source_amplitude (algebra), DiamondGreen.source_amplitude_bounds (0.1094722281, 0.1094722285) |
| C05-26 | C | medium | Continuum source equation | premise (C) |
| C05-27 | C | easy | Source-to-stiffness ratio (boxed) | proved: AppCDE.kappa_over_gamma |
| C05-28 | A | easy | Newton constant from bridge with one-bit dictionary | proved: AppCDE.newton_from_bridge |
| C05-29 | B | medium | S_0 value and G/G_* = S_0/S_inf | proved given cited input DiamondGreen.WatsonFCC (Watson 1939 fcc integral in AGM form): AppCDE.G_over_Gstar (algebra), DiamondGreen.SInfCell_bounds (S₀ ∈ (0.0461482515, 0.0461482516)) |
| C05-30 | A | easy | Entropy-unit rescaling invariance | proved: AppCDE.entropy_unit; EFT.Edge.entropy_unit_ratio_invariant |
| C05-31 | B | medium | Local inverse susceptibility a_UV | proved (existing): AppB.aUV_at_root |
| C05-32 | C | easy | MOND-scale formula a_0 | proved (existing): EFT.Transverse.a0_closed; Spine.epsilon_bracket |
| C05-33 | A | easy | G_* closed form (Appendix C restatement) | proved (existing): AppB.Gstar_closed_form; EFT.Scale.Gstar_closed_form |
| C05-34 | A | medium | Volume of a 4D causal diamond | proved: AppCDE.CausalDiamond.diamond_volume, diamond_volume_cT |
| C05-35 | C | easy | Event four-volume from chain identification | proved: AppCDE.event_volume |
| C05-36 | A | medium | Fixed-total-count fluctuation moments | proved: AppCDE.Sprinkling.count_moments, second_moment |
| C05-37 | A | easy | Regular-tetrahedron area-volume conversion | proved: AppCDE.regular_tetrahedron, tet_det, areg_volume |
| C05-38 | C | easy | G_0/G_* formula from Q.11 rule | proved: AppCDE.Calibration.G0_formula, G0_eq_K, K_bounds |
| C05-39 | B | easy | Calibration numerics at m_4 = 2.35 | proved: AppCDE.Calibration.calibration_235 |
| C05-40 | B | easy | Calibration root and sensitivity range | proved: AppCDE.Calibration.calibration_root, G0_strictMono |
| C05-41 | B | medium | Pair-volume spectrum | simulation output (not a theorem; reclassified in the second pass): numerical spectrum of the H.12 volume operator |
| C05-42 | A | medium | Maximum-entropy volume state | partial: AppCDE.Tilted.M_strictMono, unique_tilt; λ value needs H.12 spectrum |
| C05-43 | B | hard | Minimum RMS face-cosine deviation at j=3 | simulation output (not a theorem; reclassified in the second pass): numerical minimization over H.12 shapes |
| C05-44 | C | easy | Scalar normalization at event-calibrated volume | partial: AppCDE.Calibration.displacement_ratio (scaling premise) |
| C05-45 | C | easy | Einstein-continuation scalar coefficients | proved: AppCDE.Calibration.einstein_coefficients |
| C05-46 | A | easy | Bridge field redefinition (uniqueness) | proved: AppCDE.bridge_unique |
| C05-47 | A | easy | Bounded lapse versus exponential lapse | proved: AppCDE.bounded_lapse |
| C05-48 | A | hard | Point-source solution of static Poisson | partial: AppCDE.point_source (radial/Gauss form); distributional identity deferred |
| C05-49 | A | easy | Newtonian acceleration from bridge | proved: AppCDE.newton_acceleration |
| C05-50 | C | hard | Phi = Psi in longitudinal branch | premise (C) + Liouville (deferred) |
| C05-51 | A | easy | Effective halo density | proved: AppCDE.halo_density, halo_integrand |
| C05-52 | A | easy | Mass-entropy running and electron anchor | proved: AppCDE.mass_entropy_anchor |
| C05-53 | A | easy | Determinant / Shannon identity and multiplicativity | proved: AppCDE.fuglede_kadison, product_entropy |
| C05-54 | A | hard | Wyner-Ziv / Ornstein-Weiss recurrence theorem | cited theorem (Ornstein–Weiss); not formalized |
| C05-55 | B | medium | Renyi entropies of the one-layer distribution | proved: AppCDE.renyi_order, Hinf_value, H2_value, sum_prob_sq, max_prob |
| C05-56 | C | easy | Electron gap, cadence and L_* | proved: AppCDE.electron_tick |
| C05-57 | A | easy | Exact L_* formula and leading asymptotic | proved: AppCDE.neglog_bounds, neglog_second, anchor_expansion |
| C05-58 | B | easy | Correction magnitudes | proved: AppCDE.prec_half (Z_e from ζ: Ze_bracket) |
| C05-59 | A | easy | Transfer-support step count | proved: AppCDE.support_scale |
| C05-60 | A | medium | Ordering sectors of the single-label move class | proved: AppCDE.MoveGraph.components, pattern_classes |
| C05-61 | A | easy | ln(lambda_e/L_*) decomposition | proved: AppCDE.log_ratio |
| C05-62 | A | easy | G_* closed form (boxed) | proved (existing): AppB.Gstar_closed_form |
| C05-63 | D | easy | L_* numeric and Planck-length comparison | proved: AppCDE.Lstar_value, Lstar_planck (CODATA 2022 inputs) |
| C05-64 | A | easy | 1680-state ensemble and Gibbs weight | proved (existing): EFT.UV.boundaryStates_card |
| C05-65 | D | easy | G_* numeric and CODATA comparison | proved: AppCDE.Gstar_value (−0.0729…−0.0727σ), AppCDE.Conditional.muon_sigma; tau σ data (D) |
| C05-66 | A | easy | Closure-saturation factor by construction | proved: AppCDE.closure_saturation |
| C05-67 | E | n | Discrete sensitivity audit (576 formulas) | interpretive (E) |
| C05-68 | A | easy | Face-label algebra | proved: AppCDE.E_mul, E_sum, E_comm, E_independent |
| C05-69 | A | easy | Refresh kernel stationarity and entropy | proved: AppCDE.refresh_unique, refresh_path_entropy; EFT.Information.refresh_stationary |
| C05-70 | A | medium | One-pass dressing operator is order-independent | proved: AppCDE.History.one_pass_eq_tensor_power, T_comm, order_independent |
| C05-71 | B | medium | Conditioning on a label changes entropy | proved: AppCDE.Conditional.condLaw_entropy_lt, card_label |
| C05-72 | B | easy | Effective dimensions e^{7g} and (2/3)e^{7g} | proved: AppCDE.dim_eff_values, product_entropy |
| C05-73 | A | easy | Support-scale relation (boxed) and expansion | proved: AppCDE.support_scale, anchor_expansion |
| C05-74 | A | easy | Telegrapher plane-wave dispersion | proved: AppCDE.plane_wave_dispersion, time_factor_deriv |
| C05-75 | A | easy | Linear stability of telegrapher vacuum | proved: AppCDE.telegrapher_stable, decay_modulus |
| C05-76 | A | easy | Causal characteristic speed and preferred branch | proved: AppCDE.characteristic_speed; EFT.Transport.CanonicalHubbleTransport.diffusion_closed |
| C05-77 | A | easy | Static limit of sourced telegrapher equation | proved: AppCDE.static_limit |
| C05-78 | A | easy | Characteristic roots and underdamped limit | proved: AppCDE.underdamped_roots, omega_over_ck |
| C05-79 | B | easy | Critical wavelength lambda_c | proved: AppCDE.critical_wavelength, lambda_c_numeric (H₀ = 67.4) |
| C05-80 | E | n | Ponderomotive residual bound | interpretive (E) |
| C05-81 | C | easy | Apparent-horizon capacity and trace suppression | partial: AppCDE.radiation_trace (coupling to T is premise) |
| C05-82 | C | easy | Positive static stiffness | proved: AppCDE.gamma_pos |
| C05-83 | B | easy | Calibration numerics at the computed chain constants (m_4 = 2.3219 and fixed-exponent fits) | Proved: Extensions20261115.ChainConstant.calibration_23219, Extensions20261115.ChainConstant.calibration_fixed_exponent, Extensions20261115.ChainConstant.below_equality. The m_4 values, their errors and the W = 64 window dependence are simulation results, not formalized. |
| C05-84 | A | easy | Cavity ensemble: coexistence at τ_c = 32/27, jump (64/81)N_B, stationary caps for τ ≤ 8√3/9 | Proved on the reduced weight F(τ,x) = τ(1 − √(1−x)) − x²: Extensions20261119.Cavity.F_critical_nonneg, Extensions20261119.Cavity.F_critical_zero, Extensions20261119.Cavity.gas_wins, Extensions20261119.Cavity.cap_wins, Extensions20261119.Cavity.coexistence, Extensions20261119.Cavity.stationary_bound. The reduced weight from the two fillings is an input |
| C05-85 | A | easy | Boundary weight per channel: T_eq = T_H/(1 − γ/ln 2), unbiased only at γ = 0 | Proved: Extensions20261119.Cavity.unbiased_boundary |
| C05-86 | A | easy | Cell density of O.3: mutual-field form, Planck-scale cell grip (4π/g)ħc/L_*, bound by the horizon nats | Proved: Extensions20261119.CellDensity.half_theta_mutual, Extensions20261119.CellDensity.cell_grip, Extensions20261119.CellDensity.horizon_fraction, Extensions20261119.CellDensity.x4_einstein_le, Extensions20261119.CellDensity.eps_le, Extensions20261119.CellDensity.horizon_bound. The equipartition matching of O.3 is the input; the maximum 0.115 is numerical |
| C05-87 | A | easy | One or two tilt polarizations: 1 + n_B, coth(x/2) with scale 4a, coth x; two-polarization tilt spread | Proved: Extensions20261119.Polarizations.one_ladder, Extensions20261119.Polarizations.two_ladders, Extensions20261119.Polarizations.two_ladders_coth, Extensions20261119.Polarizations.zero_m, Extensions20261119.Polarizations.deep_scale, Extensions20261119.CellDensity.tilt_spread. The premise of the contact is now equipartition over the tilt polarizations (C05-88); the SPARC fits are numerical |
| C05-88 | A | easy | Equipartition over the tilt polarizations fixes the field unit and the O.3 matching coefficient: E = Θ(1+qmn)/(2qλ(1+n)) equals mΘ/2 for every n iff λ = 1 and qm = 1; then the response is 1 + n_B | Proved: Extensions20261119.Equipartition.cell_energy, Extensions20261119.Equipartition.equipartition_iff, Extensions20261119.Equipartition.mean_response. The equipartition identification is the input; the measurements λqm = 0.997 ± 0.012 (abundance) and qm = 0.991 ± 0.029 (SPARC) are numerical |
| C05-89 | A | easy | Displaced nats are horizon nats; holographic form of the O.3 matching | Proved: Extensions20261119.Equipartition.displaced_nat_mass, Extensions20261119.Equipartition.holographic_equipartition. Single occupancy of displaced nats (Section 20) and its per-nat unit are a premise and a numerical test |
| C05-90 | A | easy | Response ladders: T_U/T_H = εx² (harmonic requirement Nεx² ≳ 2.5 as summed Unruh grip > 2.5 k_BT_H); bulk-equipartition counts give εC_E ladders per displaced nat | Proved: Extensions20261119.Ladders.unruh_ratio, Extensions20261119.Ladders.ladders_per_nat. The threshold 2.5, the SPARC bound on the locked group, the per-source reading of single occupancy and the identification with bulk equipartition are numerical or premises |
| C05-91 | A | easy | Cell count as a register state count: Iħ⁻²k_BT_H = g/4π² = ε; u_b/(k_BT_U) = n_nat/2; O.3 density = 2[u_b/k_BT_U]εC_E. One-cell means at fixed marginals: E[Σ_i h(x_i)] = N Σ_s p_s h_s for any joint law | Proved: Extensions20261120.CellCount.register_state_count, Extensions20261120.CellCount.field_energy_count, Extensions20261120.CellCount.cell_density_count, Extensions20261120.CellCount.one_cell_mean. The quantum trace form and the vanishing thermal response are stated in N.8 and not formalized; the one-register count (one state) and the 1% threshold near 100 registers are numerical |
| C05-92 | B | n | Stock transport and the lag bound: maximum caliber with slice marginals redraws per slice (H.4), so the measured lag bounds stock transport. With a₀ = εcH(t) followed from a state settled at the z = 2 scale, the contact dynamics at one proposal per orbit keeps the fitted scale at z = 0.97 equal to its fixed-scale value within 1% at 10 to 50 kpc, and 9% and 30% above it at 100 and 200 kpc; the bound a_fit = εcH(t − 0.66 Gyr) is an 11% excess. A step in a₀, read against a paired fixed-scale branch, reaches 1 − 1/e of its response in 0.25, 0.38, 0.49, 0.89, 1.6, 3.1, 4.2 Gyr at 5 to 200 kpc (one proposal) and 0.12 to 2.2 Gyr (three) | numerical, eight seeds (02 Research/UV origin of carrier and thermal matching 2026-11-19, RULE_56 and VERIFICATION_OF_THE_TRANSPORT_NUMBERS_2026-11-21, which replace the values of LAG_BY_RADIUS_2026-11-20); the slice-marginal entropy bound is standard and not formalized |
| C06-01 | C | easy | Capacity fraction lies in [0,1] | proved: AppFG.capacity_fraction; the finite-capacity premise holds for vacuum causal diamonds in the Lorentzian quantization of GR (Chandrasekaran 2026, arXiv:2611.34924), external and not formalized; it remains a premise here |
| C06-02 | C | medium | Continuous multiplicative lapse map is a power law | proved (existing): BlackHole.lapse_is_power, lapse_exponent_pos, f_one |
| C06-03 | A | easy | Weak-field expansion of q^alpha | proved: AppFG.power_weak_field |
| C06-04 | C | easy | Weak-field matching fixes alpha = 1/2, N = sqrt q, N^2 = q | proved (existing): BlackHole.lapse_is_sqrt; AppFG.lapse_square_is_identity, exponent_eq_slope |
| C06-05 | A | hard | Warped-product scalar curvature decomposition | not formalized (warped-product curvature; no Lorentzian geometry in Mathlib) (second pass, time-boxed: warped-product curvature of a 4D Lorentzian metric: no coordinate Lorentzian geometry beyond the conformally flat 3D case (Var.conformal_scalar_curvature)) |
| C06-06 | A | hard | Spherically reduced Einstein-Hilbert action | partial: AppFG.reduced_integrand, reduced_prefactor (integration by parts deferred) |
| C06-07 | A | hard | Boundary extrinsic curvature split and reduced GHY term | not formalized (GHY boundary split) (second pass, time-boxed: GHY boundary split not formalized) |
| C06-08 | A | hard | Reduced vacuum field equations | not formalized (variational calculus on curved 2D metric) (second pass, time-boxed: variational calculus on a curved 2-metric not formalized) |
| C06-09 | A | medium | Misner-Sharp mass is conserved in vacuum | proved: AppFG.misner_sharp_conserved (pointwise tensor form); BlackHole.vacuum_iff_schwarzschild (static radial form) |
| C06-10 | A | easy | Multiplier form gives lambda = 0 | proved: AppFG.multiplier_zero |
| C06-11 | A | hard | Schwarzschild is the unique static spherical vacuum exterior (Birkhoff) | partial: BlackHole.vacuum_iff_schwarzschild, Lorentzian.Static.static_iff, Lorentzian.Static.kottler and Lorentzian.Static.schwarzschild (unique mass and constant lapse offset on a nonempty connected static exterior interval). The curvature ansatz is input. General Birkhoff and the global chart are outside this proof |
| C06-12 | A | easy | q_geo equals N^2 on Schwarzschild exterior; zero at r_h; negative inside | proved (existing): BlackHole.qS_sign, lapse_sq_eq_qgeo; AppFG.qgeo_inverse_metric |
| C06-13 | C | easy | Agreement with weak-field capacity deficit | proved: AppFG.weak_deficit_matches |
| C06-14 | A | easy | Dynamical q_geo in terms of Misner-Sharp mass | proved (existing): EFT.Gravity.qgeo_from_misnerSharp |
| C06-15 | A | medium | Sign of q_geo classifies trapping, independent of null normalization | proved: AppFG.null_decomposition, trapping_sign |
| C06-16 | C | hard | Hawking temperature from surface gravity (general form) | definition (semiclassical premise) |
| C06-17 | C | easy | Schwarzschild surface gravity and T_H | proved (existing): BlackHole.surface_gravity_from_q, hawking_temperature |
| C06-18 | C | easy | Bekenstein-Hawking law with matched length | proved (existing): BlackHole.entropy_eq (L_P = L_* premise) |
| C06-19 | A | hard | Cauchy surface-area formula: mean projected area = A/4 | not formalized: (Cauchy surface-area formula); sphere case BlackHole.quarter_as_projection |
| C06-20 | C | easy | Entropy as mean projected area per L_*^2 | proved: AppFG.projected_area_form; BlackHole.quarter_as_projection |
| C06-21 | C | easy | One capacity cut carries ln 2 | proved: AppFG.cut_entropy |
| C06-22 | C | easy | LQG area spectrum vs coherent linear area; renormalization factor Z_A | proved: AppFG.ZA_props |
| C06-23 | C | easy | Immirzi parameter from area-entropy matching | proved: AppFG.immirzi_from_matching, gammaBI_value (12 digits), log_two_tight |
| C06-24 | A | easy | Area per channel and channel density | proved: AppFG.channel_numbers; Spine.channel_area |
| C06-25 | A | easy | Bare Casimir alternative value of gamma | proved: AppFG.casimir_alternative |
| C06-26 | A | easy | Renormalized Casimir area reproduces entropy for every N | proved (existing): Spine.area_blocking |
| C06-27 | A | easy | Isotropic local response: G_perp = (2/3) G_tet(0) | proved (existing): AppCDE.green_transverse |
| C06-28 | A | easy | Angular response number n_hor | proved (existing): EFT.Gravity.nHor |
| C06-29 | A | easy | Response identity n_hor S_inf^cell = 1/4 | proved (existing): Spine.horizon_quarter; EFT.Gravity.horizon_quarter_identity |
| C06-30 | C | easy | Status box consistency | summary (C06-21…-24 proved) |
| C06-31 | A | medium | Tortoise coordinate near the marginal surface | proved: AppFG.tortoise |
| C06-32 | C | easy | Ingoing condition gives zero reflectivity | definitional (premise C) |
| C06-33 | C | medium | Echo delay scaling | proved: AppFG.echo_delay |
| C06-34 | A | medium | Telegrapher system has finite characteristic speed | proved: AppFG.telegrapher_elimination, local_speed_bound |
| C06-35 | A | hard | Invariance of q_cap = 0 and q_cap = 1 under trial constitutive functions | REFUTED as stated: AppFG.capacity_overshoot, crossing_mechanism (hyperbolic system leaves [0,1]; holds only parabolic/relaxed-flux) |
| C06-36 | A | easy | Level-set normal velocity | proved: AppFG.front_velocity |
| C06-37 | C | medium | PPN parameters of the metric-only parent | proved (existing): BlackHole.ppn_beta, ppn_gamma (other PPN coefficients: deferred) |
| C06-38 | A | easy | Class operators and decoherence functional | proved: AppFG.Histories.dec_hermitian, dec_psd, prob_nonneg |
| C06-39 | A | easy | Additivity of diagonal weights under coarse-graining given decoherence | proved: AppFG.Histories.coarse_grain, coarse_grain_decoherent |
| C06-40 | A | medium | Record probability equals Born trace | proved: AppFG.Histories.record_born, exhaustive |
| C06-41 | A | easy | Conditional Many-Pasts measure is normalized | proved: AppFG.Histories.conditional_normalized |
| C06-42 | A | easy | Softmax form with D(h,P) = -ln p(h) | proved: AppFG.Histories.softmax_form, boltz_eq |
| C06-43 | A | easy | Instrument outcome probabilities are a distribution | proved: AppFG.Histories.instrument_distribution |
| C06-44 | A | medium | Conditional history probability given record | proved: AppFG.Histories.record_conditional |
| C06-45 | C | easy | Born rule from norm dependence plus orthogonal additivity | proved: AppFG.Born.born |
| C06-46 | A | medium | No-signaling of local marginals | proved: AppFG.Histories.no_signaling |
| C06-47 | A | easy | Record coarse-graining is linear push-forward | proved: AppFG.Histories.record_pushforward |
| C06-48 | E | n | Markov macrohistory weight (coarse Markov form) | interpretive (E) |
| C06-49 | C | hard | Relative-entropy contraction for primitive channel (cross-reference to P.8) | withdrawn (domain, 31 Oct): the persistent sector's reduced channel is unitary by the H.11 renewal identity, so primitivity on the present register is replaced by the one-tick renewal H-theorem (C14-69) and case-by-case irreducibility of record-writing couplings (P.8) |
| C06-50 | C | medium | False-record bounds (cross-references to P.4, P.10) | premise (C), cross-ref P.4/P.10 (chunk 11) |
| C06-51 | A | easy | Product kernel is detailed-balanced | proved: AppFG.Info.product_kernel_detailed_balance |
| C06-52 | A | medium | Conditional entropy bound for stationary dressing kernel | proved: AppFG.Info.dressing_bound, subadditive, subadditive_eq_iff |
| C06-53 | A | hard | Entropy rate of stationary process bounded by marginal entropy | partial: AppFG.Info.conditional_le, rate_le (equality-iff-iid part deferred) |
| C06-54 | C | easy | Isotropy benchmark ln(7/6) (cross-reference to P.3) | proved (existing): AppCDE.Defect.log_seven_sixths (identity in P.3) |
| C07-01 | A | easy | Madelung (hydrodynamic) identity | proved: AppH1.madelung, AppH1.madelung_deriv |
| C07-02 | C | easy | Positive scalar stiffness from logarithmic entropy | proved: AppH1.log_entropy_stiffness (premise C: log entropy form, taken as hypothesis) |
| C07-03 | C | easy | Support relation and mass for k occupied channels | proved: AppH1.support_mass |
| C07-04 | B | easy | Ratio of consecutive minimal masses | proved: AppH1.consecutive_ratio |
| C07-05 | A | easy | Unique lightest branch k=7, Δ_7=0 | proved: AppH1.lightest_branch |
| C07-06 | A | easy | Occupation ordering under finite marked correction | proved: AppH1.occupation_ordering |
| C07-07 | A | easy | Superlinearity of f(x) = −ln(1−x) | proved: AppH1.superlinear |
| C07-08 | B | easy | Weakest ordering bound e^g/Z_e | proved: AppH1.ordering_bound |
| C07-09 | A | easy | Pair form of the closure invariant | proved: AppH1.pair_form |
| C07-10 | B | medium | Slot mutual information on the closed ensemble | numeric (recomputed 0.154514 nats, ratio 0.07941, matches); certified enclosure deferred to chunk 14 numerics |
| C07-11 | A | easy | Trace factorization and additivity of D | proved: AppH1.trace_kron_factor, AppH1.neg_log_prod |
| C07-12 | A | easy | Entropy of product of seven equal marginals | proved (existing): AppCDE.product_entropy |
| C07-13 | A | medium | Subadditivity ceiling and total-correlation deficit | proved: AppH1.fixed_marginal_kl, AppH1.gibbs (fixed-marginal form: Σ H(marg) − H(P) = D(P‖p^⊗n) ≥ 0, = 0 iff product); two-factor general case AppFG.Info.subadditive, subadditive_eq_iff |
| C07-14 | A | hard | Entropy-rate ceiling and i.i.d. equality case (H.4 form) | not formalized: infinite stationary-process entropy rate (limit existence) not formalized; finite-block content covered by C07-13 |
| C07-15 | A | easy | Memory family shares the stationary law | proved: AppH1.memory_family |
| C07-16 | B | medium | Conditional entropy table for K_a | numeric (recomputed, five values match to stated digits); certified enclosure deferred to chunk 14 numerics |
| C07-17 | A | medium | Markov ceiling and uniqueness of the replacement kernel | proved (existing): AppFG.Info.dressing_bound, product_kernel_detailed_balance |
| C07-18 | A | easy | Locality fracture: 48 × 35 | proved (existing): AppCDE.MoveGraph.components |
| C07-19 | C | easy | Temporal mutual information raises mass | proved: AppH1.deficit_min |
| C07-20 | B | hard | Historical mixing benchmark; explicit reset-generator replacement | B: former occupied-label-swap MI values withdrawn; H.4 now specifies Q_bb'=p_*(b')-delta_bb' and its analytic semigroup; no new Lean proof credit |
| C07-21 | C | easy | Correlation deficit and mass (H.5) | proved: AppH1.deficit_min, AppH1.support_mass (premise C: support-to-length relation) |
| C07-22 | C | easy | Motif sum independent of readout law | premise C (motif operator independent of P); remainder trivial: Z_e defined from ζ_* only (AppCDE.Ze) |
| C07-23 | A | medium | Fixed-marginal KL identity (seven layers) | proved: AppH1.fixed_marginal_kl |
| C07-24 | A | easy | Energy ratio bound for correlated clouds | proved: AppH1.correlated_energy |
| C07-25 | B | easy | Z_μ-only model's unexcluded window | proved: AppH1.zmu_window |
| C07-26 | C | medium | Determinant of seven-fold tensor power | premise C (per-cloud determinant e^{-g}); exp-additivity of tensor power: AppH1.neg_log_prod |
| C07-27 | A | easy | Grassmann determinant of the one-bit survival | convention-level identity (∫dc̄dc e^{-a c̄ c} = a with a = 1−r); no Grassmann algebra formalized |
| C07-28 | C | easy | Electron calibration fixes τ_*^{(0)}, L_*^{(0)} | proved: AppH1.electron_calibration; numeric: AppCDE.L0_value |
| C07-29 | A | easy | Small-r expansion of L_*^{(0)} | proved: AppH1.log_small_r |
| C07-30 | B | easy | Size of the logarithmic correction | proved (existing): AppCDE.prec_half |
| C07-31 | A | easy | Baseline induced Newton scale | proved: AppH1.baseline_newton; limit form AppCDE.log_sq_ratio |
| C07-32 | A | easy | Scaling by Z_e | proved: AppH1.Ze_scaling; numerics AppCDE.Lstar_value, Gstar_value |
| C07-33 | B | medium | Closure-temperature reading | numeric B (recomputed T_*=33.481944, <K²>=50.222915, match); definitional identity η<K²>=3/2 is ClosureStationary |
| C07-34 | A | easy | Detailed-balance symmetrization of the replacement kernel | proved: AppH1.symmetrized_kernel |
| C07-35 | A | easy | Condensate stationary point | proved: AppH1.condensate_min |
| C07-36 | A | medium | Quadratic fluctuation spectrum | not formalized: Hessian of the 1680-component effective potential (mass² values) not formalized (second pass, time-boxed: Hessian of the effective action at σ₀ not formalized) |
| C07-37 | A | easy | Linear source overlap with density mode | proved: AppH1.density_overlap |
| C07-38 | A | easy | Madelung density–phase mixing term | proved: AppH1.madelung_cross |
| C07-39 | A | easy | Lindblad relaxation of the replacement channel | proved: AppH1.lindblad_relaxation |
| C07-40 | A | easy | Rank-one inter-channel coupling | proved: AppH1.rank_one_coupling |
| C07-41 | A | easy | Renewal transfer block form (H.7 statement) | proved: AppH1.renewal_triangular, AppH1.renewal_eigen (same as C07-127) |
| C07-42 | A | medium | Finite-record KL identity | proved: AppH1.fixed_marginal_kl |
| C07-43 | A | hard | Entropy rate (H.8 form) and i.i.d. maximizer | partial: finite factorization from D = 0 via AppH1.gibbs/fixed_marginal_kl; infinite entropy-rate limit deferred |
| C07-44 | A | easy | Time-reversal symmetry of renewal | proved: AppH1.time_reversal |
| C07-45 | A | medium | Quantum replacement theorem | proved (existing): AppFG.Histories.replacement_unique |
| C07-46 | A | medium | Reversible export (Stinespring register permutation) | proved: Sweep.Alg.regPerm_inState, Sweep.Alg.reversible_export |
| C07-47 | A | easy | Ensemble count | proved (existing): EFT.UV.boundaryStates_card |
| C07-48 | A | easy | Pairwise comparator depth | proved: AppH1.comparator_depth |
| C07-49 | A | hard | Maximal fusion of two spin-3/2 slots | proved (ladder-basis model): Sweep.SpinPair.projector_split; AppP.Spin.multiplicities, AppP.Spin.total_spin (Casimir eigenvalues J(J+1), multiplicities 7, 5, 3, 1) |
| C07-50 | A | hard | Two vector strands | proved (ladder-basis model): AppQ.W.spin1_pair (multiplicities 1, 3, 5) |
| C07-51 | A | hard | Unique isometric intertwiner Q → H_mark | proved: Pass2.Intertwiner.intertwiner (explicit equivariant 𝓘 : H_mark → Q with 𝓛𝓘 = I₉, 𝓘𝓛 = P_Q), intertwiner_unique (every equivariant J : H_mark → Q is 𝓘(aΠ₂ + bΠ₁ + cΠ₀)), mark_commutant |
| C07-52 | A | medium | Matching complement and strand product | partial: instances s = 1 (AppQ.W.spin1_pair), j = 3/2 (Sweep.SpinPair.projector_split); label form Sweep.Alg.label_match |
| C07-53 | A | easy | Closure vector norm and regularity | proved (existing): AppB.closure_norm |
| C07-54 | A | medium | Gaussian (Hubbard–Stratonovich) representation | proved: Sweep.Ana.gaussian_representation_3d, Sweep.Ana.amplitude_sq |
| C07-55 | A | medium | Hermite product basis orthonormality and Gram matrix | proved: Sweep.Gauss.hermite_gram (Gram matrix I₉), Sweep.Gauss.cov3, Sweep.Gauss.so3_split (trace, antisymmetric and symmetric traceless parts, SO(3)-equivariant) |
| C07-56 | A | easy | Pair contraction norm u | proved: AppH1.pair_contraction |
| C07-57 | A | medium | Halmos unitary dilation and no-event amplitude | proved: AppH1.halmos_sqrt |
| C07-58 | A | easy | Pfaffian edge factor | proved: AppH1.pfaffian_edge |
| C07-59 | B | easy | Marked fugacity ζ_* | proved (existing): AppCDE.zeta_rat |
| C07-60 | A | medium | Johnson-graph edge spectra | proved: AppH1.johnson_polynomials, AppH1.johnson_multiplicities, AppH1.A1_sq, AppH1.A0_sq |
| C07-61 | A | easy | Conditioned edge kernel | proved: AppH1.pfaffian_edge (block-diagonal form is the definition) |
| C07-62 | A | medium | S_7 average of edge permutation matrices | proved: Sweep.Count.fibre_card (240 = 5040/21 permutations per entry), Sweep.Count.average |
| C07-63 | A | easy | Routing traces and state counts | proved (existing): GH CorrectedH9 counts; proved: AppH1.motif_table |
| C07-64 | A | easy | Electron motif table | proved: AppH1.motif_table |
| C07-65 | D | medium | Alternative routing controls vs CODATA G | proved: AppH1.routing_controls |
| C07-66 | A | medium | Continuous scalar semigroup | proved: AppH1.scalar_semigroup |
| C07-67 | C | easy | Additive-generator charged transfer and energy | proved: AppH1.charged_transfer |
| C07-68 | A | easy | Recurrence-completion kernel: Schur complement | proved: AppH1.recurrence_det |
| C07-69 | A | medium | Spectrum of the recurrence kernel | proved: AppH1.recurrence_spectrum, AppH1.recurrence_eigen, AppH1.recurrence_eigen_t |
| C07-70 | C | easy | Recurrence-completion energy and length | proved: AppH1.recurrence_energy |
| C07-71 | A | easy | Difference between recurrence and additive prescriptions | proved (existing): AppCDE.event_energy_difference, event_additive_gap |
| C07-72 | A | easy | Correlated cloud bound for recurrence completion | proved: AppH1.correlated_energy, AppH1.joint_ge_marginal |
| C07-73 | B | easy | Independent-factor completion difference | numeric B (sign checked: 'in magnitude'); not certified |
| C07-74 | B | medium | Physical scale and lepton mass ratios (values) | proved: AppH1.tau_mass; AppCDE.Gstar_value |
| C07-75 | D | easy | Residuals against CODATA/PDG | proved: AppH1.tau_mass; AppCDE.Conditional.muon_sigma |
| C07-76 | A | easy | Relational frame gauge covariance | proved: AppH1.relFrame_inv, AppH1.relFrame_gauge, AppH1.relFrame_loop, AppH1.relFrame_loop_conj |
| C07-77 | A | hard | Four-valent spin-3 intertwiner space | partial: weight count AppQ.W.intertwiner_counts (c₀ − c₁ = 7); the sl₂ identity dim Inv = c₀ − c₁ is not formalized |
| C07-78 | A | hard | Minkowski reconstruction of a tetrahedron | not formalized: Minkowski reconstruction (convex geometry) |
| C07-79 | A | easy | Mismatch operator kernel | proved (ladder-basis model): Sweep.SpinPair.Qf_psd, Sweep.SpinPair.selfadjoint, Sweep.SpinPair.kernel_V3, Sweep.SpinPair.fixed_on_V3 |
| C07-80 | A | hard | Unique maximal fusion map | partial: AppQ.W.top_weight (weight 3N occurs once); uniqueness of equivariant coisometries needs Schur theory (not formalized) |
| C07-81 | A | hard | Coherent-state fusion identities | not formalized: SU(2) rep theory (second pass, time-boxed: as C03-26) |
| C07-82 | A | easy | Berry form reparametrization | proved: AppH1.berry_reparam |
| C07-83 | A | easy | Z_3 twist quotient | proved: AppH1.twist_bijection |
| C07-84 | A | hard | Overcomplete coherent family resolves the ray | not formalized: SU(2) coherent-state integrals |
| C07-85 | A | easy | Relative number fluctuation | proved: AppH1.relative_fluctuation |
| C07-86 | A | medium | Lorentzian Y-map projection coefficient | proved: AppH1.y_map_coefficient |
| C07-87 | A | easy | Persistent orientation bit forces mutual information | proved: AppH1.orientation_bit |
| C07-88 | A | hard | Dirac action under discrete frame flips | proved (spinor bilinears): Sweep.Dirac.parity, Sweep.Dirac.time_flip, Sweep.Dirac.inversion, Sweep.Dirac.no_compensation; the field-level action follows by substitution (spinor bundle not formalized) |
| C07-89 | C | easy | Lift-phase diffusion rates | numeric B (recomputed e 0.0325, 87Rb 8.17e8, 25000u 6.75e13: match to one digit); premise C phase diffusion |
| C07-90 | D | easy | Coherence data comparison | D: external data comparison |
| C07-91 | A | easy | Spin-1/2 face gluing | partial: (n·σ)² = I proved (AppH1.gluing_unitary); matrix-exponential form deferred |
| C07-92 | A | easy | Tetrahedral normal sums | proved: AppH1.gluing_sum_zero; existing AppCDE.frame_identity, frame_sum_zero |
| C07-93 | A | medium | Massless Dirac cone of the diamond hopping | proved: AppH1.dirac_cone_linear |
| C07-94 | B | hard | Other spins and nodal structure | B: simulation (not formalized) |
| C07-95 | A | easy | Two-gluing amplitude | proved: AppH1.pauli_product |
| C07-96 | A | hard | Weyl node charges sum to zero | not formalized: Nielsen-Ninomiya (topological) |
| C07-97 | A | hard | Wilson-type handedness term | B: simulation; vanishing at k=0 trivial |
| C07-98 | A | medium | First-order cone splitting and cubic Dresselhaus vector | proved: AppH1.dresselhaus_bound, AppH1.dresselhaus_extremes |
| C07-99 | B | hard | Orientation-refresh doubler count | B: simulation |
| C07-100 | A | easy | Mean edge degree in closed triangulated 3-manifolds | proved: AppH1.edge_degree |
| C07-101 | A | medium | Diamond girth and balanced-complex zero modes | proved: AppH1.gluing_sum_zero (zero modes); InversionGluing.no_two_ring, InversionGluing.no_four_ring, InversionGluing.six_ring_iff (girth) |
| C07-102 | A | medium | Tetragonal-disphenoid honeycomb edge degrees | partial: 36/7 arithmetic trivial; 2π/arccos(1/3) = 5.1043 recomputed, enclosure deferred |
| C07-103 | B | hard | BCC honeycomb spectrum and dispersion coefficient | B: simulation |
| C07-104 | D | easy | Crab Nebula bound comparison | D: external data comparison |
| C07-105 | B | hard | Generic balanced complexes | B: simulation |
| C07-106 | A | hard | Dirac–Kähler zero modes and Betti numbers | not formalized: discrete Hodge theory on T³ (second pass, time-boxed: discrete Hodge operator on a triangulated 3-torus not encoded) |
| C07-107 | A | easy | Reality relates opposite-momentum spectra | proved: AppH1.reality_even_spectrum (unordered spectral identity); branchwise dispersion requires additional control |
| C07-108 | B | hard | Sector speeds under different Hodge weights | B: simulation |
| C07-109 | D | easy | Lorentz-violation bound comparison | D: external data comparison |
| C07-110 | C | easy | Immirzi normalization from channel entropy | proved (existing): AppFG.immirzi_from_matching |
| C07-111 | A | hard | Equal face areas imply disphenoid | not formalized: equal-area tetrahedron geometry (second pass, time-boxed: equal-area tetrahedron theorem not formalized) |
| C07-112 | C | medium | Face-wise lock gives regular cells; edge length | proved: AppH1.cell_edge |
| C07-113 | A | medium | Hinge amplitude from Cauchy equations | not formalized: continuous U(1) Cauchy equation in two variables (second pass, time-boxed: continuous bimultiplicative U(1) maps (Cauchy equations) not formalized) |
| C07-114 | A | easy | Regge coefficient and channel form | proved: AppH1.regge_coefficient |
| C07-115 | C | hard | Regge-to-Einstein–Hilbert limit | partial. ReggeGraviton.symbol_limit, ReggeGraviton.Kred_schur and ReggeGraviton.regge_strong_resolvent_normalized give the regular quadratic limit. Foundations.Kuhn.action_hessian and Foundations.Kuhn.assembled derive its input from the simplex action. Foundations.ComplexAction.variation proves the nonlinear finite deficit variation for matching hinge areas. General nonlinear convergence remains open. |
| C07-116 | C | hard | Two-derivative uniqueness | premise C (Lovelock); not formalized |
| C07-117 | A | easy | Proper-time composition gives worldline action | proved: AppH1.phase_composition |
| C07-118 | A | hard | Point-particle stress tensor | not formalized: functional derivative on Lorentzian manifolds (second pass, time-boxed: functional derivative on Lorentzian manifolds not formalized) |
| C07-119 | A | hard | Einstein equations from ordinary action | not formalized: variational GR (second pass, time-boxed: variational GR not formalized) |
| C07-120 | A | easy | Dirac dispersion with negative Clifford convention | proved: AppH1.clifford_square, AppH1.dirac_dispersion |
| C07-121 | C | easy | Event count and proper-time fluctuation | proved: AppH1.phase_composition |
| C07-122 | A | hard | Geodesic equation from worldline action | not formalized: variational geodesic equation (second pass, time-boxed: geodesic equation from the worldline action not formalized) |
| C07-123 | A | easy | Weak-field proper time expansion | proved: AppH1.proper_time_slope |
| C07-124 | A | easy | Equality of inertial and gravitational mass | proved: AppH1.equivalence_principle |
| C07-125 | C | hard | Newtonian limit and no-slip | premise C; not formalized (linearized Einstein equations) |
| C07-126 | A | hard | Commutant of the marked fiber | proved: Pass2.Schur.block_commutant, blocks_idem, blocks_diag, commutant_C3 (commutant spanned by three orthogonal block idempotents) |
| C07-127 | A | easy | Renewal triangularity: no extra persistent pole | proved: AppH1.renewal_triangular, AppH1.renewal_eigen |
| C07-128 | C | medium | Inversion vacuum completion | Premise; host-action selection and the implication from local port symmetry alone are not formalized. |
| C07-129 | A | medium | Inversion development, closure and diamond identification | Proved: InversionGluing.develop, InversionGluing.closed_iff_balanced, InversionGluing.six_ring_iff, InversionGluing.Bridge.embed_nbr, InversionGluing.Bridge.embed_injective, InversionGluing.Bridge.embed_walk. Core Lean uses the regular integer frame; the arbitrary affine-frame argument is given in H.9a. |
| C07-130 | A | easy | Position and frame transport compatibility | Proved: InversionGluing.Bridge.plane_reflection_eq, InversionGluing.Bridge.plane_reflection_det, InversionGluing.Bridge.gluing_sum_zero_inverted, InversionGluing.Bridge.inversion_vacuum_compatible. The product with EffectiveModel asserts joint inhabitation without shared metric or clock variables. |
| C07-131 | A | easy | Triangular-face exclusion for inversion gluing | Proved: InversionGluing.inversion_moves_face_vertices, InversionGluing.mirror_fixes_face_vertices. The simplicial host and cage realization have distinct geometric face identifications. |
| C07-132 | A | medium | Inversion cochain spectrum with specified Hodge weights | Exact symbolic Laurent-polynomial verification in diamond_derivation_audit_2026-11-14; not formalized in Lean. The physical Hodge prescription and interacting dispersion remain open. |
| C07-133 | B | medium | Natural diamond cage realization | External natural-tiling reference plus direct coordinate checks; the centroid-fan realization gives pi/3 hinge angles. Not a regular-tetrahedron tessellation; not formalized in Lean. |
| C08-01 | A | easy | Whitened Hessian and relative covariance | proved: AppH10.whiten, AppH10.whiten_posDef, AppH10.whiten_inv, AppH10.psqrt_mul_self, AppH10.psqrt_transpose |
| C08-02 | A | medium | Finite-regulator Gaussian determinant theorem | proved: AppH10.determinant_theorem, AppH10.gaussian_integral, AppH10.det_whiten |
| C08-03 | A | easy | Trace-log form of the determinant theorem | proved: AppH10.trace_log_form, AppH10.sum_log_eigenvalues |
| C08-04 | A | hard | Finite-dimensional Gaussian integral | proved: AppH10.gaussian_integral |
| C08-05 | A | easy | Gaussian elimination with sources (completed square) | proved: AppH10.complete_square_matrix, AppH10.complete_square_min, AppH10.eliminate_integral; scalar form existing GaussianSource.complete_square |
| C08-06 | A | medium | Successive elimination equals joint elimination | partial: det multiplicativity AppH10.successive_det; source-shift bookkeeping follows from C08-05 applied twice (Fubini step not formalized) |
| C08-07 | A | medium | Connected functional and its derivative | proved: AppH10.connected_derivative, AppH10.hasDerivAt_det_one_add |
| C08-08 | A | medium | Exact Legendre (convex-conjugate) identity | proved: AppH10.legendre_le, AppH10.legendre_attained, AppH10.legendre_admissible |
| C08-09 | A | easy | Nonnegativity and vanishing of Gamma_rel | proved: AppH10.gammaRel_nonneg, AppH10.gammaRel_eq_zero_iff, AppH10.trace_sub_logdet_nonneg, AppH10.trace_sub_logdet_eq_zero |
| C08-10 | A | hard | Gamma_rel equals Gaussian KL divergence | partial: AppH10.gammaRel_kl_form identifies Γ_rel with the closed-form Gaussian KL; the KL integral itself not formalized |
| C08-11 | C | easy | Bianconi operator identification | premise C (Θ_B = Θ); remainder is C08-03/C08-08 (proved) |
| C08-12 | A | easy | Euclidean one-loop sign | proved: AppH10.trace_log_form |
| C08-13 | C | hard | Conditional local derivative expansion | premise C (quasilocality); not formalized |
| C08-14 | A | medium | Trace-log power series | proved: AppH10.trace_log_series, AppH10.trace_pow_eq |
| C08-15 | A | easy | Static capacity action equals rescaled Newton action | proved: AppH10.static_capacity |
| C08-16 | B | easy | Values of u and alpha | proved: AppH10.marked_edge_values |
| C08-17 | B | easy | Value of alpha^21 | proved: AppH10.marked_edge_values |
| C08-18 | B | easy | Value of r | proved (existing): AppCDE.r_bracket, expneg_g_bracket |
| C08-19 | A | easy | Positivity of marked edge factor | proved: AppH10.edge_factor_pos |
| C08-20 | B | easy | Value and positivity of zeta_* | proved (existing): AppCDE.zeta_rat (ζ_* bracket, positive) |
| C08-21 | A | medium | Spin-3/2 fusion and nine-dimensional complement | partial: dimension count AppH10.fiber_dimensions; SU(2) Clebsch-Gordan decomposition deferred (rep theory) |
| C08-22 | A | medium | Marked fiber decomposition and equivalence with Q | partial: dimension count AppH10.fiber_dimensions; isomorphism deferred (rep theory) |
| C08-23 | A | medium | ADM rotational content | partial: dimension count AppH10.fiber_dimensions; SO(3) decomposition deferred |
| C08-24 | A | easy | Stationary projector, register state, replacement channel | proved: AppH10.stat_projector, AppH10.replace_props |
| C08-25 | A | easy | Renewal channel kills traceless perturbations | proved: AppH10.replace_props |
| C08-26 | C | easy | Capacity normalization of reference amplitude | premise C (centering prescription); not formalized |
| C08-27 | E | n | Schematic physical Hessian on witness branch | E: schematic |
| C08-28 | C | medium | Stack localization bound | premise C (∣τ_k∣ ≤ d_k² from cited Hann definition); remainder: ln of ratio ≤ 1 is ≤ 0 (trivial) |
| C08-29 | A | easy | Roots-of-unity filter for multiples of 3 | proved: AppH10.roots_filter, AppH10.cube_root_sum |
| C08-30 | A | hard | Support of the 3N-restricted delta | not formalized: distributional support on SU(2) class angles |
| C08-31 | A | medium | Coherent maximal-fusion kinematics | not formalized: SU(2) coherent states (rep theory) (second pass, time-boxed: as C03-26) |
| C08-32 | A | easy | Null complement and face dimension | proved: AppH10.fine_null, AppH10.F_nullQ, AppH10.fiber_dimensions |
| C08-33 | A | hard | Form compression of the master constraint | not formalized: closed quadratic forms on Hilbert space (form compression); finite-dim analogue via C08-34 |
| C08-34 | A | easy | Compression versus projected constraints | proved: AppH10.compression_split, AppH10.compression_nonneg |
| C08-35 | C | medium | Frozen areas under standard compression | proved: AppH10.frozen_areas, AppH10.selection (premise C: spin-shift bound, taken as hypothesis) |
| C08-36 | C | easy | Spin-three regularization normalization and selection rule | premise C (classical-limit normalization); selection rule part follows from C08-35 |
| C08-37 | A | easy | Symbol expansion | proved: AppH10.symbol_expansion, AppH10.cos_bound6 |
| C08-38 | C | easy | Expectation of M^(3) and 2 pi/3 periodicity | partial: 2π/3 periodicity AppH10.symbol_periodic; coherent-state expectation premise C |
| C08-39 | A | medium | Kernel of nearest-neighbour alignment Hamiltonian | not formalized: Heisenberg kernel = maximal multiplet (rep theory) (second pass, time-boxed: as C04-58) |
| C08-40 | A | medium | One-magnon reduction and vanishing gap | not formalized: one-magnon reduction (rep theory) (second pass, time-boxed: one-magnon reduction on general graphs not formalized) |
| C08-41 | A | medium | Periodic-cube spectral gap values | proved: AppH10.cycle_eigen, AppH10.cube_gaps (eigenvector + values; minimality of λ₂ over all modes not formalized) |
| C08-42 | C | hard | Ordering of the local Heisenberg model in d >= 3 | premise C (cited ordering theorem) |
| C08-43 | A | medium | Dimension of tetrahedral intertwiner space | partial: weight count AppQ.W.intertwiner_counts (c₀ − c₁ = 7); the sl₂ identity dim Inv = c₀ − c₁ is not formalized |
| C08-44 | A | medium | Gauss-projected flux vanishes | proved: Sweep.Alg.projected_vector_zero |
| C08-45 | A | easy | Transported bilinear between projected cells vanishes | proved: Sweep.Alg.transported_bilinear_zero |
| C08-46 | A | medium | Second-moment identity and Gauss-penalty energy | partial: AppH10.orth_frobenius, AppH10.second_order_coefficient (scalar bookkeeping); second-moment identity premise (rep theory) |
| C08-47 | A | easy | Second-order effective Hamiltonian | partial: AppH10.second_order_coefficient (−48g²/(4λ) = −12g²/λ); operator identity rests on C08-46 |
| C08-48 | A | easy | Shape-operator spectrum | proved: AppH10.shape_spectrum (spectrum from the recoupling formula; recoupling basis premise) |
| C08-49 | A | medium | Hierarchical fusion-tree Hamiltonian | proved: AppH10.fusion_gap (eigenvalue arithmetic; commuting nested Casimirs premise) |
| C08-50 | A | medium | Tree independence of the kernel | partial: AppQ.W.top_weight (weight 3N occurs once); kernel identification needs sl₂ theory (not formalized) |
| C08-51 | A | easy | Perfect-action pullback (resolvent and spectrum) | proved: AppH10.prim_compress, AppH10.prim_resolvent, AppH10.prim_intertwine, AppH10.nullQ_idem (spectrum-union statement not separately formalized) |
| C08-52 | A | easy | Joint geometry-defect pullback | proved: AppH10.prim_resolvent (apply with F ⊗ I) |
| C08-53 | A | easy | Pullback of unitary evolution | proved: AppH10.prim_exp, AppH10.prim_pow_intertwine |
| C08-54 | A | easy | Replacing the flat complement by H_T | proved: AppH10.prim_resolvent_general |
| C08-55 | A | medium | Associativity and cylindrical consistency | partial: A_fine ∘ I_N = A_N AppH10.fine_embed; associativity of top-channel fusion deferred (rep theory) |
| C08-56 | A | easy | Block length definition | proved: AppH10.block_length |
| C08-57 | B | easy | Provisional numerical bracket for L_block | proved: AppH10.block_length |
| C08-58 | B | easy | Momentum condition | proved: AppH10.momentum_condition |
| C08-59 | C | hard | Regge length-metric TT symbol | premise C (Dittrich-Kogios symbol) |
| C08-60 | A | easy | Pointwise resolvent limit and uniform bound | proved: AppH10.resolvent_bound, AppH10.resolvent_lower (uniform bound; pointwise limit is continuity of inversion) |
| C08-61 | A | hard | Strong-resolvent convergence to Z_G(-Delta)P_TT | proved in Euclidean signature on the regular Freudenthal–Kuhn branch by ReggeGraviton.regge_strong_resolvent_normalized and ReggeGraviton.KEHg_TT with Foundations.Kuhn.geometric_limit. Propagation.TT_euclidean and Propagation.TT_real_time give continuum coefficients. Foundations.FiniteCell.time_asymmetry and Foundations.FiniteCell.averaged_asymmetry test finite spacing. Foundations.FiniteCell.parity_restored and Foundations.FiniteCell.averaged_ir give the leading limits. Lorentzian strong-resolvent convergence remains open. |
| C08-62 | A | hard | Strong-resolvent convergence of the Hamiltonians | not formalized: functional calculus for s.r. convergence |
| C08-63 | A | medium | Massless TT spectrum | partial. ReggeGraviton.KEHg_TT and Propagation.regge_mode give the massless TT symbol. Propagation.axial_complete, Propagation.regge_helicities, Propagation.spin_two and Propagation.circular identify the helicities. Foundations.Bose.intertwines and Foundations.Bose.rotation_time_commute implement them in the discrete free model. A full spectral limit remains open. |
| C08-64 | A | easy | Primitive pullback with hierarchical complement | proved: AppH10.prim_resolvent_general |
| C08-65 | A | easy | TT projector trace | proved: AppH10.tt_trace, AppH10.tt_projector, AppH10.ttMap_apply |
| C08-66 | E | n | Graviton Fock space | constructed for distinct positive null momenta with discrete mode labels. Foundations.Bose.ccr, Foundations.Bose.creations_commute, Foundations.Bose.lower_commute and Foundations.Bose.adjoint hold on the dense core by Foundations.Bose.complete_domain. Foundations.Bose.energy_nonneg, Foundations.Bose.one_particle, Foundations.Bose.unitary_add, Foundations.Bose.unitary_onto, Foundations.Bose.strong_continuity and Foundations.Bose.derivative_on_core give free dynamics. |
| C08-67 | A | medium | Euclidean TT covariance | proved for continuum modes by Sweep.Ana.two_sided_transform and Propagation.regge_covariance. Foundations.Bose.two_point and Foundations.geometric_vacuum match the discrete free vacuum to the inverse of the restricted quadratic coefficient in the limit. |
| C08-68 | A | medium | Reflection positivity of the Gaussian TT theory | proved for the free sector. AppH10.reflection_positive and Propagation.reflection_positive cover finite samples. Propagation.unitary_time, Propagation.time_generator and Propagation.continuation_unique give the analytic continuation under the stated conditions. Foundations.Bose.wick_recursion, Foundations.Bose.reflection_moment, Foundations.Bose.history_positive and Foundations.marked_free_sector extend the test to free polynomials and factorized marks. |
| C08-69 | C | hard | OS reconstruction yields graviton Fock representation | partial: proved for the constructed discrete free correlations with positive normalization. Foundations.Bose.polynomial_inner, Foundations.Bose.polynomial_null, Foundations.Bose.cyclic and Foundations.Bose.polynomial_quotient identify the quotient with the dense occupation core. Foundations.Bose.os_dense covers occupation tests. Native reconstruction and the continuum momentum measure remain open. Clock.Test.tt_moments passes an assumed three-lag bound and a vanishing higher pairing defect to all ordered free moments. The finite two-boundary observable fails Gaussianity by Clock.Slab.non_gaussian. |
| C08-70 | A | hard | Convergence of Gaussian characteristic functionals | partial: proved for finite-dimensional Gaussian tests by Clock.Test.gaussian_limit under covariance convergence. Clock.Test.exact_test, Clock.Test.three_lags and Clock.Test.tt_limit give criteria on symmetric normalized transfers with variable state spaces. The native limiting estimates and infinite-dimensional convergence remain open. |
| C08-71 | E | n | Native phase condition (H_phase) | E: not well posed as stated. Related results: Foundations.Clock.cell_symmetry, Foundations.Clock.no_cell_axis and Foundations.Clock.no_invariant_line delimit selection. Foundations.Slicing.classification, Foundations.Slicing.reflected_simplex and Foundations.Slicing.no_crossing give admissible one-layer clocks. Foundations.Exchange.exact_reflection, Foundations.Exchange.cone, Foundations.Exchange.difference_equation and Foundations.Exchange.sector cover the first coordinate difference. Foundations.Slicing.paired_positive and Foundations.Slicing.marked_regge prove positivity for conjugate simplex pairs with shared boundary data. Foundations.Transfer.marked_criterion and Foundations.Transfer.undecided_by_marks leave the independent native gluing dynamics open. On the Q.11b labelled branch, Clock.recovery, Clock.split_unique and Clock.global_rigidity recover the slices used to assign the channels, and determine compatible time assignments up to sign and translation with connected nonfolding overlaps. Clock.no_arrow and Clock.Grid.folded show the limitations. Clock.Grid.infer_pair and Clock.Grid.read_back concern the labelled regular lattice. Clock.Grid.unequal_metrics separates the two length assignments. Clock.Grid.no_fold and Clock.Grid.arrow replace the nonfolding condition and the free sign by one input, a uniform record direction that agrees with the clock. Clock.ExportOrder.counterexample and Clock.ExportOrder.no_orientation show why logical non-reuse alone leaves this open. Clock.ExportOrder.separated_iff and Clock.ExportOrder.agrees give a conditional test using the old labels of a fixed register route. |
| C08-72 | C | easy | Decoration rescales the propagator | proved for the geometry-independent nine-state trace when 8η < 49. Foundations.Transfer.trace_formula, Foundations.Transfer.same_zeros, Foundations.Transfer.residue_iff, Foundations.Transfer.positive_residue and Foundations.Transfer.traced_iff check rescaling, residues and positivity. The factorization is a premise. |
| C08-73 | C | easy | Dilated update is an isometry | proved: AppH10.dilation_isometry |
| C08-74 | A | easy | Refresh-first trigger independence | partial: channel identity AppH10.idReplace_kron, AppH10.idReplace_unitary; expectation equality premise C |
| C08-75 | C | easy | Local Einstein-phase stability | proved: AppH10.einstein_phase_stability (premises: Ward identity, quasilocality) |
| C08-76 | A | easy | Schur complement of the coupled kernel | proved: AppH10.capacity_schur |
| C08-77 | A | easy | Small-k expansion and norm bound | proved: AppH10.schur_norm_bound, AppH10.coercive_inverse (small-k expansion is the algebra K_eff = k²(…) for B = kB₁) |
| C08-78 | A | easy | Sufficient condition for no extra massless pole | proved: AppH10.no_extra_pole |
| C08-79 | C | medium | Capacity invariants independent of the gluing tensor | proved for finite product weights with nonzero partition sums by Foundations.Transfer.normalization and Foundations.Transfer.host_independence. Coupled weights require a separate argument. |
| C08-80 | E | n | Saddle existence does not imply phase dominance | E |
| C08-81 | E | n | Non-uniqueness of G_v | E |
| C08-82 | E | n | Area-law / PEPS theorems do not fix the host | E/C (cited theorems) |
| C08-83 | C | hard | Hyperreflexivity distance bound | premise C (cited hyperreflexivity theorem) |
| C08-84 | A | easy | Heisenberg renewal map is the GNS orthogonal projector onto C I | proved: AppH10.gns_projector |
| C08-85 | A | medium | Capacity-decorated rigging lift | not formalized: rigging-map quotient (functional-analytic); positivity follows from C08-84 and premise |
| C08-86 | A | easy | Renewal factorization of joint states | proved: AppH10.idReplace_kron, AppH10.idReplace_add, AppH10.idReplace_unitary |
| C08-87 | A | hard | Finite-regulator group averaging | not formalized: distributional group averaging |
| C08-88 | A | hard | Clock-test-space formula | not formalized: Fourier/spectral clock formula |
| C08-89 | A | easy | h_fg is in C_0 | proved: Sweep.Ana.hfg_C0 |
| C08-90 | A | hard | Strong-resolvent convergence implies rigging-form convergence | not formalized: s.r. convergence of rigging forms |
| C08-91 | A | medium | Positivity and constraint annihilation of the limiting form | not formalized: spectral-measure positivity |
| C08-92 | A | medium | Regularity of smeared spectral density | not formalized: smeared spectral density regularity |
| C08-93 | A | hard | Feynman boundary value and Plemelj | not formalized: Plemelj formula |
| C08-94 | E | n | Clock-equation remarks | E |
| C08-95 | C | hard | Masslessness test (H_TT) | premise C |
| C08-96 | E | n | Canonical open condition (H'_can) | E: open |
| C08-97 | E | n | Status table | E: status table |
| C08-98 | C | easy | Fixed CDT edge and Regge coefficient | proved: AppH10.cdt_edge; existing AppH1.cell_edge, AppFG.immirzi_from_matching |
| C09-01 | A | easy | Heisenberg dual of the replacement channel | proved (existing): AppFG.Histories.replacement_dual; AppH10.gns_projector, replace_props |
| C09-02 | A | easy | Replacement channel is entanglement-breaking | proved: AppH11.replace_tensor, AppH11.idTensor_kron |
| C09-03 | A | easy | One-step record-overlap multiplier | proved: AppH11.ptr_record; existing AppFG.Histories.environment_overlap |
| C09-04 | A | easy | n-step product of overlaps | proved: AppH11.overlap_product |
| C09-05 | A | easy | Limiting overlap cases | proved: AppH11.overlap_cases |
| C09-06 | A | medium | Primitive fusion decomposition and projector traces | proved (ladder-basis model): Sweep.SpinPair.projector_split (P_Q P₃ = 0, P_Q + P₃ = I, Tr P₃ = 7, Tr P_Q = 9); AppP.Spin.multiplicities |
| C09-07 | A | easy | Sector dephasing under a sector-resolving record | proved: AppH11.ptr_record (orthogonal sector records give zero off-diagonal block) |
| C09-08 | C | easy | Free-vertex overlap condition | proved: AppH11.overlap_cases (⟨e_y∣e_x⟩ = 1 iff e_x = e_y; premise C on free sector) |
| C09-09 | A | medium | Real form of the complement Q | proved: Pass2.RealForms.real_forms, ad_casimir (scalar, antisymmetric and symmetric-traceless real 3 × 3 matrices: Casimir 0, 2, 6), with Sweep.Gauss.so3_split |
| C09-10 | C | easy | Retained map Gram identity | proved: AppH11.retained_gram |
| C09-11 | A | easy | Real isometry L between Q_R and the one-mark carrier | proved: AppH11.carrier_isometry |
| C09-12 | C | easy | Quadratic operator, inherited Hessian, mismatch gap | proved: AppH11.inherited_hessian, AppH11.mismatch_gap |
| C09-13 | A | medium | Frame connection and Born-Huang decomposition | proved: AppH11.frame_connection |
| C09-14 | A | medium | Exact leakage sum for relative spin-3/2 rotation | proved (ladder-basis model): Sweep.SpinPair.leakage (Σ_a B_a†B_a = (21/20)P₂), Sweep.SpinPair.leakage_weighted ((7/20)ω²P₂) |
| C09-15 | A | easy | Frequency operator eigenvalues and stability bound | partial: lower bound AppH11.mismatch_gap; PSD square-root eigenvalue statement not separately formalized |
| C09-16 | A | easy | Hamiltonian generator and its polar part | proved: AppH11.polar_generator |
| C09-17 | A | easy | Positivity of the induced metric g_0 | proved: AppH11.polar_metric_pos |
| C09-18 | A | easy | Complex amplitude obeys Schrödinger equation | proved: AppH11.schrodinger_amplitude |
| C09-19 | A | medium | Symplectic transport of the polarization | partial: AppH11.symplectic_derivative, AppH11.transported_complex_structure (algebraic core; ODE composition law not formalized) |
| C09-20 | A | easy | Transported Hermitian form is preserved and positive | proved: AppH11.transported_form, AppH11.transported_complex_structure |
| C09-21 | A | easy | Effective Hamiltonian is Hermitian | proved: AppH11.heff_hermitian, AppH11.heff_schrodinger, AppH11.unitary_deriv |
| C09-22 | C | medium | Lie algebra generated by so(9) and i S_omega | premise C; Lie-algebra generation deferred |
| C09-23 | A | easy | Bilinear responses separate rays | proved: AppH11.responses_separate, AppH11.response_phase |
| C09-24 | A | hard | One-mark state space is CP^8 | not formalized: S¹⁷/U(1) ≅ CP⁸ (topology) |
| C09-25 | A | easy | Fubini-Study metric in probability/phase coordinates | proved: AppH11.fubini_study |
| C09-26 | A | easy | Canonical polar coordinates preserve area form | proved: AppH11.polar_jacobian |
| C09-27 | A | medium | Kähler form and scaled metric | proved: AppH11.kahler_bookkeeping (coefficient bookkeeping) |
| C09-28 | A | hard | Gaussian first-moment bridge identity | proved: Sweep.Ana.gaussian_first_moment, Sweep.Ana.moment_1d |
| C09-29 | C | easy | Isotropic second moment and normalized response | proved: AppH11.isotropic_moments (arithmetic; isotropy premise C) |
| C09-30 | C | easy | Fisher metric equals 4 x mark metric | proved: AppH11.fisher_four (arithmetic; identification premise C) |
| C09-31 | A | medium | Tensor-product factorization from commuting full matrix algebras | not formalized (second pass, time-boxed): structure theorem for commuting full matrix subalgebras (double commutant factorization) is not in Mathlib |
| C09-32 | A | medium | Projected bridge factorizes; rank, trace, Hilbert-Schmidt norm | partial: Sweep.Alg.bridge_factorizes (mixed product), AppP.Spin.bridge_traces (Tr A = 0, Tr A² = 38); rank 8 not certified |
| C09-33 | A | easy | Bridge is not a sum of one-mark Hamiltonians | proved: AppH11.bridge_not_additive |
| C09-34 | A | hard | Two-mark Lie closure su(81) | partial: Pass2.Bridge81.bridge_generates (complex form); real form su(81) not formalized |
| C09-35 | C | hard | Network extension | premise C; not formalized (Lie closure su(9^N)) |
| C09-36 | A | medium | Spectrum and operator norm of the projected bridge | partial: AppH11.bridge_spectrum_arith (Σλ² = 38, norm √205/5 = 2.8636, ‖A⊗A‖ = 41/5; eigenvalues themselves need the explicit matrix) |
| C09-37 | A | hard | Infinite-volume quasi-local dynamics and GNS | not formalized: quasi-local C*-dynamics (Lieb-Robinson) |
| C09-38 | A | medium | Born rule from invariance plus additivity | partial (existing): AppFG.Born.born (additive invariant weight is ∣v∣² on rays); SU(d) reduction not formalized |
| C09-39 | A | easy | Projector probabilities | proved: AppH11.projector_prob, AppH11.projector_complete |
| C09-40 | A | easy | Mixed-state probability | proved: AppH11.pure_trace, AppH11.mixed_prob, AppH11.reduced_prob |
| C09-41 | A | easy | Kraus operators from a unitary dilation | proved: AppH11.kraus_complete, AppH11.kraus_dilation |
| C09-42 | A | medium | Converse dilation (Stinespring for finite Kraus families) | partial: isometry AppH11.stinespring_isometry; unitary extension not formalized |
| C09-43 | A | easy | No-signaling | proved (existing): AppFG.Histories.no_signaling |
| C09-44 | A | easy | Decoherence functional as Gram kernel | proved (existing): AppFG.Histories.dec_hermitian, dec_psd, coarse_grain, coarse_grain_decoherent |
| C09-45 | A | easy | Tautological U(1) connection and its gauge shift | proved: AppH11.tautological_connection |
| C09-46 | C | easy | Response-mark number is not conserved by the incidence vertex | premise C; CCR commutator deferred |
| C09-47 | A | medium | Invariant space of four spin-3 and the Z relation | partial: Sweep.Alg.z_relation (Z = −12 − X − Y on invariants); dim 7 from AppQ.W.intertwiner_counts (c₀ − c₁ = 7) with the sl₂ identity dim Inv = c₀ − c₁ not formalized |
| C09-48 | A | medium | Pair parent: positivity, 13-dim kernel, 36 positive levels, gap | B: numerical (49×49 parent); deferred |
| C09-49 | A | medium | Fusion map and polar normalization | not formalized: Wigner 9j fusion map (second pass, time-boxed: Wigner 9j fusion matrix not formalized) |
| C09-50 | B | hard | Common annihilator family at shape degree four | B |
| C09-51 | A | easy | Exact retained evolution of the fine Hamiltonian | proved (existing): AppH10.prim_exp, prim_pow_intertwine (with F̃ = F ⊗ I) |
| C09-52 | C | easy | Fused versus additive volume scaling | proved: AppH11.fused_volume (premise C: degree-3/2 homogeneity) |
| C09-53 | A | medium | Connected-pair kernel parametrization and determinant | not formalized: Clebsch-Gordan kernel parametrization (second pass, time-boxed: Clebsch–Gordan matrix and kernel of H₁₂ not formalized) |
| C09-54 | A | medium | Kernel dimension of the all-edge parent on a connected graph | not formalized: kernel dimension 6n+1 (needs C09-53) (second pass, time-boxed: kernel dimension on general connected graphs not formalized) |
| C09-55 | B | medium | Two-, three-, four-site gaps | B |
| C09-56 | A | medium | Variational upper bound on path gaps | proved: AppH11.path_gap_bound (variational premise from C09-55) |
| C09-57 | A | medium | Kuhn triangulation counts | proved: AppH11.kuhn_counts |
| C09-58 | B | hard | Angular contraction equals Einstein-Regge weight on a six-simplex complex | B: numerical |
| C09-59 | A | hard | Schläfli Hessian at a flat simplex | proved for the flat Kuhn simplex. Foundations.Kuhn.complementary, Foundations.Kuhn.area_normal, Foundations.Regge.schlafli and Foundations.Kuhn.simplex_variation give the exact geometric variation. Foundations.Kuhn.flat_shape, Foundations.Kuhn.hessian_table and Foundations.Kuhn.action_hessian identify all 100 entries of the squared-length Hessian. |
| C09-60 | A | hard | Bloch-assembled Hessian annihilates gauge modes | proved for the full fifteen-edge regular Hessian by Foundations.Ward.ward_check, Foundations.Ward.exact_balance and Foundations.Ward.bloch_gauge at all Bloch momenta. |
| C09-61 | A | easy | Edge response to a plane-wave metric | proved for a fixed straight edge of positive background length. Propagation.length_variation and Propagation.edge_response differentiate the length integral in both quadratures, including zero phase advance. Propagation.edge_map checks the integer contraction. |
| C09-62 | C | hard | Effective quadratic metric form (linearized Einstein) | partial. Propagation.unit_line and Propagation.pair_line give the straight-edge maps. Propagation.line_action_limit, Propagation.regge_equation and Foundations.geometric_equation derive the regular quadratic equation under a chosen continuation. General backgrounds and native time selection remain open. |
| C09-63 | A | medium | Lorentzian kernel counting | proved. Lorentzian.Symbol.metricGauge_apply, Lorentzian.Symbol.metric_off_shell, Lorentzian.Symbol.metric_count and Lorentzian.Symbol.physical_dimension apply to all nonzero real momenta. Propagation.regge_sector and Propagation.regge_TT connect the gauge quotient and unique TT representative to the regular limit. Propagation.retarded_transform and Propagation.poles_below give the causal prescription at fixed momentum. |
| C09-64 | B | hard | Sheared-background errors and Newton coefficient | B |
| C09-65 | A | medium | Staggered constraint complex identities | proved: Sweep.Stag.CG_zero, Sweep.Stag.LG_zero, Sweep.Stag.CK_half, Sweep.Stag.L_symmetric, Sweep.Stag.CK_lambda (C(2K_λ) + dGᵀ = 2(2λ − 1)ΔT) |
| C09-66 | A | medium | TT frequencies and unit speed | proved: AppH11.lattice_symbol_zero (zeros of k̂²; unit speed limit not separately formalized) |
| C09-67 | A | medium | Finite-field Weyl constraint ranks | B (finite-field rank computation) |
| C09-68 | B | hard | Naive deformation violates constraints | B |
| C09-69 | A | easy | Local canonical map is canonical | proved: AppH11.canonical_map (Jacobian = 1; constraint transformation premise C) |
| C09-70 | A | medium | F(1) as a Beta value and limiting interval gap | not formalized: Beta-function value F(1) = 1.19814023 (second pass, time-boxed: Beta-function value needs a certified Γ(3/4) enclosure) |
| C09-71 | B | easy | Native electron rest gap value | proved (existing): AppCDE.electron_planck_ratio (4.18546·10⁻²³) |
| C09-72 | A | easy | Proper-time semigroup and phase composition | proved: AppH11.proper_time_semigroup |
| C09-73 | B | hard | Slab-family geodesic durations | B |
| C09-74 | A | easy | Fixed edge cancels in normalized two-source ratio | proved: AppH11.fixed_edge_ratio |
| C09-75 | A | easy | Mixed log-derivative equals covariance | proved: AppH11.mixed_log_derivative, AppH11.hasDerivAt_Zs_m2, AppH11.hasDerivAt_mom_m1 |
| C09-76 | B | medium | Free-line covariance and connected logarithm | B |
| C09-77 | C | medium | SWAP-reset dilation off-diagonal multiplier | premise C; Tr ρ_*² numeric deferred |
| C09-78 | A | easy | Background renewal preserves the retained marginal | proved: AppH11.idTensor_marginal (identity); numerics B |
| C09-79 | A | hard | Mass-conjugate clock monotonicity and bounds | not formalized: operator-log derivative integral representation (second pass, time-boxed: operator logarithm derivative integral not formalized) |
| C09-80 | A | medium | Entrywise-positive weights do not imply clock positivity | B (counterexample by computation) |
| C09-81 | A | easy | Metric codifferential, Dirac-Kähler operator, orbital frequency | proved: AppH11.codifferential_adjoint, AppH11.dirac_kahler_selfadjoint, AppH11.orbital_frequency_pos |
| C09-82 | A | easy | Mass derivative of the orbital frequency | proved: AppH11.orbital_mass_derivative (eigenvalue form) |
| C09-83 | A | easy | Lapse-weighted Hamiltonian is mass-monotone | proved: AppH11.lapse_monotone |
| C09-84 | A | medium | Integrated clock response (Duhamel) | not formalized: Duhamel formula for matrix exponentials (second pass, time-boxed: Duhamel formula for e^{−itH(m)} not formalized) |
| C09-85 | A | easy | Coarse symbol: velocity, proper time, Legendre transform | proved: AppH11.coarse_symbol |
| C09-86 | A | easy | Cochain dimensions of the two geometries | proved: AppH11.cochain_counts (harmonic-mode count deferred) |
| C09-87 | B | hard | Causal slab counts | B |
| C09-88 | B | easy | Two-geometry transfer matrix and eigenvalues | B |
| C09-89 | B | hard | Raw interpolation singular value and ground-energy shift | B |
| C09-90 | A | medium | Exact marked rest gap with polar-normalized transport | not formalized: min-spectrum of polar-normalized block operator (second pass, time-boxed: minimum-spectrum comparison for the block operator not formalized) |
| C09-91 | A | medium | Microscopic metric making the coarse code orthogonal | proved: AppH11.micro_metric |
| C09-92 | A | medium | Encoding intertwines Dirac operator, dispersion, clock, evolution | partial: intertwining of powers AppH11.lift_intertwine_pow; J†J = I via AppH10.psqrt not assembled |
| C09-93 | A | easy | Isometric lift identities | proved: AppH11.lift_identities, AppH11.lift_posSemidef, AppH11.lift_intertwine_pow |
| C09-94 | A | easy | Product rule for a moving retained subspace | proved: AppH11.moving_subspace |
| C09-95 | B | hard | Refinement and joint-lift intertwining errors | B |
| C09-96 | B | hard | Intrinsic-metric light-cone split on periodic BCC | B |
| C10-01 | A | easy | Injectivity bound on number of shells | proved: AppIJ.shells_injective, AppIJ.shells_count; existing ShellLadder.shell_allowed_iff |
| C10-02 | A | easy | K^2 spectrum collapse on four-label alphabets | proved (existing): GenerationCutoff.three_exclusion_constant (kernel decide), threeK2_swap* |
| C10-03 | A | easy | Positive K^2 dispersion for five- and six-label alphabets | proved (existing): GenerationCutoff.one_exclusion_nonconstant, two_exclusion_nonconstant; AppIJ.variance_pos |
| C10-04 | A | medium | Closure equation solvability | proved: AppIJ.closure_solvable (IVT, any finite positive K²; constant case η = 3/(2K₀²) trivial) |
| C10-05 | A | medium | Fisher information equals closure variance equals fluctuation norm | proved: AppIJ.fisher_score, AppIJ.fisher_eq_variance |
| C10-06 | A | easy | Vanishing Fisher information at N = 3 | proved (existing + new): GenerationCutoff exclusion theorems with AppIJ.variance_pos |
| C10-07 | B | easy | First-shell oriented state count | proved: AppIJ.first_shell_count; existing ShellLadder.shell_load |
| C10-08 | A | easy | Geometric return-time law | proved: AppIJ.geometric_return |
| C10-09 | A | easy | Kac-type arithmetic mean of return times | proved: AppIJ.kac_mean; return-time dynamics with no independence assumption: FiniteRenewal.kac_sum, FiniteRenewal.label_kac, FiniteRenewal.arithmetic_return_load |
| C10-10 | A | easy | Geometric mean of return times equals exp(entropy) | proved: AppIJ.entropy_le_log_card; FiniteRenewal.geometric_return_load |
| C10-11 | B | hard | ln 720 - H_1 range over excluded labels | B: numeric (not certified) |
| C10-12 | B | medium | Mass-factor shift from replacing 720 by e^{H_1} | B |
| C10-13 | A | easy | Singlet-complement projector matrix elements | proved: AppIJ.singlet_complement |
| C10-14 | A | easy | Coherent source norm through the singlet projector | proved (existing): ShellLadder.singlet_source_norm |
| C10-15 | A | easy | Ordered-incidence product and pair count | proved: AppIJ.ordered_incidence |
| C10-16 | B | easy | Quadratic coefficient value | proved: AppIJ.A0_value, AppIJ.log_seven_bounds |
| C10-17 | D | n | Empirical A_0 comparison | D |
| C10-18 | A | medium | Gaussian characteristic function realizes q^{N^2} | proved: AppIJ.gaussian_ladder (charFun of gaussianReal; the i.i.d. sum enters through its N(0, Nv) law) |
| C10-19 | A | easy | Shell mass ladder and its recurrence | proved: AppIJ.ladder_recurrence |
| C10-20 | B | easy | Second difference of log-mass | proved: AppIJ.second_difference |
| C10-21 | C | easy | Log-overlap mass functional (premise) | premise C (mass functional) |
| C10-22 | C | easy | Muon and tau mass ratios with marked response | proved (existing): Spine.muRatio_bracket, tauRatio_bracket |
| C10-23 | D | n | Lepton ratios versus measurement (sigma pulls, percent gaps) | D (existing: AppH1.tau_mass / AppCDE.Conditional.muon_sigma give the pulls) |
| C10-24 | D | n | Support exponent fits alpha_mu, alpha_tau | D |
| C10-25 | A | easy | Abelian baseline-redundancy gauge invariance | proved: AppIJ.baseline_gauge |
| C10-26 | A | easy | Three opposite-face pairings and transitivity | proved: AppIJ.pairings |
| C10-27 | A | easy | Route sum equals closure invariant | proved (existing): EFT.Gauge.route_sum_identity, route_sum_closure_identity |
| C10-28 | B | medium | Route covariance matrix at eta_* | B: numeric |
| C10-29 | B | easy | Spectral decomposition of C_R | proved: AppIJ.circulant_decomp, AppIJ.P1_idem, AppIJ.P2_idem, AppIJ.P1_P2 (identity; numeric values B) |
| C10-30 | A | easy | Singlet eigenvalue of C_R from Var(K^2) | proved: AppIJ.singlet_eigenvalue |
| C10-31 | A | medium | Route triple decomposes as 1 + 2 | proved: AppIJ.route_irreducible |
| C10-32 | A | hard | Primitive recoupling overlaps equal -1/20 | not formalized: CG recoupling overlaps −1/20 (rep theory); consequence 7/6 existing EFT.Gauge.primitive_route_ratio (second pass, time-boxed: spin-3/2 recoupling overlaps need square-root Clebsch–Gordan coefficients in (ℂ⁴)^{⊗4}) |
| C10-33 | A | easy | Route Gram matrix spectrum and 7/6 ratio | proved: AppIJ.route_gram; existing EFT.Gauge.route_ratio_eq_seven_six |
| C10-34 | A | hard | Reversible channels are unitary conjugations; PU(3) | partial: (b) AppIJ.projective_channel; (a) Wigner-type reversibility deferred |
| C10-35 | A | medium | Matrix units and the algebra generated by S_3 | partial: (a) Sweep.Alg.matrix_units, Sweep.Alg.units_span; (b) dimension 5 from Sweep.Alg.s3_relation, Sweep.Alg.s3_independent, Sweep.Alg.s3_closed; the isomorphism with ℂ ⊕ M₂(ℂ) is not formalized |
| C10-36 | A | easy | Plaquette holonomy transforms by conjugation | proved: AppIJ.holonomy_gauge |
| C10-37 | A | easy | Hilbert-Schmidt return failure identity | proved: AppIJ.return_failure |
| C10-38 | A | hard | Uniqueness of the frame-invariant quadratic form on the adjoint | proved: Pass2.SU3Form.su3_invariant_form, invariant_form_unique, conj_coords, trace_form (invariance under three unitaries already forces q = c Tr X²) |
| C10-39 | A | hard | Haar second moment for a qutrit | not formalized: Haar moments on S⁵ (second pass, time-boxed: Haar measure on the unit sphere of ℂ³ not formalized) |
| C10-40 | A | medium | Adjoint character formula | proved: AppIJ.adjoint_character (trace of Ad on M₃ = ∣Tr U∣²; −1 on the traceless part is the CI component) |
| C10-41 | A | easy | Averaged return failure and adjoint Wilson coefficient | proved: AppIJ.wilson_coefficient, AppIJ.center_invariance |
| C10-42 | A | easy | Maximal-throughput direct branch K and complement L | proved: AppIJ.throughput_pair, AppIJ.throughput_max |
| C10-43 | A | easy | Frame-rotated Kraus pair | proved: AppIJ.rotated_kraus |
| C10-44 | A | hard | Haar projector moment identities | not formalized: Haar projector moments (premise of C10-45) (second pass, time-boxed: as C10-39) |
| C10-45 | A | easy | Averaged covariant channel and t_8 = 13/14 | proved: AppIJ.averaged_channel (from the C10-44 moments) |
| C10-46 | A | medium | Adjoint generator reproduces t_8 | proved: AppIJ.adjoint_casimir, AppIJ.t8_exponent (given completeness relations) |
| C10-47 | B | easy | Step heat-kernel coupling | proved: AppIJ.heat_kernel_couplings, AppIJ.log_14_13 |
| C10-48 | A | medium | Diamond lattice shortest loops | proved: AppIJ.diamond_girth, AppIJ.diamond_time_square |
| C10-49 | A | medium | Per-site oriented area tensors on D_diamond x Z | not formalized: per-site area tensors (second pass, time-boxed: plaquette area tensors not encoded) |
| C10-50 | A | easy | Diamond primitive cell and volume per site | proved: AppIJ.diamond_cell |
| C10-51 | C | medium | Electric/magnetic coupling matching | premise C |
| C10-52 | A | easy | Isotropy solution | proved: AppIJ.isotropy, AppIJ.isotropy_rho_one |
| C10-53 | B | easy | Graph heat-kernel coupling value | proved: AppIJ.heat_kernel_couplings |
| C10-54 | A | easy | Color and shell operators commute | proved: AppIJ.color_shell_commute |
| C10-55 | A | medium | Thermodynamic-integration form of the centering constant | proved: AppIJ.thermodynamic_integration, AppIJ.hasDerivAt_logZt |
| C10-56 | A | easy | Energy-origin invariance of the centered factor | proved: AppIJ.origin_invariance |
| C10-57 | A | easy | CDT coupling displacement from an N_41 source | proved: AppIJ.cdt_displacement |
| C10-58 | B | medium | Single-cell anchor values | proved (existing): Spine/AppCDE η_* and g brackets |
| C10-59 | A | easy | Orientation parity contributes ln 2 | proved: AppIJ.orientation_ln2 |
| C10-60 | A | easy | Closure-energy orbit count (210) | partial: count AppIJ.sorted_orbits (210); distinct-value claim not formalized |
| C10-61 | B | easy | Uniform-measure collision benchmark | proved: AppIJ.collision_benchmark |
| C10-62 | D | n | Matched-volume compatibility data | D |
| C10-63 | B | medium | Zero-lattice single-cell free energy | B |
| C10-64 | A | easy | Volume displacement from the uncentered tilt | proved: AppIJ.volume_tilt |
| C10-65 | B | easy | Demonstration-point prediction value | proved: AppIJ.demonstration_point |
| C10-66 | D | n | Volume-shift measurement | D |
| C10-67 | A | medium | Ehrenfest slope and concavity in beta | proved: AppIJ.gmean_deriv, AppIJ.variance_nonneg (derivative −N·Var ≤ 0; concavity is the consequence) |
| C10-68 | B | medium | Shuffled-table free energy offset | B |
| C10-69 | B | hard | Induced curvature coupling at cell order | B |
| C10-70 | C | medium | Refresh-model retention law | premise C |
| C10-71 | B | hard | History-weighting ceiling numbers | B |
| C10-72 | A | hard | Gaussian field integration and spanning-tree entropy | not formalized: matrix-tree theorem / det′L (second pass, time-boxed: matrix-tree theorem not in Mathlib) |
| C10-73 | B | easy | Budget saturation mass | B |
| C10-74 | A | medium | Fracture of the unit-shift move graph | proved (existing): AppCDE.MoveGraph.components (48 × 35) |
| C10-75 | D | n | Pinned-defect separations | D |
| C10-76 | A | medium | Maximum-entropy budget operator has no small-momentum pole | proved: AppIJ.budget_operator |
| C10-77 | A | easy | Conservation of the transported free field | proved: AppIJ.transport_conservation |
| C10-78 | D | n | Transport-instrument measurements | D |
| C10-79 | A | easy | Effective action from integrating labels/capacity | proved: AppIJ.effective_action |
| C10-80 | A | medium | Euclidean four-simplex volumes in CDT | partial: (4,1) volume AppIJ.simplex41_volume from base×height; (3,2) volume deferred |
| C10-81 | A | easy | Two-source volume consistency and combined normalization | proved: AppIJ.two_source_volume |
| C10-82 | C | hard | Native bare coupling kappa_0 = 2 ln 2 | premise C; numerics existing AppH1.cell_edge |
| C10-83 | A | hard | Timelike-triangle counting identity | not formalized: CDT timelike-triangle counting (second pass, time-boxed: CDT triangulation counts not encoded) |
| C10-84 | A | easy | Bare-cosmological contribution to Delta | proved: AppIJ.cosmological_delta |
| C10-85 | B | hard | kappa_0, Delta along alpha-tilde and dS-point inversion | B |
| C10-86 | A | easy | Apex height and tick floors | proved: AppIJ.apex_height, AppIJ.apex_numbers |
| C10-87 | B | easy | Event-per-simplex asymmetry alpha-tilde ~ 1.05, n = 3 | B |
| C10-88 | B | hard | Native coupling point | B |
| C10-89 | D | n | Bare-measure phase-grid and volume-ladder results | D |
| C10-90 | B | hard | Area-Regge shape-sector modes and decoupling length | B |
| C10-91 | C | medium | Volume-profile Newton normalization | premise C |
| C10-92 | D | n | Events-per-simplex range | D |
| C10-93 | B | easy | Bulk/cut Newton ratio | B |
| C10-94 | B | easy | Paired calibration a^2/G_0 and m_4 chain | B |
| C10-95 | A | easy | Action-basis rewriting | proved: AppIJ.cdt_displacement |
| C10-96 | B | hard | Curvature-map couplings at alpha = 11.312 and 7 | B |
| C10-97 | B | easy | Volume-equivalent duration | B |
| C10-98 | A | medium | Mixed derivative of log ratio equals covariance | proved (finite-support form): AppH11.mixed_log_derivative |
| C10-99 | A | medium | Finite-duration Newton benchmark and its limit | proved: AppIJ.newton_benchmark |
| C10-100 | A | easy | Minimum-norm held velocity | proved: AppIJ.min_norm_velocity |
| C10-101 | A | medium | Lipschitz lower bound on distance | not formalized: length-space Lipschitz bound (second pass, time-boxed: Lipschitz bound on a length space not formalized) |
| C10-102 | A | easy | Normalization of the sourced partition function | proved: AppIJ.sourced_normalization |
| C10-103 | B | easy | Registered normalization result Q2 | B |
| C10-104 | D | n | Matter-response trace diagnostic interval | D |
| C10-105 | A | easy | Direction-record identity W = (3/2)|V|^2 = 8(1 − |f|^2/16) | Proved: Extensions20261115.DirectionRecord.wilson_identity, Extensions20261115.DirectionRecord.wilson_eq_port, Extensions20261115.DirectionRecord.wilson_eq_direction, Extensions20261115.DirectionRecord.wilson_cos, Extensions20261115.DirectionRecord.direction_weight, Extensions20261115.DirectionRecord.tet_dot. |
| C10-106 | A | easy | Hop as −it σ·V; symmetric component at zero momentum and O(k^2) direction weight | Proved: Extensions20261115.DirectionRecord.hop_eq_sigma_dot, Extensions20261115.DirectionRecord.hop_det, Extensions20261115.DirectionRecord.wilson_zero, Extensions20261115.DirectionRecord.wilson_le_sq (W ≤ (8/3)|k|^2). |
| C10-107 | A | medium | Bloch symbol W/2 of the cell-projector sum and the renewal decay generator | Proved: Extensions20261115.DirectionRecord.record_symbol, Extensions20261115.DirectionRecord.decay_generator, Extensions20261115.DirectionRecord.decay_symbol, Extensions20261115.DirectionRecord.gammaW_eq. Zero-field statement; colour parallel transport is not formalized. |
| C10-108 | B | easy | Bond length d/L_* = 1.0731 and complete-record coefficient γ_W = 0.2683 | Proved: Extensions20261115.ClockCoupling.bond_length_value, Extensions20261115.ClockCoupling.gammaW_value, Extensions20261115.ClockCoupling.dispersion_value, Extensions20261115.ClockCoupling.gammaW_below_dispersion, given the C.8 volume identification at m_4 = 2.3219. |
| C10-109 | C | hard | Identification of the record damping with the Hermitian Wilson mass; 51.15 at r_W = 0.2683 | Premise (many-body realization open) and numerical matching. Proved (2026-12-14): the shared two-mode deficit λs², Extensions20261214.FermionRecord.shared_two, Extensions20261214.FermionRecord.pair_return. The rate bound for one shared renewal (s ≤ 2/g) is a research note, see ledger/NATIVE_RESPONSE_RING_20261214.md. |
| C10-110 | C | medium | Clock attachment of closure records: renewal-triangle and independent-reading completions | Premise: the assignment of record processes is clock data beyond the four closure conditions. Independence at fixed marginals is AppH1.fixed_marginal_kl (existing). The 1.40c speed of the every-change rule is numerical. |
| C10-111 | A | easy | Relaxed link field: admissible background changes preserve the total field and the minimum | Proved: Extensions20261115.ClockCoupling.relaxed_field_invariance. |
| C10-112 | B | hard | Matched inverse couplings for four clock attachments (50.99, 51.04, 52.10, 53.98) and their offsets | Values numerical (02 Research/Native color running 2026-11-10; stiffness, quark and paired-limit calculations), not formalized. Arithmetic of the comparison proved: Extensions20261115.ClockCoupling.independent_row_offsets, Extensions20261115.ClockCoupling.renewal_triangle_offsets, Extensions20261115.ClockCoupling.reference_between. |
| C10-113 | A | easy | Leading-log scale sensitivity Δ ln Λ_3 = −(2π/9) Δα_s^{-1}(μ_*); ratios 4.1 and 0.51 | Proved: Extensions20261115.ClockCoupling.runChain_shift, Extensions20261115.ClockCoupling.scale_sensitivity, Extensions20261115.ClockCoupling.Lambda3_invariant, Extensions20261115.ClockCoupling.scale_ratios, Extensions20261115.ClockCoupling.beta_values. |
| C10-114 | A | easy | Labels on the inversion complex: orientation readings coincide on even rings; tree density ½ ln(27/8) | Proved: Extensions20261115.LabelRing.orientation_even, Extensions20261115.LabelRing.orientation_six, Extensions20261115.LabelRing.orientation_odd, Extensions20261115.LabelRing.tree_density. Ring residuals, correlation length and the diamond determinant integral are numerical, not formalized. |
| C10-115 | A | easy | Count content of the host couplings: κ₀ + 6Δ = 2r ln 2; Δ from the angular amplitude; centring leaves κ₀ + 6Δ fixed | Proved: Extensions20261119.HostCount.logW_counts, Extensions20261119.HostCount.einstein_coefficient, Extensions20261119.HostCount.delta_from_amplitude, Extensions20261119.HostCount.centring_shift, Extensions20261119.HostCount.six_ln_two. Counting identities (Dehn–Sommerville) and the coverage sums S₄₁, S₃₂ are inputs |
| C10-116 | D | n | Volume dependence of the bifurcation line at κ₀ = 2.2 and the host value Δ = 0.326 | data (D): published pseudo-critical values and an unregistered four-slice probe; not formalized |
| C10-117 | C | easy | No flat hinge on the α = 7 host; count form of the full-turn normalization from two sequences of closed histories | proved (count form): Extensions20261213.SingleWeight.remainder_form, Extensions20261213.SingleWeight.two_ratios_fix_coefficients, Extensions20261213.SingleWeight.density_limit, Extensions20261213.SingleWeight.in_host_normalization, Extensions20261213.Reconnection.bulk. Numerical, not formalized: the five wedge angles and the 0.022 rad bound (host_check.py); the two sequences (chains of joins of 12-gons and of 16-gons with (2,8) moves) and their limits 0.8198, 0.7123 |
| C10-118 | A | easy | Auxiliary separation of the occupied hexagon at every positive pinning: γ ≥ J max{ϑ/6, ϑ − 2} | proved (spectral inputs as hypotheses): Extensions20261214.RingMatching.path_lowest, Extensions20261214.RingMatching.cycle_plane_wave, Extensions20261214.RingMatching.cos_pi_div_six_le, Extensions20261214.RingMatching.separation. Interlacing and the anchor-probability comparison are standard and taken as given; numerical check in Ring curvature matching 2026-12-14/coupling.py (sampled gap and anchor overlap). |
| C10-119 | A | medium | Ring curvature and the finite-pinning Wilson comparison: κ_Mδ ≤ E_ϑ ≤ (1 + ε_ϑ)κ_Mδ, ε_ϑ ~ 20/ϑ⁶ | partial: Extensions20261214.RingMatching.F_poly, Extensions20261214.RingMatching.hasDerivAt_F, Extensions20261214.RingMatching.hasDerivAt_F', Extensions20261214.RingMatching.F''_pos. The averaging step, the asymptotic 20/ϑ⁶ and the values 0.296%, 0.00668% are numerical (Ring curvature matching 2026-12-14/check.py). |
| C10-120 | A | hard | Ordinary electric energy at strong pinning: resolvent comparison O(ϑ⁻⁶) | not formalized: resolvent and form estimates; walk weights and the charged-pair spectrum checked numerically (Ring curvature matching 2026-12-14/bare_electric.py). |
| C10-121 | B | easy | Clock normalization of the electric and magnetic coefficients: dκ_E = 2h/r, dκ_M = r/(8h), g² = 2√6 h; β_M = (3r²/16)β_E | proved (identities): Extensions20261214.RingMatching.clock_square, Extensions20261214.RingMatching.common_cone. The heat curvature β_E = (8/3)κ_4h = 13.16049157 and the decimal values are numerical (coupling.py). |
| C10-122 | A | medium | Quartic matching of the ring to the finite-count action and the minimum of fourteen slots | proved: Extensions20261214.RingMatching.adjoint_moments, Extensions20261214.RingMatching.ring_quartic, Extensions20261214.RingMatching.count_quartic, Extensions20261214.RingMatching.vartheta_at_two, Extensions20261214.RingMatching.eta_at_two, Extensions20261214.RingMatching.slot_condition, Extensions20261214.RingMatching.fourteen_slots. Inputs: the monotonicity of ϑ(x) and η(x) on x > 2 (exact symbolic check in coupling.py), the value of β_M and the return-probability bound of I.6. |
| C10-123 | B | easy | Matched values at fourteen slots: ϑ = 0.3326154, a_tJ = 20.30131; Δβ_M = −0.04542296, α⁻¹(1/d) = 47.5945; sixth-order difference 0.001088ε⁶ | numerical (Ring curvature matching 2026-12-14/coupling.py, output coupling_check_2026-12-14.txt); not formalized. |
| C11-01 | A | easy | One-bit fermionic defect entropy | proved: AppKN.one_bit_entropy |
| C11-02 | E | n | Remaining K.1 cross-check list | E |
| C11-03 | A | easy | Count of oriented injective tetrahedral states | proved (existing): EFT.UV.boundaryStates_card |
| C11-04 | B | medium | Admissibility stationarity point eta_* | proved (existing): AppCDE.eta_bracket, ClosureRoot.stationary_existsUnique (unique root) |
| C11-05 | B | medium | Sharing entropy value g_share,eff | proved (existing): ClosureRoot.gshare_bracket, gshare_eq |
| C11-06 | B | easy | Seven-sector history support e^{7g} | proved (existing): AppCDE.dim_eff_values |
| C11-07 | B | easy | Transverse export (2/3)e^{7g} | proved (existing): AppCDE.dim_eff_values |
| C11-08 | B | easy | Baseline substrate length L_*^(0) | proved (existing): AppCDE.L0_value |
| C11-09 | B | hard | Marked-vertex constants zeta_*, Z_e | proved (existing): AppCDE.zeta_rat, Ze_bracket |
| C11-10 | B | easy | Dressed substrate length L_* | proved (existing): AppCDE.Lstar_value |
| C11-11 | B | easy | Induced Newton scale G_* | proved (existing): AppCDE.Gstar_value |
| C11-12 | B | medium | Numerical value of the Joyce closed form | proved given cited input DiamondGreen.WatsonFCC (Watson 1939 fcc integral in AGM form): DiamondGreen.watsonAGM_bounds (AGM value, unconditional), DiamondGreen.Gtet0_eq |
| C11-13 | A | hard | Diamond-lattice Green function equals Joyce value | proved given cited input DiamondGreen.WatsonFCC (Watson 1939 fcc integral in AGM form): DiamondGreen.manuscript_Gtet |
| C11-14 | B | medium | Route covariance spectrum and lambda_1 = (3/4)Var(K^2) | B |
| C11-15 | A | easy | Primitive recoupling spectrum and ratio | proved (existing): AppIJ.route_gram |
| C11-16 | A | easy | Kraus completeness of direct and complementary branches | proved (existing): AppIJ.throughput_pair |
| C11-17 | A | medium | Projective loop-cost representation identity | proved (existing): AppIJ.wilson_coefficient, center_invariance |
| C11-18 | A | hard | Haar channel spectrum | proved (existing): AppIJ.averaged_channel (given Haar moments) |
| C11-19 | B | easy | Heat-kernel step coupling | proved (existing): AppIJ.heat_kernel_couplings |
| C11-20 | B | easy | Diamond blocking factor value | proved (existing): AppIJ.heat_kernel_couplings (√6 bracket) |
| C11-21 | B | easy | Graph heat-kernel coupling | proved (existing): AppIJ.heat_kernel_couplings |
| C11-22 | A | easy | Reduced-alphabet closure variances (one- and two-label exclusions) | proved (existing): GenerationCutoff.one_exclusion_nonconstant, two_exclusion_nonconstant |
| C11-23 | A | easy | Three-label exclusions give zero variance | proved (existing): GenerationCutoff.three_exclusion_constant |
| C11-24 | A | easy | Record-retention normalization | proved (existing): AppFG.Histories.conditional_normalized |
| C11-25 | D | n | Required uplift table | D |
| C11-26 | B | easy | Tau-to-muon residual ratio | proved: AppKN.uplift_ratios |
| C11-27 | B | easy | Newton deficit is twice the length deficit | proved: AppKN.uplift_ratios |
| C11-28 | A | easy | Leading behavior of the exact substrate length | proved: AppKN.substrate_leading; existing AppCDE.log_sq_ratio |
| C11-29 | A | easy | Size of original construction grammar | proved: AppKN.grammar_size |
| C11-30 | D | n | Marked-sector formula menu | D |
| C11-31 | D | n | One-integer routing scan | D |
| C11-32 | C | easy | Phase-cell coefficient relations | premise C |
| C11-33 | D | n | Normalization window from RAR | D |
| C11-34 | A | easy | Only (2 pi)^2 of the compact-volume menu lies in the window | proved: AppKN.phase_cell_window |
| C11-35 | D | n | Alternative abundance-map pulls | D |
| C11-36 | D | n | Probability and Bayes factors for the N selection | D |
| C11-37 | A | easy | Native numbers inside the a_0 window | proved: AppKN.native_numbers_window |
| C11-38 | D | n | Growth-limited kernel window is empty | D |
| C11-39 | A | easy | First-order lag transmission | proved: AppKN.lag_transmission |
| C11-40 | D | n | Lagged-response exclusion | D |
| C11-41 | C | medium | Sound speed of L = f(X) | premise C |
| C11-42 | A | easy | Plateau continuation is gradient-unstable | proved: AppKN.plateau_sound_speed |
| C11-43 | A | easy | Both cap readings sit on the c_s^2 pole | proved: AppKN.cap_readings |
| C11-44 | A | easy | Instantaneous coupling of periodic bounded input | proved: AppKN.instantaneous_coupling |
| C11-45 | A | easy | Einstein-Hilbert normalization conventions | proved: AppKN.eh_conventions |
| C11-46 | A | hard | Matter conservation from the Bianchi identity | proved: Lorentzian.BianchiEvolution.bianchi, Lorentzian.FixedLambda.conserved and Lorentzian.EFT.matter_conservation on a smooth connected Lorentzian chart with Levi-Civita connection, differentiable stress, constant Λ and constant nonzero coupling |
| C11-47 | A | medium | Trace coupling vanishes for classical radiation | proved: AppKN.maxwell_traceless |
| C11-48 | A | easy | Lapse expansion | proved: AppKN.lapse_expansion (explicit 2φ² remainder) |
| C11-49 | A | easy | Conformal factor expansion | proved: Sweep.Alg.conformal_expansion (remainder ≤ 4∣ψ∣³/(1 − 2∣ψ∣)) |
| C11-50 | A | hard | Scalar curvature of a conformally flat 3-metric | proved: Var.conformal_scalar_curvature, christoffel_eq (Γ and R computed from h = e^{2ζ}δ by the coordinate formulas) |
| C11-51 | A | medium | Second-order expansion of N sqrt(h) ^(3)R | proved: Var.adm_density_expansion (N = 1 + εφ, ζ = −εψ − ε²ψ²: N√h ^(3)R = ε·4Δψ + ε²(4φΔψ + 4ψΔψ + 6|∇ψ|²) + O(ε³) with an explicit C|ε|³ bound) |
| C11-52 | A | medium | Integrated-by-parts quadratic form | proved: Var.quad_form_ibp (explicit divergence B = 4φ∇ψ + 4ψ∇ψ), with Var.adm_density_expansion for the c-expansion |
| C11-53 | C | easy | First-order nonrelativistic matter action | premise C |
| C11-54 | A | easy | Reduced two-potential action | E: definition |
| C11-55 | A | medium | Constraint equations | proved: Var.two_potential_Φ, two_potential_Ψ (C² fields, continuous ρ, all compactly supported smooth variations; first variation by Var.gateaux, Var.euler_lagrange) |
| C11-56 | A | hard | Harmonic difference vanishes for isolated sources | proved: Var.harmonic_decay_zero, no_slip (C² harmonic on ℝⁿ, n ≥ 1, tending to 0 at infinity) |
| C11-57 | A | easy | Newton action from substitution | proved: Var.I2_diag, newton_EL |
| C11-58 | A | easy | Pre-variation identification loses a constraint | proved: Var.identification_before_variation (single-field variation: ΔΦ = 4πGρ; independent variation: ΔΨ = 4πGρ and Δ(Φ − Ψ) = 0) |
| C11-59 | A | easy | Field-redefinition coefficient A | proved: AppKN.redefinition_coefficient |
| C11-60 | A | easy | Capacity action in Phi | proved (existing): AppH10.static_capacity |
| C11-61 | A | easy | Off-shell identity I_cap = (2 kappa S_inf/c^2) I_Newton | proved (existing): AppH10.static_capacity |
| C11-62 | A | easy | Unit-normalization invariance | proved: AppKN.unit_normalization |
| C11-63 | A | easy | Unit-normalized representative | proved: AppKN.unit_normalization |
| C11-64 | A | easy | Canonical scalar stress is second order | trivial (O(ρ)·O(ρ) = O(ρ²)); not separately formalized |
| C11-65 | A | easy | Algebraic multiplier routes are empty | proved: AppKN.multiplier_routes |
| C11-66 | A | hard | Warped-product curvature identity | not formalized: warped-product curvature (second pass, time-boxed: as C06-05) |
| C11-67 | A | medium | Angular reduction of the Einstein-Hilbert action | not formalized (warped-product curvature) (second pass, time-boxed: rests on C11-66) |
| C11-68 | A | medium | Reduced spherical action after integration by parts | not formalized (integration by parts on a curved 2-metric) (second pass, time-boxed: needs covariant divergence on a curved 2-metric) |
| C11-69 | A | hard | Extrinsic curvature of a product boundary | not formalized (extrinsic curvature of product boundaries) (second pass, time-boxed: extrinsic curvature of product boundaries not formalized) |
| C11-70 | A | medium | Reduced GHY coefficient | not formalized (GHY reduction) (second pass, time-boxed: rests on C11-69) |
| C11-71 | A | hard | Vacuum Euler-Lagrange equations | not formalized: derivation of the reduced EL equations (second pass, time-boxed: as C06-08) |
| C11-72 | A | medium | Misner-Sharp first integral | proved: AppKN.misner_sharp_conserved (from the vacuum EL equations) |
| C11-73 | A | easy | q_geo in terms of the constant mass | proved: AppKN.qgeo_from_mass; existing EFT.Gravity.qgeo_from_misnerSharp |
| C11-74 | A | hard | Schwarzschild exterior and q_geo = N^2 | proved (existing): BlackHole.vacuum_iff_schwarzschild, schwarzschild_vacuum, lapse_sq_eq_qgeo |
| C11-75 | C | medium | Clock-to-radial ratio gradient | premise C |
| C11-76 | C | easy | Supported shell interior | premise C |
| C11-77 | C | hard | Static lapse equation | premise C |
| C11-78 | A | easy | Equation for q_tau = N^2 | proved: AppKN.lapse_square_equation |
| C11-79 | A | easy | Exact static capacity equation | proved: AppKN.capacity_equation |
| C11-80 | A | easy | Weak-field capacity equation | proved: AppKN.weak_capacity |
| C11-81 | C | easy | ADM lapse equation for q_N | premise C |
| C11-82 | A | medium | Relative-entropy first law | proved: AppKN.relative_first_law (classical/commuting form); O(ε²) from C11-83 |
| C11-83 | A | easy | No linear response from a function of D alone | proved: AppKN.no_linear_response |
| C11-84 | E | n | N.7 boundary claims and boundary functional | E |
| C11-85 | A | medium | Carrier projector idempotence and orthogonality | proved: AppKN.carrier_projector |
| C11-86 | A | easy | Total source preservation | proved: AppKN.source_preservation |
| C11-87 | A | easy | Finite blockwise realization | proved: AppKN.block_average (per block) |
| C11-88 | A | medium | Tower identity for nested carriers | proved: AppKN.carrier_tower |
| C11-89 | A | medium | Kernel reconstruction preserves mass | proved: Sweep.Alg.kernel_mass (Tonelli, nonnegative kernels) |
| C11-90 | A | easy | Interpolation partition of unity | proved: AppKN.partition_unity |
| C11-91 | A | easy | Positive column-stochastic reconstruction | proved: AppKN.column_stochastic |
| C11-92 | A | easy | Tetrahedral face directions | proved (existing): AppCDE.d_dot, frame_sum_zero, frame_identity |
| C11-93 | A | easy | Norm identity on the sum-zero sector | proved: AppKN.sum_zero_norm |
| C11-94 | A | hard | Schur-lemma version | proved (consequence form): Sweep.Alg.invariant_form_scalar (A₄-invariant forms are scalar on the sum-zero subspace) |
| C11-95 | A | easy | Longitudinal/transverse split inherits Z_0 | proved: AppKN.longitudinal_split |
| C11-96 | A | easy | Polar decomposition of the transverse pair | proved: AppKN.polar_kinetic |
| C11-97 | C | easy | Phase-cell Haar volume | premise C |
| C11-98 | A | easy | Varying-frame kinetic expansion | not formalized: varying-frame expansion (second pass, time-boxed: varying-frame expansion not formalized) |
| C11-99 | A | easy | Rank-one quartic coupling matrix | proved: AppKN.rank_one_criterion |
| C11-100 | A | easy | Legendre form of the capacity potential | proved: AppKN.capacity_legendre |
| C11-101 | A | easy | Hessian on the stationary surface is rank one | proved: AppKN.rank_one_hessian |
| C11-102 | A | easy | Explicit Hessian and its consequences | proved: AppKN.rank_one_hessian |
| C11-103 | A | easy | Decoupling of the difference mode | proved: AppKN.difference_mode |
| C11-104 | A | easy | Standalone mass term raises Hessian rank | proved: AppKN.mass_term_rank |
| C11-105 | A | medium | Thermal and coherent single-mode susceptibility | proved: AppKN.thermal_variance, AppKN.coherent_variance (from the factorial moments) |
| C11-106 | A | easy | Susceptibility cancels from the rank-one ratio | proved: AppKN.susceptibility_cancels |
| C11-107 | C | easy | Phase-cell acceleration scale | premise C; ε bracket existing Spine.epsilon_bracket |
| C11-108 | A | easy | Thermal free energy and occupation | proved: AppKN.thermal_occupation |
| C12-01 | A | easy | Derivative of the Q function | proved (chunk 13): Main.Galactic.qint_integrable, Main.Galactic.Qperp_deriv |
| C12-02 | A | medium | Euler-Lagrange equations of the carrier action | partial: Var.carrier_Φ, carrier_Φb (C² Q; see C02-11 for the z = 0 caveat) |
| C12-03 | A | easy | Transverse Poisson equation (spherical-slaved form) | premise C (the C12-02 field equations): Sweep.Alg.transverse_poisson with Main.Galactic.Qperp_deriv |
| C12-04 | A | medium | Spherical sources give the exponential RAR | proved: AppKN.radial_divfree_zero (bounded radial divergence-free field vanishes); RAR form existing GalacticLaw.gObs_thermal |
| C12-05 | A | easy | Saddle-splay is a divergence; integration by parts | proved: AppKN.saddle_splay |
| C12-06 | C | medium | Phi_b equation with director and stiffness | premise C |
| C12-07 | A | medium | Director Euler-Lagrange equation | not formalized: director EL (second pass, time-boxed: director EL with the unit-length constraint (multiplier and projection) not formalized; the unconstrained first-variation theorem is Var.euler_lagrange) |
| C12-08 | A | medium | Radial-director identity | partial (existing): Director.radial_selects_kappa |
| C12-09 | A | easy | Total-Q replacement spoils Newtonian limit | proved: AppKN.total_q_replacement |
| C12-10 | A | medium | Axisymmetric director energy density | not formalized: cylindrical director energy (second pass, time-boxed: cylindrical director energy not formalized) |
| C12-11 | C | easy | Linearized coherence length | premise C |
| C12-12 | B | hard | Milky Way coherence-length and potential-shift numbers | B |
| C12-13 | A | hard | Stock variation of the stiffness energy | not formalized: functional derivative of Green potential (second pass, time-boxed: needs the Newtonian Green function of Δ on ℝ³ (not in Mathlib)) |
| C12-14 | A | easy | Multi-carrier static energy and excess flux | proved (pointwise derivative): Sweep.Alg.constitutive_derivative |
| C12-15 | A | hard | Force from stationary directors and momentum balance | not formalized: envelope theorem in field space (second pass, time-boxed: envelope theorem in field space not formalized) |
| C12-16 | B | hard | MW-LMC force table | B |
| C12-17 | B | hard | Independent reproduction and four results | B |
| C12-18 | B | hard | Single continuous director outcomes | B |
| C12-19 | E | medium | Interface flux argument | E |
| C12-20 | A | easy | Interface order parameter limits and thermal term | proved: AppKN.interface_order |
| C12-21 | C | easy | Stock-amplitude stiffness source | premise C |
| C12-22 | B | hard | Stock-amplitude test table | B |
| C12-23 | B | hard | Stock accelerations and deficit | B |
| C12-24 | D | hard | Milky Way potential benchmark versus c | D |
| C12-25 | B | hard | Satellite stock bounds and dwarf dispersion | B |
| C12-26 | A | easy | External-field flux multiplier | proved: AppKN.flux_multiplier (a_par; m(k) premise C) |
| C12-27 | B | hard | Dwarf dispersion table and c window | B |
| C12-28 | A | easy | CTP influence functional unitarity conditions | proved: AppKN.influence_unitarity |
| C12-29 | A | easy | Quasistatic contact: no-slip metric response | proved: AppKN.no_slip_response (a),(b); (c) premise |
| C12-30 | A | hard | Linear Ward identity from Bianchi; covariance of carrier maps | proved (linear statement): Lorentzian.Symbol.differential_ward, Lorentzian.Symbol.fourier_response and Lorentzian.Symbol.metric_ward on flat spacetime for C³ perturbations. Nonlinear covariance of carrier maps remains a requirement |
| C12-31 | C | hard | Kubo retarded kernel sign and noise kernel | premise C |
| C12-32 | C | medium | Point-mass deep-regime lensing | premise C |
| C12-33 | A | easy | Causal transport: response function and poles | proved: AppKN.causal_transport |
| C12-34 | D | hard | Solar-System nesting and Cassini resolution bound | D |
| C12-35 | A | easy | Static slope of Bose occupation | proved: AppKN.bose_slope |
| C12-36 | A | easy | Two-pole retarded susceptibility | proved: AppKN.two_pole_symbol |
| C12-37 | A | medium | Time-domain kernel, coincident limit, causality | proved: Sweep.Ana.chiR_transform (forward transform), Sweep.Ana.chiR_coincident, Sweep.Ana.chiR_causal, Sweep.Ana.chiR_poles |
| C12-38 | A | easy | Dissipative spectrum and positivity | proved: AppKN.dissipative_spectrum |
| C12-39 | A | medium | Static sum rule | proved: Sweep.Ana.static_sum_rule (all γ, Ω > 0, including γ = Ω), Sweep.Ana.integral_two_pole |
| C12-40 | C | medium | Quantum noise spectrum: parity, positivity, finite variance | premise C |
| C12-41 | A | medium | Variance lower bound | proved: AppKN.x_coth_ge_one (x coth x ≥ 1); combination with the sum rule deferred |
| C12-42 | A | easy | Low-frequency and classical limits | proved: AppKN.low_frequency_limit (exact factorization) |
| C12-43 | C | easy | Fractional acceleration variance | premise C |
| C12-44 | A | easy | Reconstruction preserves positivity and thermal relation | proved: AppKN.reconstruction_positivity |
| C12-45 | A | easy | Exact closure condition | proved: AppKN.exact_closure |
| C12-46 | A | medium | Memory (variation-of-constants) formula | not formalized: variation of constants (second pass, time-boxed: variation-of-constants formula for matrix ODEs not formalized) |
| C12-47 | C | easy | Cofactor reconstruction of the metric from six areas | proved: AppKN.cofactor_reconstruction (premise C: area-ratio formula) |
| C12-48 | A | easy | Differential of g(C) | not formalized: Jacobi formula (second pass, time-boxed: Jacobi formula for d det not formalized in this form) |
| C12-49 | A | medium | DeWitt kinetic matrix: determinant and signature | not formalized: 6×6 DeWitt determinant (second pass, time-boxed: symbolic 6 × 6 DeWitt determinant over g exceeds the simp budget) |
| C12-50 | A | easy | Kasner exact-solution data | proved: AppKN.kasner_exponents (exponents; metric data routine) |
| C12-51 | B | hard | Kasner integration numerics | B |
| C12-52 | B | hard | TOV demonstration solution | B |
| C12-53 | A | medium | Hermiticity of the static Dirac Hamiltonian | not formalized: Dirac Hermiticity (second pass, time-boxed: symmetric Dirac operator with matrix coefficients not formalized; Var.ibp is the scalar integration by parts it needs) |
| C12-54 | A | medium | Configuration-space determinants | not formalized (symbolic DeWitt-supermetric calculus) (second pass, time-boxed: rests on C12-49) |
| C12-55 | A | easy | Measure, half-density, and pattern normalization | proved: AppKN.pattern_normalization |
| C12-56 | A | medium | Weyl symbol of a quadratic kinetic term | not formalized: Weyl symbol (second pass, time-boxed: Weyl quantization not formalized) |
| C12-57 | A | medium | Weyl scalar coefficients | not formalized (symbolic DeWitt-supermetric calculus) (second pass, time-boxed: symbolic DeWitt derivatives not formalized) |
| C12-58 | A | medium | Weyl vs Laplace-Beltrami ordering | not formalized (Weyl and Laplace–Beltrami orderings) (second pass, time-boxed: Weyl and Laplace–Beltrami orderings not formalized) |
| C12-59 | A | hard | Weyl-ordered constraint commutators | not formalized (Weyl quantization on function spaces) (second pass, time-boxed: Weyl-quantized constraint commutators not formalized) |
| C12-60 | A | easy | Two-Killing-direction sector: momenta and DOF count | proved: AppKN.two_killing_sector |
| C12-61 | A | easy | Diffeomorphism generator in the sector | proved: AppKN.two_killing_sector |
| C12-62 | A | medium | Integrated scalar curvature in the sector | not formalized (curvature identity in the sector) (second pass, time-boxed: sector metric curvature identity not formalized) |
| C12-63 | A | hard | Constraint algebra in the sector | not formalized: constraint algebra (second pass, time-boxed: Poisson brackets of the nonlinear sector constraints not formalized) |
| C12-64 | B | hard | Discrete bracket defects and rates | B |
| C12-65 | A | easy | Finite-area Hamiltonian commutator | proved: Sweep.Alg.area_commutator |
| C12-66 | A | medium | Continuous-configuration current | not formalized (operator commutators on half-densities) (second pass, time-boxed: operator commutator on half-densities not formalized) |
| C12-67 | B | hard | Count-current convergence numerics | B |
| C12-68 | A | easy | Graph-lift state counts | proved: AppKN.graph_lift_counts (counts); numerics B |
| C12-69 | B | hard | One-cell reflecting-box spectrum | B |
| C12-70 | A | easy | No derivations on finite commutative function algebras | proved: AppKN.commutator_diag, AppKN.derivation_idempotent |
| C12-71 | A | easy | Volume-shape decomposition | proved: AppKN.volume_shape |
| C12-72 | A | medium | DeWitt line element in volume-shape variables | not formalized (symbolic DeWitt-supermetric calculus) (second pass, time-boxed: DeWitt metric on SPD matrices not formalized) |
| C12-73 | A | medium | Homogeneous Weyl constraint in volume-shape variables | not formalized (Laplace–Beltrami on SL(3)/SO(3)) (second pass, time-boxed: Laplace–Beltrami operator of the DeWitt metric not formalized) |
| C12-74 | A | easy | Flat-density congruence | not formalized (Laplace–Beltrami on SL(3)/SO(3)) (second pass, time-boxed: rests on C12-73) |
| C12-75 | A | hard | Positive rigging form | proved: AppKN.rigging_threshold |
| C12-76 | A | hard | Iwasawa mode frequency and residuals | proved: AppKN.iwasawa_frequency (ω from λ); residuals B |
| C12-77 | A | easy | Cycle products are rephasing invariant | proved: AppKN.cycle_rephasing |
| C12-78 | A | medium | Conformal/shape split of the kinetic matrix | not formalized (symbolic DeWitt-supermetric calculus) (second pass, time-boxed: rests on C12-49) |
| C12-79 | A | easy | Rotated-contour covariance | proved: Sweep.Alg.rotated_contour |
| C12-80 | B | hard | Static source response ratios | B |
| C12-81 | A | hard | Conformal-factor form of the Euclidean action | not formalized (conformal transformation of scalar curvature) (second pass, time-boxed: 4D conformal transformation of scalar curvature not formalized (3D conformally flat case: Var.conformal_scalar_curvature)) |
| C12-82 | A | medium | Gaussian integration of the conformal mode | not formalized (Gaussian integral with general quadratic form) (second pass, time-boxed: Gaussian integral over the nonconstant subspace not formalized) |
| C12-83 | A | easy | Transfer-kernel density cancellation | proved: AppKN.density_cancellation |
| C12-84 | A | medium | Integrated proper clock (Duhamel) and cocycle | not formalized: Duhamel (second pass, time-boxed: as C09-84) |
| C12-85 | A | easy | Flux-norm conservation and half-density reduction | proved: AppKN.flux_conservation, AppKN.herm_form_star |
| C12-86 | A | easy | Scalar transfer is N-isometric | proved: AppKN.n_isometry |
| C12-87 | C | easy | Composite renewal map is an isometry | proved: AppKN.composite_isometry |
| C13-01 | A | easy | Primitive face-map dimension count | proved: AppO.face_map_dims (dimension count; unitarity of the CG isomorphism not formalized) |
| C13-02 | C | hard | Unimodular trace-free field equation | premise (C): unimodular variational restriction; trace-free form taken as input to C13-03 |
| C13-03 | A | easy | Bianchi integration gives Lambda as integration constant | proved: AppO.unimodular_to_einstein, AppO.integration_constant and Lorentzian.EFT.unimodular (trace-free equation plus covariant conservation yields one constant on a connected chart) |
| C13-04 | A | easy | Vacuum-shift decoupling | proved: AppO.vacuum_shift |
| C13-05 | A | easy | Constant-mode projection of the release profile | proved: AppO.constant_mode |
| C13-06 | A | medium | Spatial-average estimator: mean and variance | proved (finite form): AppO.average_mean_var, AppO.average_var_bound (Σ_j v_j∣C_ij∣ ≤ L ⇒ Var ≤ L/V); continuum L¹ version not formalized |
| C13-07 | A | easy | Uniform-clock vacuum homogeneity identity | proved: AppO.clock_homogeneity |
| C13-08 | E | n | Zero-derivative stress of orthogonal history output | premise (E) |
| C13-09 | C | hard | Monopole capacity stress and correction order | premise (C) |
| C13-10 | A | hard | Constrained clock action: field equations | partial: field equations from the action not formalized (variational calculus); stress form used as input by C13-11/13 |
| C13-11 | A | medium | Geodesic flow and exchange from the clock action | proved: AppO.clock_geodesic, AppO.currents_sum and Lorentzian.EFT.capacity_exchange (gradient exchange from the sourced equation with separately conserved ordinary matter). Action variation remains C13-10 |
| C13-12 | A | easy | Composition-preserving drain allocation (uniqueness) | proved: PositiveLedger.common_fractional_drain_unique |
| C13-13 | A | easy | Covariant exchange currents sum to zero | proved: AppO.currents_sum, PositiveLedger.common_drain_conserves |
| C13-14 | A | easy | Common-clock evolution equations | proved: AppO.common_clock |
| C13-15 | A | medium | Invariance of [0,1] for rho_u, R (positivity at boundaries) | proved: AppO.release_positivity (integrating factor, continuous rates), AppO.linear_positivity |
| C13-16 | A | easy | Reallocated fraction ODE | proved: AppO.reallocated_fraction (Ḟ = Γ(1−F)), AppO.fraction_in_unit (F stays in [0,1]) |
| C13-17 | A | easy | Positive finite update conserves composition and positivity | proved: PositiveLedger.step_positive, step_total, step_budget |
| C13-18 | A | easy | Homogeneous background solution (exponential allocation) | proved: PositiveLedger.stock_hasDerivAt, unreleased_hasDerivAt, reallocated_hasDerivAt, component_sum |
| C13-19 | A | easy | Transverse force from vacuum and its vanishing | proved: AppO.transverse_force |
| C13-20 | E | n | Continuity of stock per carrier | premise (E) |
| C13-21 | A | easy | Budget-preserving admissibility projection | proved (finite form): AppO.admissibility_projection |
| C13-22 | A | easy | Contact-target density ratio formula | proved: AppO.target_ratio, AppO.target_mass_deriv, AppO.x_slope |
| C13-23 | A | easy | Nonnegativity for 0 < s <= 2 | proved: AppO.ratio_pos |
| C13-24 | B | easy | Uniform-core sign change | proved: AppO.Num.uniform_core_root (unique positive root in (5.98490122635, 5.98490122645), x₀² in (35.819042685, 35.819042695), ratio vanishes) |
| C13-25 | A | easy | s <= 3 for nonincreasing spherical density | proved: AppO.mass_slope_le_three |
| C13-26 | B | medium | Global lower bound zeta_- | partial: reduction AppO.ratio_ge_three; witness AppO.Num.lower_bound_witness (R₃(6.98708) < −1.531035e-4, so ζ₋ ≥ 1.531035e-4); global minimum not certified |
| C13-27 | B | medium | s -> infinity limiting minimum | not formalized (numerical minimum) (second pass, time-boxed: certified numerical minimization not formalized) |
| C13-28 | A | easy | Change in spherical acceleration under projection | proved: AppO.projection_change |
| C13-29 | A | easy | Bound on /delta g/g/ | proved: AppO.projection_bound |
| C13-30 | B | hard | Plummer projection check | simulation output (not a theorem; reclassified in the second pass): numerical model output |
| C13-31 | A | easy | Circular-orbit kinetic realization | proved: AppO.circular_jeans (Jeans balance); distribution normalization not formalized |
| C13-32 | B | easy | Exponential vs linear budget at full release | proved: AppO.Num.budget_ratio (0.000455 < · < 0.000456), AppO.Num.budget_equality_iff, AppO.Num.budget_value (13.6–13.7 M_b at f_b = 0.157) |
| C13-33 | B | hard | NFW stock vs RAR response agreement | simulation output (not a theorem; reclassified in the second pass): model numerics |
| C13-34 | D | n | LMC reflex estimates | data (D) |
| C13-35 | A | easy | Homogeneous density, vacuum and flatness equations | partial: follows from C13-18 (PositiveLedger) with the Friedmann sum as premise; Stieltjes change of variable not formalized |
| C13-36 | B | easy | Present capacity/baryon ratio | proved: AppO.Num.capacity_baryon_ratio |
| C13-37 | B | easy | Cumulative release vs vacuum fractions by z=2 | not formalized (needs F_rel history values) (second pass, time-boxed: needs the reference F_rel history) |
| C13-38 | A | easy | Late comoving drain | partial: identity is PositiveLedger.stock (a³C̄/B = e^{−ηF}); numbers need F_rel(z=1) |
| C13-39 | A | easy | Total-stock balance along the clock | proved: AppO.stock_balance (differential), AppO.stock_integrated (FTC form) |
| C13-40 | A | easy | Local capacity under common baryon-capacity flow | proved (algebra): AppO.local_capacity, AppO.capacity_contrast |
| C13-41 | A | easy | Density-floor bound on calB | proved: AppO.density_floor (inequality), AppO.Num.density_floor_values |
| C13-42 | B | hard | Nonlinear spherical exhaustion check | simulation output (not a theorem; reclassified in the second pass): numerical model |
| C13-43 | B | medium | Linear-depletion vs positive allocation at fixed history | simulation output (not a theorem; reclassified in the second pass): numerical model |
| C13-44 | A | easy | Effective equation of state | proved: AppO.effective_w, Ledger.active_release_effectiveW_lt_neg_one |
| C13-45 | A | easy | Linear clock constraint | proved: AppO.linear_clock |
| C13-46 | A | hard | Linearized capacity perturbation equations | not formalized (perturbation linearization) (second pass, time-boxed: perturbation linearization not formalized) |
| C13-47 | A | hard | Synchronous-gauge reduction | not formalized (gauge reduction) (second pass, time-boxed: rests on C13-46) |
| C13-48 | A | easy | Conserved-fluid representation | proved: AppO.conserved_fluid |
| C13-49 | A | easy | Radial adjustment preserving angular marginals | proved: AppO.radial_adjustment; RetainedRelaxation.marginal_preserved, RetainedRelaxation.angular_observable_preserved, RetainedRelaxation.relax_nonneg |
| C13-50 | A | medium | Relative-entropy dissipation for radial master equation | proved: AppO.entropy_dissipation (conservation, symmetrized form, ≤ 0) |
| C13-51 | A | medium | Radial flux realization conserves mass | proved (1-D no-flux form): AppO.no_flux_conservation, AppO.stationary_profile |
| C13-52 | A | medium | Energy diffusion at fixed L preserves L-bin mass | proved (1-D no-flux form): AppO.no_flux_conservation |
| C13-53 | A | easy | Protected null space of noise covariance | proved: AppO.protected_null |
| C13-54 | B | hard | Numerical stock-evolution witnesses | simulation output (not a theorem; reclassified in the second pass): simulation output |
| C13-55 | E | n | Dimension ratio does not fix eta | premise (E) |
| C13-56 | C | medium | eta conditional relation | proved (remainder A): AppO.Num.drain_ratio from ClosureStationary; premises (C) as stated |
| C13-57 | B | n | Marked fugacity value | proved: AppCDE.zeta_rat (ζ* ∈ (0.005123584484, 0.005123584486)) |
| C13-58 | A | easy | Normalized-probability cancellation of extensive constant | proved: AppO.constant_cancels |
| C13-59 | E | n | Initial condition rho_{Lambda,i} = 0 | premise (E) |
| C13-60 | C | hard | Recruitment reading: unsmoothed committed-field variance and caustic probability | premise (C) |
| C13-61 | A | easy | Identity-free record overlap | proved: AppO.identity_free_record |
| C13-62 | B | easy | Stream separation time | proved: AppO.Num.stream_separation |
| C13-63 | A | easy | Fresh-draw kernel | proved: AppO.fresh_draw |
| C13-64 | B | easy | Conditional IID square-root-record decoherence timing | proved (conditional arithmetic): AppO.Num.decoherence_time; record instrument, IID overlap law and Renyi-half exponent are supplied inputs |
| C13-65 | B | easy | Early-release bound at z=15 | proved: AppO.Num.early_release (factor 17.6–17.7) |
| C13-66 | C | n | Potential-dependent vertex shift | premise (C) |
| C13-67 | C | n | Running a_0 | premise (C) |
| C13-68 | B | easy | Reionization rerouting increments | partial: AppO.Num.reionization_increments (x_ion = 1 values 2.686, 5.156, 7.83); x_ion not given in the text (PAPER_ISSUES) |
| C13-69 | A | easy | Conditional-entropy mixing fraction | proved: AppO.mixing_fraction, AppO.mixing_zero_of_function, AppO.H_le_joint (uses AppFG.Info.subadditive) |
| C13-70 | A | easy | Cumulative mixing kernel and delayed convolution | definitions; ω identity is C13-35 |
| C13-71 | E | n | Delayed release favours later epochs | premise (E) |
| C13-72 | A | medium | Memory kernel: conditional entropy strictly below share for a > 0 | proved: AppO.memory_not_product (joint law not product ⇒ I > 0 by AppFG.Info.subadditive_eq_iff) |
| C13-73 | C | easy | Full rerouting coefficient | premise (C) |
| C13-74 | C | easy | Additive pricing fixes released fraction | proved (given the C premise): AppO.additive_pricing via AppFG.Born.born |
| C13-75 | B | easy | Poisson coverage estimate | simulation output (not a theorem; reclassified in the second pass): inputs missing |
| C13-76 | A | easy | Absorbing first-entry fraction | proved: AppO.absorbing_first_entry (monotonicity); Monte Carlo values not formalized |
| C13-77 | A | hard | Closed-cohort mutual-information dissipation | not formalized (PDE dissipation) |
| C13-78 | A | medium | Bounded, nondecreasing resolved kernel | proved (given C13-77): AppO.resolved_kernel |
| C13-79 | A | easy | Coarse partition counterexample | proved: AppO.coarse_partition |
| C13-80 | A | easy | Complete-reset decomposition | proved: AppO.reset_decomposition (maximality of e not formalized) |
| C13-81 | A | medium | Reset coefficient monotone under post-processing and bounded by K_mix | partial: AppO.reset_monotone (post-processing); bound e(K) ≤ K_mix not formalized |
| C13-82 | B | easy | Binary symmetric channel example | proved: AppO.Num.bsc_entropies, AppO.Num.bsc_values |
| C13-83 | A | easy | Virial dynamical time | proved: AppO.virial_time |
| C13-84 | D | n | Approximate PPF likelihood results | data (D) |
| C13-85 | B | easy | Matched direct-perturbation chi^2 table | proved: AppO.Num.chi2_rows (arithmetic only) |
| C13-86 | B | hard | Reference-split invariance numerics | simulation output (not a theorem; reclassified in the second pass): numerics |
| C13-87 | D | n | Self-gravitating SPH measurement of K_mix | data (D) |
| C13-88 | B | easy | Virial temperature at 14 km/s | proved: AppO.Num.virial_temperature |
| C13-89 | A | easy | Large-scale release bias definitions | proved: AppO.hazard_cancels |
| C13-90 | A | easy | Release isometry | proved: AppO.release_isometry (block form; ancilla orthogonality encoded in the block sum) |
| C13-91 | A | easy | Reference decoupling after renewal | proved: AppH11.replace_tensor |
| C13-92 | A | easy | Conditional normalization formula | definitions (restatement of C13-35) |
| C13-93 | A | easy | Label cap sum | proved: AppO.label_cap |
| C13-94 | E | n | Formation energy balance | premise (E) |
| C13-95 | A | easy | Formation isometry | proved: AppO.formation_isometry |
| C13-96 | B | medium | Pair abundance and annihilation rate at k_B T = m_e c^2 | simulation output (not a theorem; reclassified in the second pass): inputs missing |
| C13-97 | B | easy | Formation-epoch radiation debit and recurrence margin | proved with correction: AppO.Num.recurrence_margin gives e^{9.1 g} ∈ (2.0e29, 2.2e29), not 3e29 (PAPER_ISSUES); 1.0024/ε ∈ (5.33, 5.335) |
| C13-98 | A | medium | Clock deficit monotonicity | proved: AppO.reverse_cauchy_schwarz, AppO.deficit_rate, AppO.deficit_persists |
| C13-99 | C | easy | No-late-recruitment theorem | proved (invariant part): AppO.no_late_recruitment; premises (i)-(vi) (C) |
| C13-100 | B | easy | Formation energy per baryon | proved: AppO.formation_energy (4.99 < m_pc²/ε < 5.00) |
| C14-01 | A | easy | Recovery map for an isometric channel | proved: AppP.recovery_map (R∘C = id, trace preserving), AppP.renewal_tp; complete positivity of R not formalized |
| C14-02 | A | medium | Isometry invariance of distinguishability measures | partial: AppP.isometry_powers (Tr((VAV†)^{n+1}) = Tr(A^{n+1}), so nonzero spectra coincide), AppP.isometry_difference; trace norm/fidelity/Umegaki invariance not formalized |
| C14-03 | A | easy | Spectrum of the rank-one renewal kernel | proved: AppP.Kstar_idem, AppP.Kstar_spectrum (eigenvalues in {0,1}, Tr = 1, 1-eigenvectors constant), AppP.Kstar_charpoly_eval (det(tI − K*) = t^{n−1}(t − 1) for t ≠ 0) |
| C14-04 | A | easy | Independence of descendant from ancestor; vanishing Kesten-Stigum quantity | proved: AppP.descendant_independent |
| C14-05 | A | hard | Cited reconstruction threshold for 3-state and 4-state broadcasting | cited (not proved in text) |
| C14-06 | A | easy | Cumulative history dimension | proved: AppP.history_dimension |
| C14-07 | A | easy | Visibility-source identity (fixed-type) | proved: AppP.visibility_source |
| C14-08 | B | medium | Numerical range of the seven channel costs | not formalized (ensemble numerics) (second pass, time-boxed: ensemble functionals at η_* need certified exponential sums over the 1680 states) |
| C14-09 | A | easy | Isotropic benchmark average | proved: AppP.isotropic_benchmark |
| C14-10 | A | easy | Jensen inequality for the averaged log cost | proved: AppP.jensen_cost (inequality and equality case) |
| C14-11 | B | medium | Jensen excess and marginal anisotropy (numerical) | not formalized (ensemble numerics) (second pass, time-boxed: as C14-08) |
| C14-12 | A | easy | Entropy-decomposition identity for a conditioned Gibbs distribution | proved: AppP.entropy_decomposition (any law Q) |
| C14-13 | A | easy | Sufficiency of the one-bit defect statistic | proved: AppP.one_bit_sufficient |
| C14-14 | A | easy | Square-root overlap | proved: AppP.sqrt_overlap |
| C14-15 | A | easy | Projective form of the source cost | proved: AppP.projective_cost |
| C14-16 | B | easy | Isotropic Fubini-Study angle | proved: AppP.Num.isotropic_angle (0.387595 < θ < 0.387605) |
| C14-17 | A | easy | Overlap of N independent records | proved: AppP.record_overlap_power |
| C14-18 | A | easy | Positivity of defect information (contrapositive) | proved: AppP.defect_positive |
| C14-19 | B | medium | Perimeter record from joint face admissibility (numerical) | not formalized (ensemble numerics) (second pass, time-boxed: as C14-08) |
| C14-20 | A | easy | Count of injective face assignments | proved: AppP.injective_count (card (Fin 4 ↪ Fin 7) = 840) |
| C14-21 | B | medium | Face entropies and mutual information of the square-root vacuum | not formalized (ensemble numerics) (second pass, time-boxed: von Neumann entropies of reduced states at η_* not certified) |
| C14-22 | B | medium | Defect-response table (numerical) | not formalized (ensemble numerics) (second pass, time-boxed: as C14-21) |
| C14-23 | B | easy | Comparative inequalities drawn from the table | not formalized (depends on C14-22 table) (second pass, time-boxed: rests on C14-21, C14-22) |
| C14-24 | A | easy | Infinite relative entropy between distinct pure states; finite dephased value | partial: (a) AppP.distinct_pure_support (support not nested); (b) is C14-07; (c) not formalized |
| C14-25 | C | easy | Union bound for false durable records | proved (given the C premise): AppP.union_bound, AppP.union_threshold |
| C14-26 | C | easy | Trial budget | proved (arithmetic): AppP.Num.trial_budget (10^243 < e^560 < 10^244); premise (C) |
| C14-27 | B | easy | Energy scale of the critical record content | proved: AppP.Num.critical_energy |
| C14-28 | B | medium | Native-locality toy-model numbers (exploratory) | exploratory (excluded by the text) |
| C14-29 | A | medium | Second-order expansion of mutual information under fixed-marginal distortion | proved: AppP.Exp.marginals, AppP.Exp.second_order (explicit cubic remainder 4Σw∣Dε∣³ for ∣Dε∣ ≤ 1/2) |
| C14-30 | A | easy | Exact monotonicity and convexity on the positive affine family | proved: AppP.Exp.first_derivative, first_derivative_nonneg, second_derivative |
| C14-31 | A | easy | Monotonicity of total history information | proved: AppP.Exp.total_history_monotone (O(ε³) clause is C14-29) |
| C14-32 | A | medium | Fubini-Study (Bhattacharyya) distance expansion | proved (quantitative): AppP.Exp.bhattacharyya, AppP.Exp.fubini_study_expansion (∣d² − (D²/4)S∣ ≤ 2∣R∣ + c(1 − BC)²) |
| C14-33 | A | medium | Mutual information equals twice the squared projective distance | proved (quantitative): AppP.Exp.info_twice_distance with C14-29/32 remainders |
| C14-34 | A | medium | Pair-generator Lie closure is sl(16) / su(16) | partial: Pass2.LieJJ.L_eq_traceless, generates_sl16 (complex form: the Lie algebra generated by the nine X ⊗ Y is 𝔰𝔩(16, ℂ), via kernel-checked bracket certificates and Pass2.SlGen.traceless_mem); the real form su(16) by complexification is not formalized |
| C14-35 | A | easy | Modular rank certifies rational rank; dimension exclusions | proved: AppP.modular_rank, AppP.dimension_exclusions |
| C14-36 | A | medium | Matching operator spans all nine bilinears | not formalized (span of SO(3) and Lie closure) (second pass, time-boxed: span of SO(3) in M₃(ℝ) argument not formalized) |
| C14-37 | A | easy | Local stability of full Lie rank | proved: AppP.full_rank_stable |
| C14-38 | A | easy | Spectral form of the matching operator on the retained complement | proved (ladder basis, similarity-invariant): AppP.Spin.minpoly_M, eigen_relations, resolution, multiplicities (7,5,3,1), total_spin (Q = 6 − J²/2), ladder_comm, kr_eq |
| C14-39 | A | medium | Compressed rotations close to so(9) | not formalized (Lie closure) (second pass, time-boxed: so(9) realization of the compressed spin generators not formalized) |
| C14-40 | A | easy | Frequency operator and relative-phase generator | proved: AppP.phase_generator, AppP.frequencies_distinct |
| C14-41 | A | hard | so(9) plus one traceless symmetric generator gives su(9) | not formalized (SO(9) irreducibility of Sym₀) (second pass, time-boxed: irreducibility of Sym₀(9) under SO(9) not formalized) |
| C14-42 | A | easy | Diagonal-bridge obstruction | proved: AppP.lie_closure_commutes (centralizer is a Lie subalgebra), AppP.bridge_generators_commute |
| C14-43 | A | medium | Tensor-product Lie generation lemma | proved: Pass2.LieTensor.gen_eq_sl, tensor_generation, ideal_all (Lie(𝔰𝔩(m) ⊗ I, I ⊗ 𝔰𝔩(n), A ⊗ B) = 𝔰𝔩(mn) for nonzero traceless A, B; elementary simplicity of 𝔰𝔩(m)) |
| C14-44 | A | easy | Three-slot algebra sl(64) | proved: Pass2.LieTensor.three_slot (Lie(𝔰𝔩(16)₁₂, 𝔰𝔩(4)₃, H₂ ⊗ H₃) = 𝔰𝔩(64), from C14-43; no modular rank computation needed) |
| C14-45 | A | medium | Network controllability by spanning-tree induction | not formalized (depends on C14-43) (second pass, time-boxed: spanning-tree induction on (ℂ⁴)^{⊗N} not formalized; the one-step lemma is Pass2.LieTensor.tensor_generation) |
| C14-46 | C | easy | Electron-anchor record energy per nat | proved: AppP.Num.electron_record_energy (0.73721–0.73722 MeV/nat); premise (C) |
| C14-47 | A | easy | Bridge operator H and its projected factorization | proved: AppP.projected_factorization |
| C14-48 | A | easy | Spectral data of A_R, A_L | proved except rank: AppP.Spin.bridge_traces (P_Q² = P_Q, Tr P_Q = 9, Tr A = 0, Tr A² = 38), AppP.Spin.not_local; rank 8 not formalized |
| C14-49 | A | medium | Operator norm of the bridge | partial: AppP.Spin.WR_chain/WL_chain (annihilating polynomial A(5A²−41)(A²−4)(25A⁴−170A²+49) = 0), AppP.Spin.eigen_root_bound (μ² ≤ 41/5); attainment and op-norm identity not formalized |
| C14-50 | A | medium | Two retained marks: su(81) | partial: Pass2.Bridge81.bridge_generates, AR_eq, AL_eq (complex form: Lie(𝔰𝔩(9) ⊗ I, I ⊗ 𝔰𝔩(9), A_R ⊗ A_L) = 𝔰𝔩(81) in H_mark coordinates of Q); the real form su(81) is not formalized |
| C14-51 | C | medium | Connected marked network: su(9^N) | premise (C) |
| C14-52 | A | medium | Data-processing bound on gate-measure information | proved: AppP.data_processing (finite G), AppP.log_sum |
| C14-53 | A | easy | Occupancy record indistinguishability | proved: AppO.identity_free_record (C13-61) |
| C14-54 | A | easy | Mixing fraction is in [0,1] | proved: AppO.mixing_fraction (C13-69) |
| C14-55 | C | n | Marked accumulation law (definitional) | premise (C) |
| C14-56 | B | medium | PPF benchmark calibration values | simulation output (not a theorem; reclassified in the second pass): inputs |
| C14-57 | A | easy | Normalized record-strand energy | proved: AppP.record_strand_energy |
| C14-58 | B | medium | Mean closure energy at η_* | proved to 9 decimals: AppP.Num.mean_closure_energy (⟨K²⟩ = 3/(2η*) ∈ (50.2229154252, 50.2229154257)); the 10th decimal is not fixed by the η* bracket |
| C14-59 | C | easy | Drain coefficient equals η_* | proved (remainder): AppO.Num.drain_ratio; premise (C) |
| C14-60 | C | easy | Monotone dark-energy ledger | proved: AppP.dark_ledger_monotone |
| C14-61 | B | easy | Thermal-scale thresholds | proved: AppP.Num.thermal_thresholds |
| C14-62 | B | easy | Electron-positron creation weight at T_dS | proved: AppP.Num.thermal_thresholds |
| C14-63 | B | easy | de Sitter temperature and entropy | proved with stated inputs: AppP.Num.de_sitter_numbers (Planck-2018 H₀ = 67.36, Ω_Λ = 0.6847) |
| C14-64 | C | easy | Written history exceeds de Sitter entropy | corrected: AppP.Num.history_vs_desitter gives 10^243/3.3e122 ∈ (3.0, 3.1)·10^120 < 10^121 (PAPER_ISSUES); (a) premise; (c) inputs missing |
| C14-65 | C | easy | Horizon cut entropy via channel-area normalization | proved: AppP.horizon_cut (with Spine.channel_area) |
| C14-66 | B | easy | Hubble-volume cell count and closure-register entropy | proved: AppP.Num.hubble_register |
| C14-67 | C | easy | History factor commutes with the local action | proved: AppP.history_commutes |
| C14-68 | A | hard | Relative-entropy contraction under a channel with fixed point | not formalized (quantum data processing) (second pass, time-boxed: quantum data processing inequality not in Mathlib) |
| C14-69 | A | medium | Renewal as a one-step H-theorem | partial: classical form via AppP.data_processing / log_sum (D ≥ 0); quantum Klein inequality not formalized |
| C14-70 | A | medium | Microcanonical form and entropy increase | not formalized (matrix logarithm) (second pass, time-boxed: matrix logarithm and relative entropy not formalized) |
| C14-71 | A | hard | Primitivity implies geometric convergence | not formalized (quantum Perron-Frobenius) (second pass, time-boxed: quantum Perron–Frobenius theorem not in Mathlib) |
| C14-72 | A | easy | Aperiodicity from a positive-definite Kraus operator | partial: (a) AppP.Num.no_event_kraus; (b) not formalized |
| C14-73 | A | easy | Spin-3/2 pair channel: commutant dimensions and gap | partial: (a) Pass2.PairGen.bilinear_commutant (commutant of {J_a ⊗ J_b} is C·I); (c) Pass2.DiagCommutant.jzz_commutant, jzz_support_card (48); (b) dimension 8 and (d) channel not formalized |
| C14-74 | A | easy | Lower bound on K² over injective assignments | proved: AppP.Num.K2_floor (pair sum ≤ 11 by kernel enumeration, equality cases); also EFT.UV.quantumK2R_lower |
| C14-75 | A | medium | Intertwiner space dimension and vanishing transported bilinears | partial: (a) Pass2.RealForms.four_slot_weights (weight multiplicities 44 and 40; dim = 44 − 40 via the character formula, not formalized); (b) Sweep.Alg.projected_vector_zero |
| C14-76 | C | easy | Gauge factorization (premise) | premise (C) |
| C14-77 | A | easy | Mirror gluing as a π rotation and the product angle | proved: AppP.Num.mirror_rotation, product_angle, gluing_angle_degrees (141.055° < θ < 141.065°) |
| C14-78 | A | medium | Irrationality of the gluing angle | proved: AppP.Num.gluing_angle_irrational (Niven) |
| C14-79 | A | hard | Density of gluing products in SO(3) | not formalized (density in SO(3)) |
| C14-80 | A | medium | Face-pair and two-pair commutants; irreducibility on networks | not formalized (second pass, time-boxed): the gate algebra of the four native gluings is not encoded as matrices in the library; scope (31 Oct): the unrestricted-tensor-product commutants are math claims; P.8 no longer uses them for an arrow theorem. On the injective closure code, code-preserving face bilinears give 576 sectors on two glued cells and intra-cell exchange joins them |
| C14-81 | C | hard | Finite-network arrow theorem | withdrawn (domain, 31 Oct): the persistent sector's reduced channel is unitary by the H.11 renewal identity, so primitivity on the present register is replaced by the one-tick renewal H-theorem (C14-69) and case-by-case irreducibility of record-writing couplings (P.8); the arrow is restated as renewal H-theorem + export orientation + record growth and typicality + record root |
| C14-82 | A | easy | Non-reuse: history dimension lower bound | proved: AppP.non_reuse |
| C14-83 | A | easy | Record root: bound on recoverable past layers | proved: AppP.record_root; Born-weight form AppP.record_root_born (31 Oct: P.9 bounds the past by the surprisal of the present record, N <= K_R / ln(1/p_max); the finite-capacity premise is equivalent to a finite past and is no longer used) |
| C14-84 | A | easy | Occupation conservation for the dressing Hamiltonian | proved: AppP.occupation_conserved |
| C14-85 | C | easy | Absorbing zero-defect sector | premise (C); invariance form as AppO.no_late_recruitment |
| C14-86 | C | easy | False-record probability bound | proved (given premises): AppP.false_record_min |
| C14-87 | A | medium | Finite shell recurrence factor and Gaussian overlap | proved (pieces): AppIJ.kac_mean (return-time factor = card), AppIJ.gaussian_ladder (q^{N²}); finite reversible register: FiniteRenewal.finite_register_reproduces |
| C14-88 | A | hard | Mixing and reset audit (O.12) | partial: see C13-77, C13-78, C13-81 |
| C14-89 | B | medium | Label-ledger enumeration (O.15) | not formalized (finite state machine of O.15) (second pass, time-boxed: label-ledger BFS not encoded) |
| C14-90 | D | n | Tied-abundance likelihood fit | data (D) |
| C14-91 | D | n | Linear lensing comparison | data (D) |
| C14-92 | E | n | Lepton-ladder sealed conjecture | conjecture (E) |
| C14-93 | B | medium | Miscellaneous reproduced numbers in the register | simulation output (not a theorem; reclassified in the second pass): miscellaneous numerics |
| C15-01 | A | medium | Face-mismatch operator eigenvalue on coupled irreps | proved (ladder basis): Q_f = 9/4 − J_L·J_R, AppP.Spin.total_spin (Q = 6 − J²/2), minpoly_M |
| C15-02 | A | medium | Spectral decomposition and kernel of Q_f | proved (ladder basis): AppP.Spin.resolution, eigen_relations, multiplicities (Q = 6P₀ + 5P₁ + 3P₂, kernel J = 3, dim 7) |
| C15-03 | A | medium | Clebsch-Gordan decomposition and dimensions 7 and 9 | proved (dimensions): AppP.Spin.multiplicities (1, 3, 5, 7), AppP.Spin.bridge_traces (Tr P_Q = 9) |
| C15-04 | A | easy | Matching transfer and its limit | proved: Sweep.SpinPair.transfer_formula, transfer_limit |
| C15-05 | A | medium | Marked present/history representation is multiplicity free | proved (multiplicities): AppQ.W.spin1_pair (V₁⊗V₁ spectrum 4, −4, −8 with multiplicities 5, 3, 1), ladder1; equivariant isomorphism to Q_cap not formalized |
| C15-06 | A | easy | Lower bound K^2 >= 122/3 | proved: AppP.Num.K2_floor, AppQ.K2_equality (equality only for {0,1,2,3}, {−3,−2,−1,0}) |
| C15-07 | C | easy | Same-factor impossibility | proved (remainder): AppQ.same_factor, AppQ.gibbs_constant; premise (C) |
| C15-08 | A | easy | Injective port count | proved: AppP.injective_count |
| C15-09 | A | easy | Capacity observables commute with geometric gauge action | proved: AppQ.capacity_commutes |
| C15-10 | A | medium | Schur form of the one-cell lock | proved: Pass2.Schur.lock_unique, phase_of_unitary (via Pass2.Schur.schur_ladder, schur_similar) |
| C15-11 | A | medium | Blockwise uniqueness of locks on Q_cap | proved: Pass2.Schur.block_phases (equivariant unitary on V₀ ⊕ V₁ ⊕ V₂ is diag(e^{iφ₀}I₁, e^{iφ₁}I₃, e^{iφ₂}I₅); commutant by Pass2.Schur.block_commutant) |
| C15-12 | A | medium | Multiplicity one of the top spin in tensor powers | partial: AppQ.W.top_weight (top weight 3N occurs once, nothing above, all N); the weight-to-multiplicity step is standard SU(2) theory, not formalized |
| C15-13 | A | hard | Equivariant lock under maximal blocking (Lemma) | not formalized (second pass, time-boxed): as C04-51; the scalar step on V_{3N} is Pass2.Schur.schur_ladder, schur_similar |
| C15-14 | A | hard | Coherent-state blocking | not formalized (coherent states) (second pass, time-boxed: as C03-26) |
| C15-15 | A | easy | Relational-frame covariance of K^2(R) | proved: AppQ.frame_covariance |
| C15-16 | A | easy | Frame-independent ranks and spectra (840, 1680) | proved: AppQ.frame_invariance (rank, trace) |
| C15-17 | A | easy | Weighted trace invariance | proved: AppQ.frame_invariance (Tr[P e^{−ηK}] invariant, via Matrix.exp_conj) |
| C15-18 | A | easy | Tetrahedral witness identity | proved: AppQ.witness_identity |
| C15-19 | A | easy | K^2 = label variance + one third of witness norm | proved: AppQ.witness_K2 |
| C15-20 | A | medium | Equilibrium transfer projector Pi_* | proved: AppQ.transfer_projector (idempotent, self-adjoint, positive definite form) |
| C15-21 | A | hard | Rigging-map lift and physical-space isomorphism | not formalized (rigging-map quotient) |
| C15-22 | E | n | Vacuum amplitude factorization | premise (E) |
| C15-23 | A | easy | Homogeneous potential of Gamma_f | proved: AppQ.potential_form |
| C15-24 | A | easy | Unique homogeneous minimum on V_3 | proved: AppQ.potential_minimum (bound and equality case) |
| C15-25 | A | easy | Relative masses 6 kappa, 5 kappa, 3 kappa | proved: AppQ.relative_masses |
| C15-26 | A | easy | Fresh-state amplitude squares to Gibbs weight | proved: AppQ.fresh_amplitude |
| C15-27 | E | n | Marked incidence Gram matrix I_9 | premise (E) |
| C15-28 | A | easy | Marked Hessian is the push-forward of the Q-restricted Hessian | proved: AppQ.hessian_pushforward |
| C15-29 | A | easy | Frame connection is antisymmetric | proved: AppQ.frame_connection_antisymm, AppQ.constraint_derivative |
| C15-30 | A | medium | Exact orthogonal kinetic decomposition | proved: Pass2.Kinetic.kinetic_split (|∂φ|² = |∂d + A d|² + |B d|² for any L with L Lᵀ = I, A = L ∂Lᵀ, B = P₃ ∂Lᵀ; one direction μ) |
| C15-31 | C | medium | Lie closure gives su(9) | not formalized (Lie closure; same as C14-41) (second pass, time-boxed: as C14-41) |
| C15-32 | A | easy | Return contraction norm and pair count | proved: AppQ.return_contraction |
| C15-33 | B | easy | Marked vertex weight zeta_* | proved: Spine.zeta definition and AppCDE.zeta_rat (ζ* ∈ (0.005123584484, 0.005123584486)) |
| C15-34 | B | medium | Sharing entropy split g_share,eff = 4 ln 2 + S(sigma) | proved (split): AppQ.sharing_split (H = 4 ln 2 + H(P) + ln 3); total via ClosureRoot.gshare_bracket (7.4198000220, 7.4198000250) |
| C15-35 | B | medium | Value of eta_* and stationarity equation | proved: ClosureRoot.stationary_exists, stationary_unique, stationary_bracket (η* ∈ (0.0298668443934, 0.0298668443936)) |
| C15-36 | C | easy | Cadence and length from the electron anchor | premise (C); formula as AppCDE.Lstar |
| C15-37 | C | easy | Identity-free capacity cannot distinguish streams | proved (remainder): AppO.identity_free_record; premise (C) |
| C15-38 | C | medium | Partial-memory kernels have conditional entropy below g; unit rerouting | proved (A part): AppO.memory_not_product with AppFG.Info.subadditive_eq_iff; premise (C) |
| C15-39 | A | easy | Normalized source dilation is an isometry | proved: AppO.release_isometry |
| C15-40 | C | easy | Drain share equals eta_* | proved (remainder): AppO.Num.drain_ratio; premise (C) |
| C15-41 | A | easy | Encoded capacity space and its dimension | proved (counts): AppQ.encoded_counts, AppP.injective_count; explicit bijection not formalized |
| C15-42 | A | easy | Closure value depends only on the unordered set | proved: AppQ.K2_perm |
| C15-43 | A | medium | S_4 character identity and equivariant encoding | partial: Pass2.Kinetic.s4_characters (characters agree on the five classes: 48, 0, 0, 0, 0); isomorphism from equal characters (character theory of S₄) not formalized |
| C15-44 | A | easy | Encoded local density matrix preserves microstate probabilities | proved: AppQ.encoded_cell |
| C15-45 | A | medium | Cut entropy of coherent bonds | partial: AppQ.W.product_entropy, AppQ.W.cut_bond (classical additivity, ln 2 per cut bond); von Neumann version not formalized |
| C15-46 | C | easy | Closure value of an unordered label set | premise (C) |
| C15-47 | A | easy | Bond Hamiltonian spectrum and unique coherent ground state | proved: AppQ.Fock.car, He_explicit, bond_spectrum (spectrum {0,1,1,2}, unique coherent ground state) |
| C15-48 | A | easy | Separable mixture has the same local marginals | proved: AppQ.Fock.separable_vs_coherent |
| C15-49 | A | easy | Joint renewal marginals | proved: AppQ.Fock.purification_marginal, AppP.renewal_tp |
| C15-50 | A | easy | Absolute angular semigroup normalization | proved: AppQ.hinge_semigroup; forced by flat subdivision: Extensions20261119.AngularRule.flat_subdivision_fixes_rule, Extensions20261119.AngularRule.rule_satisfies, Extensions20261119.AngularRule.bFlat_eq_bH; corner-trace saturation: Extensions20261126.CornerBoost.channel_full_turn, Extensions20261126.CornerBoost.sector_replica_iff, Extensions20261126.CornerBoost.level_contributes_one; as the second commitment for one bond: Extensions20261213.SingleWeight.commitment_fixes_rule |
| C15-51 | A | easy | Hinge trace and deficit weight | proved: AppQ.hinge_trace |
| C15-52 | A | easy | Replica traces | proved: AppQ.replica_traces |
| C15-53 | C | easy | Bare channel-area relation hbar G_0/c^3 = A_ch/(4 ln 2) | proved (algebra): AppQ.channel_area_relation; premises (C) |
| C15-54 | A | easy | Additive flux area and its ratio to the LQG eigenvalue | proved: AppQ.flux_area, Spine.area_blocking |
| C15-55 | C | easy | G_0/G_* = 6 pi gamma / ln 2 | proved: AppQ.matched_immirzi; premise (C) |
| C15-56 | A | easy | Matched Barbero-Immirzi value | proved: AppQ.matched_immirzi, Spine.channel_area |
| C15-57 | B | easy | C.8 calibration numbers are mutually consistent | proved: AppQ.W.calibration_numbers |
| C15-58 | A | medium | Symmetric count states and collective raising operator | not formalized (symmetric count states) (second pass, time-boxed: Dicke-state ladder for general M not formalized) |
| C15-59 | A | medium | Flat count ground state with diagonal correction | proved (quadratic form): AppQ.Fock.tri_sum_squares, flat_ground_state; spin-sector matrix identification not formalized |
| C15-60 | B | medium | First count gap values | not formalized (numerics) (second pass, time-boxed: eigenvalue numerics, not a theorem) |
| C15-61 | B | hard | TT count-oscillator gap ratios | simulation output (not a theorem; reclassified in the second pass): numerics |
| C15-62 | A | easy | Aggregate count entropy is logarithmic | proved: AppIJ.entropy_le_log_card |
| C15-63 | A | easy | Frame-covariant transport intertwines | proved: AppQ.transport_intertwines |
| C15-64 | A | easy | Two-direction decomposition of K^{AB} | proved: AppQ.two_direction |
| C15-65 | A | easy | Count-lift sizes and move directions; exact intertwining | partial: AppQ.lift_counts; intertwining not formalized |
| C15-66 | A | easy | CDT asymmetry parameter from channel counts | proved: AppQ.cdt_asymmetry |
| C15-67 | A | easy | Port parity forces odd mixed counts | proved: AppQ.port_parity, AppQ.odd_mixed |
| C15-68 | A | easy | The n = 3 branch: alpha = 7 | proved: AppQ.alpha_seven. Clock.Metric.unique_normal and Clock.Metric.causal identify the normal and the two squared proper heights under the signed continuation. |
| C15-69 | A | medium | Intertwiner dimensions 7, 7, 19 | partial: AppQ.W.intertwiner_counts (c₀ − c₁ = 7, 7, 19); the character formula for dim Inv is not formalized |
| C15-70 | A | medium | Spin nine is the maximal fusion of three spin-three facets | partial: AppQ.W.top_fusion (weight 9 once, 10 never) |
| C15-71 | A | easy | Three-facet fusion matrix is a coisometry | proved: AppQ.Fock.vandermonde3, F3_coisometry |
| C15-72 | B | hard | Connected-interface ranks | not formalized (rank numerics) (second pass, time-boxed: rank numerics (169- and 19-dimensional maps) not encoded) |
| C15-73 | A | easy | Polar-normalized gluing is isometric | proved: AppQ.Fock.polar_gluing |
| C15-74 | A | easy | Block interaction selects the code | proved: AppQ.block_selection |
| C15-75 | A | easy | Half-turn boundary factor | proved: AppQ.half_turn |
| C15-76 | C | medium | Factorized history weight W(T) | partial (C): Clock.Angular.packet_eq and Clock.Angular.weight_eq prove factorization for normalized scalar packets. Clock.Angular.from_packets reduces the two-type expression with specified incidence totals to the slab exponent. The gluing prescription and finite inventory are inputs. |
| C15-77 | A | easy | Symmetrized sewing kernel | proved: AppQ.sewing, sewing_psd. For the restricted Q.11b staircase family with one move and its symmetry quotient, Clock.Slab.marked_det and Clock.Slab.quotient_det give the signed determinants. Clock.Slab.finite_sector, Clock.Slab.gap_bound, Clock.Slab.all_moments, Clock.Slab.marked and Clock.Slab.unitary cover reflection, transfer and quantum correlations of the scalar boundary observable. The inventory comes from tools/clock_slabs.py. |
| C15-78 | A | easy | Encoded transfer powers | proved: AppQ.encoded_powers |
| C15-79 | E | n | Status ledgers and schematic chains | status ledger (E) |
| C15-80 | C | easy | Second commitment: a history has one weight, the trace of the angular transfer of its bonds, and one full turn is the bond state | proved (C): Extensions20261213.SingleWeight.full_turn_state_iff, Extensions20261213.SingleWeight.hinge_trace, Extensions20261213.SingleWeight.commitment_fixes_rule, Extensions20261213.SingleWeight.no_second_weight. Premises: the commitment; the semigroup law; a wedge factor that is a scalar of its angle alone |
| C15-81 | A | medium | Finite angular sewing: a hinge-weight departure that is a finite sum of products across a cut and vanishes on an interval of angles vanishes at every positive angle | Proved: Extensions20261213.AngularSewing.extend, Extensions20261213.AngularSewing.grid, Extensions20261213.AngularSewing.rigidity, Extensions20261213.AngularSewing.finite_seam. The identification of the hinge weight with a contraction over a finite cut is an input; the unbounded rank of the smooth cutoff factor is checked by exact rational inequalities outside Lean |
| C15-82 | A | easy | Flat refinements exclude a factor per vertex; the first three trace powers of a positive eight-state transfer exclude a constant factor on a mixed hinge | Proved: Extensions20261213.VertexProbe.flat, Extensions20261213.VertexProbe.trace_test. The refinement rows (1, 6, 17.0097), (1, 6, 17.4343), (1, 8, 18.8133) are numerical inputs (vertex_check.py); the identification of the hinge weights with traces of powers of one transfer is an input |
| C15-83 | A | easy | Slice factor D T̃ D: preserves sewing and two-step positivity for every D; D = exp{X(3V − N₃ − 10)/6} is one on (5, 5) and (6, 8) and changes the relative weight of middle slices (11, 27), (10, 27) by e^X | Proved: Extensions20261213.SingleWeight.slab_two_step_psd, Extensions20261213.SingleWeight.slice_factor_sews, Extensions20261213.SingleWeight.slice_exponent_values, Extensions20261213.SingleWeight.slice_factor_boundaries, Extensions20261213.SingleWeight.slice_pair_ratio. The matched pair of two-step histories comes from an enumeration of 7,968 labelled slabs (not formalized) |
