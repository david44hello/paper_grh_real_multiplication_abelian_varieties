# Kernel axiom audit

Lean reported dependencies for 61 distinct declarations in 61 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 0.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `RMSatoTate.Paper.clifford_orbit_power_trace_match` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `RMSatoTate.Paper.corollary_2_3_field_estimates` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `RMSatoTate.Paper.corollary_2_3_frobenius_and_orbit_split` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `RMSatoTate.Paper.corollary_2_3_hInducedOrbit_bridge` | 48 | `Classical.choice`, `Quot.sound`, `propext` |
| `RMSatoTate.Paper.corollary_2_3_induced_orbit_trace_application` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `RMSatoTate.Paper.lemma_3_1_hodge_plane_classification_bridge` | 49 | `Classical.choice`, `Quot.sound`, `propext` |
| `RMSatoTate.Paper.lemma_3_1_open_subgroup_quadratic_twist` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `RMSatoTate.Paper.lemma_3_1_rm_plane_dichotomy` | 14 | `Quot.sound`, `propext` |
| `RMSatoTate.Paper.lemma_3_2_connected_kernel` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `RMSatoTate.Paper.lemma_3_2_monodromy_su2_and_torus_application` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `RMSatoTate.Paper.lemma_3_2_sym4_invariant_in_nsu2` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `RMSatoTate.Paper.lemma_3_2_trace_square_density_bridge` | 50 | `Classical.choice`, `Quot.sound`, `propext` |
| `RMSatoTate.Paper.lemma_3_3_sign_grouped_lift` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `RMSatoTate.Paper.lemma_4_3_simultaneous_automorphy` | 35 | `propext` |
| `RMSatoTate.Paper.non_vacuity_stress_witnesses` | 42 | `Classical.choice`, `Quot.sound`, `propext` |
| `RMSatoTate.Paper.proposition_2_1_block_crossing` | 2 | `Quot.sound`, `propext` |
| `RMSatoTate.Paper.proposition_2_1_endo_commutation` | 5 | `propext` |
| `RMSatoTate.Paper.proposition_2_1_marked_clifford_transport_bridge` | 46 | `Classical.choice`, `Quot.sound`, `propext` |
| `RMSatoTate.Paper.proposition_2_1_ordered_line_transport_bridge` | 43 | `Classical.choice`, `Quot.sound`, `propext` |
| `RMSatoTate.Paper.proposition_2_1_sl2_conjugate_of_trace_eq` | 45 | `Classical.choice`, `Quot.sound`, `propext` |
| `RMSatoTate.Paper.proposition_2_1_special_fibre_centralizer_eq` | 44 | `Classical.choice`, `Quot.sound`, `propext` |
| `RMSatoTate.Paper.proposition_2_1_surjectivity_and_return` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `RMSatoTate.Paper.proposition_2_1_unit_quaternion` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `RMSatoTate.Paper.remark_4_2_explicit_poles` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `RMSatoTate.Paper.remark_4_2_sl2_pairing_dim_application` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `RMSatoTate.Paper.theorem_2_2_independent_band_expansion_bridge` | 47 | `Classical.choice`, `Quot.sound`, `propext` |
| `RMSatoTate.Paper.theorem_2_2_many_interval_profile_application` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `RMSatoTate.Paper.theorem_2_2_oscillating_mixture` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `RMSatoTate.Paper.theorem_2_2_prime_estimates` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `RMSatoTate.Paper.theorem_2_2_submodular_split` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `RMSatoTate.Paper.theorem_2_2_unitary_correlation` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `RMSatoTate.Paper.theorem_3_4_descent_trace_and_parity` | 52 | `Classical.choice`, `Quot.sound`, `propext` |
| `RMSatoTate.Paper.theorem_3_4_double_cover_parity` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `RMSatoTate.Paper.theorem_3_4_finite_extension_descent_bridge` | 51 | `Classical.choice`, `Quot.sound`, `propext` |
| `RMSatoTate.Paper.theorem_3_4_global_clifford_representation_application` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `RMSatoTate.Paper.theorem_3_4_pure_tensor_comparison` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `RMSatoTate.Paper.theorem_3_5_all_rep_sato_tate_application` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `RMSatoTate.Paper.theorem_3_5_cocycle_coboundary` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `RMSatoTate.Paper.theorem_3_5_joint_sato_tate` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `RMSatoTate.Paper.theorem_3_5_pushforward_forms` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `RMSatoTate.Paper.theorem_3_5_twisted_form_and_pushforward_bridge` | 54 | `Classical.choice`, `Quot.sound`, `propext` |
| `RMSatoTate.Paper.theorem_3_6_catalan_sl2_invariants` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `RMSatoTate.Paper.theorem_3_6_isogeny_galois_descent` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `RMSatoTate.Paper.theorem_3_6_kunneth_invariant_span_bridge` | 55 | `Classical.choice`, `Quot.sound`, `propext` |
| `RMSatoTate.Paper.theorem_3_6_labeled_copy_and_basechange_application` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `RMSatoTate.Paper.theorem_3_6_sl2_invariants_unconditional` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `RMSatoTate.Paper.theorem_3_6_strong_tate` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `RMSatoTate.Paper.theorem_4_1_abel_laplace_pole_exclusion` | 38 | `Classical.choice`, `Quot.sound`, `propext` |
| `RMSatoTate.Paper.theorem_4_1_brauer_complement_transfer_application` | 41 | `Classical.choice`, `Quot.sound`, `propext` |
| `RMSatoTate.Paper.theorem_4_1_brauer_local_sign` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `RMSatoTate.Paper.theorem_4_1_completed_grh` | 40 | `Classical.choice`, `Quot.sound`, `propext` |
| `RMSatoTate.Paper.theorem_4_1_hadamard_boundary_nonvanishing` | 39 | `Classical.choice`, `Quot.sound`, `propext` |
| `RMSatoTate.Paper.theorem_4_1_laplace_linear_moment` | 37 | `Classical.choice`, `Quot.sound`, `propext` |
| `RMSatoTate.Paper.theorem_4_1_pairing_line_and_brauer_local_bridge` | 53 | `Classical.choice`, `Quot.sound`, `propext` |
| `RMSatoTateRegistry.corollary_2_3_field_estimates` | 57 | `Classical.choice`, `Quot.sound`, `propext` |
| `RMSatoTateRegistry.theorem_2_2_prime_estimates` | 56 | `Classical.choice`, `Quot.sound`, `propext` |
| `RMSatoTateRegistry.theorem_3_4_global_clifford_representation_application` | 62 | `Classical.choice`, `Quot.sound`, `propext` |
| `RMSatoTateRegistry.theorem_3_4_pure_tensor_comparison` | 58 | `Classical.choice`, `Quot.sound`, `propext` |
| `RMSatoTateRegistry.theorem_3_5_all_rep_sato_tate_application` | 59 | `Classical.choice`, `Quot.sound`, `propext` |
| `RMSatoTateRegistry.theorem_3_6_strong_tate` | 60 | `Classical.choice`, `Quot.sound`, `propext` |
| `RMSatoTateRegistry.theorem_4_1_brauer_complement_transfer_application` | 61 | `Classical.choice`, `Quot.sound`, `propext` |
