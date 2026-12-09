# Kernel axiom audit

Lean reported dependencies for 29 distinct declarations in 29 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 1.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `BoyleHandelman.Paper.corollary_3_1_nonneg` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoyleHandelman.Paper.corollary_3_2_all_dimensions` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoyleHandelman.Paper.corollary_3_2_int_perron_one_rigidity` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoyleHandelman.Paper.jll_inequality_and_witness` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoyleHandelman.Paper.lemma_2_1_dense` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoyleHandelman.Paper.lemma_2_2_cycle_peeling` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoyleHandelman.Paper.lemma_2_3_dickman` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoyleHandelman.Paper.lemma_2_5_bidiag` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoyleHandelman.Paper.lemma_4_1_zerosub` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoyleHandelman.Paper.lemma_A_1_renewal_lower` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoyleHandelman.Paper.lemma_A_2_dobrushin_contraction` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoyleHandelman.Paper.lemma_A_3_ym_rate` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoyleHandelman.Paper.proposition_2_4_positivity` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoyleHandelman.Paper.proposition_2_6_subdiv` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoyleHandelman.Paper.section_1_coeffs_equiv_qPoly` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoyleHandelman.Paper.section_1_small_k_realization` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoyleHandelman.Paper.section_1_trace_floor_pos` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoyleHandelman.Paper.section_5_example_1_z_half` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoyleHandelman.Paper.section_5_example_2_z_sqrt2` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoyleHandelman.Paper.section_5_example_3_z_2sqrt10` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoyleHandelman.Paper.section_5_example_4_z_sqrt2_and_z_impossibility` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoyleHandelman.Paper.section_6_cyclic_cokernel_submatrix_det` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoyleHandelman.Paper.section_6_nonunital_counterexample` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoyleHandelman.Paper.section_6_nonunital_graded_necessity` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoyleHandelman.Paper.theorem_1_boyle_handelman` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoyleHandelman.Paper.theorem_2_explicit_dimension_bound` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoyleHandelman.Paper.theorem_2_general_alpha_bound` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoyleHandelman.Paper.theorem_2_trace_scaling_exponent_eq_one` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoyleHandelman.Paper.theorem_3_irreducible_periodic` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
