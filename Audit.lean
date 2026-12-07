import TreeHardy

/-! Run with `lake env lean Audit.lean`. Each command prints the axioms on which the theorem
depends; the expected output is `[propext, Classical.choice, Quot.sound]` for every line. -/

#print axioms TreeHardy.TREE_spec
#print axioms TreeHardy.maxLength_spec
#print axioms TreeHardy.Lambda_eq_sup
#print axioms TreeHardy.theta_nat
#print axioms TreeHardy.fs_strictMono
#print axioms TreeHardy.fs_cofinal
#print axioms TreeHardy.main
#print axioms TreeHardy.main_lower
#print axioms TreeHardy.TREE_one
#print axioms TreeHardy.TREE_two
#print axioms TreeHardy.level_at_one
#print axioms TreeHardy.level_upper
#print axioms TreeHardy.level_lower
#print axioms TreeHardy.level_lower_of_le_TREE
#print axioms TreeHardy.level_lower_three
#print axioms TreeHardy.level_lower_full
#print axioms TreeHardy.least_labels_at_level
#print axioms TreeHardy.ordinal_minimality_uniform
#print axioms TreeHardy.finite_composition_below
#print axioms TreeHardy.ordinal_minimality
#print axioms TreeHardy.ackermann_gap
#print axioms TreeHardy.ackermann_interleaving
#print axioms TreeHardy.extension_agrees
#print axioms TreeHardy.main_of_clauses
#print axioms TreeHardy.theta_clauses
#print axioms TreeHardy.fs_clauses
#print axioms TreeHardy.H_clauses
#print axioms TreeHardy.first_leaf
#print axioms TreeHardy.embeds_iff
#print axioms TreeHardy.literal_realizes
#print axioms TreeHardy.literal_realizes_iff
#print axioms TreeHardy.first_step_overshoot
#print axioms TreeHardy.regular_descent_hardy
#print axioms TreeHardy.fs_goodFS
#print axioms TreeHardy.regular_descent_pad
#print axioms TreeHardy.main_of_goodFS
#print axioms TreeHardy.level_upper_of_goodFS
#print axioms TreeHardy.ordinal_minimality_of_goodFS
#print axioms TreeHardy.level_lower_three_of_goodFS
#print axioms TreeHardy.marker_window
#print axioms TreeHardy.marker_upper_of_goodFS
#print axioms TreeHardy.level_window
#print axioms TreeHardy.tree_step
#print axioms TreeHardy.tree_step_of_goodFS
#print axioms TreeHardy.refined_marker_between
#print axioms TreeHardy.residual_collapse_between
#print axioms TreeHardy.residual_upper_of_components
#print axioms TreeHardy.residual_upper
#print axioms TreeHardy.refined_level_window
#print axioms TreeHardy.refined_tree_step_of_components
#print axioms TreeHardy.refined_tree_step_of_goodFS
#print axioms TreeHardy.refined_tree_step
#print axioms TreeHardy.interval_output
#print axioms TreeHardy.shifted_level_counterexample
#print axioms TreeHardy.endpoint_sampling_reaches_iff
#print axioms TreeHardy.endpoint_sampling_even_isLeast
#print axioms TreeHardy.uniform_shift_reaches_iff
#print axioms TreeHardy.uniform_shift_isLeast
#print axioms TreeHardy.interior_shift_eventually_reaches_iff
#print axioms TreeHardy.interior_shift_one_isLeast
#print axioms TreeHardy.second_step_no_overshoot
#print axioms TreeHardy.fsShiftOmega_strictMono
#print axioms TreeHardy.fsShiftOmega_cofinal
#print axioms TreeHardy.fsShiftOmega_goodFS
#print axioms TreeHardy.fsShiftOmega_ne_fs
#print axioms TreeHardy.fsShiftOmega_theta_Omega_one
#print axioms TreeHardy.hardy_fs_theta_Omega_two
#print axioms TreeHardy.hardy_fsShiftOmega_theta_Omega_two
#print axioms TreeHardy.fsShiftOmega_no_first_overshoot

/-! Residual ranks and results used by the paper with their component hypotheses. -/

#print axioms TreeLean.Semantic.two_vertex_rank_between
#print axioms TreeLean.Semantic.first_residual_least_marker_index
#print axioms TreeLean.Semantic.residualCollapse_between

#print axioms TreeLean.Semantic.regular_descent_pad_of_step
#print axioms TreeLean.Semantic.NQO.nqo_bad_length_le_of_step
#print axioms TreeLean.Semantic.treeNumber_lt_hardy_residualCollapse
#print axioms TreeLean.Semantic.treeNumber_lt_hardy_thirdMarker
#print axioms TreeLean.Semantic.treeNumber_lt_hardy_marker_of_step
#print axioms TreeLean.Semantic.treeNumber_lt_hardy_level_of_step
#print axioms TreeLean.Semantic.full_states_norm_le
#print axioms TreeLean.Semantic.level_bracket_states
#print axioms TreeLean.Semantic.clocked_lower_below
#print axioms TreeLean.Semantic.clocked_lower_below_amp
#print axioms TreeLean.Semantic.clocked_lower_three
#print axioms TreeLean.Semantic.prepend_amplified_opening
#print axioms TreeLean.Semantic.clocked_endpoint
#print axioms TreeLean.Semantic.level_lt_TREE_of_le_TREE_succ_of_norm_step

/-! Sharp two-vertex residual results (`b_k{2}` lower bound and true residual `τ_k` upper bound). -/

#print axioms TreeHardy.true_residual_between
#print axioms TreeHardy.secondMarker_lower_of_norm_step
#print axioms TreeHardy.secondMarker_lower_of_goodFS
#print axioms TreeHardy.true_residual_upper_of_goodFS
#print axioms TreeHardy.true_residual_succ_upper_of_components
#print axioms TreeHardy.true_residual_tree_step_of_goodFS
#print axioms TreeHardy.true_residual_tree_step
#print axioms TreeLean.Semantic.ordE_two_vertex_residual
