import TreeHardy

/-! Run with `lake env lean Audit.lean`. Each command prints the axioms on which the theorem
depends; the expected output is `[propext, Classical.choice, Quot.sound]` for every line. -/

#print axioms TreeHardy.TREE_spec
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
#print axioms TreeHardy.marker_window
#print axioms TreeHardy.marker_upper_of_goodFS
#print axioms TreeHardy.level_window
#print axioms TreeHardy.tree_step
#print axioms TreeHardy.tree_step_of_goodFS
