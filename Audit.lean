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
#print axioms TreeHardy.least_input
#print axioms TreeHardy.least_input_two
#print axioms TreeHardy.TREE_three
#print axioms TreeHardy.dual_bracketing
#print axioms TreeHardy.least_labels
#print axioms TreeHardy.least_labels_zero
#print axioms TreeHardy.least_labels_one
#print axioms TreeHardy.H_Lambda_strictMono
#print axioms TreeHardy.dominates_below
#print axioms TreeHardy.TREE_one
#print axioms TreeHardy.TREE_two
#print axioms TreeHardy.extension_agrees
#print axioms TreeHardy.main_of_clauses
#print axioms TreeHardy.theta_clauses
#print axioms TreeHardy.fs_clauses
#print axioms TreeHardy.H_clauses
#print axioms TreeHardy.first_leaf
#print axioms TreeHardy.Theta_eq_levelBase
#print axioms TreeHardy.rank_exact
#print axioms TreeHardy.embeds_iff
#print axioms TreeHardy.literal_realizes
#print axioms TreeHardy.first_step_overshoot
#print axioms TreeHardy.first_step_overshoot_values
