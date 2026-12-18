module

import Solution

/-! Inspect the definition, the complete theorem statements, and their logical dependencies. -/
#print TSO.tripletIndex
#print TSO.OneCycle
#print TSO.NoTri
#print TSO.Tri
#print TSO.balanced
#print TSO.Witness.broom
#print TSO.Witness.tail
#print TSO.Witness.starPlus

#check TSO.conjecture1
#check TSO.conjecture2
#check TSO.conjecture3
#check TSO.conjecture3_fixed
#check TSO.connected_fixed
#check TSO.connected_fixed_strict
#check TSO.connected_fixed_value
#check TSO.spanning_star
#check TSO.spanning_maxDegree
#check TSO.tripletIndex_lt_of_lt
#check TSO.models1
#check TSO.model2
#check TSO.model3

#print axioms TSO.conjecture1
#print axioms TSO.conjecture2
#print axioms TSO.conjecture3
#print axioms TSO.conjecture3_fixed
#print axioms TSO.connected_fixed
#print axioms TSO.connected_fixed_strict
#print axioms TSO.connected_fixed_value
#print axioms TSO.spanning_star
#print axioms TSO.spanning_maxDegree
#print axioms TSO.tripletIndex_lt_of_lt
#print axioms TSO.models1
#print axioms TSO.model2
#print axioms TSO.model3
#print axioms TSO.score_eq_induced_sum
#print axioms TSO.score_iso
#print axioms TSO.unicyclic_iff
#print axioms TSO.not_path_iff
#print axioms TSO.cycle_min
#print axioms TSO.cycle_second
#print axioms TSO.cycle_value
#print axioms TSO.hub_max
#print axioms TSO.triangleFree_max_iso_iff
#print axioms TSO.tree_nonpath
#print axioms TSO.tree_fixed

/- The exported Palomar claims, including all three attainment checks. -/
#print axioms TripletSombor.unicyclic_examples
#print axioms TripletSombor.conjecture1
#print axioms TripletSombor.balanced_example
#print axioms TripletSombor.conjecture2
#print axioms TripletSombor.spider_example
#print axioms TripletSombor.conjecture3
#print axioms TripletSombor.conjecture3_fixed
#print axioms TripletSombor.connected_corollary
