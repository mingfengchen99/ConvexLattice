import ConvexGraph.Direction
import ConvexGraph.BVTube

/-!
# Theorems 1.1 and 1.2

The analytic construction and the lattice-vector estimate discharge the two
inputs of Assembly. No local estimate is assumed in the theorems below.
-/

namespace ConvexGraph

/-- All short groups with small variation have suitable integer directions. -/
theorem bvLocalDirections : BVLocalDirections :=
  local_directions_of_estimates bvTubeEstimate packedDirectionEstimate

/-- The uniform estimate with the norm and variation bounded separately. -/
theorem bvCore : BVCore := bvCore_of_local_directions bvLocalDirections

/-- Theorem 1.2, with a bound on the sum of the derivative norm and variation. -/
theorem theorem_1_2 : MainBV := (main_of_core bvCore).1

/-- Theorem 1.1, both the C⁴ and the Lipschitz third-derivative statements. -/
theorem theorem_1_1 : MainC4 ∧ MainLip :=
  ⟨(main_of_core bvCore).2.2, (main_of_core bvCore).2.1⟩

end ConvexGraph
