import ConvexGraph
import Lean.Util.CollectAxioms

/-!
Run with `lake env lean -DwarningAsError=true Audit.lean`.
Check the transitive axiom dependencies of declarations in every project module.
-/

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  -- Also catch sources omitted from the root module in an incremental build,
  -- even when a stale .olean for the omitted module is still on disk.
  let dir : System.FilePath := "ConvexGraph"
  for path in ← dir.walkDir do
    if path.extension == some "lean" then
      let modName := (String.intercalate "." (path.withExtension "").components).toName
      unless env.header.moduleNames.contains modName do
        throwError "Source file {path} is missing from the ConvexGraph import tree"
  let mut modules : Nat := 0
  let mut decls : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`ConvexGraph).isPrefixOf mod then
      modules := modules + 1
      for n in data.constNames do
        let deps ← collectAxioms n
        for a in deps do
          unless allowed.contains a do
            throwError "Unexpected axiom {a} in {n} (module {mod})"
        decls := decls + 1
  if decls == 0 then throwError "Found no project declarations"
  logInfo m!"Checked {decls} declarations in {modules} ConvexGraph modules."

#print axioms ConvexGraph.count_two_thirds
#print axioms ConvexGraph.small_curvature
#print axioms ConvexGraph.Groups.short_curvature
#print axioms ConvexGraph.Bezout.dvd_of_many_zeros
#print axioms ConvexGraph.Adapted.mulMatrix_injective
#print axioms ConvexGraph.Packing.lemma_4_1
#print axioms ConvexGraph.Packing.lemma_4_1_coefficients
#print axioms ConvexGraph.Packing.packed_full_group
#print axioms ConvexGraph.Counting.count_curve_scales
#print axioms ConvexGraph.Counting.uniform_count_of_directions
#print axioms ConvexGraph.Groups.exists_good_groups
#print axioms ConvexGraph.bvCore_of_normalized
#print axioms ConvexGraph.Packing.Tube.planar_basis_unit
#print axioms ConvexGraph.Packing.detect_leading
#print axioms ConvexGraph.Packing.leading_bound
#print axioms ConvexGraph.Packing.Tube.short_vector
#print axioms ConvexGraph.packedDirectionEstimate
#print axioms ConvexGraph.bvTubeEstimate
#print axioms ConvexGraph.lemma_5_1
#print axioms ConvexGraph.bvCore
#print axioms ConvexGraph.theorem_1_1
#print axioms ConvexGraph.theorem_1_2
#print axioms ConvexGraph.theorem_1_1_explicit
#print axioms ConvexGraph.theorem_1_2_explicit
#print axioms ConvexGraph.c3_tube
#print axioms ConvexGraph.Counting.count_c3_directions
#print axioms ConvexGraph.c3_normalized
#print axioms ConvexGraph.theorem_9_1
#print axioms ConvexGraph.theorem_9_1_explicit
#print axioms ConvexGraph.Endpoint.length_sum
#print axioms ConvexGraph.Endpoint.exists_template
#print axioms ConvexGraph.Endpoint.chart_match
#print axioms ConvexGraph.Endpoint.chart_tail
#print axioms ConvexGraph.Endpoint.extend_and_scale
#print axioms ConvexGraph.Endpoint.arc_lower
#print axioms ConvexGraph.Endpoint.normalized_arcs
#print axioms ConvexGraph.proposition_8_1
