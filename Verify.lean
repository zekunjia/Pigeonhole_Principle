import Pigeonhole_Principle
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut modules : NameSet := {}
  let mut count : Nat := 0
  let mut used : NameSet := {}
  for (name, _) in env.constants.toList do
    let some moduleIdx := env.getModuleIdxFor? name | continue
    let moduleName := env.header.moduleNames[moduleIdx.toNat]!
    unless (`Pigeonhole_Principle).isPrefixOf moduleName do continue
    modules := modules.insert moduleName
    count := count + 1
    for ax in ← collectAxioms name do
      unless allowed.contains ax do
        throwError "{name} ({moduleName}) depends on unexpected axiom {ax}"
      used := used.insert ax
  if count == 0 then throwError "No library declarations were checked"
  logInfo m!"Checked {count} declarations originating in {modules.toList.length} modules. Axioms used: {used.toList}"

#print axioms Pigeonhole_Principle.exists_weakPigeonhole_without_pairRamsey_fixed_sequence
#print axioms Pigeonhole_Principle.exists_pairRamsey_without_tripleRamsey_fixed_formula
#print axioms Pigeonhole_Principle.concentration_and_universal_weakPigeonhole_extension
#print axioms Pigeonhole_Principle.pigeonhole_characterizations_by_colorings
#print axioms Pigeonhole_Principle.FirstOrderComparison.Ordinary.generalizedPigeonhole_randomness_incomparable_diagonal
#print axioms Pigeonhole_Principle.FoundationBridge.induction_proves_finiteRamsey
#print axioms Pigeonhole_Principle.weakPigeonhole_iff_weighted_and_unit_concentration
#print axioms Pigeonhole_Principle.exists_uniform_injection_of_half_concentration_failure
#print axioms Pigeonhole_Principle.concentration_iff_preservable_in_weakPigeonhole_extension
#print axioms Pigeonhole_Principle.concentrated_iff_coloring_preservable
#print axioms Pigeonhole_Principle.exists_pi_universal_weakPigeonhole_extension
#print axioms Pigeonhole_Principle.exists_collection_extension_with_bounded_witness_criterion
#print axioms Pigeonhole_Principle.homogeneous_sequence_bound_of_weakPigeonhole
#print axioms Pigeonhole_Principle.comparison_bounds_characterize_weakPigeonhole_and_collection
#print axioms Pigeonhole_Principle.weakPigeonhole_iff_relative_injection_exclusion
#print axioms Pigeonhole_Principle.collection_iff_half_concentrated_injection_exclusion
#print axioms Pigeonhole_Principle.generalizedPigeonhole_iff_star_and_block_schemes
#print axioms Pigeonhole_Principle.exists_product_thinning_with_clique_bound
#print axioms Pigeonhole_Principle.certificate_random_iff_multitape_tree_random
#print axioms Pigeonhole_Principle.OracleMultitape.exists_randomness_expansion_of_amenable_random
#print axioms Pigeonhole_Principle.Randomness.exists_randomness_model_without_generalizedPigeonhole
#print axioms Pigeonhole_Principle.OrdinaryHenkinBridge.randomness_proves_separator_sentence
#print axioms Pigeonhole_Principle.OrdinaryHenkinBridge.universal_separator_theory_closure_eq_separator_theory
#print axioms Pigeonhole_Principle.UniversalSequence.OrderedMachine.exists_universal_finite_sequence_program
#print axioms Pigeonhole_Principle.SeparatorDiagonal.exists_generalizedPigeonhole_model_without_diagonal_separator
#print axioms Pigeonhole_Principle.FirstOrderComparison.Ordinary.cardinality_and_weakPigeonhole_bound_first_order_theories
#print axioms Pigeonhole_Principle.FirstOrderComparison.Ordinary.strict_theory_bounds_and_halfWWKL_consequences
#print axioms Pigeonhole_Principle.exists_weakPigeonhole_without_higherRamsey
#print axioms Pigeonhole_Principle.OrdinaryArithmetic.exists_weakPigeonhole_without_higherRamsey_ordinary
#print axioms Pigeonhole_Principle.FirstOrderProof.weakPigeonhole_does_not_prove_pairRamsey
#print axioms Pigeonhole_Principle.OrdinaryArithmetic.exists_pairRamsey_without_tripleRamsey_ordinary
#print axioms Pigeonhole_Principle.FirstOrderProof.pairRamsey_does_not_prove_tripleRamsey
#print axioms Pigeonhole_Principle.FoundationBridge.induction_proves_erdosRado_bound
#print axioms Pigeonhole_Principle.FoundationBridge.induction_proves_binomial_pair_bound
#print axioms Pigeonhole_Principle.exists_extension_preserving_colorings
#print axioms Pigeonhole_Principle.OracleMultitape.exists_countable_randomness_expansion_of_amenable_random
#print axioms Pigeonhole_Principle.Randomness.ordinary_randomness_does_not_prove_gamma
#print axioms Pigeonhole_Principle.OrdinaryHenkinBridge.separator_theory_proves_cardinality
#print axioms Pigeonhole_Principle.SeparatorDiagonal.diagonalOccurrence_program
#print axioms Pigeonhole_Principle.FirstOrderComparison.Ordinary.halfWWKL_first_order
#print axioms Pigeonhole_Principle.FirstOrderComparison.Ordinary.fixed_wphp_not_mem_h
#print axioms Pigeonhole_Principle.FirstOrderComparison.Ordinary.rca0_ran_does_not_prove_wphp

-- ADR randomness, its tree-test equivalence, and the Problem 13 comparisons.
#print axioms Pigeonhole_Principle.HalfMeasureTrees.ADR.random_iff_source
#print axioms Pigeonhole_Principle.HalfMeasureTrees.ADR.modelsRAN_iff_source
#print axioms Pigeonhole_Principle.HalfMeasureTrees.ADR.holds_ordinaryRanSentence
#print axioms Pigeonhole_Principle.HalfMeasureTrees.ADR.firstOrderConsequences_eq
#print axioms Pigeonhole_Principle.HalfMeasureTrees.ADR.exists_model_without_generalizedPigeonhole_and_weakPigeonhole
#print axioms Pigeonhole_Principle.HalfMeasureTrees.ADR.separator_sentence_of_randomness
#print axioms Pigeonhole_Principle.HalfMeasureTrees.ADR.diagonal_separator_consequence_and_not_provable
#print axioms Pigeonhole_Principle.HalfMeasureTrees.ADR.generalizedPigeonhole_randomness_incomparable
#print axioms Pigeonhole_Principle.HalfMeasureTrees.ADR.strict_firstOrder_bounds
#print axioms Pigeonhole_Principle.HalfMeasureTrees.ADR.fixed_wphp_not_consequence
#print axioms Pigeonhole_Principle.HalfMeasureTrees.ADR.halfWWKL_implies_RAN
#print axioms Pigeonhole_Principle.HalfMeasureTrees.ADR.strictly_below_halfWWKL
