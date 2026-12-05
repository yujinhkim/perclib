/-
New work in Ultramath `smx7u053k`, member `m4`, Direction D.
Read-only production base `02feb43807cc159ad3ae2fb37bae8b8dfab7a480`.
-/
module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I511Eventual.Main
public import PercLib.CriticalLRP.Analysis.GyrationMoments.SmallRadius

/-!
# Axiom audit for the eventual I.5.11 assembly and its small-radius scope
-/

set_option linter.hashCommand false
set_option linter.style.longLine false

#print axioms PercLib.CriticalLRP.Orchestration.I511.exists_cutMoment_one_lower_data_of_tendsto
#print axioms PercLib.CriticalLRP.Orchestration.I511.exists_case2_radial_moment_expectation_lower_of_asymptotic
#print axioms PercLib.CriticalLRP.Orchestration.I511.exists_case3_radial_moment_expectation_lower_of_asymptotic
#print axioms PercLib.CriticalLRP.Orchestration.I511.exists_case2_radial_moment_expectation_lower_of_case2HD
#print axioms PercLib.CriticalLRP.Orchestration.I511.exists_case3_radial_moment_expectation_lower_of_case3HD
#print axioms PercLib.CriticalLRP.Orchestration.I511.lemma_I_5_11_eventual

-- Independently substantiated reason that `lemma_I_5_11_eventual` is not an
-- all-radii promotion of the printed statement.
#print axioms PercLib.CriticalLRP.Orchestration.I511SmallRadius.sourceModelWitness_radial_moment_expectation_eq_zero_of_le_two
#print axioms PercLib.CriticalLRP.Orchestration.I511SmallRadius.sourceModelWitness_no_uniform_case2_radial_lower_bound
#print axioms PercLib.CriticalLRP.Orchestration.I511SmallRadius.sourceModelWitness_no_uniform_case3_radial_lower_bound
