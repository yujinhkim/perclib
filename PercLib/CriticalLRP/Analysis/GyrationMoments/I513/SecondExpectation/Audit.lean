module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I513.SecondExpectation.Main

/-! Standard Lean axiom and declaration-shape audit for the second gap. -/

set_option autoImplicit false
set_option linter.hashCommand false

open Filter
open scoped Topology ENNReal BigOperators

namespace PercLib.CriticalLRP.Orchestration.I513.SecondExpectation

open PercLib.CriticalLRP Orchestration
open PercLib.CriticalLRP.Orchestration.I513.ExpectationGaps.SourceModelData
open SourceModelData

#print axioms secondFiveArmGap_le_uNormSq_mul_secondFiveArm
#print axioms secondFiveArmGap_ne_top_of_secondFiveArm_ne_top
#print axioms gyrationMoment_ne_top_of_one
#print axioms gyrationMoment_ne_top_of_asymptotic
#print axioms eventually_secondFiveArm_ne_top
#print axioms eventually_secondFiveArmGap_ne_top
#print axioms exists_secondFiveArmGap_error_bound
#print axioms exists_secondExpectationGap_error_bound

#print secondFiveArmGap_le_uNormSq_mul_secondFiveArm
#print gyrationMoment_ne_top_of_one
#print exists_secondFiveArmGap_error_bound
#print exists_secondExpectationGap_error_bound

end PercLib.CriticalLRP.Orchestration.I513.SecondExpectation
