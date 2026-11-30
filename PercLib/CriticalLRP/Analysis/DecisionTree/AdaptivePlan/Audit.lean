module

public import PercLib.CriticalLRP.Analysis.DecisionTree.AdaptivePlan.Freshness
public import PercLib.CriticalLRP.Analysis.DecisionTree.AdaptivePlan.ExpectedWeight

/-! # Focused API and axiom checks for the faithful adaptive-plan bridge -/

set_option autoImplicit false
set_option linter.hashCommand false

@[expose] public section

#check @LRP.AdaptivePlan.ans_eq_iff_transcript_eq_wordHistory
#check @LRP.AdaptivePlan.longRangeMeasure_ans
#check @LRP.AdaptivePlan.answerLaw_eq_diracSum
#check @LRP.AdaptivePlan.klDiv_ans_eq_klPath
#check @LRP.AdaptivePlan.klDiv_ans_le

#print axioms LRP.AdaptivePlan.wordHistory_getElem
#print axioms LRP.AdaptivePlan.lawful_wordHistory
#print axioms LRP.AdaptivePlan.ans_eq_iff_transcript_eq_wordHistory
#print axioms LRP.AdaptivePlan.wordHistory_prod_map
#print axioms LRP.AdaptivePlan.longRangeMeasure_ans
#print axioms LRP.AdaptivePlan.measurable_ans
#print axioms LRP.AdaptivePlan.canonical_ans_eq_wordMass
#print axioms LRP.AdaptivePlan.answerLaw_eq_diracSum
#print axioms LRP.AdaptivePlan.klDiv_ans_eq_klPath
#print axioms LRP.AdaptivePlan.klDiv_ans_le

#print axioms LRP.AdaptivePlan.fresh_toQueryPlan
#print axioms LRP.AdaptivePlan.mem_transcript_iff_exists_query
#print axioms LRP.AdaptivePlan.klDiv_ans_le_expectedQueryWeight
