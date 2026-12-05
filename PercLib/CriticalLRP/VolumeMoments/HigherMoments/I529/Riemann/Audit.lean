/-
Integration source: `.ultramath/smx9xhkmx/m5/src/I529M5/Audit.lean`.
Production base: 02feb43807cc159ad3ae2fb37bae8b8dfab7a480; Lean 4.35.0.
Remaining source/maths inputs stay explicit at their conditional scope.
-/

module

public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I529.Riemann.Source

/-! # Standard-logic audit for the scoped I.5.29 Riemann component -/

set_option autoImplicit false
set_option linter.hashCommand false

#print axioms PercLib.CriticalLRP.I529.continuous_realMonomialEval
#print axioms PercLib.CriticalLRP.I529.realMonomialEval_smul
#print axioms PercLib.CriticalLRP.I529.card_bridgeMultiset
#print axioms PercLib.CriticalLRP.I529.multisetEval_bridgeMultiset
#print axioms PercLib.CriticalLRP.I529.abs_realMonomialEval_le
#print axioms PercLib.CriticalLRP.I529.abs_realMonomialEval_sub_le
#print axioms PercLib.CriticalLRP.I529.setIntegral_realMonomialEval_normBall
#print axioms PercLib.CriticalLRP.I529.latticeBall_realMonomialEval_discrepancy
#print axioms PercLib.CriticalLRP.I529.latticeBall_realMonomialEval_sub_scaledIntegral_isBigO
#print axioms PercLib.CriticalLRP.I529.latticeBall_realMonomialEval_sub_scaledIntegral_isBigO_atTop
#print axioms PercLib.CriticalLRP.I529.tendsto_latticeBall_realMonomialEval_div_pow
#print axioms PercLib.CriticalLRP.I529.latticeBall_realMonomialEval_isEquivalent
#print axioms PercLib.CriticalLRP.I529.latticeBall_bridgeProduct_sub_scaledIntegral_isBigO_atTop
#print axioms PercLib.CriticalLRP.I529.tendsto_latticeBall_bridgeProduct_div_pow
#print axioms PercLib.CriticalLRP.I529.tendsto_sourceBridgeBallProduct_div_pow

#print axioms PercLib.CriticalLRP.I528.rate_mul_scaledBall_eq_rate_mul_bridgeCorrection
#print axioms PercLib.CriticalLRP.I528.abs_rate_sum_sub_le_shared
#print axioms PercLib.CriticalLRP.I528.tendsto_normalized_rate_sum_sub
