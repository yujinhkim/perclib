/-
Reviewed completed partial package from smx9ymoo4; named inputs remain explicit.
No FULL-row promotion is claimed by this migration comment.
-/

/-
Source anchor: Lemma I.5.29, supplied tom1.pdf p.85.
Standard-logic audit for the translated weighted Riemann predecessor.
-/
module

public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I529.Riemann.Weighted

/-! # Axiom audit for the scoped I.5.29 analytic predecessor -/

set_option autoImplicit false
set_option linter.hashCommand false

#print axioms PercLib.CriticalLRP.I529.exists_translatedBall_weighted_realMonomialEval_error_bound
#print axioms PercLib.CriticalLRP.I529.exists_translatedBall_weighted_bridgeProduct_error_bound
#print axioms PercLib.CriticalLRP.I529.tendsto_tsum_weighted_translatedBall_realMonomialEval_div_pow
#print axioms PercLib.CriticalLRP.I529.tendsto_tsum_weighted_translatedBall_bridgeProduct_div_pow
