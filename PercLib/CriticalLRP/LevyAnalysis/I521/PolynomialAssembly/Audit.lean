/-
Integration source: `.ultramath/smx9xhkmx/m4/I521M4/Audit.lean`.
Production base: 02feb43807cc159ad3ae2fb37bae8b8dfab7a480; Lean 4.35.0.
Remaining source/maths inputs stay explicit at their conditional scope.
-/

module

public import PercLib.CriticalLRP.LevyAnalysis.I521.PolynomialAssembly.Capstone

/-! # Standard-axiom audit for the arbitrary-polynomial I.5.21 assembly -/

set_option autoImplicit false
set_option linter.hashCommand false

#print axioms PercLib.CriticalLRP.I521.prod_map_toMultiset
#print axioms PercLib.CriticalLRP.I521.continuumMonomialEval_coordinateMonomial
#print axioms PercLib.CriticalLRP.I521.continuumPolynomialEval_eq_sum
#print axioms PercLib.CriticalLRP.I521.prod_continuumPolynomialEval
#print axioms PercLib.CriticalLRP.I521.tsum_fintype_sum_of_summable
#print axioms PercLib.CriticalLRP.I521.scaledClusterPolynomial_eq_sum
#print axioms PercLib.CriticalLRP.I521.sourceScaledPolynomialMoment_eq_sum
#print axioms PercLib.CriticalLRP.I521.sourceScaledPolynomial_ratio_eq_sum
#print axioms PercLib.CriticalLRP.I521.SignedDiagram.subtreeWeight_congr
#print axioms PercLib.CriticalLRP.I521.globalTreeChoice_injective_of_fullyLabelled
#print axioms PercLib.CriticalLRP.I521.globalTreeChoice_surjective_of_fullyLabelled
#print axioms PercLib.CriticalLRP.I521.treeChoiceCoeff_globalTreeChoice
#print axioms PercLib.CriticalLRP.I521.card_treeChoice
#print axioms PercLib.CriticalLRP.I521.card_polynomialChoice_treeChoice
#print axioms PercLib.CriticalLRP.I521.SignedDiagram.subtreeWeight_expansion
#print axioms PercLib.CriticalLRP.I521.SignedDiagram.positionIntegral_expansion
#print axioms PercLib.CriticalLRP.I521.fullyLabelled_orbitRep
#print axioms PercLib.CriticalLRP.I521.positionIntegral_polynomial_eq_globalSum
#print axioms PercLib.CriticalLRP.I521.polynomialSignedTreeCoefficient_eq_sum
#print axioms PercLib.CriticalLRP.I521.source_scaled_polynomial_tendsto_of_monomial
#print axioms PercLib.CriticalLRP.I521.source_scaled_polynomial_isLittleO_of_tendsto
#print axioms PercLib.CriticalLRP.I521.source_stable_scaled_polynomial_tendsto_of_I544
#print axioms PercLib.CriticalLRP.I521.source_brownian_scaled_polynomial_tendsto_of_I544
