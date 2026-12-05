/-
Integrated from member packet `smx9hs04l/m4` after coordinator source review
and independent strict compilation. Detailed source mappings are retained in
the batch documentation. This is PARTIAL support, not a FULL promotion.
-/
module

public import PercLib.CriticalLRP.LevyAnalysis.I534.Brownian.Assembly

/-!
# Axiom audit for the Brownian I.5.34 instantiation

The audited estimate concerns production's literal covariance-transported
Brownian Green kernel and the exact non-plane source class.  No canonical
excursion measure or stable Green comparison is asserted by this audit.
-/

set_option autoImplicit false
set_option linter.hashCommand false

namespace PercLib.CriticalLRP.Orchestration.I534Brownian

#print axioms isoGreenReal_zero
#print axioms rpow_neg_le_of_inv_mul_le
#print axioms rpow_neg_le_of_le_mul
#print axioms one_le_brownianRieszConstant
#print axioms brownianRieszConstant_nonneg
#print axioms transportedGreenReal_le_brownianRieszConstant
#print axioms transportedBrownianGreenKernel_le_riesz
#print axioms measurable_transportedBrownianGreenKernel_pair
#print axioms hconv_of_le_riesz
#print axioms treeDiagram_le_brownian_of_fullyLabelled
#print axioms canonicalMomentDiagram_factorial_le_brownian
#print axioms exists_repeatedSourceTestMoment_factorial_bound_brownian

end PercLib.CriticalLRP.Orchestration.I534Brownian
