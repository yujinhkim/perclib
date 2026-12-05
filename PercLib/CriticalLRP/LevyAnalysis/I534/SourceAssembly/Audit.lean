/-
Integration source:
`.ultramath/smx9xhkmx/m7/src/PercLib/CriticalLRP/LevyAnalysis/I534/SourceAssembly/Audit.lean`.
Production base: 02feb43807cc159ad3ae2fb37bae8b8dfab7a480; Lean 4.35.0.
Remaining source/maths inputs stay explicit at their conditional scope.
-/

/-
Axiom audit for the conditional I.5.34 source assembly.
-/
module

public import PercLib.CriticalLRP.LevyAnalysis.I534.SourceAssembly.Assembly

/-! Standard-axiom audit for the substantial declarations. -/

@[expose] public section

set_option linter.hashCommand false

open PercLib.CriticalLRP.Orchestration.I534SourceAssembly

#print axioms realAbsTestMoment_le_randomProductMoment
#print axioms exists_realAbsTestMoment_factorial_bound
#print axioms hconv_of_ae_le_riesz
#print axioms treeDiagram_le_of_ae_le_riesz
#print axioms canonicalMomentDiagram_factorial_le_of_ae_le_riesz
#print axioms exists_repeatedSourceTestMoment_factorial_bound_of_ae_le_riesz
#print axioms exists_realAbsTestMoment_factorial_bound_of_ae_le_riesz
#print axioms measurable_stableGreenKernel_pair
#print axioms stableGreen_ofReal_le_riesz_ae_of_heat_bounds
#print axioms stableGreenKernel_ae_le_riesz_of_heat_bounds
#print axioms exists_realAbsTestMoment_factorial_bound_stable_of_heat_bounds
#print axioms exists_realAbsTestMoment_factorial_bound_riesz
#print axioms exists_realAbsTestMoment_factorial_bound_brownian

end
