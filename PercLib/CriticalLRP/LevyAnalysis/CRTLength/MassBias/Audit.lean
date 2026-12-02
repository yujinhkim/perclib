/- Standard-axioms audit for the scalar CRT mass-mixture overlay. -/
module

public import PercLib.CriticalLRP.LevyAnalysis.CRTLength.MassBias.Main

/-!
# Standard-axiom audit for the scalar mass-bias normalization

This file prints the axiom dependencies of the source-facing scalar conclusions.
-/

set_option linter.hashCommand false

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

open PercLib.CriticalLRP.CRTLength

#print axioms massBiasedChiSquareMeasure_univ
#print axioms massBiasedJointDensity_of_pos
#print axioms oddFact_mul_two_pow_mul_gamma
#print axioms massBiasedLengthDensity_eq_unnormalized
#print axioms massBiasedLengthDensity_of_pos
#print axioms massBiasedLengthDensity_ae
#print axioms unnormalizedMassBiasedLengthMeasure_eq
#print axioms massBiasedLengthMeasure_eq_crtTotalLengthMeasure
#print axioms isProbabilityMeasure_massBiasedLengthMeasure
#print axioms massBiasedLengthMeasure_eq_crtTotalLengthMeasure_of_pos
#print axioms unnormalizedLengthMeasure_univ_eq_massBias
#print axioms unnormalizedLengthMeasure_univ
#print axioms oddFact_eq_two_pow_mul_gamma_div_sqrt_pi
