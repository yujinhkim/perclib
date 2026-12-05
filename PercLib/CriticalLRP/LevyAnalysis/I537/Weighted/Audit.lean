/-
Integrated from `.ultramath/smx9k2mqq/m5` after coordinator source review
and strict compilation. The genuine X^n weighted laws are PARTIAL input,
not FULL I.5.37 formalization.
-/
module

public import PercLib.CriticalLRP.LevyAnalysis.I537.Weighted.Assembly

/-! Axiom audit for the raw weighted-measure I.5.37 transfer. -/

set_option linter.hashCommand false

#print axioms PercLib.CriticalLRP.LevyAnalysis.I537.integral_eq_mass_toReal_mul_integral_normalize
#print axioms PercLib.CriticalLRP.LevyAnalysis.I537.mass_toReal_pos_of_nonzero
#print axioms PercLib.CriticalLRP.LevyAnalysis.I537.integral_pow_normalize_eq_div
#print axioms PercLib.CriticalLRP.LevyAnalysis.I537.ae_nonneg_normalize
#print axioms PercLib.CriticalLRP.LevyAnalysis.I537.integrable_normalize
#print axioms PercLib.CriticalLRP.LevyAnalysis.I537.mass_toReal_eq_integral_pow_zero
#print axioms PercLib.CriticalLRP.LevyAnalysis.I537.weightedDensityMeasure
#print axioms PercLib.CriticalLRP.LevyAnalysis.I537.weightedPushforward
#print axioms PercLib.CriticalLRP.LevyAnalysis.I537.integral_weightedPushforward
#print axioms PercLib.CriticalLRP.LevyAnalysis.I537.ae_nonneg_weightedPushforward
#print axioms PercLib.CriticalLRP.LevyAnalysis.I537.finiteMeasure_weighted_doubleLimit
#print axioms PercLib.CriticalLRP.LevyAnalysis.I537.exists_sharpLevel_weightedPushforward_integral
