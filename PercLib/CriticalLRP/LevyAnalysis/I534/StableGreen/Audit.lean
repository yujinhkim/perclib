/-
Integrated from `.ultramath/smx9k2mqq/m1` after coordinator source review
and strict compilation. This is PARTIAL stable-Green input, not a FULL
I.5.34 theorem or canonical-moment construction.
-/
/- Axiom audit for the stable Green integration artifact. -/
module

public import PercLib.CriticalLRP.LevyAnalysis.I534.StableGreen.Basic

/-! # Axiom audit for the stable Green integration artifact. -/

set_option autoImplicit false
set_option linter.hashCommand false

namespace PercLib.CriticalLRP.Orchestration.I534StableGreen

#print axioms stableGreenEReal_eq_integral_ae_global
#print axioms lintegral_Ioi_le_riesz_of_two_bounds

end PercLib.CriticalLRP.Orchestration.I534StableGreen
