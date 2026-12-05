/-
Integrated from member packet `smx9k2mqq/m3/src` after coordinator source review
and independent strict compilation. This is PARTIAL support, not a FULL
numbered-row promotion.
-/
module

public import PercLib.CriticalLRP.LevyAnalysis.I533.Basic

/-!
# Axiom audit for the I.5.33 truncation theorem
-/

set_option linter.hashCommand false
set_option linter.style.longLine false

#print axioms
  PercLib.CriticalLRP.LevyAnalysis.I533.exists_innerLimits_and_iteratedLimit_of_uniform_truncation
