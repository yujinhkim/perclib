/-
Integrated from member packet `smx9gn1vj/m3` after coordinator source review
and independent strict compilation. The full member-relative source mapping is
retained in this batch's integration documentation. This is PARTIAL support,
not a FULL numbered-row promotion.
-/
module

public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I521.Basic

/-!
# Axiom audit for the I.5.21 recurrence component

All substantive exports use only the standard logical axioms.  These commands are
checked as part of the focused strict build and their output is retained in the
submission's verification log.
-/

set_option autoImplicit false
set_option linter.hashCommand false

#print axioms PercLib.CriticalLRP.I521.splitFactor_add_add_add
#print axioms PercLib.CriticalLRP.I521.sum_colourings_eq_sum_splitting
#print axioms PercLib.CriticalLRP.I521.sum_multiplicity
#print axioms PercLib.CriticalLRP.I521.familyDegree_left_add_right_add_bridge
#print axioms PercLib.CriticalLRP.I521.familyDegree_left_lt_of_ne
#print axioms PercLib.CriticalLRP.I521.familyDegree_right_lt_of_ne
#print axioms PercLib.CriticalLRP.I521.leftFamily_lex_lt
#print axioms PercLib.CriticalLRP.I521.rightFamily_lex_lt
#print axioms PercLib.CriticalLRP.I521.eq_of_stableRecurrence
#print axioms PercLib.CriticalLRP.I521.eq_of_brownianRecurrence
