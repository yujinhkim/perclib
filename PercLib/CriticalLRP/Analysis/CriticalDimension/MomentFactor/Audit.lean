/-
Integrated from `.ultramath/smx9el7t1/m7/Audit.lean` after
independent strict coordinator compilation at base
02feb43807cc159ad3ae2fb37bae8b8dfab7a480; these are reviewed I.1.15 components.
-/
/-
Direction A deliverable (m7): a complete cutoff-moment half of Theorem I.1.15.

Inputs: an arbitrary normalized SourceModelData M, hsub, htop, d=3α, Hydro.
Output: R≥1 and A=factor M R, globally positive, bounded and measurable,
slowly varying, exactly equal to the actual size-biased scale on [R,∞), with
all-order real and ENNReal cutoff-moment ratio-one asymptotics.

Boundedness is not taken as an input and does not follow merely from RV(0):
the ordinary atlas inequality E2≤E1^3 and I.4.2's bound E1≤B r^α imply
rawFactor≤B². Constant glue before R handles all early radii without changing
an asymptotic. I.4.20 supplies the exact mixedMoment ratio, and the identity
mixedMoment/I116rhs = E1/(c r^α) eventually transports it to I116rhs.

Not claimed here: construction of A_n* with the exact global MutuallyInverse
identity, or the actual uncut tail. Those are the only missing parts of the
frozen full I.1.15 after this factor is supplied. No hfin is needed for the
cutoff-moment half; it remains a separate input for critical tail restoration.
-/
module

public import PercLib.CriticalLRP.Analysis.CriticalDimension.MomentFactor.Final

/-!
Comprehensive standard-only axiom audit for every exported proof.
-/

set_option linter.hashCommand false

#print axioms PercLib.CriticalLRP.TheoremI115.moment_ne_top_of_firstMoment
#print axioms PercLib.CriticalLRP.TheoremI115.mom_eq_toReal
#print axioms PercLib.CriticalLRP.TheoremI115.mom_one_pos_of_firstMoment
#print axioms PercLib.CriticalLRP.TheoremI115.mom_two_pos_of_firstMoment
#print axioms PercLib.CriticalLRP.TheoremI115.rawFactor_pos_of_firstMoment
#print axioms PercLib.CriticalLRP.TheoremI115.rawFactor_measurable_of_firstMoment
#print axioms PercLib.CriticalLRP.TheoremI115.factor_measurable_of_firstMoment
#print axioms PercLib.CriticalLRP.TheoremI115.factor_pos_of_firstMoment
#print axioms PercLib.CriticalLRP.TheoremI115.factor_eq_raw
#print axioms PercLib.CriticalLRP.TheoremI115.scaleMap_factor_of_le
#print axioms PercLib.CriticalLRP.TheoremI115.rawFactor_slowlyVarying
#print axioms PercLib.CriticalLRP.TheoremI115.factor_slowlyVarying
#print axioms PercLib.CriticalLRP.TheoremI115.rawFactor_abs_le_of_momentBound
#print axioms PercLib.CriticalLRP.TheoremI115.factor_bounded_of_momentBound
#print axioms PercLib.CriticalLRP.TheoremI115.I116rhs_pos_of_pos
#print axioms PercLib.CriticalLRP.TheoremI115.real_moment_asymptotic
#print axioms PercLib.CriticalLRP.TheoremI115.ennreal_moment_asymptotic
#print axioms PercLib.CriticalLRP.TheoremI115.criticalDimension_caseTwo_moment_package
