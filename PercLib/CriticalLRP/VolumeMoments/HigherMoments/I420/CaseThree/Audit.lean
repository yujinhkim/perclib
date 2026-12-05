/- Independent import and axiom audit for the Case-3 all-order capstone. -/
module

public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I420.CaseThree.Basic

/-!
# Case-3 all-order assembly: signature and axiom audit.
-/

set_option linter.hashCommand false

open PercLib.CriticalLRP
open PercLib.CriticalLRP.HigherMomentRusso

#check Orchestration.case3_moment_asymptotic_all_of_derivative
#check case3_moment_asymptotic_all_of_russo
#check case3_moment_asymptotic_all_of_case3HDLarge
#check case3_moment_asymptotic_all_of_case3HDLarge_of_susceptibilityBound

#print axioms Orchestration.case3_moment_asymptotic_all_of_derivative
#print axioms case3_moment_asymptotic_all_of_russo
#print axioms case3_moment_asymptotic_all_of_case3HDLarge
#print axioms case3_moment_asymptotic_all_of_case3HDLarge_of_susceptibilityBound
