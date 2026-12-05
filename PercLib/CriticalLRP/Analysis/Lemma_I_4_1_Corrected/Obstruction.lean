/- Preservation of the literal every-positive-radius Lemma-I.4.1 obstruction. -/
module

public import PercLib.CriticalLRP.Analysis.Cutoff.OffCorner.I41Counterexample

/-! # The literal every-positive-radius first-moment obstruction. -/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.hashCommand false

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Topology BigOperators

namespace PercLib.CriticalLRP.LemmaI41Corrected

open Orchestration Orchestration.Witness

/-- The uncorrected paper quantifier over every positive radius is false: the
actual normalized source witness has a genuine attained-radius corner already
for its real first cutoff moment. -/
theorem literal_every_positive_radius_differentiability_false
    (d : ℕ) (hd : 1 ≤ d) (α : ℝ) (hα : 0 < α)
    (hβ : 0 < (sourceModelWitness d hd α hα).betaCrit)
    (hsub : ∀ β : ℝ≥0, β < (sourceModelWitness d hd α hα).betaCrit →
      (∫⁻ ω, clusterVol ω (0 : (sourceModelWitness d hd α hα).V)
        ∂((sourceModelWitness d hd α hα).law β)) ≠ ⊤) :
    ¬ (∀ r : ℝ, 0 < r →
      ∃ L, HasDerivAt (sourceModelWitness d hd α hα).cutMassReal L r) :=
  sourceModelWitness_not_forall_hasDerivAt_cutMassReal_of_subcritical
    d hd α hα hβ hsub

#check literal_every_positive_radius_differentiability_false
#print axioms literal_every_positive_radius_differentiability_false

end PercLib.CriticalLRP.LemmaI41Corrected
