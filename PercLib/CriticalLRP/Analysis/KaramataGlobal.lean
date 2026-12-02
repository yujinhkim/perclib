module

public import PercLib.CriticalLRP.Analysis.KaramataSource

@[expose] public section

/-!
# Global corrected form of Karamata's two integral assertions

The tail coefficient is the corrected `-1 / (α + 1)`. Local integrability is
kept visible; it is not inferred from the ratio limits.
-/

set_option autoImplicit false

namespace PercLib.CriticalLRP.Analysis.KaramataSourceAudit

open Filter Set MeasureTheory
open scoped Topology

/-- Primitive Karamata from one, with no additional positivity premise. -/
theorem primitive_from_one_global {f : ℝ → ℝ} {α : ℝ} (hα : -1 < α)
    (hmeas : Measurable f) (hloc : LocallyIntegrableOn f (Ioi 0))
    (hrv : RegularlyVaryingAtTop f α) :
    Tendsto (fun R => (∫ s in 1..R, f s) / (R * f R)) atTop
      (𝓝 (1 / (α + 1))) := by
  apply primitive_from_one hα hmeas hrv
  intro x y hx hxy
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hxy (by simp)]
  exact (locallyIntegrableOn_iff isLocallyClosed_Ioi).1 hloc (Icc x y)
    (fun z hz => lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one hx) hz.1) isCompact_Icc

/-- Corrected tail Karamata, with both the integrability assertion used by the
source and the correct limiting coefficient. -/
theorem tail_global {f : ℝ → ℝ} {α : ℝ} (hα : α < -1)
    (hmeas : Measurable f) (hloc : LocallyIntegrableOn f (Ioi 0))
    (hrv : RegularlyVaryingAtTop f α) :
    (∀ R : ℝ, 0 < R → IntegrableOn f (Ioi R)) ∧
      Tendsto (fun R => (∫ s in Ioi R, f s) / (R * f R)) atTop
        (𝓝 (-1 / (α + 1))) := by
  exact ⟨fun R hR => integrableOn_Ioi_of_regularlyVarying hα hmeas hloc hrv R hR,
    lemma_I_2_10_tail hα hmeas hloc hrv⟩

set_option linter.hashCommand false
#print axioms primitive_from_one_global
#print axioms tail_global

end PercLib.CriticalLRP.Analysis.KaramataSourceAudit
