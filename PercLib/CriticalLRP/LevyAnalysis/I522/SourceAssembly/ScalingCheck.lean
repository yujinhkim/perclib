/-
Integrated from
`.ultramath/smx9u3mr3/m8/PercLib/CriticalLRP/LevyAnalysis/I522/SourceAssembly/ScalingCheck.lean`.
Production base: 02feb43807cc159ad3ae2fb37bae8b8dfab7a480; Lean 4.35.0.
Imported from the reviewed smx9u3mr3 packet; remaining source inputs stay explicit.
-/

module
public import PercLib.CriticalLRP.LevyAnalysis.I522.SourceAssembly.Basic

/-! Definitional expansion of the I.5.22 empirical scaling constants. -/

open MeasureTheory
open scoped ENNReal

namespace PercLib.CriticalLRP.I522

open PercLib.CriticalLRP.Orchestration
open PercLib.CriticalLRP.LevyAnalysis.I533
open UltraM6

/-- The empirical measure has precisely the printed inverse size-biased mean and
spatial `σ(r)` scaling. -/
example (M : SourceModelData) (σ : ℝ → ℝ) (r : ℝ) (ω : Config M.V) :
    normalizedSizeBiasedEmpiricalMeasure M σ r ω =
      ENNReal.ofReal (((∫ ω, ((clusterVol ω (0 : M.V)).toReal) ^ 2 ∂M.cutLaw r) /
        ∫ ω, (clusterVol ω (0 : M.V)).toReal ∂M.cutLaw r)⁻¹) •
        Measure.map (fun x : M.V => ((σ r)⁻¹ : ℝ) • toVec x)
          (Measure.count.restrict (cluster ω (0 : M.V))) := by
  rfl

end PercLib.CriticalLRP.I522
