module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I57CaseOneODE.Basic

/-!
# Assembly of the Case-1 second directional-moment ODE

This file combines the completed I.5.8 derivative estimate with the two Case-1
remainders and the two exact coefficient-normalization errors. -/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public section

noncomputable section

open MeasureTheory Measure Finset Filter Topology Set
open scoped ENNReal NNReal Topology BigOperators

namespace PercLib.CriticalLRP.I57CaseOneODE

open PercLib.CriticalLRP Orchestration
open I513.CoefficientAssembly
open PercLib.CriticalLRP.I58FluxTransport I58Covariance

namespace SourceModelData

variable (M : SourceModelData)

private theorem isLogErrorFunction_abs {e : ℝ → ℝ} (he : Analysis.IsLogErrorFunction e) :
    Analysis.IsLogErrorFunction (fun r => |e r|) :=
  ⟨CaseOne.logIntegrable_abs he.1, (tendsto_zero_iff_abs_tendsto_zero e).1 he.2⟩

/-- The assembled error has both convergence to zero and logarithmic integrability. -/
theorem i57CaseOneODEError_isLogErrorFunction (C : ℝ) (u : Fin M.d → ℝ)
    (h3α : 3 * M.α < (M.d : ℝ)) (hsub : M.SubcriticalFiniteMean)
    (htop : M.uncutMean M.betaCrit = ⊤) (hu : u ≠ 0) :
    Analysis.IsLogErrorFunction (i57CaseOneODEError M C u) := by
  have hV := (M.caseOne_i57FirstVolumeWindowError h3α hsub htop).2.2
  have hG := I57Case1Mixed.Orchestration.SourceModelData.isLogErrorFunction_mixedSpatialRatio_of_caseOne
    M u h3α hsub htop
  have hE1 := I57CaseOne.SourceModelData.firstCoefficientError_isLogErrorFunction_caseOne
    M h3α hsub htop
  have hE2 := I57CaseOne.SourceModelData.secondCoefficientError_isLogErrorFunction_caseOne
    M h3α hsub htop hu
  have hV' := Analysis.isLogErrorFunction_const_mul hV
    (3 * C * (4 / M2.DirectionalCovariance.sourceBallMoment M.S u))
  have hG1 := Analysis.isLogErrorFunction_const_mul hG (6 * (2 : ℝ) ^ (M.d + 1))
  have hG2 := Analysis.isLogErrorFunction_const_mul hG
    (6 * (4 / M2.DirectionalCovariance.sourceBallMoment M.S u))
  have hE1' := isLogErrorFunction_abs hE1
  have hE2' := isLogErrorFunction_abs hE2
  exact Analysis.isLogErrorFunction_add
    (Analysis.isLogErrorFunction_add
      (Analysis.isLogErrorFunction_add
        (Analysis.isLogErrorFunction_add hV' hG1) hG2) hE1') hE2'

/-- For a nonzero direction the source leading sum is strictly positive at every
positive radius with positive critical intensity. -/
theorem sourceLeading_pos (hβ : 0 < (M.betaCrit : ℝ)) {r : ℝ} (hr : 0 < r)
    {u : Fin M.d → ℝ} (hu : u ≠ 0) : 0 < sourceLeading M u r := by
  have hI : 0 < M2.DirectionalCovariance.sourceBallMoment M.S u :=
    M2.DirectionalCovariance.sourceBallMoment_pos M.S (by have hd := M.hd; omega) hu
  have hA : 0 ≤ (2 * M.α / r) * (M2.displacementMoment M 1 r u).toReal :=
    mul_nonneg (div_nonneg (mul_nonneg (by norm_num) M.hα.le) hr.le) ENNReal.toReal_nonneg
  have hB : 0 < (M.α ^ 2 / (M.betaCrit : ℝ)) * r ^ (M.α + 1) *
      M2.DirectionalCovariance.sourceBallMoment M.S u := by
    exact mul_pos (mul_pos (div_pos (sq_pos_of_pos M.hα) hβ)
      (Real.rpow_pos_of_pos hr _)) hI
  exact add_pos_of_nonneg_of_pos hA hB

end SourceModelData
end PercLib.CriticalLRP.I57CaseOneODE
