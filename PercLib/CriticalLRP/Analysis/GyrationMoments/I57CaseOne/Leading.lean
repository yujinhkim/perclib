module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I57CaseOne.Main
public import PercLib.CriticalLRP.Analysis.GyrationMoments.I513.CoefficientAssembly.Main

/-!
# Case-1 normalization errors for the I.5.7 leading ODE terms

This module discharges the two coefficient-normalization errors already defined in
`I513.CoefficientAssembly`.  It uses only Case-1 first-moment data and the model's
kernel and lattice-Riemann errors; none of the HD-specific gyration lower bounds
used by the later I.5.13 wrappers is imported into the proof.  The second mixed
spatial remainder of I.5.7 is not addressed here.
-/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public section

noncomputable section

open MeasureTheory Measure Finset Filter Topology Set
open scoped ENNReal NNReal Topology BigOperators

namespace PercLib.CriticalLRP.I57CaseOne

open PercLib.CriticalLRP Orchestration
open I513.CoefficientAssembly
open PercLib.CriticalLRP.I58FluxTransport I58Covariance

/-- A product of two `1 + error` factors has a logarithmic error whenever both
factors do.  The bounded factor is chosen from convergence of the first error,
so no global boundedness is imposed near radius zero. -/
private theorem one_add_mul_isLogErrorFunction {δ η : ℝ → ℝ}
    (hδ : Analysis.IsLogErrorFunction δ) (hη : Analysis.IsLogErrorFunction η) :
    Analysis.IsLogErrorFunction (fun r => (1 + δ r) * (1 + η r) - 1) := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hδ.2 1 zero_lt_one
  have hb : ∀ r : ℝ, N ≤ r → |δ r| ≤ 1 := by
    intro r hr
    have h := hN r hr
    rw [Real.dist_eq, sub_zero] at h
    exact h.le
  have hprod : Analysis.IsLogErrorFunction (fun r => δ r * η r) :=
    CornerSafe.isLogErrorFunction_mul_right_bounded hη hδ.1.1 hb
  have hsum : Analysis.IsLogErrorFunction (fun r => δ r + η r + δ r * η r) :=
    Analysis.isLogErrorFunction_add (Analysis.isLogErrorFunction_add hδ hη) hprod
  refine Analysis.isLogErrorFunction_congr hsum ?_ ?_
  · filter_upwards with r
    ring
  · exact ((measurable_const.add hδ.1.1).mul (measurable_const.add hη.1.1)).sub
      measurable_const

namespace SourceModelData

variable (M : SourceModelData)

/-- The quadratic Riemann error in the source leading driver is measurable:
its finite-ball numerator is monotone in the radius. -/
theorem measurable_riemannRatioError (u : Fin M.d → ℝ) :
    Measurable (riemannRatioError M u) := by
  have hN : Monotone (fun r : ℝ =>
      ∑ y ∈ (M.finite_ball r).toFinset, dotR u y ^ 2) := by
    intro r s hrs
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact Set.Finite.toFinset_mono (BallAverage.ball_mono M hrs)
    · intro y _ _
      positivity
  have hNm := hN.measurable
  unfold riemannRatioError
  fun_prop

/-- In Case 1 the directional Riemann ratio error is logarithmically integrable. -/
theorem riemannRatioError_isLogErrorFunction_caseOne
    (h3α : 3 * M.α < (M.d : ℝ)) (hsub : M.SubcriticalFiniteMean)
    (htop : M.uncutMean M.betaCrit = ⊤) {u : Fin M.d → ℝ} (hu : u ≠ 0) :
    Analysis.IsLogErrorFunction (riemannRatioError M u) := by
  obtain ⟨C, hC, hbound⟩ :=
    I513.CoefficientAssembly.SourceModelData.exists_riemannRatioError_bound M hu
  obtain ⟨N, hN⟩ := eventually_atTop.1 hbound
  let r₀ := max 1 N
  have hr₀ : 0 < r₀ := lt_max_of_lt_left one_pos
  apply Analysis.isLogErrorFunction_of_denominator_bound
    (measurable_riemannRatioError M u) hC hr₀
  intro r hr
  exact hN r (le_trans (le_max_right 1 N) hr)

/-- The raw first leading coefficient has a Case-1 logarithmic normalization error. -/
theorem firstCoefficientError_isLogErrorFunction_caseOne
    (h3α : 3 * M.α < (M.d : ℝ)) (hsub : M.SubcriticalFiniteMean)
    (htop : M.uncutMean M.betaCrit = ⊤) :
    Analysis.IsLogErrorFunction (firstCoefficientError M) := by
  obtain ⟨_, _, hH⟩ := PropositionI42Source.caseOne M h3α hsub htop
  have hE0 : Analysis.IsLogErrorFunction (PivotFlux.cutE0 M) :=
    ⟨CaseOne.logIntegrable_cutE0 M, PivotFlux.tendsto_cutE0 M⟩
  have hE0m : Measurable (PivotFlux.cutE0 M) := hE0.1.1
  have hHm : Measurable M.p2H := hH.1.1
  have hmain := one_add_mul_isLogErrorFunction (Analysis.isLogErrorFunction_neg hE0) hH
  refine Analysis.isLogErrorFunction_congr hmain ?_ ?_
  · filter_upwards with r
    unfold firstCoefficientError
    ring
  · unfold firstCoefficientError
    fun_prop

/-- The raw second leading coefficient has a Case-1 logarithmic normalization error
for each nonzero direction.  The square of the first-moment factor is handled by
two uses of the product closure, not by an asymptotic-rate assumption. -/
theorem secondCoefficientError_isLogErrorFunction_caseOne
    (h3α : 3 * M.α < (M.d : ℝ)) (hsub : M.SubcriticalFiniteMean)
    (htop : M.uncutMean M.betaCrit = ⊤) {u : Fin M.d → ℝ} (hu : u ≠ 0) :
    Analysis.IsLogErrorFunction (secondCoefficientError M u) := by
  obtain ⟨_, _, hH⟩ := PropositionI42Source.caseOne M h3α hsub htop
  have hδ := I513.CoefficientAssembly.SourceModelData.kernelError_isLogErrorFunction M
  have hR := riemannRatioError_isLogErrorFunction_caseOne M h3α hsub htop hu
  have hδm : Measurable (kernelError M) := hδ.1.1
  have hHm : Measurable M.p2H := hH.1.1
  have hRm : Measurable (riemannRatioError M u) := hR.1.1
  have hδH := one_add_mul_isLogErrorFunction hδ hH
  have hsquare := one_add_mul_isLogErrorFunction hδH hH
  have htriple := one_add_mul_isLogErrorFunction hsquare hR
  refine Analysis.isLogErrorFunction_congr htriple ?_ ?_
  · filter_upwards with r
    unfold secondCoefficientError
    ring
  · unfold secondCoefficientError
    fun_prop

/-- The first volume-window error and both source-leading normalization errors,
all in the actual Case-1 asymptotic/log-integrable form. -/
theorem caseOne_i57LeadingErrorPackage
    (h3α : 3 * M.α < (M.d : ℝ)) (hsub : M.SubcriticalFiniteMean)
    (htop : M.uncutMean M.betaCrit = ⊤) {u : Fin M.d → ℝ} (hu : u ≠ 0) :
    Analysis.IsLogErrorFunction M.i57FirstVolumeWindowError ∧
      Analysis.IsLogErrorFunction (firstCoefficientError M) ∧
      Analysis.IsLogErrorFunction (secondCoefficientError M u) :=
  ⟨(M.caseOne_i57FirstVolumeWindowError h3α hsub htop).2.2,
    firstCoefficientError_isLogErrorFunction_caseOne M h3α hsub htop,
    secondCoefficientError_isLogErrorFunction_caseOne M h3α hsub htop hu⟩

end SourceModelData
end PercLib.CriticalLRP.I57CaseOne
