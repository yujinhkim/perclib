/-
Integrated from `.ultramath/smx9k2mqq/m11` after coordinator source review
and strict compilation. This is a PARTIAL erratum, not a FULL row promotion.
-/
/-
# I.5.13: exact multiplicative-error ODE and normalization log-errors

The squared-logarithm coefficient-replacement step in the printed proof is not
available from logarithmic integrability alone. This module formalizes the
source-compatible correction: both normalization factors remain in the leading
terms, while only the independently proved five-arm remainder is bounded at the
squared-logarithm scale. No rate is invented.
-/
module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I513.LogRate.Main
public import PercLib.CriticalLRP.Analysis.GyrationMoments.I57CaseOne.Leading
public import PercLib.CriticalLRP.Analysis.Cutoff.I42.Capstone.Main
public import PercLib.CriticalLRP.Analysis.OpenTriangle.Case23

/-! Exact leading coefficients and source-compatible error rates for I.5.13. -/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false

@[expose] public section

noncomputable section

open MeasureTheory Measure Finset Filter Topology Set
open scoped ENNReal NNReal Topology BigOperators Asymptotics

namespace PercLib.CriticalLRP.Orchestration.I513.LogErrorCorrection

open PercLib.CriticalLRP Orchestration CriticalLRPConv
open PercLib.CriticalLRP.I58FluxTransport I58Covariance
open PercLib.CriticalLRP.Orchestration.I513.CoefficientAssembly
open PercLib.CriticalLRP.Orchestration.I513.CoefficientAssembly.SourceModelData

/-- A product of two `1 + error` factors has a logarithmic error whenever both
factors do. Only eventual boundedness is needed; it follows from convergence. -/
theorem one_add_mul_isLogErrorFunction {δ η : ℝ → ℝ}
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

/-- The printed coefficient-rate inference is false for the class of
normalization factors supplied by logarithmic integrability alone.  Every factor
below is a genuine logarithmic error, but both exact coefficient defects are the
same slow `(log r)^(-3/2)` profile.  This is a coefficient-model obstruction,
not a percolation counterexample. -/
theorem exists_logError_factors_with_slow_coefficient_products :
    ∃ E₀ H δ R : ℝ → ℝ,
      Analysis.IsLogErrorFunction E₀ ∧ Analysis.IsLogErrorFunction H ∧
      Analysis.IsLogErrorFunction δ ∧ Analysis.IsLogErrorFunction R ∧
      ¬ (fun r => (1 - E₀ r) * (1 + H r) - 1) =O[atTop]
        (fun r : ℝ => (Real.log r) ^ (-2 : ℝ)) ∧
      ¬ (fun r => (1 + δ r) * (1 + H r) ^ 2 * (1 + R r) - 1) =O[atTop]
        (fun r : ℝ => (Real.log r) ^ (-2 : ℝ)) := by
  let slow : ℝ → ℝ := fun r => (Real.log r) ^ (-(3 / 2) : ℝ)
  have hs : Analysis.IsLogErrorFunction slow :=
    LogRate.isLogErrorFunction_log_rpow_neg_three_halves
  have hn : Analysis.IsLogErrorFunction (fun r => -slow r) :=
    Analysis.isLogErrorFunction_neg hs
  have hz : Analysis.IsLogErrorFunction (fun _ : ℝ => (0 : ℝ)) := by
    simpa using Analysis.isLogErrorFunction_const_mul hs 0
  have hfail : ¬ slow =O[atTop] (fun r : ℝ => (Real.log r) ^ (-2 : ℝ)) :=
    LogRate.not_isBigO_log_rpow_neg_three_halves_log_sq
  refine ⟨fun r => -slow r, fun _ => 0, slow, fun _ => 0, hn, hz, hs, hz, ?_, ?_⟩
  · have hid : (fun r => (1 - -slow r) * (1 + (0 : ℝ)) - 1) = slow := by
      funext r
      ring
    rw [hid]
    exact hfail
  · have hid : (fun r => (1 + slow r) * (1 + (0 : ℝ)) ^ 2 * (1 + (0 : ℝ)) - 1) =
        slow := by
      funext r
      ring
    rw [hid]
    exact hfail

namespace SourceModelData

variable (M : SourceModelData)

/-- The genuine HD(2)/HD(3) first-moment error is a logarithmic error, not merely
an eventually vanishing ratio. The proof passes through the actual open-triangle
bound and the arbitrary-source first-moment ODE. -/
theorem isLogErrorFunction_p2H_of_HD23
    (hreg : M.Case2HD ∨ M.Case3HD)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤) :
    Analysis.IsLogErrorFunction M.p2H := by
  rcases hreg with hcase | hcase
  · exact PropositionI42Source.isLogErrorFunction_p2H_of_triangle_logTail M hsub htop
      (M.openTriangleSelf_lt_top_of_case2HD hcase)
      (M.isLogErrorFunction_nablaTail_of_HD_case2_or_case3 (Or.inl hcase))
  · exact PropositionI42Source.isLogErrorFunction_p2H_of_triangle_logTail M hsub htop
      (M.openTriangleSelf_lt_top_of_case3 hcase)
      (M.isLogErrorFunction_nablaTail_of_HD_case2_or_case3 (Or.inr hcase))

/-- The directional lattice-Riemann error is logarithmically integrable for every
nonzero direction. Its quantitative `O(1/r)` bound is independent of the phase. -/
theorem riemannRatioError_isLogErrorFunction {u : Fin M.d → ℝ} (hu : u ≠ 0) :
    Analysis.IsLogErrorFunction (riemannRatioError M u) := by
  obtain ⟨C, hC, hbound⟩ := exists_riemannRatioError_bound M hu
  obtain ⟨N, hN⟩ := eventually_atTop.1 hbound
  let r₀ := max 1 N
  have hr₀ : 0 < r₀ := lt_max_of_lt_left one_pos
  apply Analysis.isLogErrorFunction_of_denominator_bound
    (I57CaseOne.SourceModelData.measurable_riemannRatioError M u) hC hr₀
  intro r hr
  exact hN r (le_trans (le_max_right 1 N) hr)

/-- The first raw/source coefficient defect is a genuine logarithmic error under
HD(2)/(3), with no squared-logarithm rate asserted. -/
theorem firstCoefficientError_isLogErrorFunction_of_HD23
    (hreg : M.Case2HD ∨ M.Case3HD)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤) :
    Analysis.IsLogErrorFunction (firstCoefficientError M) := by
  have hH := isLogErrorFunction_p2H_of_HD23 M hreg hsub htop
  have hE0 : Analysis.IsLogErrorFunction (PivotFlux.cutE0 M) :=
    M.isLogErrorFunction_cutE0
  have hmain := one_add_mul_isLogErrorFunction (Analysis.isLogErrorFunction_neg hE0) hH
  refine Analysis.isLogErrorFunction_congr hmain ?_ ?_
  · filter_upwards with r
    unfold firstCoefficientError
    ring
  · unfold firstCoefficientError
    exact ((measurable_const.sub hE0.1.1).mul (measurable_const.add hH.1.1)).sub
      measurable_const

/-- The second raw/source coefficient defect is likewise a genuine logarithmic
error. This does not imply that multiplying it by `r^(2-α)` preserves either
logarithmic integrability or a squared-logarithm bound. -/
theorem secondCoefficientError_isLogErrorFunction_of_HD23
    (hreg : M.Case2HD ∨ M.Case3HD)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    {u : Fin M.d → ℝ} (hu : u ≠ 0) :
    Analysis.IsLogErrorFunction (secondCoefficientError M u) := by
  have hH := isLogErrorFunction_p2H_of_HD23 M hreg hsub htop
  have hδ := kernelError_isLogErrorFunction M
  have hR := riemannRatioError_isLogErrorFunction M hu
  have hδH := one_add_mul_isLogErrorFunction hδ hH
  have hsquare := one_add_mul_isLogErrorFunction hδH hH
  have htriple := one_add_mul_isLogErrorFunction hsquare hR
  refine Analysis.isLogErrorFunction_congr htriple ?_ ?_
  · filter_upwards with r
    unfold secondCoefficientError
    ring
  · have hδm : Measurable (kernelError M) := hδ.1.1
    have hHm : Measurable M.p2H := hH.1.1
    have hRm : Measurable (riemannRatioError M u) := hR.1.1
    unfold secondCoefficientError
    fun_prop

/-- Exact identity for the normalized second error in the zero-H, zero-Riemann
slice. Any slow kernel error survives unchanged in this slice. -/
theorem secondCoefficientError_eq_kernelError_of_zero_errors
    (u : Fin M.d → ℝ) (r : ℝ)
    (hH : M.p2H r = 0) (hR : riemannRatioError M u r = 0) :
    secondCoefficientError M u r = kernelError M r := by
  simp [secondCoefficientError, hH, hR]

/-- **Corrected exact-leading form of Lemma I.5.13.** Both coefficient errors
remain multiplied by the terms they actually normalize. The only term put into
a squared-logarithm envelope is the proved five-arm remainder. -/
theorem exists_betaAbsDeriv_mul_fourTermBracket_sub_multiplicativeLeading_bound
    (hreg : M.Case2HD ∨ M.Case3HD)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    (u : Fin M.d → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℝ in atTop,
      |(M.betaCrit : ℝ) * |deriv M.K r| * fourTermBracket M u r -
          ((2 * M.α / r) * (1 + firstCoefficientError M r) *
              (M2.displacementMoment M 1 r u).toReal +
            (M.α ^ 2 / (M.betaCrit : ℝ)) * r ^ (M.α + 1) *
              M2.DirectionalCovariance.sourceBallMoment M.S u *
              (1 + secondCoefficientError M u r))| ≤
        C * I58.uNormSq u * ((M2.gyrationMoment M r).toReal *
          (r ^ (-1 : ℝ) * (Real.log r) ^ (-2 : ℝ))) := by
  have hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal
      / ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1) := by
    simpa only [SourceModelData.cutMassReal] using
      I512.tendsto_cutMassReal_ratio_of_HD23 M hreg hsub htop
  have hβ0 : (M.betaCrit : ℝ) ≠ 0 := M.betaCrit_coe_ne_zero_of_hP hP
  have hβ : 0 < (M.betaCrit : ℝ) := M.betaCrit_coe_pos hβ0
  obtain ⟨C, hC, hraw₀⟩ :=
    I513.NormalizedAssembly.SourceModelData.exists_betaAbsDeriv_mul_sourceBall_four_sub_i58_leading_sourceError
      M hreg hsub htop u
  have hraw : ∀ᶠ r : ℝ in atTop,
      |((M.betaCrit : ℝ) * |deriv M.K r|) * fourTermBracket M u r -
        ((M.betaCrit : ℝ) * |deriv M.K r|) * rawLeading M u r| ≤
      C * I58.uNormSq u * ((M2.gyrationMoment M r).toReal *
        (r ^ (-1 : ℝ) * (Real.log r) ^ (-2 : ℝ))) := by
    filter_upwards [hraw₀] with r hr
    have hκ : 0 ≤ (M.betaCrit : ℝ) * |deriv M.K r| :=
      mul_nonneg (by positivity) (abs_nonneg _)
    calc
      |((M.betaCrit : ℝ) * |deriv M.K r|) * fourTermBracket M u r -
          ((M.betaCrit : ℝ) * |deriv M.K r|) * rawLeading M u r| =
          ((M.betaCrit : ℝ) * |deriv M.K r|) *
            |fourTermBracket M u r - rawLeading M u r| := by
              rw [← mul_sub, abs_mul, abs_of_nonneg hκ]
      _ ≤ _ := by simpa only [fourTermBracket, rawLeading] using hr
  refine ⟨C, hC, ?_⟩
  by_cases hu : u = 0
  · subst u
    filter_upwards [hraw] with r hr
    have hF : (M2.displacementMoment M 1 r (0 : Fin M.d → ℝ)).toReal = 0 := by
      rw [M2.displacementMoment_eq_tsum]
      simp [M2.dot]
    simpa [rawLeading, hF, dotR, M2.DirectionalCovariance.sourceBallMoment, M2.dot] using hr
  · filter_upwards [hraw, eventually_gt_atTop (0 : ℝ)] with r hr hpos
    have hfac1 := first_rawCoefficient_factorization M hpos hβ
    have hfac2 := second_rawCoefficient_factorization M hpos hβ hu
    have hid : (M.betaCrit : ℝ) * |deriv M.K r| * rawLeading M u r =
        (2 * M.α / r) * (1 + firstCoefficientError M r) *
            (M2.displacementMoment M 1 r u).toReal +
          (M.α ^ 2 / (M.betaCrit : ℝ)) * r ^ (M.α + 1) *
            M2.DirectionalCovariance.sourceBallMoment M.S u *
            (1 + secondCoefficientError M u r) := by
      unfold rawLeading
      rw [mul_add]
      rw [show (M.betaCrit : ℝ) * |deriv M.K r| *
          (2 * ((M.ball r).ncard : ℝ) * (M.cutMoment 1 r).toReal *
            (M2.displacementMoment M 1 r u).toReal) =
        ((M.betaCrit : ℝ) * |deriv M.K r| *
          (2 * ((M.ball r).ncard : ℝ) * (M.cutMoment 1 r).toReal)) *
            (M2.displacementMoment M 1 r u).toReal by ring,
        hfac1]
      rw [show (M.betaCrit : ℝ) * |deriv M.K r| *
          ((M.cutMoment 1 r).toReal ^ 2 *
            ∑ y ∈ (M.finite_ball r).toFinset, dotR u y ^ 2) =
        (M.α ^ 2 / (M.betaCrit : ℝ)) * r ^ (M.α + 1) *
          M2.DirectionalCovariance.sourceBallMoment M.S u *
            (1 + secondCoefficientError M u r) by exact hfac2]
    rw [← hid]
    exact hr

/-- Compact-tail almost-everywhere derivative form of the corrected leading ODE.
Differentiability is genuine almost-everywhere differentiability on positive
bounded windows; no attained-cutoff corner derivative is asserted. -/
theorem exists_compact_tail_ae_hasDerivAt_multiplicativeLeading
    (hreg : M.Case2HD ∨ M.Case3HD)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    (A : ℕ → Finset M.V) (hAmono : Monotone A) (hA : ∀ x : M.V, ∃ n, x ∈ A n)
    (S : ℕ → Finset (Sym2 M.V)) (hSmono : Monotone S)
    (hS : ∀ e : Sym2 M.V, ∃ n, e ∈ S n) (u : Fin M.d → ℝ) :
    ∃ R C : ℝ, 1 ≤ R ∧ 0 < C ∧
      ∀ {I : Set ℝ} {a b c : ℝ}, (∀ r ∈ I, R ≤ r) →
      (∀ r ∈ I, r ≤ c) → Set.uIcc a b ⊆ I → a ≤ b → b < c →
      ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Set.Ioo a b →
        HasDerivAt (fun r => (M2.displacementMoment M 1 r u).toReal)
          ((M.betaCrit : ℝ) * |deriv M.K x| * fourTermBracket M u x) x ∧
        |deriv (fun r => (M2.displacementMoment M 1 r u).toReal) x -
          ((2 * M.α / x) * (1 + firstCoefficientError M x) *
              (M2.displacementMoment M 1 x u).toReal +
            (M.α ^ 2 / (M.betaCrit : ℝ)) * x ^ (M.α + 1) *
              M2.DirectionalCovariance.sourceBallMoment M.S u *
              (1 + secondCoefficientError M u x))| ≤
        C * I58.uNormSq u * ((M2.gyrationMoment M x).toReal *
          (x ^ (-1 : ℝ) * (Real.log x) ^ (-2 : ℝ))) := by
  obtain ⟨R₀, _, _, hR₀, _, _, hold⟩ :=
    exists_compact_tail_ae_hasDerivAt_sourceError M hreg hsub htop
      A hAmono hA S hSmono hS u
  obtain ⟨C, hC, hmul⟩ :=
    exists_betaAbsDeriv_mul_fourTermBracket_sub_multiplicativeLeading_bound
      M hreg hsub htop u
  obtain ⟨N, hN⟩ := eventually_atTop.1 hmul
  let R : ℝ := max R₀ N
  have hR : 1 ≤ R := hR₀.trans (le_max_left _ _)
  refine ⟨R, C, hR, hC, ?_⟩
  intro I a b c hRI hIc hsubI hab hbc
  have hRI₀ : ∀ r ∈ I, R₀ ≤ r := by
    intro r hr
    exact (le_max_left R₀ N).trans (hRI r hr)
  filter_upwards [hold hRI₀ hIc hsubI hab hbc] with x hx
  intro hxab
  have hxI : x ∈ I := hsubI (Set.Icc_subset_uIcc (Set.Ioo_subset_Icc_self hxab))
  have hxN : N ≤ x := (le_max_right R₀ N).trans (hRI x hxI)
  have hder := (hx hxab).1
  refine ⟨hder, ?_⟩
  rw [hder.deriv]
  exact hN x hxN

end SourceModelData
end PercLib.CriticalLRP.Orchestration.I513.LogErrorCorrection

end
