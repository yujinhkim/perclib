module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I57Uniform.Defs

/-! # The two HD regimes of Lemma I.5.7

The accepted corrected I.5.13 package retains both coefficient errors
multiplicatively. The source's directional lower comparison absorbs its
squared-log five-arm remainder into the self-leading term. No stronger
coefficient-rate hypothesis is used.
-/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public section

noncomputable section

open MeasureTheory Measure Finset Filter Topology Set
open scoped ENNReal NNReal Topology BigOperators

namespace PercLib.CriticalLRP.I57Uniform

open PercLib.CriticalLRP Orchestration
open I513.CoefficientAssembly
open PercLib.CriticalLRP.I58FluxTransport I58Covariance
open I57CaseOneODE

/-- Scalar absorption of multiplicative leading defects and a remainder already
charged to the first leading summand. -/
theorem normalized_error_of_multiplicative_bound
    {raw A B rem e₁ e₂ k l : ℝ}
    (hraw : |raw - ((1 + e₁) * A + (1 + e₂) * B)| ≤ rem)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hkl : 0 ≤ k * l)
    (hrem : rem ≤ k * l * A) :
    |raw - (A + B)| ≤ (|e₁| + |e₂| + k * l) * (A + B) := by
  have hcross : |e₁ * A + e₂ * B| ≤ |e₁| * A + |e₂| * B := by
    calc
      |e₁ * A + e₂ * B| ≤ |e₁ * A| + |e₂ * B| := abs_add_le _ _
      _ = |e₁| * A + |e₂| * B := by
        rw [abs_mul, abs_mul, abs_of_nonneg hA, abs_of_nonneg hB]
  calc
    |raw - (A + B)| ≤
        |raw - ((1 + e₁) * A + (1 + e₂) * B)| + |e₁ * A + e₂ * B| := by
      have hid : raw - (A + B) =
          (raw - ((1 + e₁) * A + (1 + e₂) * B)) + (e₁ * A + e₂ * B) := by ring
      rw [hid]
      exact abs_add_le _ _
    _ ≤ rem + (|e₁| * A + |e₂| * B) := add_le_add hraw hcross
    _ ≤ k * l * A + (|e₁| * A + |e₂| * B) := add_le_add_left hrem _
    _ ≤ (|e₁| + |e₂| + k * l) * (A + B) := by
      nlinarith [mul_nonneg (abs_nonneg e₁) hB, mul_nonneg (abs_nonneg e₂) hA,
        mul_nonneg hkl hB]

/-- The squared-logarithm error profile, in the exact source normalization. -/
theorem isLogErrorFunction_log_rpow_neg_two :
    Analysis.IsLogErrorFunction (fun r : ℝ => (Real.log r) ^ (-2 : ℝ)) := by
  have hp : (1 : ℝ) < 2 := by norm_num
  refine ⟨?_, ?_⟩
  · refine ⟨by fun_prop, 2, by norm_num, ?_⟩
    have hint := Analysis.integrableOn_log_rpow_neg_div_id hp
    refine hint.congr_fun (fun r hr => ?_) measurableSet_Ioi
    have hlog : 0 < Real.log r := Real.log_pos (lt_trans (by norm_num) hr)
    rw [abs_of_pos (Real.rpow_pos_of_pos hlog _)]
  · simpa only [Function.comp_def] using
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).comp Real.tendsto_log_atTop

/-- Absolute value preserves the source's logarithmic-error predicate. -/
theorem isLogErrorFunction_abs {e : ℝ → ℝ} (he : Analysis.IsLogErrorFunction e) :
    Analysis.IsLogErrorFunction (fun r => |e r|) :=
  ⟨he.1.abs, (tendsto_zero_iff_abs_tendsto_zero e).1 he.2⟩

/-- The corrected multiplicative I.5.13 estimate becomes a logarithmic-error
bound against the literal I.5.7 leading sum, using only display (I.5.13). -/
theorem exists_hd_sourceLeading_log_bound (M : SourceModelData)
    (hreg : M.Case2HD ∨ M.Case3HD)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    {u : Fin M.d → ℝ} (hu : u ≠ 0) (hLower : DirectionalGyrationLower M u) :
    ∃ K : ℝ, 0 ≤ K ∧
      Analysis.IsLogErrorFunction (fun r =>
        |firstCoefficientError M r| + |secondCoefficientError M u r| +
          K * (Real.log r) ^ (-2 : ℝ)) ∧
      ∀ᶠ r : ℝ in atTop,
        |(M.betaCrit : ℝ) * |deriv M.K r| * fourTermBracket M u r - sourceLeading M u r| ≤
          (|firstCoefficientError M r| + |secondCoefficientError M u r| +
            K * (Real.log r) ^ (-2 : ℝ)) * sourceLeading M u r := by
  obtain ⟨c, hc, hlower⟩ := hLower
  obtain ⟨C, hC, hmul⟩ :=
    I513.LogErrorCorrection.SourceModelData.exists_betaAbsDeriv_mul_fourTermBracket_sub_multiplicativeLeading_bound
      M hreg hsub htop u
  let K : ℝ := C * I58.uNormSq u / (2 * M.α * c)
  have hK : 0 ≤ K := by
    dsimp [K]
    exact div_nonneg (mul_nonneg hC.le (I58.uNormSq_nonneg u)) (mul_pos (mul_pos (by norm_num) M.hα) hc).le
  have hE₁ := isLogErrorFunction_abs
    (I513.LogErrorCorrection.SourceModelData.firstCoefficientError_isLogErrorFunction_of_HD23
      M hreg hsub htop)
  have hE₂ := isLogErrorFunction_abs
    (I513.LogErrorCorrection.SourceModelData.secondCoefficientError_isLogErrorFunction_of_HD23
      M hreg hsub htop hu)
  have hlog := Analysis.isLogErrorFunction_const_mul isLogErrorFunction_log_rpow_neg_two K
  refine ⟨K, hK, Analysis.isLogErrorFunction_add
    (Analysis.isLogErrorFunction_add hE₁ hE₂) hlog, ?_⟩
  filter_upwards [hmul, hlower, eventually_ge_atTop (1 : ℝ)] with r hr hcr hr1
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  have hβ : 0 < (M.betaCrit : ℝ) := PowerLawI42.betaCrit_pos_of_uncutMean_eq_top M htop
  let A : ℝ := (2 * M.α / r) * (M2.displacementMoment M 1 r u).toReal
  let B : ℝ := (M.α ^ 2 / (M.betaCrit : ℝ)) * r ^ (M.α + 1) *
    M2.DirectionalCovariance.sourceBallMoment M.S u
  let R : ℝ := C * I58.uNormSq u * ((M2.gyrationMoment M r).toReal *
    (r ^ (-1 : ℝ) * (Real.log r) ^ (-2 : ℝ)))
  let l : ℝ := (Real.log r) ^ (-2 : ℝ)
  have hl : 0 ≤ l := by
    dsimp [l]
    exact Real.rpow_nonneg (Real.log_nonneg hr1) _
  have hA : 0 ≤ A := by
    dsimp [A]
    exact mul_nonneg (div_nonneg (mul_nonneg (by norm_num) M.hα.le) hr0.le)
      ENNReal.toReal_nonneg
  have hB : 0 ≤ B := by
    have hI : 0 < M2.DirectionalCovariance.sourceBallMoment M.S u :=
      M2.DirectionalCovariance.sourceBallMoment_pos M.S (by have hd := M.hd; omega) hu
    dsimp [B]
    positivity
  have hlowdiv : c * (M2.gyrationMoment M r).toReal / r ≤
      (M2.displacementMoment M 1 r u).toReal / r :=
    div_le_div_of_nonneg_right hcr hr0.le
  have hcf : 0 ≤ C * I58.uNormSq u / c :=
    div_nonneg (mul_nonneg hC.le (I58.uNormSq_nonneg u)) hc.le
  have hR : R ≤ K * l * A := by
    dsimp [R, K, A]
    rw [Real.rpow_neg_one]
    calc
      C * I58.uNormSq u * ((M2.gyrationMoment M r).toReal *
          (r⁻¹ * (Real.log r) ^ (-2 : ℝ))) =
          (C * I58.uNormSq u / c) *
            (c * (M2.gyrationMoment M r).toReal / r) *
              (Real.log r) ^ (-2 : ℝ) := by
        field_simp [hc.ne', hr0.ne']
      _ ≤ (C * I58.uNormSq u / c) *
            ((M2.displacementMoment M 1 r u).toReal / r) *
              (Real.log r) ^ (-2 : ℝ) := by gcongr
      _ = C * I58.uNormSq u / (2 * M.α * c) * (Real.log r) ^ (-2 : ℝ) *
            ((2 * M.α / r) * (M2.displacementMoment M 1 r u).toReal) := by
        field_simp [hc.ne', M.hα.ne', hr0.ne']
  have hraw : |(M.betaCrit : ℝ) * |deriv M.K r| * fourTermBracket M u r -
      ((1 + firstCoefficientError M r) * A + (1 + secondCoefficientError M u r) * B)| ≤ R := by
    have hid : (1 + firstCoefficientError M r) * A + (1 + secondCoefficientError M u r) * B =
        (2 * M.α / r) * (1 + firstCoefficientError M r) *
            (M2.displacementMoment M 1 r u).toReal +
          (M.α ^ 2 / (M.betaCrit : ℝ)) * r ^ (M.α + 1) *
            M2.DirectionalCovariance.sourceBallMoment M.S u *
              (1 + secondCoefficientError M u r) := by
      dsimp [A, B]
      ring
    rw [hid]
    exact hr
  have hfinal := normalized_error_of_multiplicative_bound hraw hA hB (mul_nonneg hK hl) hR
  simpa only [sourceLeading, A, B, K, l] using hfinal

end PercLib.CriticalLRP.I57Uniform
