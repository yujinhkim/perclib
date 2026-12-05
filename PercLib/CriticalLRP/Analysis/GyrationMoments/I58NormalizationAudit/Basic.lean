/-
Independent scalar audit helpers for Lemma I.5.8.

This file deliberately does not assert the normalized capstone. It records the
exact error budget supplied by the accepted factoring/covariance interfaces and
the nonzero-denominator requirement for the beta_c |J'| normalization.
-/
module

public import PercLib.CriticalLRP.I58Factoring.Main
public import PercLib.CriticalLRP.Analysis.GyrationMoments.I58Aggregation.Basic

/-!
# Fixed-radius normalization helpers for Lemma I.5.8
-/

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ENNReal NNReal Topology Asymptotics

@[expose] public section

namespace PercLib.CriticalLRP.I58NormalizationAudit

/-- The error budget obtained from `firstConnectedError = H`,
`secondConnectedError = G`, `|T3| ≤ G`, and `|T4| ≤ (G + H) / 2`.
The coefficient `6` on `G` is the one supplied by the accepted interfaces. -/
theorem abs_fourTerm_sub_twoLeading_le_three_mul_add_six_mul
    {A C T3 T4 L₁ L₂ G H : ℝ}
    (h₁ : |L₁ - A| ≤ H) (h₂ : |L₂ - C| ≤ G)
    (h₃ : |T3| ≤ G) (h₄ : |T4| ≤ (G + H) / 2) :
    |A + 2 * C - 2 * T3 - 4 * T4 - (L₁ + 2 * L₂)| ≤ 3 * H + 6 * G := by
  have h₁lo := neg_le_of_abs_le h₁
  have h₁hi := le_of_abs_le h₁
  have h₂lo := neg_le_of_abs_le h₂
  have h₂hi := le_of_abs_le h₂
  have h₃lo := neg_le_of_abs_le h₃
  have h₃hi := le_of_abs_le h₃
  have h₄lo := neg_le_of_abs_le h₄
  have h₄hi := le_of_abs_le h₄
  rw [abs_le]
  constructor <;> linarith

/-- If the PDF's displayed T3 bound `|T3| ≤ G / 2` is available, the error budget
improves to `3 H + 5 G`. This is not used in the accepted-interface bound above. -/
theorem abs_fourTerm_sub_twoLeading_le_three_mul_add_five_mul_of_t3_half
    {A C T3 T4 L₁ L₂ G H : ℝ}
    (h₁ : |L₁ - A| ≤ H) (h₂ : |L₂ - C| ≤ G)
    (h₃ : |T3| ≤ G / 2) (h₄ : |T4| ≤ (G + H) / 2) :
    |A + 2 * C - 2 * T3 - 4 * T4 - (L₁ + 2 * L₂)| ≤ 3 * H + 5 * G := by
  have h₁lo := neg_le_of_abs_le h₁
  have h₁hi := le_of_abs_le h₁
  have h₂lo := neg_le_of_abs_le h₂
  have h₂hi := le_of_abs_le h₂
  have h₃lo := neg_le_of_abs_le h₃
  have h₃hi := le_of_abs_le h₃
  have h₄lo := neg_le_of_abs_le h₄
  have h₄hi := le_of_abs_le h₄
  rw [abs_le]
  constructor <;> linarith

open Orchestration I58FluxTransport I58Covariance
open I58Covariance.SourceModelData I58Factoring.SourceModelData

/-- Fixed-radius separated four-term estimate using exactly the accepted global
factoring and covariance bounds. Here `firstConnectedError` is the source's `H`
and `secondConnectedError` is the source's `G`; both remain literal quantities. -/
theorem abs_separated_fourTerm_sub_twoLeading_le
    (M : SourceModelData) (r : ℝ) (u : Fin M.d → ℝ)
    (hr : 0 ≤ r) (h1 : M.cutMoment 1 r ≠ ⊤) :
    |(firstSeparated M r u).toReal + 2 * (secondSeparated M r u).toReal -
        2 * (∑ y ∈ (M.finite_ball r).toFinset, crossT3 M r u y) -
        4 * (∑ y ∈ (M.finite_ball r).toFinset, crossT4 M r u y) -
        ((firstLeading M r u).toReal + 2 * (secondLeading M r u).toReal)| ≤
      3 * (firstConnectedError M r u).toReal +
        6 * (secondConnectedError M r u).toReal := by
  have hG : (∫⁻ ω, clusterVol ω 0 * clusterVolIn ω 0 (M.ball r) *
      spatialMomentENN (fun x => dotR u x ^ 2) 0 ω ∂(M.cutLaw r)) ≠ ⊤ := by
    rw [← secondConnectedError_eq_lintegral]
    exact secondConnectedError_ne_top_of_one M u hr h1
  have hH : (∫⁻ ω, clusterVol ω 0 ^ 2 *
      spatialMomentInENN (fun y => dotR u y ^ 2) 0 (M.ball r) ω ∂(M.cutLaw r)) ≠ ⊤ := by
    rw [← firstConnectedError_eq_lintegral]
    exact firstConnectedError_ne_top_of_one M r u h1
  have h₁ := abs_firstLeading_toReal_sub_firstSeparated_le M r u h1
  have h₂ := abs_secondLeading_toReal_sub_secondSeparated_le M u hr h1
  have h₃ := abs_sum_crossT3_le_toReal_mixed M r u hG
  rw [← secondConnectedError_eq_lintegral] at h₃
  have h₄raw := abs_sum_crossT4_le_toReal_mixed M r u hG hH
  have hhalf : ((1 / 2 : ℝ≥0∞) *
      ((∫⁻ ω, clusterVol ω 0 * clusterVolIn ω 0 (M.ball r) *
        spatialMomentENN (fun x => dotR u x ^ 2) 0 ω ∂(M.cutLaw r)) +
       ∫⁻ ω, clusterVol ω 0 ^ 2 *
        spatialMomentInENN (fun y => dotR u y ^ 2) 0 (M.ball r) ω ∂(M.cutLaw r))).toReal =
      ((secondConnectedError M r u).toReal + (firstConnectedError M r u).toReal) / 2 := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_add hG hH,
      ← secondConnectedError_eq_lintegral, ← firstConnectedError_eq_lintegral]
    norm_num
    ring
  have h₄ := h₄raw.trans_eq hhalf
  exact abs_fourTerm_sub_twoLeading_le_three_mul_add_six_mul h₁ h₂ h₃ h₄

/-- The same fixed-radius estimate with the two source error expectations exposed
as literal lintegrals. -/
theorem abs_separated_fourTerm_sub_twoLeading_le_lintegrals
    (M : SourceModelData) (r : ℝ) (u : Fin M.d → ℝ)
    (hr : 0 ≤ r) (h1 : M.cutMoment 1 r ≠ ⊤) :
    |(firstSeparated M r u).toReal + 2 * (secondSeparated M r u).toReal -
        2 * (∑ y ∈ (M.finite_ball r).toFinset, crossT3 M r u y) -
        4 * (∑ y ∈ (M.finite_ball r).toFinset, crossT4 M r u y) -
        ((firstLeading M r u).toReal + 2 * (secondLeading M r u).toReal)| ≤
      3 * (∫⁻ ω, clusterVol ω 0 ^ 2 *
        spatialMomentInENN (fun y => dotR u y ^ 2) 0 (M.ball r) ω ∂(M.cutLaw r)).toReal +
      6 * (∫⁻ ω, clusterVol ω 0 * clusterVolIn ω 0 (M.ball r) *
        spatialMomentENN (fun x => dotR u x ^ 2) 0 ω ∂(M.cutLaw r)).toReal := by
  simpa only [firstConnectedError_eq_lintegral, secondConnectedError_eq_lintegral] using
    abs_separated_fourTerm_sub_twoLeading_le M r u hr h1

/-- Exact scalar normalization of a known derivative coefficient. -/
theorem inv_mul_deriv_eq_of_hasDerivAt_mul
    {F : ℝ → ℝ} {x c Q : ℝ} (hc : c ≠ 0)
    (hF : HasDerivAt F (c * Q) x) :
    c⁻¹ * deriv F x = Q := by
  rw [hF.deriv]
  field_simp

open Orchestration

/-- The cutoff coefficient uses `|deriv K|` exactly; only nonnegativity of
`-deriv K` is needed for this identity. -/
theorem betaCrit_mul_abs_deriv (M : SourceModelData) {r : ℝ} (hr : 0 < r) :
    (M.betaCrit : ℝ) * |deriv M.K r| = (M.betaCrit : ℝ) * (-(deriv M.K r)) := by
  rw [abs_of_nonpos (neg_nonneg.mp (M.neg_deriv_K_nonneg hr))]

/-- The source error asymptotic makes `J'` strictly negative on a tail. This
constructively supplies the nonzero denominator needed by the normalized display. -/
theorem exists_one_le_forall_deriv_K_neg (M : SourceModelData) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ r : ℝ, R ≤ r → deriv M.K r < 0 := by
  obtain ⟨δ, hδeq, hδlog⟩ := M.exists_error
  obtain ⟨R₀, hR₀⟩ := Metric.tendsto_atTop.1 hδlog.2 1 one_pos
  refine ⟨max R₀ 1, le_max_right _ _, ?_⟩
  intro r hr
  have hrR₀ : R₀ ≤ r := le_trans (le_max_left _ _) hr
  have hr1 : 1 ≤ r := le_trans (le_max_right _ _) hr
  have hrpos : 0 < r := lt_of_lt_of_le one_pos hr1
  have hδ : |δ r| < 1 := by
    have h := hR₀ r hrR₀
    rwa [Real.dist_eq, sub_zero] at h
  have hval : -(deriv M.K r) = (1 + δ r) * r ^ (-(M.d : ℝ) - M.α - 1) := by
    rw [← abs_of_nonpos (neg_nonneg.mp (M.neg_deriv_K_nonneg hrpos)), hδeq r hrpos]
  have hfac : 0 < 1 + δ r := by
    have hlo : -1 < δ r := by linarith [neg_abs_le (δ r), hδ.le]
    linarith
  have hpow : 0 < r ^ (-(M.d : ℝ) - M.α - 1) := Real.rpow_pos_of_pos hrpos _
  have hpos : 0 < -(deriv M.K r) := hval ▸ mul_pos hfac hpow
  linarith

/-- Source-coefficient normalization with the necessary nonzero `J'` hypothesis
made explicit. No differentiability or every-radius claim is added here. -/
theorem normalized_deriv_eq_of_hasDerivAt_source
    (M : SourceModelData) {F : ℝ → ℝ} {r Q : ℝ}
    (hβ : 0 < M.betaCrit) (hr : 0 < r) (hK : deriv M.K r ≠ 0)
    (hF : HasDerivAt F (((M.betaCrit : ℝ) * (-(deriv M.K r))) * Q) r) :
    ((M.betaCrit : ℝ) * |deriv M.K r|)⁻¹ * deriv F r = Q := by
  have hβR : (0 : ℝ) < (M.betaCrit : ℝ) := by exact_mod_cast hβ
  have hc : (M.betaCrit : ℝ) * |deriv M.K r| ≠ 0 :=
    mul_ne_zero hβR.ne' (abs_ne_zero.mpr hK)
  rw [betaCrit_mul_abs_deriv M hr] at hc ⊢
  exact inv_mul_deriv_eq_of_hasDerivAt_mul hc hF

end PercLib.CriticalLRP.I58NormalizationAudit
