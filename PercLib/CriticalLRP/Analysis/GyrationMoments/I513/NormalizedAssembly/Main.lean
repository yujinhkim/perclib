/-
# Genuine five-arm errors in the normalized I.5.13 bracket

This file replaces the old all-connected majorants by the actual separated
five-arm gaps. The two cross-term bounds are explicit fixed-radius inputs; no
cross-term estimate is asserted on Direction A's behalf.
-/
module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I513.NormalizedAssembly.Basic

/-! Fixed-radius bracket and source-normalized derivative estimates. -/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false

@[expose] public section

noncomputable section

open MeasureTheory Measure Finset Filter
open scoped ENNReal NNReal Topology BigOperators

namespace PercLib.CriticalLRP.Orchestration.I513.NormalizedAssembly

open PercLib.CriticalLRP Orchestration CriticalLRPConv
open PercLib.CriticalLRP.I58FluxTransport I58Canonical
open PercLib.CriticalLRP.I58Covariance I58Aggregation I58Factoring
open PercLib.CriticalLRP.I58Factoring.SourceModelData
open PercLib.CriticalLRP.Orchestration.I513.ExpectationGaps
open PercLib.CriticalLRP.Orchestration.I513.ExpectationGaps.SourceModelData
open PercLib.CriticalLRP.Orchestration.I513.SecondExpectation

attribute [local instance] Classical.propDecidable

/-- Scalar normalization identity for the first I.5.13 leading coefficient. -/
theorem beta_mul_firstCoefficient_ratio {α β J B χ r : ℝ}
    (hr : 0 < r) (hβ : 0 < β) (hα : 0 < α) :
    (β * J * (2 * B * χ)) / (2 * α / r) =
      (J * B * r ^ (α + 1)) * (χ / ((α / β) * r ^ α)) := by
  have hr0 : r ≠ 0 := hr.ne'
  have hβ0 : β ≠ 0 := hβ.ne'
  have hα0 : α ≠ 0 := hα.ne'
  have hpα : r ^ α ≠ 0 := (Real.rpow_pos_of_pos hr α).ne'
  have hpn : r ^ (α + 1) ≠ 0 := (Real.rpow_pos_of_pos hr (α + 1)).ne'
  field_simp
  rw [Real.rpow_add hr]
  simp
  ring

/-- Scalar normalization identity for the second I.5.13 leading coefficient. -/
theorem beta_mul_secondCoefficient_ratio {d : ℕ} {α β χ Q I δ r : ℝ}
    (hr : 0 < r) (hβ : 0 < β) (hI : I ≠ 0) :
    (β * ((1 + δ) * r ^ (-(d : ℝ) - α - 1)) * χ ^ 2 * Q) /
        ((α ^ 2 / β) * r ^ (α + 1) * I) =
      (1 + δ) * (χ / ((α / β) * r ^ α)) ^ 2 *
        (Q / (r ^ (d + 2) * I)) := by
  have hr0 : r ≠ 0 := hr.ne'
  have hβ0 : β ≠ 0 := hβ.ne'
  have hpα : r ^ α ≠ 0 := (Real.rpow_pos_of_pos hr α).ne'
  have hpn : r ^ (α + 1) ≠ 0 := (Real.rpow_pos_of_pos hr (α + 1)).ne'
  have hpk : r ^ (-(d : ℝ) - α - 1) ≠ 0 :=
    (Real.rpow_pos_of_pos hr (-(d : ℝ) - α - 1)).ne'
  have hpd : r ^ (d + 2) ≠ 0 := pow_ne_zero _ hr0
  have hpow : r ^ (-(d : ℝ) - α - 1) * (r ^ α) ^ 2 * r ^ (d + 2) =
      r ^ (α + 1) := by
    rw [pow_two, ← Real.rpow_add hr, ← Real.rpow_natCast]
    push_cast
    rw [← Real.rpow_add hr, ← Real.rpow_add hr]
    congr 1
    ring
  field_simp
  calc
    _ = (1 + δ) * χ ^ 2 * Q *
        (r ^ (-(d : ℝ) - α - 1) * (r ^ α) ^ 2 * r ^ (d + 2)) / α ^ 2 := by ring
    _ = _ := by rw [hpow]

namespace SourceModelData

variable (M : SourceModelData)

/-- The exact four-term source bracket has the genuine `3*Gq + 6*G` error
budget. Here `Gq` and `G` are the I.4.12 first and second five-arm gaps, not the
old all-connected I.5.8 quantities. The remaining hypotheses are precisely the
two signed cross-term estimates owned by Direction A. -/
theorem abs_sourceBall_four_sub_i58_leading_le_expectationGaps
    (u : Fin M.d → ℝ) {r C : ℝ} (hr : 0 ≤ r) (hC : 0 ≤ C)
    (hCle : ∀ v : Fin M.d → ℝ, M2.dot v u ^ 2 ≤ C * M.S.ρ v ^ 2)
    (h1 : M.cutMoment 1 r ≠ ⊤)
    (hDq : firstFiveArmGap M r u ≠ ⊤) (hD : secondFiveArmGap M r u ≠ ⊤)
    (hT3 : |∑ y ∈ (M.finite_ball r).toFinset,
        I58Covariance.SourceModelData.crossT3 M r u y| ≤
      (secondFiveArmGap M r u).toReal)
    (hT4 : |∑ y ∈ (M.finite_ball r).toFinset,
        I58Covariance.SourceModelData.crossT4 M r u y| ≤
      ((secondFiveArmGap M r u).toReal + (firstFiveArmGap M r u).toReal) / 2) :
    |(∑ y ∈ (M.finite_ball r).toFinset,
        ∫ ω, sixTermA (fun _ => 1) u y ω ∂(M.cutLaw r)) +
      2 * (∑ y ∈ (M.finite_ball r).toFinset,
        ∫ ω, sixTermC (fun _ => 1) u y ω ∂(M.cutLaw r)) -
      2 * (∑ y ∈ (M.finite_ball r).toFinset,
        I58Covariance.SourceModelData.crossT3 M r u y) -
      4 * (∑ y ∈ (M.finite_ball r).toFinset,
        I58Covariance.SourceModelData.crossT4 M r u y) -
      (2 * ((M.ball r).ncard : ℝ) * (M.cutMoment 1 r).toReal *
          (M2.displacementMoment M 1 r u).toReal +
        (M.cutMoment 1 r).toReal ^ 2 *
          ∑ y ∈ (M.finite_ball r).toFinset, dotR u y ^ 2)| ≤
      3 * (firstFiveArmGap M r u).toReal + 6 * (secondFiveArmGap M r u).toReal := by
  have hA := I58Normalized.Orchestration.SourceModelData.sum_sixTermA_one_eq_firstSeparated_toReal
    M u h1
  have hCsum := I58Normalized.Orchestration.SourceModelData.sum_sixTermC_one_eq_secondSeparated_toReal
    M u hr hC hCle h1
  have hfac1 := abs_firstLeading_toReal_sub_firstSeparated_le_firstFiveArmGap M r u h1 hDq
  have hfac2 := abs_secondLeading_toReal_sub_secondSeparated_le_secondFiveArmGap M u hr h1 hD
  rw [← hA, I58Factoring.SourceModelData.firstLeading_toReal] at hfac1
  rw [← hCsum] at hfac2
  have hdis : (∫⁻ ω, spatialMomentENN (fun x => dotR u x ^ 2) 0 ω ∂(M.cutLaw r)) =
      M2.displacementMoment M 1 r u := by
    rw [M2.displacementMoment_eq_spatialMomentENN]
    simp only [Nat.mul_one, pow_two, I58Covariance.SourceModelData.dotR_eq_M2_dot]
  have hL2 := I58Factoring.SourceModelData.secondLeading_toReal M r u
  rw [hdis] at hL2
  rw [hL2] at hfac2
  simpa only [mul_assoc] using
    I58Normalized.abs_fourTerm_sub_twoLeading_le hfac1 hfac2 hT3 hT4

/-- Source-normalized fixed-radius derivative estimate with genuine I.4.12
expectation gaps. The derivative input is the actual four-term Russo derivative
at the specified radius; it is not promoted to attained cutoff corners. -/
theorem abs_normalized_deriv_secondDisplacementMoment_sub_i58_leading_le_expectationGaps
    (u : Fin M.d → ℝ) {r C : ℝ} (hr : 0 ≤ r) (hC : 0 ≤ C)
    (hCle : ∀ v : Fin M.d → ℝ, M2.dot v u ^ 2 ≤ C * M.S.ρ v ^ 2)
    (h1 : M.cutMoment 1 r ≠ ⊤)
    (hDq : firstFiveArmGap M r u ≠ ⊤) (hD : secondFiveArmGap M r u ≠ ⊤)
    (hκ : 0 < (M.betaCrit : ℝ) * |deriv M.K r|)
    (hder : HasDerivAt (fun s => (M2.displacementMoment M 1 s u).toReal)
      ((M.betaCrit : ℝ) * |deriv M.K r| *
        ((∑ y ∈ (M.finite_ball r).toFinset,
          ∫ ω, sixTermA (fun _ => 1) u y ω ∂(M.cutLaw r)) +
        2 * (∑ y ∈ (M.finite_ball r).toFinset,
          ∫ ω, sixTermC (fun _ => 1) u y ω ∂(M.cutLaw r)) -
        2 * (∑ y ∈ (M.finite_ball r).toFinset,
          I58Covariance.SourceModelData.crossT3 M r u y) -
        4 * (∑ y ∈ (M.finite_ball r).toFinset,
          I58Covariance.SourceModelData.crossT4 M r u y))) r)
    (hT3 : |∑ y ∈ (M.finite_ball r).toFinset,
        I58Covariance.SourceModelData.crossT3 M r u y| ≤
      (secondFiveArmGap M r u).toReal)
    (hT4 : |∑ y ∈ (M.finite_ball r).toFinset,
        I58Covariance.SourceModelData.crossT4 M r u y| ≤
      ((secondFiveArmGap M r u).toReal + (firstFiveArmGap M r u).toReal) / 2) :
    |deriv (fun s => (M2.displacementMoment M 1 s u).toReal) r /
        ((M.betaCrit : ℝ) * |deriv M.K r|) -
      (2 * ((M.ball r).ncard : ℝ) * (M.cutMoment 1 r).toReal *
          (M2.displacementMoment M 1 r u).toReal +
        (M.cutMoment 1 r).toReal ^ 2 *
          ∑ y ∈ (M.finite_ball r).toFinset, dotR u y ^ 2)| ≤
      3 * (firstFiveArmGap M r u).toReal + 6 * (secondFiveArmGap M r u).toReal := by
  rw [I58SourceFidelity.deriv_div_eq_of_hasDerivAt_mul hκ.ne' hder]
  exact abs_sourceBall_four_sub_i58_leading_le_expectationGaps
    M u hr hC hCle h1 hDq hD hT3 hT4

/-- Eventual calibrated `3*Gq + 6*G` bracket estimate. The only remaining
probabilistic inputs are Direction A's two signed cross-term estimates on the
same tail. Both five-arm finiteness facts are discharged analytically. -/
theorem exists_sourceBall_four_sub_i58_leading_le_calibrated_expectationGaps
    (hreg : M.Case2HD ∨ M.Case3HD)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    (u : Fin M.d → ℝ)
    (hT3 : ∀ᶠ r : ℝ in atTop,
      |∑ y ∈ (M.finite_ball r).toFinset,
        I58Covariance.SourceModelData.crossT3 M r u y| ≤
        (secondFiveArmGap M r u).toReal)
    (hT4 : ∀ᶠ r : ℝ in atTop,
      |∑ y ∈ (M.finite_ball r).toFinset,
        I58Covariance.SourceModelData.crossT4 M r u y| ≤
        ((secondFiveArmGap M r u).toReal + (firstFiveArmGap M r u).toReal) / 2) :
    ∃ Cq Cg : ℝ, 0 < Cq ∧ 0 < Cg ∧ ∀ᶠ r : ℝ in atTop,
      |(∑ y ∈ (M.finite_ball r).toFinset,
          ∫ ω, sixTermA (fun _ => 1) u y ω ∂(M.cutLaw r)) +
        2 * (∑ y ∈ (M.finite_ball r).toFinset,
          ∫ ω, sixTermC (fun _ => 1) u y ω ∂(M.cutLaw r)) -
        2 * (∑ y ∈ (M.finite_ball r).toFinset,
          I58Covariance.SourceModelData.crossT3 M r u y) -
        4 * (∑ y ∈ (M.finite_ball r).toFinset,
          I58Covariance.SourceModelData.crossT4 M r u y) -
        (2 * ((M.ball r).ncard : ℝ) * (M.cutMoment 1 r).toReal *
            (M2.displacementMoment M 1 r u).toReal +
          (M.cutMoment 1 r).toReal ^ 2 *
            ∑ y ∈ (M.finite_ball r).toFinset, dotR u y ^ 2)| ≤
        3 * (I58.uNormSq u * (Cq * (r ^ ((M.d : ℝ) + 3 * M.α) *
            (Real.log r) ^ (-2 : ℝ)))) +
          6 * ((M2.gyrationMoment M r).toReal *
            (I58.uNormSq u * (Cg * (r ^ ((M.d : ℝ) + M.α) *
              (Real.log r) ^ (-2 : ℝ))))) := by
  obtain ⟨C₀, hC₀, hCle⟩ := M.exists_directional_sq_le_srcNorm u
  have hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal
      / ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1) := by
    simpa only [SourceModelData.cutMassReal] using
      I512.tendsto_cutMassReal_ratio_of_HD23 M hreg hsub htop
  obtain ⟨Cq, hCq, hq⟩ :=
    exists_firstFiveArmGap_error_bound M hreg hsub htop u
  obtain ⟨Cg, hCg, hg⟩ :=
    SecondExpectation.SourceModelData.exists_secondFiveArmGap_error_bound M hreg hsub htop u
  refine ⟨Cq, Cg, hCq, hCg, ?_⟩
  filter_upwards [hq, hg, hT3, hT4, eventually_ge_atTop (Real.exp 1)] with
    r hq hg h3 h4 hre
  have hr0 : 0 < r := by
    have hexp : 0 < Real.exp 1 := Real.exp_pos 1
    linarith
  have hr1 : 1 ≤ r := by
    have hexp : (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_two
    linarith
  have hqpoly : 0 ≤ Cq * (r ^ ((M.d : ℝ) + 3 * M.α) *
      (Real.log r) ^ (-2 : ℝ)) :=
    mul_nonneg hCq.le (mul_nonneg (Real.rpow_nonneg hr0.le _)
      (Real.rpow_nonneg (Real.log_nonneg hr1) _))
  have hgpoly : 0 ≤ Cg * (r ^ ((M.d : ℝ) + M.α) *
      (Real.log r) ^ (-2 : ℝ)) :=
    mul_nonneg hCg.le (mul_nonneg (Real.rpow_nonneg hr0.le _)
      (Real.rpow_nonneg (Real.log_nonneg hr1) _))
  have hqnonneg : 0 ≤ I58.uNormSq u * (Cq * (r ^ ((M.d : ℝ) + 3 * M.α) *
      (Real.log r) ^ (-2 : ℝ))) := mul_nonneg (I58.uNormSq_nonneg u) hqpoly
  have hgnonneg : 0 ≤ I58.uNormSq u * (Cg * (r ^ ((M.d : ℝ) + M.α) *
      (Real.log r) ^ (-2 : ℝ))) := mul_nonneg (I58.uNormSq_nonneg u) hgpoly
  have h1 := M.cutMoment_one_ne_top_of_asymptotic hP r
  have hG := SecondExpectation.SourceModelData.gyrationMoment_ne_top_of_asymptotic
    M hP r hr0.le
  have hDq : firstFiveArmGap M r u ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hq
  have hD : secondFiveArmGap M r u ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top hG ENNReal.ofReal_ne_top) hg
  have hbr := abs_sourceBall_four_sub_i58_leading_le_expectationGaps
    M u hr0.le hC₀ hCle h1 hDq hD h3 h4
  have hqreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hq
  rw [ENNReal.toReal_ofReal hqnonneg] at hqreal
  have hgreal := ENNReal.toReal_mono (ENNReal.mul_ne_top hG ENNReal.ofReal_ne_top) hg
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hgnonneg] at hgreal
  exact hbr.trans (add_le_add
    (mul_le_mul_of_nonneg_left hqreal (by norm_num : (0 : ℝ) ≤ 3))
    (mul_le_mul_of_nonneg_left hgreal (by norm_num : (0 : ℝ) ≤ 6)))

/-- Unconditional fixed-radius normalized derivative estimate after Direction
A's accepted cross-term packet. -/
theorem abs_normalized_deriv_secondDisplacementMoment_sub_i58_leading_le_expectationGaps_of_crossTerms
    (u : Fin M.d → ℝ) {r C : ℝ} (hr : 0 ≤ r) (hC : 0 ≤ C)
    (hCle : ∀ v : Fin M.d → ℝ, M2.dot v u ^ 2 ≤ C * M.S.ρ v ^ 2)
    (h1 : M.cutMoment 1 r ≠ ⊤)
    (hDq : firstFiveArmGap M r u ≠ ⊤) (hD : secondFiveArmGap M r u ≠ ⊤)
    (hκ : 0 < (M.betaCrit : ℝ) * |deriv M.K r|)
    (hder : HasDerivAt (fun s => (M2.displacementMoment M 1 s u).toReal)
      ((M.betaCrit : ℝ) * |deriv M.K r| *
        ((∑ y ∈ (M.finite_ball r).toFinset,
          ∫ ω, sixTermA (fun _ => 1) u y ω ∂(M.cutLaw r)) +
        2 * (∑ y ∈ (M.finite_ball r).toFinset,
          ∫ ω, sixTermC (fun _ => 1) u y ω ∂(M.cutLaw r)) -
        2 * (∑ y ∈ (M.finite_ball r).toFinset,
          I58Covariance.SourceModelData.crossT3 M r u y) -
        4 * (∑ y ∈ (M.finite_ball r).toFinset,
          I58Covariance.SourceModelData.crossT4 M r u y))) r) :
    |deriv (fun s => (M2.displacementMoment M 1 s u).toReal) r /
        ((M.betaCrit : ℝ) * |deriv M.K r|) -
      (2 * ((M.ball r).ncard : ℝ) * (M.cutMoment 1 r).toReal *
          (M2.displacementMoment M 1 r u).toReal +
        (M.cutMoment 1 r).toReal ^ 2 *
          ∑ y ∈ (M.finite_ball r).toFinset, dotR u y ^ 2)| ≤
      3 * (firstFiveArmGap M r u).toReal + 6 * (secondFiveArmGap M r u).toReal := by
  exact abs_normalized_deriv_secondDisplacementMoment_sub_i58_leading_le_expectationGaps
    M u hr hC hCle h1 hDq hD hκ hder
      (I513.CrossTerms.SourceModelData.abs_sum_crossT3_le_toReal_secondFiveArmGap M r u hD)
      (I513.CrossTerms.SourceModelData.abs_sum_crossT4_le_toReal_half_second_add_first
        M r u hD hDq)

/-- Equivalent unnormalized form of the fixed-radius estimate, directly
bounding the actual derivative minus `βc |K'|` times the raw leading bracket. -/
theorem abs_deriv_sub_betaAbsDeriv_mul_i58_leading_le_of_crossTerms
    (u : Fin M.d → ℝ) {r C : ℝ} (hr : 0 ≤ r) (hC : 0 ≤ C)
    (hCle : ∀ v : Fin M.d → ℝ, M2.dot v u ^ 2 ≤ C * M.S.ρ v ^ 2)
    (h1 : M.cutMoment 1 r ≠ ⊤)
    (hDq : firstFiveArmGap M r u ≠ ⊤) (hD : secondFiveArmGap M r u ≠ ⊤)
    (hκ : 0 < (M.betaCrit : ℝ) * |deriv M.K r|)
    (hder : HasDerivAt (fun s => (M2.displacementMoment M 1 s u).toReal)
      ((M.betaCrit : ℝ) * |deriv M.K r| *
        ((∑ y ∈ (M.finite_ball r).toFinset,
          ∫ ω, sixTermA (fun _ => 1) u y ω ∂(M.cutLaw r)) +
        2 * (∑ y ∈ (M.finite_ball r).toFinset,
          ∫ ω, sixTermC (fun _ => 1) u y ω ∂(M.cutLaw r)) -
        2 * (∑ y ∈ (M.finite_ball r).toFinset,
          I58Covariance.SourceModelData.crossT3 M r u y) -
        4 * (∑ y ∈ (M.finite_ball r).toFinset,
          I58Covariance.SourceModelData.crossT4 M r u y))) r) :
    |deriv (fun s => (M2.displacementMoment M 1 s u).toReal) r -
        ((M.betaCrit : ℝ) * |deriv M.K r|) *
          (2 * ((M.ball r).ncard : ℝ) * (M.cutMoment 1 r).toReal *
              (M2.displacementMoment M 1 r u).toReal +
            (M.cutMoment 1 r).toReal ^ 2 *
              ∑ y ∈ (M.finite_ball r).toFinset, dotR u y ^ 2)| ≤
      ((M.betaCrit : ℝ) * |deriv M.K r|) *
        (3 * (firstFiveArmGap M r u).toReal + 6 * (secondFiveArmGap M r u).toReal) := by
  have hb := abs_normalized_deriv_secondDisplacementMoment_sub_i58_leading_le_expectationGaps_of_crossTerms
    M u hr hC hCle h1 hDq hD hκ hder
  have hid : deriv (fun s => (M2.displacementMoment M 1 s u).toReal) r -
      ((M.betaCrit : ℝ) * |deriv M.K r|) *
        (2 * ((M.ball r).ncard : ℝ) * (M.cutMoment 1 r).toReal *
            (M2.displacementMoment M 1 r u).toReal +
          (M.cutMoment 1 r).toReal ^ 2 *
            ∑ y ∈ (M.finite_ball r).toFinset, dotR u y ^ 2) =
      ((M.betaCrit : ℝ) * |deriv M.K r|) *
        (deriv (fun s => (M2.displacementMoment M 1 s u).toReal) r /
          ((M.betaCrit : ℝ) * |deriv M.K r|) -
          (2 * ((M.ball r).ncard : ℝ) * (M.cutMoment 1 r).toReal *
              (M2.displacementMoment M 1 r u).toReal +
            (M.cutMoment 1 r).toReal ^ 2 *
              ∑ y ∈ (M.finite_ball r).toFinset, dotR u y ^ 2)) := by
    have hnorm := I58SourceFidelity.deriv_div_eq_of_hasDerivAt_mul hκ.ne' hder
    rw [hnorm, hder.deriv]
    ring
  rw [hid, abs_mul, abs_of_pos hκ]
  exact mul_le_mul_of_nonneg_left hb hκ.le

/-- Complete eventual genuine five-arm bracket estimate, now with no cross-term
hypothesis: the accepted CrossTerms packet supplies both fixed-radius bounds. -/
theorem exists_sourceBall_four_sub_i58_leading_le_calibrated_expectationGaps_of_crossTerms
    (hreg : M.Case2HD ∨ M.Case3HD)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    (u : Fin M.d → ℝ) :
    ∃ Cq Cg : ℝ, 0 < Cq ∧ 0 < Cg ∧ ∀ᶠ r : ℝ in atTop,
      |(∑ y ∈ (M.finite_ball r).toFinset,
          ∫ ω, sixTermA (fun _ => 1) u y ω ∂(M.cutLaw r)) +
        2 * (∑ y ∈ (M.finite_ball r).toFinset,
          ∫ ω, sixTermC (fun _ => 1) u y ω ∂(M.cutLaw r)) -
        2 * (∑ y ∈ (M.finite_ball r).toFinset,
          I58Covariance.SourceModelData.crossT3 M r u y) -
        4 * (∑ y ∈ (M.finite_ball r).toFinset,
          I58Covariance.SourceModelData.crossT4 M r u y) -
        (2 * ((M.ball r).ncard : ℝ) * (M.cutMoment 1 r).toReal *
            (M2.displacementMoment M 1 r u).toReal +
          (M.cutMoment 1 r).toReal ^ 2 *
            ∑ y ∈ (M.finite_ball r).toFinset, dotR u y ^ 2)| ≤
        3 * (I58.uNormSq u * (Cq * (r ^ ((M.d : ℝ) + 3 * M.α) *
            (Real.log r) ^ (-2 : ℝ)))) +
          6 * ((M2.gyrationMoment M r).toReal *
            (I58.uNormSq u * (Cg * (r ^ ((M.d : ℝ) + M.α) *
              (Real.log r) ^ (-2 : ℝ))))) := by
  apply exists_sourceBall_four_sub_i58_leading_le_calibrated_expectationGaps
    M hreg hsub htop u
  · filter_upwards [SecondExpectation.SourceModelData.eventually_secondFiveArmGap_ne_top
      M hreg hsub htop u] with r hD
    exact I513.CrossTerms.SourceModelData.abs_sum_crossT3_le_toReal_secondFiveArmGap M r u hD
  · obtain ⟨Cq, hCq, hq⟩ := exists_firstFiveArmGap_error_bound M hreg hsub htop u
    filter_upwards [hq, SecondExpectation.SourceModelData.eventually_secondFiveArmGap_ne_top
      M hreg hsub htop u] with r hq hD
    have hDq : firstFiveArmGap M r u ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hq
    exact I513.CrossTerms.SourceModelData.abs_sum_crossT4_le_toReal_half_second_add_first
      M r u hD hDq

/-- The complete analytic I.5.13 remainder after multiplication by the source
normalizer `βc |K'|`. Direction A's scaled first-gap theorem absorbs the pure
polynomial diagram into the genuine gyration moment; no additional tail,
sharpness, or finiteness premise is used. -/
theorem exists_betaAbsDeriv_mul_sourceBall_four_sub_i58_leading_sourceError
    (hreg : M.Case2HD ∨ M.Case3HD)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    (u : Fin M.d → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℝ in atTop,
      ((M.betaCrit : ℝ) * |deriv M.K r|) *
        |(∑ y ∈ (M.finite_ball r).toFinset,
            ∫ ω, sixTermA (fun _ => 1) u y ω ∂(M.cutLaw r)) +
          2 * (∑ y ∈ (M.finite_ball r).toFinset,
            ∫ ω, sixTermC (fun _ => 1) u y ω ∂(M.cutLaw r)) -
          2 * (∑ y ∈ (M.finite_ball r).toFinset,
            I58Covariance.SourceModelData.crossT3 M r u y) -
          4 * (∑ y ∈ (M.finite_ball r).toFinset,
            I58Covariance.SourceModelData.crossT4 M r u y) -
          (2 * ((M.ball r).ncard : ℝ) * (M.cutMoment 1 r).toReal *
              (M2.displacementMoment M 1 r u).toReal +
            (M.cutMoment 1 r).toReal ^ 2 *
              ∑ y ∈ (M.finite_ball r).toFinset, dotR u y ^ 2)| ≤
        C * I58.uNormSq u * ((M2.gyrationMoment M r).toReal *
          (r ^ (-1 : ℝ) * (Real.log r) ^ (-2 : ℝ))) := by
  obtain ⟨C₀, hC₀, hCle⟩ := M.exists_directional_sq_le_srcNorm u
  have hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal
      / ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1) := by
    simpa only [SourceModelData.cutMassReal] using
      I512.tendsto_cutMassReal_ratio_of_HD23 M hreg hsub htop
  have hβ0 : (M.betaCrit : ℝ) ≠ 0 := M.betaCrit_coe_ne_zero_of_hP hP
  have hβ : 0 < (M.betaCrit : ℝ) := M.betaCrit_coe_pos hβ0
  obtain ⟨C₁, hC₁, hfirst⟩ :=
    I513.CrossTerms.SourceModelData.exists_firstFiveArmGap_scaled_error_bound
      M hreg hsub htop u
  obtain ⟨C₂, hC₂, hsecond⟩ :=
    I513.CrossTerms.SourceModelData.exists_secondFiveArmGap_error_bound
      M hreg hsub htop u
  let C : ℝ := 2 * (M.betaCrit : ℝ) * (3 * C₁ + 6 * C₂)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  filter_upwards [hfirst, hsecond, M.eventually_deriv_le,
    eventually_ge_atTop (Real.exp 1)] with r hf hs hk hre
  have hr0 : 0 < r := by
    have hexp : 0 < Real.exp 1 := Real.exp_pos 1
    linarith
  have hr1 : 1 ≤ r := by
    have hexp : (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_two
    linarith
  have hsp₁ : 0 ≤ C₁ * (r ^ ((M.d : ℝ) + M.α) * (Real.log r) ^ (-2 : ℝ)) :=
    mul_nonneg hC₁.le (mul_nonneg (Real.rpow_nonneg hr0.le _)
      (Real.rpow_nonneg (Real.log_nonneg hr1) _))
  have hsp₂ : 0 ≤ C₂ * (r ^ ((M.d : ℝ) + M.α) * (Real.log r) ^ (-2 : ℝ)) :=
    mul_nonneg hC₂.le (mul_nonneg (Real.rpow_nonneg hr0.le _)
      (Real.rpow_nonneg (Real.log_nonneg hr1) _))
  have h1 := M.cutMoment_one_ne_top_of_asymptotic hP r
  have hG := SecondExpectation.SourceModelData.gyrationMoment_ne_top_of_asymptotic
    M hP r hr0.le
  have hmajor₁ : ENNReal.ofReal (I58.uNormSq u) *
      (M2.gyrationMoment M r * ENNReal.ofReal
        (C₁ * (r ^ ((M.d : ℝ) + M.α) * (Real.log r) ^ (-2 : ℝ)))) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top hG ENNReal.ofReal_ne_top)
  have hmajor₂ : ENNReal.ofReal (I58.uNormSq u) *
      (M2.gyrationMoment M r * ENNReal.ofReal
        (C₂ * (r ^ ((M.d : ℝ) + M.α) * (Real.log r) ^ (-2 : ℝ)))) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top hG ENNReal.ofReal_ne_top)
  have hDq : firstFiveArmGap M r u ≠ ⊤ := ne_top_of_le_ne_top hmajor₁ hf
  have hD : secondFiveArmGap M r u ≠ ⊤ := ne_top_of_le_ne_top hmajor₂ hs
  have hbr := abs_sourceBall_four_sub_i58_leading_le_expectationGaps
    M u hr0.le hC₀ hCle h1 hDq hD
    (I513.CrossTerms.SourceModelData.abs_sum_crossT3_le_toReal_secondFiveArmGap M r u hD)
    (I513.CrossTerms.SourceModelData.abs_sum_crossT4_le_toReal_half_second_add_first
      M r u hD hDq)
  have hfr := ENNReal.toReal_mono hmajor₁ hf
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (I58.uNormSq_nonneg u), ENNReal.toReal_ofReal hsp₁] at hfr
  have hsr := ENNReal.toReal_mono hmajor₂ hs
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (I58.uNormSq_nonneg u), ENNReal.toReal_ofReal hsp₂] at hsr
  have hκ : (M.betaCrit : ℝ) * |deriv M.K r| ≤
      2 * (M.betaCrit : ℝ) * r ^ (-(M.d : ℝ) - M.α - 1) := by
    calc
      (M.betaCrit : ℝ) * |deriv M.K r| ≤
          (M.betaCrit : ℝ) * (2 * r ^ (-(M.d : ℝ) - M.α - 1)) :=
        mul_le_mul_of_nonneg_left hk hβ.le
      _ = 2 * (M.betaCrit : ℝ) * r ^ (-(M.d : ℝ) - M.α - 1) := by ring
  have herr : 3 * (firstFiveArmGap M r u).toReal +
      6 * (secondFiveArmGap M r u).toReal ≤
      3 * (I58.uNormSq u * ((M2.gyrationMoment M r).toReal *
          (C₁ * (r ^ ((M.d : ℝ) + M.α) * (Real.log r) ^ (-2 : ℝ))))) +
        6 * (I58.uNormSq u * ((M2.gyrationMoment M r).toReal *
          (C₂ * (r ^ ((M.d : ℝ) + M.α) * (Real.log r) ^ (-2 : ℝ))))) :=
    add_le_add (mul_le_mul_of_nonneg_left hfr (by norm_num : (0 : ℝ) ≤ 3))
      (mul_le_mul_of_nonneg_left hsr (by norm_num : (0 : ℝ) ≤ 6))
  have hpow : r ^ (-(M.d : ℝ) - M.α - 1) *
      (C₁ * (r ^ ((M.d : ℝ) + M.α) * (Real.log r) ^ (-2 : ℝ))) =
        C₁ * (r ^ (-1 : ℝ) * (Real.log r) ^ (-2 : ℝ)) := by
    have hp : r ^ (-(M.d : ℝ) - M.α - 1) * r ^ ((M.d : ℝ) + M.α) =
        r ^ (-1 : ℝ) := by
      rw [← Real.rpow_add hr0]
      congr 1
      ring
    calc
      r ^ (-(M.d : ℝ) - M.α - 1) *
          (C₁ * (r ^ ((M.d : ℝ) + M.α) * (Real.log r) ^ (-2 : ℝ))) =
          C₁ * ((r ^ (-(M.d : ℝ) - M.α - 1) * r ^ ((M.d : ℝ) + M.α)) *
            (Real.log r) ^ (-2 : ℝ)) := by ring
      _ = C₁ * (r ^ (-1 : ℝ) * (Real.log r) ^ (-2 : ℝ)) := by rw [hp]
  have hpow₂ : r ^ (-(M.d : ℝ) - M.α - 1) *
      (C₂ * (r ^ ((M.d : ℝ) + M.α) * (Real.log r) ^ (-2 : ℝ))) =
        C₂ * (r ^ (-1 : ℝ) * (Real.log r) ^ (-2 : ℝ)) := by
    have hp : r ^ (-(M.d : ℝ) - M.α - 1) * r ^ ((M.d : ℝ) + M.α) =
        r ^ (-1 : ℝ) := by
      rw [← Real.rpow_add hr0]
      congr 1
      ring
    calc
      r ^ (-(M.d : ℝ) - M.α - 1) *
          (C₂ * (r ^ ((M.d : ℝ) + M.α) * (Real.log r) ^ (-2 : ℝ))) =
          C₂ * ((r ^ (-(M.d : ℝ) - M.α - 1) * r ^ ((M.d : ℝ) + M.α)) *
            (Real.log r) ^ (-2 : ℝ)) := by ring
      _ = C₂ * (r ^ (-1 : ℝ) * (Real.log r) ^ (-2 : ℝ)) := by rw [hp]
  calc
    ((M.betaCrit : ℝ) * |deriv M.K r|) *
        |(∑ y ∈ (M.finite_ball r).toFinset,
            ∫ ω, sixTermA (fun _ => 1) u y ω ∂(M.cutLaw r)) +
          2 * (∑ y ∈ (M.finite_ball r).toFinset,
            ∫ ω, sixTermC (fun _ => 1) u y ω ∂(M.cutLaw r)) -
          2 * (∑ y ∈ (M.finite_ball r).toFinset,
            I58Covariance.SourceModelData.crossT3 M r u y) -
          4 * (∑ y ∈ (M.finite_ball r).toFinset,
            I58Covariance.SourceModelData.crossT4 M r u y) -
          (2 * ((M.ball r).ncard : ℝ) * (M.cutMoment 1 r).toReal *
              (M2.displacementMoment M 1 r u).toReal +
            (M.cutMoment 1 r).toReal ^ 2 *
              ∑ y ∈ (M.finite_ball r).toFinset, dotR u y ^ 2)| ≤
        ((M.betaCrit : ℝ) * |deriv M.K r|) *
          (3 * (firstFiveArmGap M r u).toReal + 6 * (secondFiveArmGap M r u).toReal) :=
      mul_le_mul_of_nonneg_left hbr (mul_nonneg hβ.le (abs_nonneg _))
    _ ≤ (2 * (M.betaCrit : ℝ) * r ^ (-(M.d : ℝ) - M.α - 1)) *
        (3 * (I58.uNormSq u * ((M2.gyrationMoment M r).toReal *
            (C₁ * (r ^ ((M.d : ℝ) + M.α) * (Real.log r) ^ (-2 : ℝ))))) +
          6 * (I58.uNormSq u * ((M2.gyrationMoment M r).toReal *
            (C₂ * (r ^ ((M.d : ℝ) + M.α) * (Real.log r) ^ (-2 : ℝ)))))) := by
      have hnonneg : 0 ≤ 3 * (firstFiveArmGap M r u).toReal +
          6 * (secondFiveArmGap M r u).toReal := by positivity
      have hk0 : 0 ≤ 2 * (M.betaCrit : ℝ) * r ^ (-(M.d : ℝ) - M.α - 1) := by
        positivity
      exact mul_le_mul hκ herr hnonneg hk0
    _ = (2 * (M.betaCrit : ℝ) * (3 * C₁ + 6 * C₂)) * I58.uNormSq u *
        ((M2.gyrationMoment M r).toReal *
          (r ^ (-1 : ℝ) * (Real.log r) ^ (-2 : ℝ))) := by
      calc
        _ = (2 * (M.betaCrit : ℝ)) * I58.uNormSq u *
            ((M2.gyrationMoment M r).toReal *
              (3 * (r ^ (-(M.d : ℝ) - M.α - 1) *
                  (C₁ * (r ^ ((M.d : ℝ) + M.α) * (Real.log r) ^ (-2 : ℝ)))) +
                6 * (r ^ (-(M.d : ℝ) - M.α - 1) *
                  (C₂ * (r ^ ((M.d : ℝ) + M.α) * (Real.log r) ^ (-2 : ℝ)))))) := by ring
        _ = _ := by rw [hpow, hpow₂]; ring

/-- The literal finite source-ball directional sum has the unit-ball Riemann
asymptotic used in I.5.13. -/
theorem tendsto_finiteBall_dotR_div_pow_mul_sourceBallMoment
    {u : Fin M.d → ℝ} (hu : u ≠ 0) :
    Tendsto (fun r : ℝ =>
      (∑ y ∈ (M.finite_ball r).toFinset, dotR u y ^ 2) /
        (r ^ (M.d + 2) * M2.DirectionalCovariance.sourceBallMoment M.S u)) atTop
      (𝓝 1) := by
  have hset (r : ℝ) :
      M.S.toLatticeBallRiemann.ballFinset (by have hd := M.hd; omega) r =
        (M.finite_ball r).toFinset := by
    ext y
    simp only [I518.SourceModelData.mem_riemannBallFinset_iff_mem_ball,
      Set.Finite.mem_toFinset]
  have hsum (r : ℝ) :
      (∑ y ∈ M.S.toLatticeBallRiemann.ballFinset (by have hd := M.hd; omega) r,
        LongRangePercolation.LatticeBallRiemann.SourceNormData.wmono u 1
          (LongRangePercolation.LatticeBallRiemann.toReal y)) =
        ∑ y ∈ (M.finite_ball r).toFinset, dotR u y ^ 2 := by
    rw [hset]
    apply Finset.sum_congr rfl
    intro y hy
    simp [LongRangePercolation.LatticeBallRiemann.SourceNormData.wmono, M2.dot,
      I58Covariance.SourceModelData.dotR_eq_M2_dot, toVec]
  have hI : I518.SourceModelData.sourceBallPow M u 1 =
      M2.DirectionalCovariance.sourceBallMoment M.S u := rfl
  have h := I518.SourceModelData.tendsto_sourceLatticeBallPow_ratio_one M hu 1
  simpa only [hsum, hI, Nat.mul_one] using h

/-- Compatibility of the first raw leading coefficient with the literal source
coefficient `2α/r`. This is a ratio-to-one statement, not an unproved
`O((log r)^(-2))` assertion about the normalization error. -/
theorem tendsto_beta_absDeriv_firstCoefficient_ratio
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal
      / ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1)) :
    Tendsto (fun r : ℝ =>
      ((M.betaCrit : ℝ) * |deriv M.K r| *
          (2 * ((M.ball r).ncard : ℝ) * (M.cutMoment 1 r).toReal)) /
        (2 * M.α / r)) atTop (𝓝 1) := by
  obtain ⟨δ, hδ, hδlog⟩ := M.exists_error
  have hβ : (M.betaCrit : ℝ) ≠ 0 := M.betaCrit_coe_ne_zero_of_hP hP
  have hstd := PivotFlux.tendsto_oneSubE0 M δ hδ hδlog.2
  have hprod := hstd.mul hP
  simp only [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  rw [SourceModelData.cutMassAt_zero_eq_cutMoment]
  unfold VolumeMoments.oneSubE0
  exact (beta_mul_firstCoefficient_ratio hr (M.betaCrit_coe_pos hβ) M.hα).symm

/-- Compatibility of the second raw leading coefficient with the literal
source coefficient `(α^2/βc) * r^(α+1) * ∫_B〈y,u〉²dy`. -/
theorem tendsto_beta_absDeriv_secondCoefficient_ratio
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal
      / ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1))
    {u : Fin M.d → ℝ} (hu : u ≠ 0) :
    Tendsto (fun r : ℝ =>
      ((M.betaCrit : ℝ) * |deriv M.K r| *
          ((M.cutMoment 1 r).toReal ^ 2 *
            ∑ y ∈ (M.finite_ball r).toFinset, dotR u y ^ 2)) /
        ((M.α ^ 2 / (M.betaCrit : ℝ)) * r ^ (M.α + 1) *
          M2.DirectionalCovariance.sourceBallMoment M.S u)) atTop (𝓝 1) := by
  obtain ⟨δ, hδ, hδlog⟩ := M.exists_error
  have hβ : (M.betaCrit : ℝ) ≠ 0 := M.betaCrit_coe_ne_zero_of_hP hP
  have hδtend : Tendsto (fun r : ℝ => 1 + δ r) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add hδlog.2
  have hChiSq : Tendsto (fun r : ℝ =>
      ((M.cutMassAt r 0).toReal /
        ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) ^ 2) atTop (𝓝 1) := by
    simpa using hP.pow 2
  have hQ := tendsto_finiteBall_dotR_div_pow_mul_sourceBallMoment M hu
  have hprod := (hδtend.mul hChiSq).mul hQ
  simp only [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  rw [hδ r hr, SourceModelData.cutMassAt_zero_eq_cutMoment]
  have hI : M2.DirectionalCovariance.sourceBallMoment M.S u ≠ 0 :=
    (M2.DirectionalCovariance.sourceBallMoment_pos M.S
      (by have hd := M.hd; omega) hu).ne'
  simpa only [mul_assoc] using
    (beta_mul_secondCoefficient_ratio hr (M.betaCrit_coe_pos hβ) hI).symm

end SourceModelData
end PercLib.CriticalLRP.Orchestration.I513.NormalizedAssembly

end
