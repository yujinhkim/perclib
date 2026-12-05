/-
# The second genuine expectation-gap estimate of Lemma I.5.13

The directional weight is compared with the Euclidean weight by
Cauchy--Schwarz. Finiteness of the radial gyration moment is proved from its
coordinate directional moments, not asserted by definition. All conversions
to real numbers use bounds in `ℝ≥0∞`; no infinite subtraction is used.
-/
module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I513.SecondExpectation.Basic

/-! Genuine finite second expectation comparison, with analytic finiteness. -/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false

@[expose] public section

noncomputable section

open MeasureTheory Measure Finset Filter
open scoped ENNReal NNReal Topology BigOperators

namespace PercLib.CriticalLRP.Orchestration.I513.SecondExpectation

open PercLib.CriticalLRP Orchestration CriticalLRPConv
open PercLib.CriticalLRP.I58FluxTransport
open PercLib.CriticalLRP.I58Covariance
open PercLib.CriticalLRP.I58Factoring
open PercLib.CriticalLRP.I58Factoring.SourceModelData
open PercLib.CriticalLRP.Orchestration.I513.ExpectationGaps
open PercLib.CriticalLRP.Orchestration.I513.ExpectationGaps.SourceModelData

attribute [local instance] Classical.propDecidable

namespace SourceModelData

variable (M : SourceModelData)

/-- Cauchy--Schwarz controls the genuine directional second expectation-gap
majorant by the completed Euclidean second five-arm diagram. -/
theorem secondFiveArmGap_le_uNormSq_mul_secondFiveArm
    (r : ℝ) (u : Fin M.d → ℝ) :
    secondFiveArmGap M r u ≤
      ENNReal.ofReal (I58.uNormSq u) * I513.secondFiveArm M r := by
  rw [secondFiveArmGap_eq_source_order, I513.secondFiveArm, I513.weightedFiveArm]
  calc
    (∑' x, ∑' z, ∑' a, ∑' b, ∑' y, ballWeight M.S.ρ r y *
        ((M.cutTwoPointE r 0 a * M.cutTwoPointE r a x * M.cutTwoPointE r a b *
          M.cutTwoPointE r b y * M.cutTwoPointE r b z) * qWeight u x)) ≤
        ∑' x, ∑' z, ∑' a, ∑' b, ∑' y, ENNReal.ofReal (I58.uNormSq u) *
          (if y ∈ M.ball r then
            ENNReal.ofReal (I512.sqEuclid x) * M.cutTwoPointE r 0 a *
              M.cutTwoPointE r a x * M.cutTwoPointE r a b *
                M.cutTwoPointE r b y * M.cutTwoPointE r b z
          else 0) := by
      refine ENNReal.tsum_le_tsum fun x => ENNReal.tsum_le_tsum fun z =>
        ENNReal.tsum_le_tsum fun a => ENNReal.tsum_le_tsum fun b =>
          ENNReal.tsum_le_tsum fun y => ?_
      have hvec : (fun i => (y i : ℝ)) = toVec y := rfl
      by_cases hy : y ∈ M.ball r
      · have hρ : M.S.ρ (toVec y) ≤ r := hy
        simp only [ballWeight, hvec, hρ, ↓reduceIte, hy, one_mul]
        calc
          (M.cutTwoPointE r 0 a * M.cutTwoPointE r a x * M.cutTwoPointE r a b *
              M.cutTwoPointE r b y * M.cutTwoPointE r b z) * qWeight u x ≤
              (M.cutTwoPointE r 0 a * M.cutTwoPointE r a x * M.cutTwoPointE r a b *
                M.cutTwoPointE r b y * M.cutTwoPointE r b z) *
                (ENNReal.ofReal (I58.uNormSq u) * ENNReal.ofReal (I512.sqEuclid x)) :=
            mul_le_mul_of_nonneg_left (qWeight_le_uNormSq_mul_sqEuclid M u x) zero_le
          _ = ENNReal.ofReal (I58.uNormSq u) *
              (ENNReal.ofReal (I512.sqEuclid x) * M.cutTwoPointE r 0 a *
                M.cutTwoPointE r a x * M.cutTwoPointE r a b *
                  M.cutTwoPointE r b y * M.cutTwoPointE r b z) := by ring
      · have hρ : ¬M.S.ρ (toVec y) ≤ r := hy
        simp [ballWeight, hvec, hρ, hy]
    _ = ENNReal.ofReal (I58.uNormSq u) * ∑' x, ∑' z, ∑' a, ∑' b, ∑' y,
          (if y ∈ M.ball r then
            ENNReal.ofReal (I512.sqEuclid x) * M.cutTwoPointE r 0 a *
              M.cutTwoPointE r a x * M.cutTwoPointE r a b *
                M.cutTwoPointE r b y * M.cutTwoPointE r b z
          else 0) := by
      simp_rw [ENNReal.tsum_mul_left]

/-- Finiteness of the Euclidean second diagram immediately gives finiteness of
its directional expectation-gap majorant. -/
theorem secondFiveArmGap_ne_top_of_secondFiveArm_ne_top
    (r : ℝ) (u : Fin M.d → ℝ) (hF : I513.secondFiveArm M r ≠ ⊤) :
    secondFiveArmGap M r u ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hF)
    (secondFiveArmGap_le_uNormSq_mul_secondFiveArm M r u)

/-- The actual cutoff gyration numerator is finite whenever the ordinary first
cutoff moment is finite. The proof uses the finite coordinate decomposition and
`displacementMoment_one_ne_top_of_one` for every coordinate vector. -/
theorem gyrationMoment_ne_top_of_one (r : ℝ) (hr : 0 ≤ r)
    (h1 : M.cutMoment 1 r ≠ ⊤) : M2.gyrationMoment M r ≠ ⊤ := by
  rw [M2.DirectionalCovariance.gyrationMoment_eq_sum_coordinate_displacementMoment]
  exact ENNReal.sum_ne_top.mpr fun i _ =>
    M.displacementMoment_one_ne_top_of_one r hr h1 (Pi.single i 1)

/-- First-moment regular variation supplies genuine finiteness of the cutoff
radial second spatial moment. -/
theorem gyrationMoment_ne_top_of_asymptotic {c : ℝ}
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal / (c * r ^ M.α))
      atTop (𝓝 1)) (r : ℝ) (hr : 0 ≤ r) : M2.gyrationMoment M r ≠ ⊤ :=
  gyrationMoment_ne_top_of_one M r hr (M.cutMoment_one_ne_top_of_asymptotic hP r)

/-- The accepted analytic second-five-arm estimate proves eventual finiteness
of the Euclidean diagram itself. -/
theorem eventually_secondFiveArm_ne_top
    (hreg : M.Case2HD ∨ M.Case3HD)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤) :
    ∀ᶠ r : ℝ in atTop, I513.secondFiveArm M r ≠ ⊤ := by
  have hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal
      / ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1) := by
    simpa only [SourceModelData.cutMassReal] using
      I512.tendsto_cutMassReal_ratio_of_HD23 M hreg hsub htop
  obtain ⟨C, hC, hbound⟩ := I513.exists_secondFiveArm_error_bound M hreg hsub htop
  filter_upwards [hbound, eventually_ge_atTop (0 : ℝ)] with r hr hr0
  have hG := gyrationMoment_ne_top_of_asymptotic M hP r hr0
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hG ENNReal.ofReal_ne_top) hr

/-- Consequently the genuine directional second expectation-gap majorant is
also eventually finite, with no separate diagram-finiteness premise. -/
theorem eventually_secondFiveArmGap_ne_top
    (hreg : M.Case2HD ∨ M.Case3HD)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    (u : Fin M.d → ℝ) :
    ∀ᶠ r : ℝ in atTop, secondFiveArmGap M r u ≠ ⊤ := by
  filter_upwards [eventually_secondFiveArm_ne_top M hreg hsub htop] with r hr
  exact secondFiveArmGap_ne_top_of_secondFiveArm_ne_top M r u hr

/-- The genuine directional second gap has the completed source-order analytic
bound, with the Euclidean directional constant `‖u‖₂²` kept explicit. -/
theorem exists_secondFiveArmGap_error_bound
    (hreg : M.Case2HD ∨ M.Case3HD)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    (u : Fin M.d → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℝ in atTop,
      secondFiveArmGap M r u ≤ M2.gyrationMoment M r * ENNReal.ofReal
        (I58.uNormSq u * (C * (r ^ ((M.d : ℝ) + M.α) *
          (Real.log r) ^ (-2 : ℝ)))) := by
  obtain ⟨C, hC, hbound⟩ := I513.exists_secondFiveArm_error_bound M hreg hsub htop
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbound] with r hr
  calc
    secondFiveArmGap M r u ≤ ENNReal.ofReal (I58.uNormSq u) * I513.secondFiveArm M r :=
      secondFiveArmGap_le_uNormSq_mul_secondFiveArm M r u
    _ ≤ ENNReal.ofReal (I58.uNormSq u) *
        (M2.gyrationMoment M r * ENNReal.ofReal
          (C * (r ^ ((M.d : ℝ) + M.α) * (Real.log r) ^ (-2 : ℝ)))) :=
      mul_le_mul_of_nonneg_left hr zero_le
    _ = M2.gyrationMoment M r * ENNReal.ofReal
        (I58.uNormSq u * (C * (r ^ ((M.d : ℝ) + M.α) *
          (Real.log r) ^ (-2 : ℝ)))) := by
      rw [ENNReal.ofReal_mul (I58.uNormSq_nonneg u)]
      ring

/-- **Second source expectation comparison of I.5.13.** The conclusion needs
no diagram-finiteness hypothesis: the analytic estimate and the proved
coordinate-moment finiteness discharge it on the eventual tail. -/
theorem exists_secondExpectationGap_error_bound
    (hreg : M.Case2HD ∨ M.Case3HD)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    (u : Fin M.d → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℝ in atTop,
      |(secondLeading M r u).toReal - (secondSeparated M r u).toReal| ≤
        (M2.gyrationMoment M r).toReal *
          (I58.uNormSq u * (C * (r ^ ((M.d : ℝ) + M.α) *
            (Real.log r) ^ (-2 : ℝ)))) := by
  have hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal
      / ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1) := by
    simpa only [SourceModelData.cutMassReal] using
      I512.tendsto_cutMassReal_ratio_of_HD23 M hreg hsub htop
  obtain ⟨C, hC, hbound⟩ := exists_secondFiveArmGap_error_bound M hreg hsub htop u
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbound, eventually_ge_atTop (Real.exp 1)] with r hr hre
  have hr0 : 0 < r := by
    have hexp : 0 < Real.exp 1 := Real.exp_pos 1
    linarith
  have hr1 : 1 ≤ r := by
    have hexp : (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_two
    linarith
  have hpoly : 0 ≤ C * (r ^ ((M.d : ℝ) + M.α) * (Real.log r) ^ (-2 : ℝ)) := by
    exact mul_nonneg hC.le (mul_nonneg (Real.rpow_nonneg hr0.le _)
      (Real.rpow_nonneg (Real.log_nonneg hr1) _))
  have hnormpoly : 0 ≤ I58.uNormSq u *
      (C * (r ^ ((M.d : ℝ) + M.α) * (Real.log r) ^ (-2 : ℝ))) :=
    mul_nonneg (I58.uNormSq_nonneg u) hpoly
  have hG := gyrationMoment_ne_top_of_asymptotic M hP r hr0.le
  have hD : secondFiveArmGap M r u ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top hG ENNReal.ofReal_ne_top) hr
  have habs := abs_secondLeading_toReal_sub_secondSeparated_le_secondFiveArmGap M u
    hr0.le (M.cutMoment_one_ne_top_of_asymptotic hP r) hD
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top hG ENNReal.ofReal_ne_top) hr
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hnormpoly] at hreal
  exact habs.trans hreal

end SourceModelData
end PercLib.CriticalLRP.Orchestration.I513.SecondExpectation

end
