/-
Integration source:
Source overlay: `.ultramath/smx9xhkmx/m3/src/`.
Integrated Lean module: `.ultramath/smx9xhkmx/m3/SourceAssembly.lean`.
Production base: 02feb43807cc159ad3ae2fb37bae8b8dfab7a480; Lean 4.35.0.
Remaining source/maths inputs stay explicit at their conditional scope.
-/

module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I514Assembly.GaussianInduction
public import PercLib.CriticalLRP.Analysis.GyrationMoments.I514Assembly.Scale

/-! # Actual-source Gaussian assembly from the full I.5.18 equation -/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.unusedSectionVars false

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped Topology BigOperators ENNReal NNReal

namespace PercLib.CriticalLRP.I514

open PercLib.CriticalLRP
open PercLib.CriticalLRP.Analysis
open PercLib.CriticalLRP.EvenMoment
open PercLib.CriticalLRP.I518
open PercLib.CriticalLRP.Orchestration
open PercLib.CriticalLRP.Orchestration.M2

noncomputable section

/-- Divergence of the directional second-moment scale relative to `r²` is
exactly the zero limit needed for the positive-`c` Gaussian correction. -/
theorem gaussian_scale_zero_of_second_scale_atTop {F G : ℝ → ℝ}
    (hscale : Tendsto (fun r : ℝ => F r / (r ^ 2 * G r)) atTop atTop) :
    Tendsto (fun r : ℝ => r ^ 2 * G r / F r) atTop (𝓝 0) := by
  have h := hscale.inv_tendsto_atTop
  refine h.congr' ?_
  filter_upwards [] with r
  simp only [Pi.inv_apply, inv_div]

/-- Gaussian moment asymptotics on an arbitrary normalized source, starting
from the actual full trinomial I.5.18 right-hand side. The scale input is a
second-moment predecessor, not a higher-moment or simplified-ODE hypothesis. -/
theorem source_evenMoment_induction_of_full_ratio
    (M : SourceModelData) (u : Fin M.d → ℝ)
    (hα : 0 < M.α) {r₀ : ℝ} (hr₀ : 1 ≤ r₀)
    (hGrv : RegularlyVaryingAtTop
      (fun r : ℝ => (M.cutMoment 1 r).toReal) M.α)
    (hF1rv : RegularlyVaryingAtTop
      (fun r : ℝ => (displacementMoment M 1 r u).toReal) (2 * M.α))
    (hGpos : ∀ᶠ r in atTop, 0 < (M.cutMoment 1 r).toReal)
    (hF1pos : ∀ᶠ r in atTop, 0 < (displacementMoment M 1 r u).toReal)
    (hGnorm : Tendsto (fun r : ℝ => (M.betaCrit : ℝ) * r ^ (-M.α) *
      (M.cutMoment 1 r).toReal) atTop (𝓝 M.α))
    (hq : Tendsto (fun r : ℝ => r ^ 2 * (M.cutMoment 1 r).toReal /
      (displacementMoment M 1 r u).toReal) atTop (𝓝 0))
    {f' : ℕ → ℝ → ℝ} (hf'meas : ∀ p, Measurable (f' p))
    (hAC : ∀ p, 1 ≤ p → ∀ R, r₀ ≤ R → AbsolutelyContinuousOnInterval
      (fun s => SourceModelData.higherMoment M p s u) r₀ R)
    (hODE : ∀ p, 2 ≤ p → ∀ᵐ r ∂(volume.restrict (Ici r₀)),
      HasDerivAt (fun s => SourceModelData.higherMoment M p s u) (f' p r) r)
    (hratio : ∀ p, 2 ≤ p → Tendsto (fun r => f' p r /
      SourceModelData.higherODERhs M p r u) atTop (𝓝 1)) :
    ∀ p, 1 ≤ p → Tendsto (fun r => SourceModelData.higherMoment M p r u /
      (dispCoeff p * evenScale
        (fun s => SourceModelData.higherMoment M 1 s u)
        (fun s => (M.cutMoment 1 s).toReal) p r)) atTop (𝓝 1) := by
  have hF0 : (fun s => SourceModelData.higherMoment M 0 s u) =
      fun s => (M.cutMoment 1 s).toReal := by
    funext s
    exact SourceModelData.higherMoment_zero M s u
  have hFmeas : ∀ p, 1 ≤ p → Measurable
      (fun s => SourceModelData.higherMoment M p s u) := by
    intro p _
    have hmono : Monotone (fun s : ℝ => displacementMoment M p s u) :=
      fun _ _ h => displacementMoment_mono M p u h
    exact ENNReal.measurable_toReal.comp hmono.measurable
  have hGmeas : Measurable (fun r : ℝ => (M.cutMoment 1 r).toReal) :=
    ENNReal.measurable_toReal.comp (M.cutMoment_monotone 1).measurable
  refine evenMoment_induction_of_full_ratio
    (β := (M.betaCrit : ℝ)) (B := SourceModelData.sourceBallPow M u)
    hα hr₀ (fun p r => SourceModelData.higherMoment_nonneg M p r u)
    hGmeas hGrv hFmeas hf'meas hF1rv hGpos hF1pos hF0
    (sourceBallPow_zero M u) hGnorm hq hAC hODE ?_
  intro p hp
  apply (hratio p hp).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  rw [driven_stable_eq_higherODERhs M p hr u]

/-- Gaussian source-normalized asymptotics from full I.5.18, with compact AC
proved by the arbitrary-order spatial-moment package. In particular, `hq` is
the genuine second-moment scale limit used to eliminate every positive-`c`
term; at `α = 2` it does not follow from regular variation alone. -/
theorem gaussian_source_normalized_ac_of_full_HDplus
    (M : SourceModelData) (hreg : HDplus M) (hsub : M.SubcriticalFiniteMean)
    (htop : M.uncutMean M.betaCrit = ⊤) {u : Fin M.d → ℝ} (hu : u ≠ 0)
    (hα2 : 2 ≤ M.α)
    (hSecond : (M.Case2HD ∨ M.Case3HD) →
      RegularlyVaryingAtTop
        (fun r => (displacementMoment M 1 r u).toReal) (2 * M.α))
    (hq : Tendsto (fun r : ℝ => r ^ 2 * (M.cutMoment 1 r).toReal /
      (displacementMoment M 1 r u).toReal) atTop (𝓝 0))
    {f' : ℕ → ℝ → ℝ} (hf'meas : ∀ p, Measurable (f' p))
    {R : ℝ} (hR : 1 ≤ R)
    (hODE : ∀ p, 2 ≤ p → ∀ᵐ r ∂(volume.restrict (Ici R)),
      HasDerivAt (fun s => SourceModelData.higherMoment M p s u) (f' p r) r)
    (hratio : ∀ p, 2 ≤ p → Tendsto (fun r => f' p r /
      SourceModelData.higherODERhs M p r u) atTop (𝓝 1)) :
    ∀ p, Tendsto (fun r => SourceModelData.higherMoment M p r u /
      (dispCoeff p * ((SourceModelData.higherMoment M 1 r u /
        (M.cutMoment 1 r).toReal) ^ p * (M.cutMoment 1 r).toReal)))
      atTop (𝓝 1) := by
  obtain ⟨T, hT, hAC⟩ := exists_higherMoment_ac_tail M htop hsub
  let r₀ := max R T
  have hr₀ : 1 ≤ r₀ := hR.trans (le_max_left _ _)
  have hAC' : ∀ p, 1 ≤ p → ∀ b, r₀ ≤ b → AbsolutelyContinuousOnInterval
      (fun s => SourceModelData.higherMoment M p s u) r₀ b := by
    intro p _ b hb
    exact (hAC u p b ((le_max_right R T).trans hb)).mono (by
      intro x hx
      rw [uIcc_of_le hb] at hx
      rw [uIcc_of_le ((le_max_right R T).trans hb)]
      exact Icc_subset_Icc (le_max_right R T) le_rfl hx)
  have hODE' : ∀ p, 2 ≤ p → ∀ᵐ r ∂(volume.restrict (Ici r₀)),
      HasDerivAt (fun s => SourceModelData.higherMoment M p s u) (f' p r) r := by
    intro p hp
    exact ae_tail_mono (le_max_left R T) (hODE p hp)
  obtain ⟨hGrv, hGpos, hGnorm⟩ := firstMoment_inputs_of_HDplus M hreg hsub htop
  have hF1rv := secondMoment_rv_gaussian_of_HDplus
    M hreg hsub htop hu hα2 hSecond
  have hF1pos := eventually_secondMoment_pos_of_rv hF1rv
  have hmain := source_evenMoment_induction_of_full_ratio M u M.hα hr₀
    hGrv hF1rv hGpos hF1pos hGnorm hq hf'meas hAC' hODE' hratio
  apply gaussian_source_normalized_of_components hGpos hmain
  funext r
  exact SourceModelData.higherMoment_zero M r u

/-- Variant with the positive-`c` scale hypothesis expressed directly as
second-moment scale divergence rather than its reciprocal tending to zero. -/
theorem gaussian_source_normalized_ac_of_full_HDplus_of_scale
    (M : SourceModelData) (hreg : HDplus M) (hsub : M.SubcriticalFiniteMean)
    (htop : M.uncutMean M.betaCrit = ⊤) {u : Fin M.d → ℝ} (hu : u ≠ 0)
    (hα2 : 2 ≤ M.α)
    (hSecond : (M.Case2HD ∨ M.Case3HD) →
      RegularlyVaryingAtTop
        (fun r => (displacementMoment M 1 r u).toReal) (2 * M.α))
    (hscale : Tendsto (fun r : ℝ => (displacementMoment M 1 r u).toReal /
      (r ^ 2 * (M.cutMoment 1 r).toReal)) atTop atTop)
    {f' : ℕ → ℝ → ℝ} (hf'meas : ∀ p, Measurable (f' p))
    {R : ℝ} (hR : 1 ≤ R)
    (hODE : ∀ p, 2 ≤ p → ∀ᵐ r ∂(volume.restrict (Ici R)),
      HasDerivAt (fun s => SourceModelData.higherMoment M p s u) (f' p r) r)
    (hratio : ∀ p, 2 ≤ p → Tendsto (fun r => f' p r /
      SourceModelData.higherODERhs M p r u) atTop (𝓝 1)) :
    ∀ p, Tendsto (fun r => SourceModelData.higherMoment M p r u /
      (dispCoeff p * ((SourceModelData.higherMoment M 1 r u /
        (M.cutMoment 1 r).toReal) ^ p * (M.cutMoment 1 r).toReal)))
      atTop (𝓝 1) := by
  exact gaussian_source_normalized_ac_of_full_HDplus M hreg hsub htop hu hα2
    hSecond (gaussian_scale_zero_of_second_scale_atTop hscale) hf'meas hR hODE hratio

/-- Sharpest regime split for the Gaussian full-ODE assembly. For `2 < α`
the scale limit is proved from regular variation and measurability. In Case 1
at `α = 2` it follows from the proved logarithmic I.5.2 asymptotic. Only the
HD(2)/HD(3) critical scale remains an explicit predecessor input. -/
theorem gaussian_source_normalized_ac_of_full_HDplus_of_critical_scale
    (M : SourceModelData) (hreg : HDplus M) (hsub : M.SubcriticalFiniteMean)
    (htop : M.uncutMean M.betaCrit = ⊤) {u : Fin M.d → ℝ} (hu : u ≠ 0)
    (hα2 : 2 ≤ M.α)
    (hSecond : (M.Case2HD ∨ M.Case3HD) →
      RegularlyVaryingAtTop
        (fun r => (displacementMoment M 1 r u).toReal) (2 * M.α))
    (hqCritical : (M.Case2HD ∨ M.Case3HD) → M.α = 2 →
      Tendsto (fun r : ℝ => r ^ 2 * (M.cutMoment 1 r).toReal /
        (displacementMoment M 1 r u).toReal) atTop (𝓝 0))
    {f' : ℕ → ℝ → ℝ} (hf'meas : ∀ p, Measurable (f' p))
    {R : ℝ} (hR : 1 ≤ R)
    (hODE : ∀ p, 2 ≤ p → ∀ᵐ r ∂(volume.restrict (Ici R)),
      HasDerivAt (fun s => SourceModelData.higherMoment M p s u) (f' p r) r)
    (hratio : ∀ p, 2 ≤ p → Tendsto (fun r => f' p r /
      SourceModelData.higherODERhs M p r u) atTop (𝓝 1)) :
    ∀ p, Tendsto (fun r => SourceModelData.higherMoment M p r u /
      (dispCoeff p * ((SourceModelData.higherMoment M 1 r u /
        (M.cutMoment 1 r).toReal) ^ p * (M.cutMoment 1 r).toReal)))
      atTop (𝓝 1) := by
  have hGrv := (firstMoment_inputs_of_HDplus M hreg hsub htop).1
  have hF1rv := secondMoment_rv_gaussian_of_HDplus
    M hreg hsub htop hu hα2 hSecond
  have hGmeas : Measurable (fun r : ℝ => (M.cutMoment 1 r).toReal) :=
    ENNReal.measurable_toReal.comp (M.cutMoment_monotone 1).measurable
  have hF1meas : Measurable
      (fun r : ℝ => (displacementMoment M 1 r u).toReal) := by
    have hmono : Monotone (fun r : ℝ => displacementMoment M 1 r u) :=
      fun _ _ h => displacementMoment_mono M 1 u h
    exact ENNReal.measurable_toReal.comp hmono.measurable
  have hq : Tendsto (fun r : ℝ => r ^ 2 * (M.cutMoment 1 r).toReal /
      (displacementMoment M 1 r u).toReal) atTop (𝓝 0) := by
    by_cases hαgt : 2 < M.α
    · exact gaussian_scale_zero_of_gt hαgt hGmeas hF1meas hGrv hF1rv
    · have hαeq : M.α = 2 := le_antisymm (le_of_not_gt hαgt) hα2
      rcases hreg with hHD | hHydro
      · rcases hHD with h₁ | h₂ | h₃
        · have htwo := (I52CaseOne.SourceModelData.caseOne_directional_two
            M h₁ hsub htop hu hαeq).2.2
          have hQ : 0 < M2.DirectionalCovariance.sourceBallMoment M.S u :=
            M2.DirectionalCovariance.sourceBallMoment_pos M.S (by
              have hd := M.hd
              omega) hu
          apply gaussian_scale_zero_of_log_normalized
            (L := 2 * M2.DirectionalCovariance.sourceBallMoment M.S u)
            (mul_ne_zero (by norm_num) hQ.ne')
          simpa only [Real.rpow_two] using htwo
        · exact hqCritical (Or.inl h₂) hαeq
        · exact hqCritical (Or.inr h₃) hαeq
      · exact (not_lt_of_ge hα2 (alpha_lt_two_of_marginal_hydro hHydro)).elim
  exact gaussian_source_normalized_ac_of_full_HDplus M hreg hsub htop hu hα2
    hSecond hq hf'meas hR hODE hratio

end
end PercLib.CriticalLRP.I514

#print axioms PercLib.CriticalLRP.I514.gaussian_scale_zero_of_second_scale_atTop
#print axioms PercLib.CriticalLRP.I514.source_evenMoment_induction_of_full_ratio
#print axioms PercLib.CriticalLRP.I514.gaussian_source_normalized_ac_of_full_HDplus
#print axioms PercLib.CriticalLRP.I514.gaussian_source_normalized_ac_of_full_HDplus_of_scale
#print axioms
  PercLib.CriticalLRP.I514.gaussian_source_normalized_ac_of_full_HDplus_of_critical_scale
