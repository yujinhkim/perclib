module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I514Conditional.GaussianMoments
public import PercLib.CriticalLRP.Analysis.GyrationMoments.I514Conditional.AsymptoticMoments
public import PercLib.CriticalLRP.Analysis.GyrationMoments.I518.SpatialMoments

/-! # Actual normalized-source moment assemblies for I.5.14 -/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.style.longLine false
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

/-- Actual-source stable moment asymptotics.  The ODE input is the full
trinomial I.5.18 right-hand side, rewritten in driven form. -/
theorem source_stableMoment_induction_of_ratio
    (M : SourceModelData) (u : Fin M.d → ℝ) (hu : u ≠ 0)
    (hα : 0 < M.α) (hα2 : M.α < 2) {r₀ : ℝ} (hr₀ : 1 ≤ r₀)
    (hGrv : RegularlyVaryingAtTop (fun r : ℝ => (M.cutMoment 1 r).toReal) M.α)
    (hGpos : ∀ᶠ r in atTop, 0 < (M.cutMoment 1 r).toReal)
    (hGnorm : Tendsto (fun r : ℝ => (M.betaCrit : ℝ) * r ^ (-M.α) *
      (M.cutMoment 1 r).toReal) atTop (𝓝 M.α))
    {f' : ℕ → ℝ → ℝ} (hf'meas : ∀ p, Measurable (f' p))
    (hAC : ∀ p, ∀ R, r₀ ≤ R → AbsolutelyContinuousOnInterval
      (fun s => I518.SourceModelData.higherMoment M p s u) r₀ R)
    (hODE : ∀ p, 1 ≤ p → ∀ᵐ r ∂(volume.restrict (Ici r₀)),
      HasDerivAt (fun s => I518.SourceModelData.higherMoment M p s u) (f' p r) r)
    (hratio : ∀ p, 1 ≤ p → Tendsto (fun r => f' p r /
      I518.SourceModelData.higherODERhs M p r u) atTop (𝓝 1)) :
    ∀ p, Tendsto (fun r => I518.SourceModelData.higherMoment M p r u /
      stableScale (stableCoeff M.α (I518.SourceModelData.sourceBallPow M u))
        (fun s => (M.cutMoment 1 s).toReal) p r) atTop (𝓝 1) := by
  have hF0 : (fun s => I518.SourceModelData.higherMoment M 0 s u) =
      fun s => (M.cutMoment 1 s).toReal := by
    funext s
    exact I518.SourceModelData.higherMoment_zero M s u
  have hFmeas : ∀ p, Measurable (fun s => I518.SourceModelData.higherMoment M p s u) := by
    intro p
    have hmono : Monotone (fun s : ℝ => displacementMoment M p s u) :=
      fun _ _ h => displacementMoment_mono M p u h
    exact ENNReal.measurable_toReal.comp hmono.measurable
  exact stableMoment_induction_of_ratio (β := (M.betaCrit : ℝ)) hα hα2 hr₀ hF0
    (fun p r => I518.SourceModelData.higherMoment_nonneg M p r u) hFmeas hf'meas
    hGrv hGpos hGnorm (fun c => I518.SourceModelData.sourceBallPow_pos M hu c)
    hAC hODE (fun p hp => by
      apply (hratio p hp).congr'
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      rw [driven_stable_eq_higherODERhs M p hr u])

/-- Actual-source Gaussian moment asymptotics from the simplified I.5.22
whole-ratio ODE.  This is deliberately not represented as the full I.5.18
trinomial ODE: eliminating its positive-`c` terms is a separate proof step. -/
theorem source_evenMoment_induction_of_ratio
    (M : SourceModelData) (u : Fin M.d → ℝ) (hα : 0 < M.α) {r₀ : ℝ} (hr₀ : 1 ≤ r₀)
    (hGrv : RegularlyVaryingAtTop (fun r : ℝ => (M.cutMoment 1 r).toReal) M.α)
    (hF1rv : RegularlyVaryingAtTop
      (fun r : ℝ => (displacementMoment M 1 r u).toReal) (2 * M.α))
    (hGpos : ∀ᶠ r in atTop, 0 < (M.cutMoment 1 r).toReal)
    (hF1pos : ∀ᶠ r in atTop, 0 < (displacementMoment M 1 r u).toReal)
    {f' : ℕ → ℝ → ℝ} (hf'meas : ∀ p, Measurable (f' p))
    (hAC : ∀ p, 1 ≤ p → ∀ R, r₀ ≤ R → AbsolutelyContinuousOnInterval
      (fun s => I518.SourceModelData.higherMoment M p s u) r₀ R)
    (hODE : ∀ p, 2 ≤ p → ∀ᵐ r ∂(volume.restrict (Ici r₀)),
      HasDerivAt (fun s => I518.SourceModelData.higherMoment M p s u) (f' p r) r)
    (hratio : ∀ p, 2 ≤ p → Tendsto (fun r => f' p r /
      ((2 * M.α * I518.SourceModelData.higherMoment M p r u +
        (M.α / (M.cutMoment 1 r).toReal) *
          (∑ a ∈ Finset.Icc 1 (p - 1), ((2 * p).choose (2 * a) : ℝ) *
            I518.SourceModelData.higherMoment M a r u *
            I518.SourceModelData.higherMoment M (p - a) r u)) / r)) atTop (𝓝 1)) :
    ∀ p, 1 ≤ p → Tendsto (fun r => I518.SourceModelData.higherMoment M p r u /
      (dispCoeff p * evenScale
        (fun s => I518.SourceModelData.higherMoment M 1 s u)
        (fun s => (M.cutMoment 1 s).toReal) p r)) atTop (𝓝 1) := by
  have hFmeas : ∀ p, 1 ≤ p → Measurable
      (fun s => I518.SourceModelData.higherMoment M p s u) := by
    intro p _
    have hmono : Monotone (fun s : ℝ => displacementMoment M p s u) :=
      fun _ _ h => displacementMoment_mono M p u h
    exact ENNReal.measurable_toReal.comp hmono.measurable
  have hGmeas : Measurable (fun r : ℝ => (M.cutMoment 1 r).toReal) :=
    ENNReal.measurable_toReal.comp (M.cutMoment_monotone 1).measurable
  exact evenMoment_induction_of_ratio hα hr₀
    (fun p r => I518.SourceModelData.higherMoment_nonneg M p r u)
    hGmeas hGrv hFmeas hf'meas hF1rv hGpos hF1pos hAC hODE hratio

/-- Every positive-order directional even moment vanishes identically in the
zero direction.  Order zero is the cluster-volume moment and is handled below. -/
theorem higherMoment_direction_zero (M : SourceModelData) {p : ℕ} (hp : 1 ≤ p) (r : ℝ) :
    I518.SourceModelData.higherMoment M p r (0 : Fin M.d → ℝ) = 0 := by
  unfold I518.SourceModelData.higherMoment
  rw [displacementMoment_eq_tsum]
  have hp0 : 2 * p ≠ 0 := by omega
  simp [dot, hp0]

/-- At order zero both normalizations are one eventually. -/
theorem zero_order_moment_ratios (M : SourceModelData) (u : Fin M.d → ℝ)
    (hGpos : ∀ᶠ r in atTop, 0 < (M.cutMoment 1 r).toReal) :
    Tendsto (fun r => I518.SourceModelData.higherMoment M 0 r u /
      stableScale (stableCoeff M.α (I518.SourceModelData.sourceBallPow M u))
        (fun s => (M.cutMoment 1 s).toReal) 0 r) atTop (𝓝 1) ∧
    Tendsto (fun r => I518.SourceModelData.higherMoment M 0 r u /
      (M.cutMoment 1 r).toReal) atTop (𝓝 1) := by
  have he : ∀ᶠ r in atTop, I518.SourceModelData.higherMoment M 0 r u /
      stableScale (stableCoeff M.α (I518.SourceModelData.sourceBallPow M u))
        (fun s => (M.cutMoment 1 s).toReal) 0 r = 1 := by
    filter_upwards [hGpos] with r hG
    rw [I518.SourceModelData.higherMoment_zero]
    simp [stableScale, hG.ne']
  have he' : ∀ᶠ r in atTop, I518.SourceModelData.higherMoment M 0 r u /
      (M.cutMoment 1 r).toReal = 1 := by
    filter_upwards [hGpos] with r hG
    rw [I518.SourceModelData.higherMoment_zero, div_self hG.ne']
  refine ⟨tendsto_const_nhds.congr' ?_, tendsto_const_nhds.congr' ?_⟩
  · filter_upwards [he] with r hr
    exact hr.symm
  · filter_upwards [he'] with r hr
    exact hr.symm

/-- For each positive order, the zero-direction cases of both moment
normalizations are exactly zero. -/
theorem zero_direction_positive_moment_ratios (M : SourceModelData) {p : ℕ} (hp : 1 ≤ p) :
    Tendsto (fun r => I518.SourceModelData.higherMoment M p r
        (0 : Fin M.d → ℝ) /
      stableScale (stableCoeff M.α (I518.SourceModelData.sourceBallPow M
        (0 : Fin M.d → ℝ))) (fun s => (M.cutMoment 1 s).toReal) p r)
      atTop (𝓝 0) ∧
    Tendsto (fun r => I518.SourceModelData.higherMoment M p r
        (0 : Fin M.d → ℝ) /
      (dispCoeff p * evenScale
        (fun s => I518.SourceModelData.higherMoment M 1 s (0 : Fin M.d → ℝ))
        (fun s => (M.cutMoment 1 s).toReal) p r)) atTop (𝓝 0) := by
  simp only [higherMoment_direction_zero M hp, zero_div]
  exact ⟨tendsto_const_nhds, tendsto_const_nhds⟩

end
end PercLib.CriticalLRP.I514

#print axioms PercLib.CriticalLRP.I514.source_stableMoment_induction_of_ratio
#print axioms PercLib.CriticalLRP.I514.source_evenMoment_induction_of_ratio
#print axioms PercLib.CriticalLRP.I514.higherMoment_direction_zero
#print axioms PercLib.CriticalLRP.I514.zero_order_moment_ratios
#print axioms PercLib.CriticalLRP.I514.zero_direction_positive_moment_ratios
