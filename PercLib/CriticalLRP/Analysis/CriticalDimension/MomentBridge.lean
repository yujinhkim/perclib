/-
Integrated from `.ultramath/smx9el7t1/m6/ScaleRegularizationMomentBridge.lean` after
independent strict coordinator compilation at base
02feb43807cc159ad3ae2fb37bae8b8dfab7a480; these are reviewed I.1.15 components.
-/
/-
Moment asymptotics are preserved by ratio-one regularization of the scale.

This connects an exactly invertible scale regularization with the actual
percolation statement (I.1.16). Eventual equality of the old and new scales is
not assumed: ratio-one asymptotics suffice.
-/
module

public import PercLib.CriticalLRP.Analysis.ClusterVolumeTail.I16Assembly.Main

/-!
# Ratio-one replacement of critical-dimensional scales

Transport of actual real and ENNReal cutoff-moment asymptotics through
ratio-one replacement of the size-biased scale.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Topology

namespace PercLib.CriticalLRP.CriticalDimension

open PercLib.CriticalLRP Orchestration

/-- Ratio-one asymptotics of the scales are exactly ratio-one asymptotics of
their slowly varying factors. -/
theorem tendsto_factor_div_of_scaleMap_div {A B : ℝ → ℝ} {α : ℝ}
    (h : Tendsto (fun r : ℝ => scaleMap α B r / scaleMap α A r) atTop (𝓝 1)) :
    Tendsto (fun r : ℝ => B r / A r) atTop (𝓝 1) := by
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hp : r ^ (2 * α) ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
  simp only [scaleMap]
  field_simp

/-- The exact dependence of the (I.1.16) normalizer on its prefactor. -/
theorem i116rhs_eq_factor_pow_mul (M : SourceModelData) (A B : ℝ → ℝ)
    (hβ : 0 < (M.betaCrit : ℝ)) {r : ℝ} (hr : 0 < r) (hA : A r ≠ 0) (p : ℕ) :
    I116rhs M B p r = (B r / A r) ^ (p - 1) * I116rhs M A p r := by
  have hm : ((VolumeMoments.M (p - 1) : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (VolumeMoments.M_pos (p - 1)).ne'
  have hc : M.α / (M.betaCrit : ℝ) ≠ 0 := (div_pos M.hα hβ).ne'
  have hp : r ^ ((2 * (p : ℝ) - 1) * M.α) ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
  simp only [I116rhs, div_pow]
  field_simp

/-- Positivity of the variable-prefactor (I.1.16) normalizer. -/
theorem i116rhs_pos (M : SourceModelData) {A : ℝ → ℝ}
    (hβ : 0 < (M.betaCrit : ℝ)) (p : ℕ) {r : ℝ} (hr : 0 < r) (hA : 0 < A r) :
    0 < I116rhs M A p r := by
  have hm : (0 : ℝ) < ((VolumeMoments.M (p - 1) : ℕ) : ℝ) := by
    exact_mod_cast VolumeMoments.M_pos (p - 1)
  have hc : 0 < M.α / (M.betaCrit : ℝ) := div_pos M.hα hβ
  exact mul_pos (mul_pos (mul_pos hm (pow_pos hA _)) hc) (Real.rpow_pos_of_pos hr _)

/-- Ratio-one replacement of the scale preserves every real cutoff-moment
asymptotic. No regular variation or inverse property is used in this lemma. -/
theorem tendsto_cutMoment_toReal_i116rhs_of_scaleMap_div
    (M : SourceModelData) (A B : ℝ → ℝ) {α : ℝ} (hβ : 0 < (M.betaCrit : ℝ))
    (hA : ∀ᶠ r in atTop, 0 < A r) (hB : ∀ᶠ r in atTop, 0 < B r)
    (hscale : Tendsto (fun r : ℝ => scaleMap α B r / scaleMap α A r) atTop (𝓝 1))
    (h : ∀ p : ℕ, 1 ≤ p → Tendsto (fun r : ℝ => (M.cutMoment p r).toReal /
      I116rhs M A p r) atTop (𝓝 1)) :
    ∀ p : ℕ, 1 ≤ p → Tendsto (fun r : ℝ => (M.cutMoment p r).toReal /
      I116rhs M B p r) atTop (𝓝 1) := by
  intro p hp
  have hfac : Tendsto (fun r : ℝ => (B r / A r) ^ (p - 1)) atTop (𝓝 1) := by
    have hdiv := tendsto_factor_div_of_scaleMap_div hscale
    simpa using hdiv.pow (p - 1)
  have hmain := (h p hp).div hfac one_ne_zero
  rw [div_one] at hmain
  refine hmain.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), hA, hB] with r hr hAr hBr
  change ((M.cutMoment p r).toReal / I116rhs M A p r) / (B r / A r) ^ (p - 1) =
    (M.cutMoment p r).toReal / I116rhs M B p r
  rw [i116rhs_eq_factor_pow_mul M A B hβ hr hAr.ne' p]
  have hAr0 : A r ≠ 0 := hAr.ne'
  have hBr0 : B r ≠ 0 := hBr.ne'
  have hfac0 : (B r / A r) ^ (p - 1) ≠ 0 := pow_ne_zero _ (div_ne_zero hBr0 hAr0)
  have hR0 : I116rhs M A p r ≠ 0 := (i116rhs_pos M hβ p hr hAr).ne'
  field_simp

/-- The same replacement in the frozen `ENNReal` formulation of (I.1.16).
Finite cutoff moments are supplied by the accepted source sharpness package. -/
theorem tendsto_cutMoment_i116rhs_of_scaleMap_div
    (M : SourceModelData) (A B : ℝ → ℝ) {α : ℝ} (hβ : 0 < (M.betaCrit : ℝ))
    (hnePow : SwarmM1.MomentFinite M)
    (hA : ∀ᶠ r in atTop, 0 < A r) (hB : ∀ᶠ r in atTop, 0 < B r)
    (hscale : Tendsto (fun r : ℝ => scaleMap α B r / scaleMap α A r) atTop (𝓝 1))
    (h : ∀ p : ℕ, 1 ≤ p → Tendsto (fun r : ℝ => (M.cutMoment p r).toReal /
      I116rhs M A p r) atTop (𝓝 1)) :
    ∀ p : ℕ, 1 ≤ p → Tendsto (fun r : ℝ => M.cutMoment p r /
      ENNReal.ofReal (I116rhs M B p r)) atTop (𝓝 1) := by
  have hreal := tendsto_cutMoment_toReal_i116rhs_of_scaleMap_div M A B hβ hA hB hscale h
  intro p hp
  have hcont := (ENNReal.continuous_ofReal.tendsto (1 : ℝ)).comp (hreal p hp)
  simp only [ENNReal.ofReal_one] at hcont
  refine hcont.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), hB] with r hr hBr
  have hR : 0 < I116rhs M B p r := i116rhs_pos M hβ p hr hBr
  have heq : M.cutMoment p r = ENNReal.ofReal ((M.cutMoment p r).toReal) :=
    (ENNReal.ofReal_toReal (hnePow r p)).symm
  symm
  conv_lhs => rw [heq]
  rw [← ENNReal.ofReal_div_of_pos hR]
  rfl

end PercLib.CriticalLRP.CriticalDimension

set_option linter.hashCommand false
#print axioms PercLib.CriticalLRP.CriticalDimension.tendsto_factor_div_of_scaleMap_div
#print axioms PercLib.CriticalLRP.CriticalDimension.i116rhs_eq_factor_pow_mul
#print axioms PercLib.CriticalLRP.CriticalDimension.i116rhs_pos
#print axioms
  PercLib.CriticalLRP.CriticalDimension.tendsto_cutMoment_toReal_i116rhs_of_scaleMap_div
#print axioms
  PercLib.CriticalLRP.CriticalDimension.tendsto_cutMoment_i116rhs_of_scaleMap_div
