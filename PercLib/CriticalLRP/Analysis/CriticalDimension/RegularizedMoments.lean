/-
Integrated from member packet `smx9fpg1a/m3` after coordinator source review
and independent strict compilation. The full member-relative source mapping is
retained in this batch's integration documentation. This is PARTIAL support,
not a FULL numbered-row promotion.
-/
/-
Theorem I.1.15: ratio-one regularization of the critical-dimension moments.

The original factor is the actual first-two-cutoff-moment construction.  This
file transports its real and `ENNReal` (I.1.16) asymptotics to any eventually
positive regularized factor whose scale is ratio-one with the original scale.
It also transports the original `meanRatio` scale and derives the size-biased
chi-squared limit.  Exact inversion, boundedness, slow variation, the uncut
tail, and critical extinction are deliberately not inputs to this moment-side
package.
-/
module

public import PercLib.CriticalLRP.Analysis.CriticalDimension.MomentFactor.Final
public import PercLib.CriticalLRP.Analysis.CriticalDimension.MomentBridge
public import PercLib.CriticalLRP.Analysis.CriticalDimension.VariableMoments

/-!
# Ratio-one regularized cutoff moments

Transport of actual cutoff-moment asymptotics and size-biased convergence
through a ratio-one replacement of the critical-dimension scale.
-/

set_option linter.hashCommand false

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Topology

namespace PercLib.CriticalLRP.TheoremI115

open PercLib.CriticalLRP Orchestration

/-- Ratio one against an original factor is ratio one against the actual
`meanRatio` scale whenever the two original scales agree eventually. -/
theorem tendsto_scaleMap_div_meanRatio_of_scaleMap_div
    (M : SourceModelData) (A B : ℝ → ℝ)
    (hscale : Tendsto (fun r : ℝ => scaleMap M.α B r / scaleMap M.α A r)
      atTop (𝓝 1))
    (hA : ∀ᶠ r in atTop, scaleMap M.α A r = SmxM7.meanRatio M r) :
    Tendsto (fun r : ℝ => scaleMap M.α B r / SmxM7.meanRatio M r)
      atTop (𝓝 1) := by
  refine hscale.congr' ?_
  filter_upwards [hA] with r hr
  rw [hr]

/-- The orientation of the scale comparison required by the I.1.15 tail
transport: the actual size-biased scale divided by the regularized scale tends
to one.  Eventual equality of the two scales is not assumed. -/
theorem tendsto_meanRatio_div_scaleMap_of_scaleMap_div_meanRatio
    (M : SourceModelData) (B : ℝ → ℝ)
    (hscale : Tendsto (fun r : ℝ => scaleMap M.α B r / SmxM7.meanRatio M r)
      atTop (𝓝 1)) :
    Tendsto (fun r : ℝ => SmxM7.meanRatio M r / scaleMap M.α B r)
      atTop (𝓝 1) := by
  have h := hscale.inv₀ one_ne_zero
  simpa only [inv_div, inv_one] using h

/-- Ratio-one replacement of every real (I.1.16) cutoff-moment normalizer. -/
theorem regularized_real_moment_asymptotic
    (M : SourceModelData) (A B : ℝ → ℝ)
    (hβ : 0 < (M.betaCrit : ℝ))
    (hA : ∀ᶠ r in atTop, 0 < A r) (hB : ∀ᶠ r in atTop, 0 < B r)
    (hscale : Tendsto (fun r : ℝ => scaleMap M.α B r / scaleMap M.α A r)
      atTop (𝓝 1))
    (hrealA : ∀ p : ℕ, 1 ≤ p → Tendsto (fun r : ℝ =>
      (M.cutMoment p r).toReal / I116rhs M A p r) atTop (𝓝 1)) :
    ∀ p : ℕ, 1 ≤ p → Tendsto (fun r : ℝ =>
      (M.cutMoment p r).toReal / I116rhs M B p r) atTop (𝓝 1) := by
  exact CriticalDimension.tendsto_cutMoment_toReal_i116rhs_of_scaleMap_div
    M A B hβ hA hB hscale hrealA

/-- Ratio-one replacement of the frozen `ENNReal` (I.1.16) statement, using
actual finiteness of every cutoff moment. -/
theorem regularized_ennreal_moment_asymptotic
    (M : SourceModelData) (A B : ℝ → ℝ)
    (hβ : 0 < (M.betaCrit : ℝ)) (hnePow : SwarmM1.MomentFinite M)
    (hA : ∀ᶠ r in atTop, 0 < A r) (hB : ∀ᶠ r in atTop, 0 < B r)
    (hscale : Tendsto (fun r : ℝ => scaleMap M.α B r / scaleMap M.α A r)
      atTop (𝓝 1))
    (hrealA : ∀ p : ℕ, 1 ≤ p → Tendsto (fun r : ℝ =>
      (M.cutMoment p r).toReal / I116rhs M A p r) atTop (𝓝 1)) :
    ∀ p : ℕ, 1 ≤ p → Tendsto (fun r : ℝ => M.cutMoment p r /
      ENNReal.ofReal (I116rhs M B p r)) atTop (𝓝 1) := by
  exact CriticalDimension.tendsto_cutMoment_i116rhs_of_scaleMap_div
    M A B hβ hnePow hA hB hscale hrealA

/-- The regularized all-order moments identify the same size-biased
chi-squared limit.  No inverse scale or tail statement is used. -/
theorem regularized_model_tendsto_Qinf
    (M : SourceModelData) (B : ℝ → ℝ) (hB : ∀ r : ℝ, 0 < B r)
    (hβ : 0 < (M.betaCrit : ℝ)) (hnePow : SwarmM1.MomentFinite M)
    (hrealB : ∀ p : ℕ, 1 ≤ p → Tendsto (fun r : ℝ =>
      (M.cutMoment p r).toReal / I116rhs M B p r) atTop (𝓝 1)) :
    Tendsto (SwarmM1.modelSB M hnePow) atTop
      (𝓝 (Measure.toProbabilityMeasure PercLib.CriticalLRP.Anchor.Qinf)) := by
  exact CriticalDimension.model_tendsto_Qinf_of_variable_moments
    M B hB hβ hnePow hrealB

/-- **Case-2 moment package after exact ratio-one scale regularization.**

The phase-transition assumptions are precisely `hsub`, `htop`, `d = 3α`, and
Hydro.  The regularized factor `B` is globally positive and its scale is
ratio-one with the actual `meanRatio` scale.  The result retains the original
bounded, measurable, slowly varying early-glued factor and its exact eventual
`meanRatio` identity, and supplies the regularized real and `ENNReal` moments,
the inverse-oriented scale limit, and the size-biased chi-squared limit.
No `hfin`, uncut-tail, exact-inverse, or eventual-equality hypothesis occurs. -/
theorem criticalDimension_caseTwo_regularized_moment_package
    (M : SourceModelData) (B : ℝ → ℝ)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    (hd : (M.d : ℝ) = 3 * M.α) (hH : Hydro M)
    (hB : ∀ r : ℝ, 0 < B r)
    (hscale : Tendsto (fun r : ℝ => scaleMap M.α B r / SmxM7.meanRatio M r)
      atTop (𝓝 1)) :
    ∃ R : ℝ, 1 ≤ R ∧
      BoundedFun (factor M R) ∧ Measurable (factor M R) ∧
      Analysis.SlowlyVaryingAtTop (factor M R) ∧
      (∀ r : ℝ, 0 < factor M R r) ∧
      (∀ r : ℝ, R ≤ r → scaleMap M.α (factor M R) r = SmxM7.meanRatio M r) ∧
      Tendsto (fun r : ℝ => SmxM7.meanRatio M r / scaleMap M.α B r)
        atTop (𝓝 1) ∧
      (∀ p : ℕ, 1 ≤ p → Tendsto (fun r : ℝ =>
        (M.cutMoment p r).toReal / I116rhs M B p r) atTop (𝓝 1)) ∧
      (∀ p : ℕ, 1 ≤ p → Tendsto (fun r : ℝ => M.cutMoment p r /
        ENNReal.ofReal (I116rhs M B p r)) atTop (𝓝 1)) ∧
      (∃ hnePow : SwarmM1.MomentFinite M,
        Tendsto (SwarmM1.modelSB M hnePow) atTop
          (𝓝 (Measure.toProbabilityMeasure PercLib.CriticalLRP.Anchor.Qinf))) := by
  have hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal /
      ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1) := by
    simpa only [SourceModelData.cutMassReal] using
      (PropositionI42Source.caseTwo M hsub htop hd hH).2.2
  have hβ : 0 < (M.betaCrit : ℝ) := M.betaCrit_pos_of_firstMoment_asymptotic hP
  have hβ0 : 0 < M.betaCrit := by exact_mod_cast hβ
  have hnePow : SwarmM1.MomentFinite M :=
    SmxM7.momentFinite_of_subcritical M hβ0 hsub
  obtain ⟨R, A, hR, rfl, hAbdd, hAmeas, hAslow, hApos, hAscale,
    hrealA, _hennA⟩ := criticalDimension_caseTwo_moment_package M hsub htop hd hH
  have hscaleFactor : Tendsto (fun r : ℝ =>
      scaleMap M.α B r / scaleMap M.α (factor M R) r) atTop (𝓝 1) := by
    refine hscale.congr' ?_
    filter_upwards [eventually_ge_atTop R, eventually_gt_atTop (0 : ℝ)] with r hrR hr
    rw [scaleMap_factor_of_le hrR hr]
  have hρ := tendsto_meanRatio_div_scaleMap_of_scaleMap_div_meanRatio M B hscale
  have hrealB := regularized_real_moment_asymptotic M (factor M R) B hβ
    (Eventually.of_forall hApos) (Eventually.of_forall hB) hscaleFactor hrealA
  have hennB := regularized_ennreal_moment_asymptotic M (factor M R) B hβ hnePow
    (Eventually.of_forall hApos) (Eventually.of_forall hB) hscaleFactor hrealA
  have hconv : Tendsto (SwarmM1.modelSB M hnePow) atTop
      (𝓝 (Measure.toProbabilityMeasure PercLib.CriticalLRP.Anchor.Qinf)) :=
    regularized_model_tendsto_Qinf M B hB hβ hnePow hrealB
  exact ⟨R, hR, hAbdd, hAmeas, hAslow, hApos, hAscale, hρ,
    hrealB, hennB, hnePow, hconv⟩

end PercLib.CriticalLRP.TheoremI115

#print axioms
  PercLib.CriticalLRP.TheoremI115.tendsto_scaleMap_div_meanRatio_of_scaleMap_div
#print axioms
  PercLib.CriticalLRP.TheoremI115.tendsto_meanRatio_div_scaleMap_of_scaleMap_div_meanRatio
#print axioms
  PercLib.CriticalLRP.TheoremI115.regularized_real_moment_asymptotic
#print axioms
  PercLib.CriticalLRP.TheoremI115.regularized_ennreal_moment_asymptotic
#print axioms
  PercLib.CriticalLRP.TheoremI115.regularized_model_tendsto_Qinf
#print axioms
  PercLib.CriticalLRP.TheoremI115.criticalDimension_caseTwo_regularized_moment_package
