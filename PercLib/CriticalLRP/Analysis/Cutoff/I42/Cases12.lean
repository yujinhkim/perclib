/-
Arbitrary-source Case 1 and Case 2 interfaces for Proposition I.4.2.

The normalized limits are derived from Lemma I.4.9 and Lemma I.4.10, not assumed.
Case 1 also derives the exact normalized-error log-integrability from the genuine
composite ODE error.  Case 2 deliberately has no H log-error conclusion.
-/
module

public import PercLib.CriticalLRP.Analysis.Cutoff.I49.General
public import PercLib.CriticalLRP.VolumeMoments.I410.Final
public import PercLib.CriticalLRP.Analysis.SecondMomentCase3.FirstMomentLogError

/-!
# Arbitrary-source interfaces for Proposition I.4.2, Cases 1 and 2.
-/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.style.longLine false

@[expose] public section

noncomputable section

open Filter Set MeasureTheory Topology
open scoped ENNReal NNReal Topology

namespace PercLib.CriticalLRP.PropositionI42Source

open Orchestration
open I49AllSubcritical

/-- Case 1 of Proposition I.4.2 at an arbitrary normalized source model.

The first conclusion packages the factor-two and exact-16 assertions of Lemma I.4.9.
The second is the normalized first-moment limit.  The third is the extra assertion
that the exact error `M.p2H` is logarithmically integrable and tends to zero; it is
proved from the composite ODE error supplied by `sourceModel_lemma_I_4_9`. -/
theorem caseOne (M : SourceModelData)
    (h3α : 3 * M.α < (M.d : ℝ)) (hsub : M.SubcriticalFiniteMean)
    (htop : M.uncutMean M.betaCrit = ⊤) :
    (∃ R : ℝ, 1 ≤ R ∧
      (∀ r : ℝ, R ≤ r → M.cutMassAt r 0 ≠ ⊤ ∧
        M.cutMassReal r ≤ 2 * M.α / (M.betaCrit : ℝ) * r ^ M.α) ∧
      (∀ r : ℝ, R ≤ r → PivotFlux.cutE1 M r ≤
        16 * M.α ^ 3 / (M.betaCrit : ℝ) ^ 3 * r ^ (3 * M.α - (M.d : ℝ)))) ∧
    Tendsto (fun r : ℝ => M.cutMassReal r /
      (M.α / (M.betaCrit : ℝ) * r ^ M.α)) atTop (𝓝 1) ∧
    Analysis.IsLogErrorFunction M.p2H := by
  obtain ⟨R, hR, hFtwo, hE1, hbarlog, hP⟩ :=
    PowerLawI42.sourceModel_lemma_I_4_9 M h3α hsub htop
  refine ⟨⟨R, hR, hFtwo, hE1⟩, hP, ?_⟩
  have hβR : 0 < (M.betaCrit : ℝ) := PowerLawI42.betaCrit_pos_of_uncutMean_eq_top M htop
  have hβ : 0 < M.betaCrit := by exact_mod_cast hβR
  have h2global : ∀ r : ℝ, 0 < r → M.cutMomentAt M.betaCrit 2 r ≠ ⊤ := by
    intro r hr
    rw [M.cutMomentAt_betaCrit]
    exact M.cutMoment_ne_top_of_subcritical_first hβ hsub (by norm_num) hr
  have hcritical := I49AllSubcritical.ac_ae_cutMassRealAt_ode_of_moments
    M M.betaCrit zero_lt_one h2global
  have hfin : ∀ r : ℝ, 0 < r → M.cutMassAt r 0 ≠ ⊤ := by
    intro r hr
    rw [M.cutMassAt_zero_eq_cutMoment]
    exact M.cutMoment_ne_top_of_subcritical_first hβ hsub (by norm_num) hr
  have hinf : Tendsto M.cutMassReal atTop atTop := by
    exact Orchestration.tendsto_cutMassAt_toReal_atTop_of_subcritical M hβ hsub htop
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hbarlog.2) 1 zero_lt_one
  let r₀ := max 1 N
  have hr₀1 : 1 ≤ r₀ := le_max_left _ _
  have hr₀pos : 0 < r₀ := zero_lt_one.trans_le hr₀1
  have hC : ∀ t : ℝ, r₀ ≤ t → |I420Case3.cutError M t| ≤ 1 := by
    intro t ht
    have htN : N ≤ t := (le_max_right 1 N).trans ht
    have h := hN t htN
    rw [Real.dist_eq, sub_zero] at h
    exact h.le
  have hac : ∀ R' : ℝ, r₀ ≤ R' →
      AbsolutelyContinuousOnInterval M.cutMassReal r₀ R' := by
    intro R' hR'
    change AbsolutelyContinuousOnInterval (cutMassRealAt M M.betaCrit) r₀ R'
    exact (hcritical.1 R' (hr₀1.trans hR')).mono (by
      intro x hx
      rw [Set.uIcc_of_le hR'] at hx
      rw [Set.uIcc_of_le (hr₀1.trans hR')]
      exact Set.Icc_subset_Icc hr₀1 le_rfl hx)
  have hae : ∀ᵐ t ∂(volume.restrict (Set.Ici r₀)),
      HasDerivAt M.cutMassReal ((M.betaCrit : ℝ) * (1 - I420Case3.cutError M t) *
        t ^ (-M.α - 1) * M.cutMassReal t ^ 2) t := by
    change ∀ᵐ t ∂(volume.restrict (Set.Ici r₀)),
      HasDerivAt (cutMassRealAt M M.betaCrit)
        ((M.betaCrit : ℝ) * (1 - PivotFlux.cutErrorAt M M.betaCrit t) *
          t ^ (-M.α - 1) * (M.cutMassAtBeta M.betaCrit t 0).toReal ^ 2) t
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (Set.Ici_subset_Ici.mpr hr₀1) hcritical.2] with t ht
    convert ht using 1
    ring
  have hpos : ∀ t : ℝ, r₀ ≤ t → 0 < M.cutMassReal t := by
    intro t ht
    have hr : 0 < t := hr₀pos.trans_le ht
    have hne : M.cutMassAt t 0 ≠ ⊤ := hfin t hr
    have hone : (1 : ℝ) ≤ M.cutMassReal t := by
      have h := ENNReal.toReal_mono hne (E1Sign.one_le_cutMassAt M t)
      simpa only [ENNReal.toReal_one, SourceModelData.cutMassReal] using h
    linarith
  have h1glob : ∀ r : ℝ, M.cutMoment 1 r ≠ ⊤ :=
    M.cutMoment_one_ne_top_of_asymptotic (c := M.α / (M.betaCrit : ℝ)) hP
  have hmass : Measurable M.cutMassReal := by
    change Measurable (cutMassRealAt M M.betaCrit)
    exact I49AllSubcritical.measurable_cutMassRealAt M M.betaCrit
  have hHmeas : Measurable (fun r : ℝ =>
      (M.betaCrit : ℝ) / M.α * r ^ (-M.α) * M.cutMassReal r - 1) := by
    fun_prop
  have hcore : Analysis.LogarithmicallyIntegrable (fun r : ℝ =>
      (M.betaCrit : ℝ) / M.α * r ^ (-M.α) * M.cutMassReal r - 1) :=
    CornerSafe.first_moment_error_logIntegrable_ae
      (f := M.cutMassReal) (h := I420Case3.cutError M)
      (A := (M.betaCrit : ℝ)) (α := M.α) (C := 1)
      hβR M.hα hr₀pos hac hpos hinf hae
      (E1Sign.measurable_cutError M) hC hbarlog.2 hbarlog.1 hHmeas
  have hshape : ∀ᶠ r : ℝ in atTop, M.p2H r =
      (M.betaCrit : ℝ) / M.α * r ^ (-M.α) * M.cutMassReal r - 1 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hβne : (M.betaCrit : ℝ) ≠ 0 := ne_of_gt hβR
    have hαne : M.α ≠ 0 := ne_of_gt M.hα
    have hpow : r ^ (-M.α) = (r ^ M.α)⁻¹ := Real.rpow_neg hr.le M.α
    have hmass' : M.cutMassReal r = (M.cutMoment 1 r).toReal := by
      rw [show M.cutMassReal r = (M.cutMassAt r 0).toReal from rfl,
        SourceModelData.cutMassAt_zero_eq_cutMoment]
    have hden : (M.α / (M.betaCrit : ℝ)) * r ^ M.α ≠ 0 :=
      mul_ne_zero (div_ne_zero hαne hβne) (Real.rpow_pos_of_pos hr M.α).ne'
    simp only [SourceModelData.p2H, hmass', hpow]
    field_simp
  constructor
  · refine Analysis.LogarithmicallyIntegrable.of_eventually_abs_le
      (M.measurable_p2H M.hα h1glob) hcore ?_
    filter_upwards [hshape] with r hr
    rw [hr]
  · have hsub : Tendsto (fun r : ℝ => M.cutMassReal r /
        (M.α / (M.betaCrit : ℝ) * r ^ M.α) - 1) atTop (𝓝 0) := by
      simpa using hP.sub_const 1
    refine hsub.congr' ?_
    filter_upwards [hshape, eventually_gt_atTop (0 : ℝ)] with r hr hrpos
    rw [hr]
    have hβne : (M.betaCrit : ℝ) ≠ 0 := ne_of_gt hβR
    have hαne : M.α ≠ 0 := ne_of_gt M.hα
    have hpow : r ^ (-M.α) = (r ^ M.α)⁻¹ := Real.rpow_neg hrpos.le M.α
    have hden : (M.α / (M.betaCrit : ℝ)) * r ^ M.α ≠ 0 :=
      mul_ne_zero (div_ne_zero hαne hβne) (Real.rpow_pos_of_pos hrpos M.α).ne'
    rw [hpow]
    field_simp

/-- Case 2 of Proposition I.4.2 at an arbitrary normalized source model.

The only marginal hypothesis is `Hydro M`; no `Case2HD` or HD two-point estimate is
used.  The additive I.4.10 bootstrap supplies the critical factor-two bound, and the
completed Lemma I.4.10 supplies `cutE1 → 0`.  Their composite with the standard `E₀`
limit gives the normalized first-moment limit through the arbitrary-source a.e. ODE.
No logarithmic integrability of `M.p2H` is asserted in this marginal case. -/
theorem caseTwo (M : SourceModelData) (hsub : M.SubcriticalFiniteMean)
    (htop : M.uncutMean M.betaCrit = ⊤)
    (hd : (M.d : ℝ) = 3 * M.α) (hH : Hydro M) :
    (∃ R : ℝ, 1 ≤ R ∧ ∀ r : ℝ, R ≤ r → M.cutMassAt r 0 ≠ ⊤ ∧
      M.cutMassReal r ≤ 2 * M.α / (M.betaCrit : ℝ) * r ^ M.α) ∧
    Tendsto (PivotFlux.cutE1 M) atTop (𝓝 0) ∧
    Tendsto (fun r : ℝ => M.cutMassReal r /
      (M.α / (M.betaCrit : ℝ) * r ^ M.α)) atTop (𝓝 1) := by
  have hβR : 0 < (M.betaCrit : ℝ) := PowerLawI42.betaCrit_pos_of_uncutMean_eq_top M htop
  have hβ : 0 < M.betaCrit := by exact_mod_cast hβR
  have hac : ∀ β r R, (M.betaCrit : ℝ) / 2 ≤ β → β ≤ (M.betaCrit : ℝ) →
      1 ≤ r → r ≤ R → AbsolutelyContinuousOnInterval
        (fun s => (M.cutMassAtBeta β.toNNReal s 0).toReal) r R := by
    intro β r R hβlo hβhi hr hR
    have hβle : β.toNNReal ≤ M.betaCrit := Real.toNNReal_le_iff_le_coe.2 hβhi
    have h2 : ∀ s : ℝ, 0 < s → M.cutMomentAt β.toNNReal 2 s ≠ ⊤ := by
      intro s hs
      exact M.cutMomentAt_ne_top_of_le_betaCrit_of_subcritical hβ hsub hβle 2 hs
    exact (I49AllSubcritical.ac_ae_cutMassRealAt_ode_of_moments M β.toNNReal
      (r₀ := r) (by linarith) h2).1 R hR
  have hae : ∀ β r, (M.betaCrit : ℝ) / 2 ≤ β → β ≤ (M.betaCrit : ℝ) → 0 < r →
      ∀ᵐ t ∂(volume.restrict (Set.Ici r)),
        HasDerivAt (fun s => (M.cutMassAtBeta β.toNNReal s 0).toReal)
          ((1 - PivotFlux.cutErrorAt M β.toNNReal t) * β * t ^ (-M.α - 1) *
            (M.cutMassAtBeta β.toNNReal t 0).toReal ^ 2) t := by
    intro β r hβlo hβhi hr
    have hβle : β.toNNReal ≤ M.betaCrit := Real.toNNReal_le_iff_le_coe.2 hβhi
    have h2 : ∀ s : ℝ, 0 < s → M.cutMomentAt β.toNNReal 2 s ≠ ⊤ := by
      intro s hs
      exact M.cutMomentAt_ne_top_of_le_betaCrit_of_subcritical hβ hsub hβle 2 hs
    have hODE := (I49AllSubcritical.ac_ae_cutMassRealAt_ode_of_moments M β.toNNReal
      (r₀ := r) hr h2).2
    simpa only [Real.coe_toNNReal _ (by linarith : 0 ≤ β)] using hODE
  obtain ⟨R, hR, hbound⟩ :=
    LemmaI410Assembly.critical_bound_of_add_delta_source_of_ac_ae
      M hβ hsub hd hH hac hae
  have hfin : ∀ r : ℝ, 0 < r → M.cutMassAt r 0 ≠ ⊤ := by
    intro r hr
    rw [M.cutMassAt_zero_eq_cutMoment]
    exact M.cutMoment_ne_top_of_subcritical_first hβ hsub (by norm_num) hr
  have hcriticalBound : ∀ r : ℝ, R ≤ r → M.cutMassAt r 0 ≠ ⊤ ∧
      M.cutMassReal r ≤ 2 * M.α / (M.betaCrit : ℝ) * r ^ M.α := by
    intro r hr
    refine ⟨hfin r (zero_lt_one.trans_le (hR.trans hr)), ?_⟩
    simpa only [SourceModelData.cutMassReal, M.cutMoment_one_eq_cutMassAt] using
      hbound r hr
  have hE1 : Tendsto (PivotFlux.cutE1 M) atTop (𝓝 0) :=
    LemmaI410.tendsto_cutE1_of_hydro M hsub hd hH
  refine ⟨⟨R, hR, hcriticalBound⟩, hE1, ?_⟩
  have hbar0 : Tendsto (I420Case3.cutError M) atTop (𝓝 0) :=
    CornerSafe.tendsto_one_sub_mul (PivotFlux.tendsto_cutE0 M) hE1
  have h2global : ∀ r : ℝ, 0 < r → M.cutMomentAt M.betaCrit 2 r ≠ ⊤ := by
    intro r hr
    rw [M.cutMomentAt_betaCrit]
    exact M.cutMoment_ne_top_of_subcritical_first hβ hsub (by norm_num) hr
  have hcritical := I49AllSubcritical.ac_ae_cutMassRealAt_ode_of_moments
    M M.betaCrit zero_lt_one h2global
  have hinf : Tendsto M.cutMassReal atTop atTop := by
    exact Orchestration.tendsto_cutMassAt_toReal_atTop_of_subcritical M hβ hsub htop
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hbar0) 1 zero_lt_one
  let r₀ := max 1 N
  have hr₀1 : 1 ≤ r₀ := le_max_left _ _
  have hr₀pos : 0 < r₀ := zero_lt_one.trans_le hr₀1
  have hC : ∀ t : ℝ, r₀ ≤ t → |I420Case3.cutError M t| ≤ 1 := by
    intro t ht
    have htN : N ≤ t := (le_max_right 1 N).trans ht
    have h := hN t htN
    rw [Real.dist_eq, sub_zero] at h
    exact h.le
  have hacCrit : ∀ R' : ℝ, r₀ ≤ R' →
      AbsolutelyContinuousOnInterval M.cutMassReal r₀ R' := by
    intro R' hR'
    change AbsolutelyContinuousOnInterval (cutMassRealAt M M.betaCrit) r₀ R'
    exact (hcritical.1 R' (hr₀1.trans hR')).mono (by
      intro x hx
      rw [Set.uIcc_of_le hR'] at hx
      rw [Set.uIcc_of_le (hr₀1.trans hR')]
      exact Set.Icc_subset_Icc hr₀1 le_rfl hx)
  have haeCrit : ∀ᵐ t ∂(volume.restrict (Set.Ici r₀)),
      HasDerivAt M.cutMassReal ((M.betaCrit : ℝ) * (1 - I420Case3.cutError M t) *
        t ^ (-M.α - 1) * M.cutMassReal t ^ 2) t := by
    change ∀ᵐ t ∂(volume.restrict (Set.Ici r₀)),
      HasDerivAt (cutMassRealAt M M.betaCrit)
        ((M.betaCrit : ℝ) * (1 - PivotFlux.cutErrorAt M M.betaCrit t) *
          t ^ (-M.α - 1) * (M.cutMassAtBeta M.betaCrit t 0).toReal ^ 2) t
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (Set.Ici_subset_Ici.mpr hr₀1) hcritical.2] with t ht
    convert ht using 1
    ring
  have hpos : ∀ t : ℝ, r₀ ≤ t → 0 < M.cutMassReal t := by
    intro t ht
    have hr : 0 < t := hr₀pos.trans_le ht
    have hne : M.cutMassAt t 0 ≠ ⊤ := hfin t hr
    have hone : (1 : ℝ) ≤ M.cutMassReal t := by
      have h := ENNReal.toReal_mono hne (E1Sign.one_le_cutMassAt M t)
      simpa only [ENNReal.toReal_one, SourceModelData.cutMassReal] using h
    linarith
  exact CornerSafe.first_moment_asymptotic_ae
    (f := M.cutMassReal) (h := I420Case3.cutError M)
    (A := (M.betaCrit : ℝ)) (α := M.α) (C := 1)
    hβR M.hα hr₀pos hacCrit hpos hinf haeCrit
    (E1Sign.measurable_cutError M) hC hbar0

end PercLib.CriticalLRP.PropositionI42Source

#print axioms PercLib.CriticalLRP.PropositionI42Source.caseOne
#print axioms PercLib.CriticalLRP.PropositionI42Source.caseTwo
