/-
Hutchcroft Lemma I.4.9 at an arbitrary normalized SourceModelData.
-/
module
public import PercLib.CriticalLRP.Analysis.Cutoff.I49.ErrorBound

/-!
# Hutchcroft Lemma I.4.9 at every normalized source model.
-/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.style.longLine false

@[expose] public section
noncomputable section

open Filter Set MeasureTheory Topology
open scoped ENNReal NNReal Topology

namespace PercLib.CriticalLRP.PowerLawI42

open _root_.PercLib.CriticalLRP.Orchestration
open PercLib.CriticalLRP.I49AllSubcritical

/-- **Lemma I.4.9 at every normalized source model with `3α < d`.** The only
retained phase-transition hypotheses are the named subcritical finite mean and
uncut critical-mean divergence. -/
theorem sourceModel_lemma_I_4_9 (M : SourceModelData)
    (h3α : 3 * M.α < (M.d : ℝ)) (hsub : M.SubcriticalFiniteMean)
    (htop : M.uncutMean M.betaCrit = ⊤) :
    ∃ R : ℝ, 1 ≤ R ∧
      (∀ r : ℝ, R ≤ r → M.cutMassAt r 0 ≠ ⊤ ∧
        M.cutMassReal r ≤ 2 * M.α / (M.betaCrit : ℝ) * r ^ M.α) ∧
      (∀ r : ℝ, R ≤ r → PivotFlux.cutE1 M r ≤
        16 * M.α ^ 3 / (M.betaCrit : ℝ) ^ 3 * r ^ (3 * M.α - (M.d : ℝ))) ∧
      Analysis.IsLogErrorFunction (I420Case3.cutError M) ∧
      Tendsto (fun r : ℝ => M.cutMassReal r / (M.α / (M.betaCrit : ℝ) * r ^ M.α))
        atTop (𝓝 1) := by
  have hβR : 0 < (M.betaCrit : ℝ) := betaCrit_pos_of_uncutMean_eq_top M htop
  have hβ : 0 < M.betaCrit := by exact_mod_cast hβR
  have hγ : 0 < (M.d : ℝ) - 3 * M.α := by linarith
  obtain ⟨C, R₁, hC, hR₁, herr⟩ := exists_uniform_cutErrorAt_bound M hβR hsub
  have hac : ∀ β R, (M.betaCrit : ℝ) / 2 ≤ β → β < (M.betaCrit : ℝ) → 1 ≤ R →
      AbsolutelyContinuousOnInterval
        (fun s => (M.cutMassAtBeta β.toNNReal s 0).toReal) 1 R := by
    intro β R hβlo hβhi hR
    have hβlt : β.toNNReal < M.betaCrit := by
      simpa only [Real.toNNReal_coe] using
        (Real.toNNReal_lt_toNNReal_iff hβR).2 hβhi
    exact (ac_ae_cutMassRealAt_ode_one_of_subcritical M hβ hsub hβlt).1 R hR
  have hae : ∀ β, (M.betaCrit : ℝ) / 2 ≤ β → β < (M.betaCrit : ℝ) →
      ∀ᵐ r ∂(volume.restrict (Set.Ici 1)),
        HasDerivAt (fun s => (M.cutMassAtBeta β.toNNReal s 0).toReal)
          ((1 - PivotFlux.cutErrorAt M β.toNNReal r) * β * r ^ (-M.α - 1) *
            (M.cutMassAtBeta β.toNNReal r 0).toReal ^ 2) r := by
    intro β hβlo hβhi
    have hβpos : 0 < β := by linarith
    have hβlt : β.toNNReal < M.betaCrit := by
      simpa only [Real.toNNReal_coe] using
        (Real.toNNReal_lt_toNNReal_iff hβR).2 hβhi
    have h := (ac_ae_cutMassRealAt_ode_one_of_subcritical M hβ hsub hβlt).2
    simpa only [cutMassRealAt, Real.coe_toNNReal _ hβpos.le] using h
  have hemeas : ∀ β, (M.betaCrit : ℝ) / 2 ≤ β → β < (M.betaCrit : ℝ) →
      Measurable (fun r => PivotFlux.cutErrorAt M β.toNNReal r) := by
    intro β _hβlo _hβhi
    exact measurable_cutErrorAt M β.toNNReal
  obtain ⟨R₂, hR₂1, hFtwo⟩ := cutMassAtBeta_factor_two_of_subcritical_ae
    M hC hR₁ hβ hsub hγ (fun β r => PivotFlux.cutErrorAt M β.toNNReal r)
    hac hae hemeas herr
  have h2R₂ : M.cutMomentAt M.betaCrit 2 R₂ ≠ ⊤ := by
    have hfin : M.cutMassAtBeta M.betaCrit R₂ 0 ≠ ⊤ := by
      rw [SourceModelData.cutMassAtBeta_betaCrit]
      exact (hFtwo R₂ le_rfl).1
    have h1 : M.cutMomentAt M.betaCrit 1 R₂ ≠ ⊤ := by
      rw [← cutMassAtBeta_eq_cutMomentAt]
      exact hfin
    exact M.cutMomentAt_ne_top_of_one M.betaCrit R₂ h1 2
  have h2global : ∀ r : ℝ, 0 < r → M.cutMomentAt M.betaCrit 2 r ≠ ⊤ := by
    intro r hr
    rcases le_total r R₂ with hle | hge
    · exact cutMomentAt_ne_top_of_le M M.betaCrit hle 2 h2R₂
    · have hfin : M.cutMassAtBeta M.betaCrit r 0 ≠ ⊤ := by
        rw [SourceModelData.cutMassAtBeta_betaCrit]
        exact (hFtwo r hge).1
      have h1 : M.cutMomentAt M.betaCrit 1 r ≠ ⊤ := by
        rw [← cutMassAtBeta_eq_cutMomentAt]
        exact hfin
      exact M.cutMomentAt_ne_top_of_one M.betaCrit r h1 2
  have hcritical := ac_ae_cutMassRealAt_ode_of_moments M M.betaCrit zero_lt_one h2global
  have hac1 : ∀ R : ℝ, 1 ≤ R → AbsolutelyContinuousOnInterval M.cutMassReal 1 R := by
    change ∀ R : ℝ, 1 ≤ R → AbsolutelyContinuousOnInterval (cutMassRealAt M M.betaCrit) 1 R
    exact hcritical.1
  have hae1 : ∀ᵐ t ∂(volume.restrict (Set.Ici 1)),
      HasDerivAt M.cutMassReal ((M.betaCrit : ℝ) * (1 - I420Case3.cutError M t) *
        t ^ (-M.α - 1) * M.cutMassReal t ^ 2) t := by
    change ∀ᵐ t ∂(volume.restrict (Set.Ici 1)),
      HasDerivAt (cutMassRealAt M M.betaCrit) ((M.betaCrit : ℝ) *
        (1 - PivotFlux.cutErrorAt M M.betaCrit t) * t ^ (-M.α - 1) *
          (M.cutMassAtBeta M.betaCrit t 0).toReal ^ 2) t
    filter_upwards [hcritical.2] with t ht
    convert ht using 1
    ring
  have hball0 : ∀ᶠ r : ℝ in atTop,
      (1 / 2 : ℝ) * r ^ (M.d : ℝ) ≤ ((M.ball r).ncard : ℝ) := by
    simpa only [Real.rpow_natCast] using M.eventually_half_card_le
  obtain ⟨Rb, hRb⟩ := eventually_atTop.1 hball0
  have hE0t : Tendsto (PivotFlux.cutE0 M) atTop (𝓝 0) := PivotFlux.tendsto_cutE0 M
  obtain ⟨Ne, hNe⟩ := (Metric.tendsto_atTop.1 hE0t) (1 / 8) (by norm_num)
  let r₀ := max 1 (max R₂ (max Rb Ne))
  have hr₀1 : 1 ≤ r₀ := le_max_left _ _
  have hr₀ : 0 < r₀ := zero_lt_one.trans_le hr₀1
  have hR₂r₀ : R₂ ≤ r₀ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hRbr₀ : Rb ≤ r₀ :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have hNer₀ : Ne ≤ r₀ :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  have hfin : ∀ t : ℝ, r₀ ≤ t → M.cutMoment 1 t ≠ ⊤ := by
    intro t ht
    rw [← M.cutMassAt_zero_eq_cutMoment]
    exact (hFtwo t (hR₂r₀.trans ht)).1
  have hFpos : ∀ t : ℝ, r₀ ≤ t → 0 < M.cutMassReal t := by
    intro t ht
    have hne : M.cutMassAt t 0 ≠ ⊤ := by
      rw [M.cutMassAt_zero_eq_cutMoment]
      exact hfin t ht
    have hone : (1 : ℝ) ≤ M.cutMassReal t := by
      have h := ENNReal.toReal_mono hne (E1Sign.one_le_cutMassAt M t)
      simpa only [ENNReal.toReal_one, SourceModelData.cutMassReal] using h
    linarith
  have hinf : Tendsto M.cutMassReal atTop atTop := by
    apply I42C.tendsto_cutMassAt_toReal_atTop M
      (I42C.tendsto_cutMassAt_atTop_nhds_top M htop)
    filter_upwards [eventually_ge_atTop r₀] with t ht
    rw [M.cutMassAt_zero_eq_cutMoment]
    exact hfin t ht
  have hac : ∀ R : ℝ, r₀ ≤ R → AbsolutelyContinuousOnInterval M.cutMassReal r₀ R := by
    intro R hR
    exact (hac1 R (hr₀1.trans hR)).mono (by
      intro x hx
      rw [Set.uIcc_of_le hR] at hx
      rw [Set.uIcc_of_le (hr₀1.trans hR)]
      exact Set.Icc_subset_Icc hr₀1 le_rfl hx)
  have hae : ∀ᵐ t ∂(volume.restrict (Set.Ici r₀)),
      HasDerivAt M.cutMassReal
        ((1 - (1 - (1 - PivotFlux.cutE0 M t) * (1 - PivotFlux.cutE1 M t))) *
          (M.betaCrit : ℝ) * t ^ (-M.α - 1) * M.cutMassReal t ^ 2) t := by
    have hbase : ∀ᵐ t ∂(volume.restrict (Set.Ici r₀)),
        HasDerivAt M.cutMassReal ((M.betaCrit : ℝ) * (1 - I420Case3.cutError M t) *
          t ^ (-M.α - 1) * M.cutMassReal t ^ 2) t :=
      ae_restrict_of_ae_restrict_of_subset (Set.Ici_subset_Ici.mpr hr₀1) hae1
    filter_upwards [hbase] with t ht
    convert ht using 1
    simp only [I420Case3.cutError]
    ring
  have hE0b : ∀ t : ℝ, r₀ ≤ t → |PivotFlux.cutE0 M t| ≤ 1 / 8 := by
    intro t ht
    have h := hNe t (hNer₀.trans ht)
    rw [Real.dist_eq, sub_zero] at h
    exact h.le
  have hE : ∀ t : ℝ, r₀ ≤ t → 0 ≤ PivotFlux.cutE1 M t ∧
      PivotFlux.cutE1 M t ≤ 3 * M.cutMassReal t ^ 3 / ((M.ball t).ncard : ℝ) := by
    intro t ht
    have hr : 0 < t := hr₀.trans_le ht
    have hne : M.cutMassAt t 0 ≠ ⊤ := by
      rw [M.cutMassAt_zero_eq_cutMoment]
      exact hfin t ht
    simpa only [SourceModelData.cutMassReal] using
      E1Sign.cutE1_nonneg_and_le_three_of_finite M hr hne
  obtain ⟨R, hR, herror, hasym⟩ :=
    VolumeMoments.FirstMoment.lemma_I_4_9_error_constant_of_apriori_ae
      (F := M.cutMassReal) (E0 := PivotFlux.cutE0 M) (E1 := PivotFlux.cutE1 M)
      (b := fun r => ((M.ball r).ncard : ℝ)) (d := (M.d : ℝ)) M.hα hβR
      hγ hr₀ (fun r hr => hRb r (hRbr₀.trans hr)) hFpos
      (fun r hr => (hFtwo r (hR₂r₀.trans hr)).2)
      (fun r hr => (hE r hr).2) (fun r hr => (hE r hr).1)
      hac hinf hae hE0t hE0b (I420Case3.measurable_cutE0 M)
      (CutoffDefect.measurable_cutE1 M)
  have hR1 : 1 ≤ R := hr₀1.trans hR
  have hE1log : Analysis.IsLogErrorFunction (PivotFlux.cutE1 M) := by
    apply VolumeMoments.FirstMoment.lemma_I_4_9_logIntegrable M.hα hβR
      (by simpa only [] using h3α) (hr₀.trans_le hR)
      (CutoffDefect.measurable_cutE1 M)
    intro r hr
    exact ⟨(hE r (hR.trans hr)).1, herror r hr⟩
  have hE0log : Analysis.IsLogErrorFunction (PivotFlux.cutE0 M) :=
    ⟨CaseOne.logIntegrable_cutE0 M, hE0t⟩
  have hbarlog : Analysis.IsLogErrorFunction (I420Case3.cutError M) := by
    have hcomp := isLogErrorFunction_one_sub_mul_of_eventually hE0log hE1log
      (B := 1 / 8) (r₀ := r₀) hE0b
    exact Analysis.isLogErrorFunction_congr hcomp
      (by filter_upwards with r; rfl) (E1Sign.measurable_cutError M)
  refine ⟨R, hR1, ?_, herror, hbarlog, ?_⟩
  · intro r hr
    exact hFtwo r (hR₂r₀.trans (hR.trans hr))
  · simpa only [SourceModelData.cutMassReal] using hasym

end PercLib.CriticalLRP.PowerLawI42

#print axioms PercLib.CriticalLRP.PowerLawI42.sourceModel_lemma_I_4_9
