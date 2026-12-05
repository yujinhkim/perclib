module

public import PercLib.CriticalLRP.Analysis.Cutoff.PowerLawCase2.LogError
public import PercLib.CriticalLRP.Analysis.Cutoff.AllSubcritical.Basic
public import PercLib.CriticalLRP.Analysis.SecondMomentCase3.TriangleFromHD.Main

/-!
# The normalized first moment under HD(2) or HD(3)

The two high-dimensional alternatives yield `cutE1 → 0` through their actual
open-triangle bounds.  The arbitrary-source subcritical AC/a.e. ODE then gives
the normalized first-moment limit.  This is not a claim about the general
triangle alternative of Proposition I.4.2.
-/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.style.longLine false

@[expose] public section

noncomputable section

open Filter Set MeasureTheory Topology
open scoped ENNReal NNReal Topology

namespace PercLib.CriticalLRP.Orchestration.I512

open PercLib.CriticalLRP Orchestration CriticalLRPConv I49AllSubcritical

/-- At an arbitrary normalized source model, the two high-dimensional HD
alternatives used by Lemma I.5.12 supply the normalized first-moment limit.
Only the named subcritical finite-mean condition and uncut critical-mean
divergence remain; no normalized asymptotic is assumed. -/
theorem tendsto_cutMassReal_ratio_of_HD23 (M : SourceModelData)
    (hreg : M.Case2HD ∨ M.Case3HD)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤) :
    Tendsto (fun r : ℝ => M.cutMassReal r /
      (M.α / (M.betaCrit : ℝ) * r ^ M.α)) atTop (𝓝 1) := by
  have hβR : 0 < (M.betaCrit : ℝ) := PowerLawI42.betaCrit_pos_of_uncutMean_eq_top M htop
  have hβ : 0 < M.betaCrit := by exact_mod_cast hβR
  have hfin : ∀ r : ℝ, 0 < r → M.cutMassAt r 0 ≠ ⊤ := by
    intro r hr
    rw [M.cutMassAt_zero_eq_cutMoment]
    exact M.cutMoment_ne_top_of_subcritical_first hβ hsub (by norm_num) hr
  have h1fin : ∀ᶠ r : ℝ in atTop, M.cutMoment 1 r ≠ ⊤ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    rw [← M.cutMassAt_zero_eq_cutMoment]
    exact hfin r hr
  have hE1 : Analysis.IsLogErrorFunction (PivotFlux.cutE1 M) := by
    rcases hreg with hcase | hcase
    · exact PowerLawI42.Orchestration.SourceModelData.isLogErrorFunction_cutE1_of_case2HD
        M hcase h1fin
    · obtain ⟨C, hC, hF⟩ := M.logRadialBound_openTriangle_of_case3 hcase
      exact CutoffDefect.isLogErrorFunction_cutE1_unconditional M
        (M.openTriangleSelf_lt_top_of_case3 hcase) h1fin hC (by norm_num) hF
  have hbar0 : Tendsto (I420Case3.cutError M) atTop (𝓝 0) :=
    CornerSafe.tendsto_one_sub_mul (PivotFlux.tendsto_cutE0 M) hE1.2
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

#print axioms tendsto_cutMassReal_ratio_of_HD23

end PercLib.CriticalLRP.Orchestration.I512
