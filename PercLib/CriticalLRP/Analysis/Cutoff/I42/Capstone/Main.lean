module

public import PercLib.CriticalLRP.Analysis.Cutoff.I42.CaseThree.Basic
public import PercLib.CriticalLRP.Analysis.Polygon.TailLog

/-!
# Proposition I.4.2 at the arbitrary normalized source

The triangle branch uses the source's own tail-log hypothesis.  The two-scale
bound on `cutE1` and power rescaling avoid any stronger pointwise radial bound.
-/

@[expose] public section

noncomputable section

open Filter Set MeasureTheory Topology
open scoped ENNReal NNReal Topology

set_option autoImplicit false
set_option linter.style.longLine false

namespace PercLib.CriticalLRP.PropositionI42Source

open Orchestration
open I49AllSubcritical

/-- Under the triangle condition, logarithmic integrability of the real open-
triangle tail gives the full log-error property of the cutoff defect. -/
theorem isLogErrorFunction_cutE1_of_nablaTail (M : SourceModelData)
    (hTri : TriTail.openTriangleSelf M.kernel M.kernel_nonneg M.betaCrit 0 < ⊤)
    (h1 : ∀ᶠ r : ℝ in atTop, M.cutMoment 1 r ≠ ⊤)
    (hTail : Analysis.IsLogErrorFunction (fun r : ℝ => (M.nablaTail r).toReal)) :
    Analysis.IsLogErrorFunction (PivotFlux.cutE1 M) := by
  have htailENN : Tendsto M.nablaTail atTop (𝓝 0) :=
    tendsto_nablaTail_of_toReal M hTri hTail.2
  refine ⟨?_, CutoffDefect.cutE1_tendsto_zero_of_nablaTail M
    (M.nablaTail_ne_top 0 hTri) h1 htailENN⟩
  have hsqrt : Analysis.IsLogErrorFunction
      (fun r : ℝ => (M.nablaTail (Real.sqrt r)).toReal) := by
    simpa only [Real.sqrt_eq_rpow] using
      Analysis.isLogErrorFunction_toReal_comp_rpow hTail
        (c := (1 / 2 : ℝ)) (by norm_num)
  have hpow : Analysis.IsLogErrorFunction (fun r : ℝ =>
      (M.nablaTail 0).toReal * r ^ (-(M.d : ℝ) / 2)) := by
    have hd : (0 : ℝ) < (M.d : ℝ) := by exact_mod_cast M.hd
    simpa only [neg_div] using
      (Analysis.isLogErrorFunction_const_rpow_neg
        (a := (M.d : ℝ) / 2) (r₀ := 1) (c := (M.nablaTail 0).toReal)
        (by positivity) zero_lt_one)
  have hmaj : Analysis.IsLogErrorFunction (fun r : ℝ =>
      (2 : ℝ) ^ M.d * ((2 : ℝ) ^ M.d *
        ((M.nablaTail 0).toReal * r ^ (-(M.d : ℝ) / 2) +
          (M.nablaTail (Real.sqrt r)).toReal))) :=
    Analysis.isLogErrorFunction_const_mul
      (Analysis.isLogErrorFunction_const_mul
        (Analysis.isLogErrorFunction_add hpow hsqrt) ((2 : ℝ) ^ M.d))
      ((2 : ℝ) ^ M.d)
  refine Analysis.LogarithmicallyIntegrable.of_eventually_abs_le
    (CutoffDefect.measurable_cutE1 M) hmaj.1 ?_
  filter_upwards [CutoffDefect.cutE1_nonneg_eventually M h1,
    CutoffDefect.cutE1_le_two_scale_nablaTail M (M.nablaTail_ne_top 0 hTri) h1,
    eventually_gt_atTop (0 : ℝ)] with r hnonneg hle hr
  change |CutoffDefect.cutE1 M r| ≤ _
  rw [abs_of_nonneg hnonneg, abs_of_nonneg (by positivity)]
  exact hle

/-- Case 3 with the source's additional tail-log hypothesis: the normalized
first-moment error is itself a logarithmically integrable error function. -/
theorem isLogErrorFunction_p2H_of_triangle_logTail (M : SourceModelData)
    (hsub : M.SubcriticalFiniteMean)
    (htop : M.uncutMean M.betaCrit = ⊤)
    (hTri : TriTail.openTriangleSelf M.kernel M.kernel_nonneg M.betaCrit 0 < ⊤)
    (hTail : Analysis.IsLogErrorFunction (fun r : ℝ => (M.nablaTail r).toReal)) :
    Analysis.IsLogErrorFunction M.p2H := by
  have hβR : 0 < (M.betaCrit : ℝ) :=
    PowerLawI42.betaCrit_pos_of_uncutMean_eq_top M htop
  have hβ : 0 < M.betaCrit := by exact_mod_cast hβR
  have h1fin : ∀ᶠ r : ℝ in atTop, M.cutMoment 1 r ≠ ⊤ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact M.cutMoment_ne_top_of_subcritical_first hβ hsub (by norm_num) hr
  have hE1 : Analysis.IsLogErrorFunction (PivotFlux.cutE1 M) :=
    isLogErrorFunction_cutE1_of_nablaTail M hTri h1fin hTail
  have hE0 : Analysis.IsLogErrorFunction (PivotFlux.cutE0 M) :=
    M.isLogErrorFunction_cutE0
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hE0.2) 1 zero_lt_one
  have hE0bound : ∀ r : ℝ, N ≤ r → |PivotFlux.cutE0 M r| ≤ 1 := by
    intro r hr
    have h := hN r hr
    rw [Real.dist_eq, sub_zero] at h
    exact h.le
  have hbarlog : Analysis.IsLogErrorFunction (I420Case3.cutError M) := by
    have h := SourceModelData.isLogErrorFunction_one_sub_mul_of_eventually hE0 hE1
      (B := 1) (r₀ := N) hE0bound
    refine Analysis.isLogErrorFunction_congr h ?_
      (E1Sign.measurable_cutError M)
    filter_upwards with r
    simp [I420Case3.cutError]
  have hP : Tendsto (fun r : ℝ => M.cutMassReal r /
      (M.α / (M.betaCrit : ℝ) * r ^ M.α)) atTop (𝓝 1) :=
    (caseThree M hsub htop hTri hTail.2).2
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
  obtain ⟨N', hN'⟩ := (Metric.tendsto_atTop.1 hbarlog.2) 1 zero_lt_one
  let r₀ := max 1 N'
  have hr₀1 : 1 ≤ r₀ := le_max_left _ _
  have hr₀pos : 0 < r₀ := zero_lt_one.trans_le hr₀1
  have hC : ∀ t : ℝ, r₀ ≤ t → |I420Case3.cutError M t| ≤ 1 := by
    intro t ht
    have htN : N' ≤ t := (le_max_right 1 N').trans ht
    have h := hN' t htN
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
  · have hsub' : Tendsto (fun r : ℝ => M.cutMassReal r /
        (M.α / (M.betaCrit : ℝ) * r ^ M.α) - 1) atTop (𝓝 0) := by
      simpa using hP.sub_const 1
    refine hsub'.congr' ?_
    filter_upwards [hshape, eventually_gt_atTop (0 : ℝ)] with r hr hrpos
    rw [hr]
    have hβne : (M.betaCrit : ℝ) ≠ 0 := ne_of_gt hβR
    have hαne : M.α ≠ 0 := ne_of_gt M.hα
    have hpow : r ^ (-M.α) = (r ^ M.α)⁻¹ := Real.rpow_neg hrpos.le M.α
    have hden : (M.α / (M.betaCrit : ℝ)) * r ^ M.α ≠ 0 :=
      mul_ne_zero (div_ne_zero hαne hβne) (Real.rpow_pos_of_pos hrpos M.α).ne'
    rw [hpow]
    field_simp

/-- Proposition I.4.2 at an arbitrary normalized source.  The main assertion
uses the three source alternatives.  The second implication uses precisely
its stronger `d > 3α` or triangle-plus-tail-log alternative; no logarithmic
clause is asserted for the marginal hydrodynamic alternative. -/
theorem propositionI42_of_phase_disjunction (M : SourceModelData)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    (hphase : 3 * M.α < (M.d : ℝ) ∨
      ((M.d : ℝ) = 3 * M.α ∧ Hydro M) ∨
      (TriTail.openTriangleSelf M.kernel M.kernel_nonneg M.betaCrit 0 < ⊤ ∧
        Tendsto (fun r : ℝ => (M.nablaTail r).toReal) atTop (𝓝 0))) :
    Tendsto (fun r : ℝ => M.cutMassReal r /
      (M.α / (M.betaCrit : ℝ) * r ^ M.α)) atTop (𝓝 1) ∧
    ((3 * M.α < (M.d : ℝ) ∨
      (TriTail.openTriangleSelf M.kernel M.kernel_nonneg M.betaCrit 0 < ⊤ ∧
        Analysis.IsLogErrorFunction (fun r : ℝ => (M.nablaTail r).toReal))) →
      Analysis.IsLogErrorFunction M.p2H) := by
  refine ⟨normalized_of_phase_disjunction M hsub htop hphase, ?_⟩
  intro hlogPhase
  rcases hlogPhase with hcase1 | hcase3
  · exact (caseOne M hcase1 hsub htop).2.2
  · exact isLogErrorFunction_p2H_of_triangle_logTail M hsub htop hcase3.1 hcase3.2

end PercLib.CriticalLRP.PropositionI42Source

set_option linter.hashCommand false
#print axioms PercLib.CriticalLRP.PropositionI42Source.isLogErrorFunction_cutE1_of_nablaTail
#print axioms PercLib.CriticalLRP.PropositionI42Source.isLogErrorFunction_p2H_of_triangle_logTail
#print axioms PercLib.CriticalLRP.PropositionI42Source.propositionI42_of_phase_disjunction
