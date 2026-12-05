module

public import PercLib.CriticalLRP.Analysis.Cutoff.I42.Cases12
public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I420.CaseThree.Basic

/-!
# Arbitrary-source Case 3 of Proposition I.4.2 and its all-moment consumers

The first-moment proof uses the same finite-window a.e. ODE as `I42.Cases12`.
The new Case-3 input is the actual finite open triangle together with its
vanishing real-valued tail.  Finiteness of the triangle converts that real tail
limit to an `ENNReal` limit, and the signed truncated-law triangle estimate then
proves `cutE1 → 0`.  The remaining steps are the standard `cutE0` limit, the
composite defect limit, and `CornerSafe.first_moment_asymptotic_ae`.

The higher-moment wrappers do not accept `hP`: it is proved by the preceding
paragraph.  The uncut critical volume tail remains an independent input, or is
obtained from the explicitly named near-critical `SusceptibilityBound` through
the proved finite two-intensity comparison at the actual infinite-volume law.
No subcritical finite mean or susceptibility bound is inferred from HD(3).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Topology BigOperators

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace PercLib.CriticalLRP.PropositionI42Source

open Orchestration
open I49AllSubcritical

/-- Finite triangle values turn the real-valued open-triangle tail limit into
the `ENNReal` limit used by the cutoff-defect estimate. -/
theorem tendsto_nablaTail_of_toReal (M : SourceModelData)
    (hTri : TriTail.openTriangleSelf M.kernel M.kernel_nonneg M.betaCrit 0 < ⊤)
    (hTail : Tendsto (fun r : ℝ => (M.nablaTail r).toReal) atTop (𝓝 0)) :
    Tendsto M.nablaTail atTop (𝓝 0) := by
  apply (ENNReal.tendsto_toReal_iff
    (fun r => M.nablaTail_ne_top r hTri) (x := (0 : ℝ≥0∞)) (by simp)).mp
  simpa using hTail

/-- A near-critical mean-field susceptibility bound proves finiteness at every
strictly subcritical intensity.  This is a direct consequence of the bound,
not an additional sharpness or zero-percolation assumption. -/
theorem subcriticalFiniteMean_of_susceptibilityBound (M : SourceModelData)
    {K : ℝ} (hSus : M.SusceptibilityBound K) : M.SubcriticalFiniteMean := by
  intro β hβ
  change M.lawSusceptibility β ≠ ⊤
  exact M.lawSusceptibility_ne_top_of_bound hβ hSus

/-- **Case 3 of Proposition I.4.2 at an arbitrary normalized source model.**

The hypotheses are the source criticality package (`hsub`, `htop`) and the
actual triangle-and-tail package.  The normalized first-moment limit is a
conclusion, not a hypothesis. -/
theorem caseThree (M : SourceModelData) (hsub : M.SubcriticalFiniteMean)
    (htop : M.uncutMean M.betaCrit = ⊤)
    (hTri : TriTail.openTriangleSelf M.kernel M.kernel_nonneg M.betaCrit 0 < ⊤)
    (hTail : Tendsto (fun r : ℝ => (M.nablaTail r).toReal) atTop (𝓝 0)) :
    Tendsto (PivotFlux.cutE1 M) atTop (𝓝 0) ∧
      Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal /
        ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1) := by
  have hβR : 0 < (M.betaCrit : ℝ) :=
    PowerLawI42.betaCrit_pos_of_uncutMean_eq_top M htop
  have hβ : 0 < M.betaCrit := by exact_mod_cast hβR
  have h1fin : ∀ᶠ r : ℝ in atTop, M.cutMoment 1 r ≠ ⊤ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact M.cutMoment_ne_top_of_subcritical_first hβ hsub (by norm_num) hr
  have hTailENN : Tendsto M.nablaTail atTop (𝓝 0) :=
    tendsto_nablaTail_of_toReal M hTri hTail
  have hE1cut : Tendsto (CutoffDefect.cutE1 M) atTop (𝓝 0) :=
    CutoffDefect.cutE1_tendsto_zero_of_nablaTail M
      (M.nablaTail_ne_top 0 hTri) h1fin hTailENN
  have hE1 : Tendsto (PivotFlux.cutE1 M) atTop (𝓝 0) := hE1cut
  have hbar0 : Tendsto (I420Case3.cutError M) atTop (𝓝 0) :=
    CornerSafe.tendsto_one_sub_mul (PivotFlux.tendsto_cutE0 M) hE1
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
  have hinf : Tendsto M.cutMassReal atTop atTop :=
    Orchestration.tendsto_cutMassAt_toReal_atTop_of_subcritical M hβ hsub htop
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
  have hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal /
      ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1) :=
    CornerSafe.first_moment_asymptotic_ae
      (f := M.cutMassReal) (h := I420Case3.cutError M)
      (A := (M.betaCrit : ℝ)) (α := M.α) (C := 1)
      hβR M.hα hr₀pos hac hpos hinf hae
      (E1Sign.measurable_cutError M) hC hbar0
  exact ⟨hE1, hP⟩

/-- The large-distance HD(3) premise supplies precisely the triangle-and-tail
input of `caseThree`; the criticality package remains separate. -/
theorem caseThree_of_case3HDLarge (M : SourceModelData)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    (hHD3 : M.Case3HDLarge) :
    Tendsto (PivotFlux.cutE1 M) atTop (𝓝 0) ∧
      Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal /
        ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1) :=
  caseThree M hsub htop (M.openTriangleSelf_lt_top_of_case3HDLarge hHD3)
    (M.isLogErrorFunction_nablaTail_of_case3HDLarge hHD3).2

/-- Sound phase-disjunction completion of the main first-moment assertion of
Proposition I.4.2.  In the third branch the finite triangle and its vanishing
tail are kept as the actual analytic inputs used by the library. -/
theorem normalized_of_phase_disjunction (M : SourceModelData)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    (hphase : 3 * M.α < (M.d : ℝ) ∨
      ((M.d : ℝ) = 3 * M.α ∧ Hydro M) ∨
      (TriTail.openTriangleSelf M.kernel M.kernel_nonneg M.betaCrit 0 < ⊤ ∧
        Tendsto (fun r : ℝ => (M.nablaTail r).toReal) atTop (𝓝 0))) :
    Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal /
      ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1) := by
  rcases hphase with hcase1 | hcase2 | hcase3
  · exact (caseOne M hcase1 hsub htop).2.1
  · exact (caseTwo M hsub htop hcase2.1 hcase2.2).2.2
  · exact (caseThree M hsub htop hcase3.1 hcase3.2).2

end PercLib.CriticalLRP.PropositionI42Source

namespace PercLib.CriticalLRP.HigherMomentRusso

open Orchestration
open PercLib.CriticalLRP.VolumeMoments.HigherMoments

/-- All-order Case 3 with the normalized first moment derived from the actual
triangle-and-tail input and the arbitrary-source ODE. -/
theorem case3_moment_asymptotic_all_of_triangleTail (M : SourceModelData)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    (hTri : TriTail.openTriangleSelf M.kernel M.kernel_nonneg M.betaCrit 0 < ⊤)
    (hTail : Tendsto (fun r : ℝ => (M.nablaTail r).toReal) atTop (𝓝 0))
    {C : ℝ} (hC : 0 ≤ C) (hVolTail : M.CriticalVolumeTail C) :
    ∀ p : ℕ, 1 ≤ p →
      Tendsto (fun r => I420Case3.momOf (fun r => M.cutProb r) (0 : M.V) p r /
        mixedMoment p (fun m r =>
          I420Case3.momOf (fun r => M.cutProb r) (0 : M.V) m r) r)
        atTop (𝓝 1) ∧
      Analysis.RegularlyVaryingAtTop
        (fun r => I420Case3.momOf (fun r => M.cutProb r) (0 : M.V) p r)
        ((2 * (p : ℝ) - 1) * M.α) := by
  have hP := (PropositionI42Source.caseThree M hsub htop hTri hTail).2
  exact case3_moment_asymptotic_all_of_russo M hP hTri hTail hC hVolTail

/-- All-order Case 3 from large-distance HD(3), criticality, and the actual
uncut critical volume tail.  No normalized first-moment premise remains. -/
theorem case3_moment_asymptotic_all_of_case3HDLarge_of_subcritical
    (M : SourceModelData) (hHD3 : M.Case3HDLarge)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    {C : ℝ} (hC : 0 ≤ C) (hVolTail : M.CriticalVolumeTail C) :
    ∀ p : ℕ, 1 ≤ p →
      Tendsto (fun r => I420Case3.momOf (fun r => M.cutProb r) (0 : M.V) p r /
        mixedMoment p (fun m r =>
          I420Case3.momOf (fun r => M.cutProb r) (0 : M.V) m r) r)
        atTop (𝓝 1) ∧
      Analysis.RegularlyVaryingAtTop
        (fun r => I420Case3.momOf (fun r => M.cutProb r) (0 : M.V) p r)
        ((2 * (p : ℝ) - 1) * M.α) := by
  have hP := (PropositionI42Source.caseThree_of_case3HDLarge M hsub htop hHD3).2
  exact case3_moment_asymptotic_all_of_case3HDLarge M hHD3 hP hC hVolTail

/-- Arbitrary-source susceptibility-bound form.  The named near-critical
mean-field bound supplies both subcritical finiteness and, through the proved
finite-source two-intensity comparison, the uncut critical volume tail. -/
theorem case3_moment_asymptotic_all_of_triangleTail_of_susceptibilityBound
    (M : SourceModelData) (htop : M.uncutMean M.betaCrit = ⊤)
    (hTri : TriTail.openTriangleSelf M.kernel M.kernel_nonneg M.betaCrit 0 < ⊤)
    (hTail : Tendsto (fun r : ℝ => (M.nablaTail r).toReal) atTop (𝓝 0))
    {K : ℝ} (hK : 0 ≤ K) (hSus : M.SusceptibilityBound K) :
    ∀ p : ℕ, 1 ≤ p →
      Tendsto (fun r => I420Case3.momOf (fun r => M.cutProb r) (0 : M.V) p r /
        mixedMoment p (fun m r =>
          I420Case3.momOf (fun r => M.cutProb r) (0 : M.V) m r) r)
        atTop (𝓝 1) ∧
      Analysis.RegularlyVaryingAtTop
        (fun r => I420Case3.momOf (fun r => M.cutProb r) (0 : M.V) p r)
        ((2 * (p : ℝ) - 1) * M.α) := by
  have hsub := PropositionI42Source.subcriticalFiniteMean_of_susceptibilityBound M hSus
  have hβ : 0 < (M.betaCrit : ℝ) :=
    PowerLawI42.betaCrit_pos_of_uncutMean_eq_top M htop
  obtain ⟨C, hC, hVolTail⟩ := M.exists_criticalVolumeTail_at_source hK hβ hSus
  exact case3_moment_asymptotic_all_of_triangleTail
    M hsub htop hTri hTail hC hVolTail

/-- The large-distance HD(3) specialization of the arbitrary-source
susceptibility-bound theorem. -/
theorem case3_moment_asymptotic_all_of_case3HDLarge_of_susceptibilityBound_of_source
    (M : SourceModelData) (hHD3 : M.Case3HDLarge)
    (htop : M.uncutMean M.betaCrit = ⊤)
    {K : ℝ} (hK : 0 ≤ K) (hSus : M.SusceptibilityBound K) :
    ∀ p : ℕ, 1 ≤ p →
      Tendsto (fun r => I420Case3.momOf (fun r => M.cutProb r) (0 : M.V) p r /
        mixedMoment p (fun m r =>
          I420Case3.momOf (fun r => M.cutProb r) (0 : M.V) m r) r)
        atTop (𝓝 1) ∧
      Analysis.RegularlyVaryingAtTop
        (fun r => I420Case3.momOf (fun r => M.cutProb r) (0 : M.V) p r)
        ((2 * (p : ℝ) - 1) * M.α) :=
  case3_moment_asymptotic_all_of_triangleTail_of_susceptibilityBound M htop
    (M.openTriangleSelf_lt_top_of_case3HDLarge hHD3)
    (M.isLogErrorFunction_nablaTail_of_case3HDLarge hHD3).2 hK hSus

end PercLib.CriticalLRP.HigherMomentRusso
