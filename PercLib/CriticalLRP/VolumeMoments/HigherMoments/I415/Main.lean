/-
Ultramath swarm `smx7w3hjd`, member `m1`, direction `d2` (Direction A).

Proposition I.4.15 on all three alternatives, on an arbitrary normalized
`SourceModelData`. The named criticality inputs, Proposition I.4.2's normalized
error where needed, and the cited uncut critical volume tail remain explicit.
-/
module

public import PercLib.CriticalLRP.Analysis.SecondMomentCase1.Source.Main
public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I420.CaseTwo.Basic
public import PercLib.CriticalLRP.Analysis.Cutoff.I42.CaseThree.Basic
public import PercLib.CriticalLRP.Analysis.SecondMomentCase3.RadialRegularity.TailRoute
public import PercLib.CriticalLRP.Analysis.SecondMomentCase3.CriticalVolumeTail.Main
public import PercLib.CriticalLRP.Analysis.SecondMomentCase3.CriticalVolumeTail.NearCriticalAdapters
public import PercLib.CriticalLRP.Analysis.NearCritical.CaseThreeConsumers.Basic

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Topology

namespace PercLib.CriticalLRP.PropositionI415

open PercLib.CriticalLRP Orchestration

/-- Case 3, regular variation, from the first-moment asymptotic, the finite
triangle and its vanishing tail, and the cited uncut volume tail. No pointwise
log-radial bound or radial AC/AE hypothesis remains. -/
theorem regularlyVarying_two_of_caseThree_tail (M : SourceModelData)
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal
      / ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1))
    (hTri : TriTail.openTriangleSelf M.kernel M.kernel_nonneg M.betaCrit 0 < ⊤)
    (hTail : Tendsto (fun r : ℝ => (M.nablaTail r).toReal) atTop (𝓝 0))
    {C : ℝ} (hC : 0 ≤ C) (hVolTail : M.CriticalVolumeTail C) :
    Analysis.RegularlyVaryingAtTop (fun r : ℝ => (M.cutMoment 2 r).toReal)
      (3 * M.α) := by
  have hβ : (M.betaCrit : ℝ) ≠ 0 := M.betaCrit_coe_ne_zero_of_hP hP
  have h2 : ∀ t : ℝ, (1 : ℝ) ≤ t → M.cutMoment 2 t ≠ ⊤ :=
    M.cutoffSecondMomentsFinite_of_firstMoment_asymptotic hP 1
  obtain ⟨c3, hc3, hgm⟩ := M.exists_momentGap_of_volumeTail_soon
    (r₀ := (1 : ℝ)) hC hVolTail (fun t ht => h2 t (by simpa using ht))
  exact Smwzlje3fM7.SourceModelData.regularlyVarying_two_of_source_p21_of_tail
    M M.hα one_pos hβ h2 hP hTri hTail hc3 hgm

/-- Case 3, sharp power-law asymptotic. `hlogH` is Proposition I.4.2's
normalized first-moment error output; `cutE0` is discharged unconditionally. -/
theorem secondMoment_asymptotic_caseThree_logTail (M : SourceModelData)
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal
      / ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1))
    (hlogH : Analysis.LogarithmicallyIntegrable M.p2H)
    (hTri : TriTail.openTriangleSelf M.kernel M.kernel_nonneg M.betaCrit 0 < ⊤)
    (hlogNabla : Analysis.IsLogErrorFunction
      (fun r : ℝ => (M.nablaTail r).toReal))
    {C : ℝ} (hC : 0 ≤ C) (hVolTail : M.CriticalVolumeTail C) :
    ∃ A : ℝ, 0 < A ∧ Tendsto
      (fun r : ℝ => (M.cutMoment 2 r).toReal / r ^ (3 * M.α)) atTop (𝓝 A) := by
  have hβ : (M.betaCrit : ℝ) ≠ 0 := M.betaCrit_coe_ne_zero_of_hP hP
  have h2 : ∀ t : ℝ, (1 : ℝ) ≤ t → M.cutMoment 2 t ≠ ⊤ :=
    M.cutoffSecondMomentsFinite_of_firstMoment_asymptotic hP 1
  obtain ⟨c3, hc3, hgm⟩ := M.exists_momentGap_of_volumeTail_soon
    (r₀ := (1 : ℝ)) hC hVolTail (fun t ht => h2 t (by simpa using ht))
  exact Smwzlje3fM7.SourceModelData.secondMoment_asymptotic_case3_of_source_of_logTail
    M M.hα one_pos hβ h2 hP hTri hlogNabla hlogH
    (CaseOne.logIntegrable_cutE0 M) hc3 hgm

/-- **Proposition I.4.15, regular-variation clause, all three alternatives.**
The third alternative keeps its actual open-triangle tail consequence and the
source-cited critical volume tail explicit. -/
theorem regularlyVarying_two_of_three_alternatives (M : SourceModelData)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    (hphase : 3 * M.α < (M.d : ℝ) ∨
      ((M.d : ℝ) = 3 * M.α ∧ Hydro M) ∨
      (TriTail.openTriangleSelf M.kernel M.kernel_nonneg M.betaCrit 0 < ⊤ ∧
        Tendsto (fun r : ℝ => (M.nablaTail r).toReal) atTop (𝓝 0) ∧
        ∃ C : ℝ, 0 ≤ C ∧ M.CriticalVolumeTail C)) :
    Analysis.RegularlyVaryingAtTop (fun r : ℝ => (M.cutMoment 2 r).toReal)
      (3 * M.α) := by
  rcases hphase with hcase1 | hcase2 | hcase3
  · have hP := (PropositionI42Source.caseOne M hcase1 hsub htop).2.1
    exact CaseOne.regularlyVarying_two_of_caseOne_source M M.hα hcase1 hP
  · exact CaseTwo.propositionI415_caseTwo_of_sharpness M hsub htop hcase2.1 hcase2.2
  · obtain ⟨hTri, hTail, C, hC, hVolTail⟩ := hcase3
    have hP := (PropositionI42Source.caseThree M hsub htop hTri hTail).2
    exact regularlyVarying_two_of_caseThree_tail M hP hTri hTail hC hVolTail

/-- **Proposition I.4.15, positive power-law asymptotic in the two regimes in
which the source asserts it.** Case 1 derives both first-moment conclusions.
Case 3 retains exactly its normalized-error log bound and cited volume tail. -/
theorem secondMoment_asymptotic_of_sharp_alternatives (M : SourceModelData)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    (hphase : 3 * M.α < (M.d : ℝ) ∨
      (TriTail.openTriangleSelf M.kernel M.kernel_nonneg M.betaCrit 0 < ⊤ ∧
        Analysis.IsLogErrorFunction (fun r : ℝ => (M.nablaTail r).toReal) ∧
        Analysis.LogarithmicallyIntegrable M.p2H ∧
        ∃ C : ℝ, 0 ≤ C ∧ M.CriticalVolumeTail C)) :
    ∃ A : ℝ, 0 < A ∧ Tendsto
      (fun r : ℝ => (M.cutMoment 2 r).toReal / r ^ (3 * M.α)) atTop (𝓝 A) := by
  rcases hphase with hcase1 | hcase3
  · have hI42 := PropositionI42Source.caseOne M hcase1 hsub htop
    exact CaseOne.tendsto_div_two_of_caseOne_source M M.hα hcase1 hI42.2.1 hI42.2.2.1
  · obtain ⟨hTri, hlogNabla, hlogH, C, hC, hVolTail⟩ := hcase3
    have hP := (PropositionI42Source.caseThree M hsub htop hTri hlogNabla.2).2
    exact secondMoment_asymptotic_caseThree_logTail M hP hlogH hTri hlogNabla hC hVolTail

/-- The susceptibility-bound form of the third alternative. The production
finite-source two-intensity comparison now derives the uncut critical volume
tail; the mean-field susceptibility bound is kept visibly as the remaining
external near-critical input. Subcritical finiteness is derived from the same
bound. -/
theorem regularlyVarying_two_of_caseThree_susceptibilityBound
    (M : SourceModelData) (htop : M.uncutMean M.betaCrit = ⊤)
    (hTri : TriTail.openTriangleSelf M.kernel M.kernel_nonneg M.betaCrit 0 < ⊤)
    (hTail : Tendsto (fun r : ℝ => (M.nablaTail r).toReal) atTop (𝓝 0))
    {K : ℝ} (hK : 0 ≤ K) (hSus : M.SusceptibilityBound K) :
    Analysis.RegularlyVaryingAtTop (fun r : ℝ => (M.cutMoment 2 r).toReal)
      (3 * M.α) := by
  have hsub := PropositionI42Source.subcriticalFiniteMean_of_susceptibilityBound M hSus
  have hP := (PropositionI42Source.caseThree M hsub htop hTri hTail).2
  have hβR : 0 < (M.betaCrit : ℝ) := M.betaCrit_pos_of_firstMoment_asymptotic hP
  obtain ⟨C, hC, hVolTail⟩ := M.exists_criticalVolumeTail_at_source hK hβR hSus
  exact regularlyVarying_two_of_caseThree_tail M hP hTri hTail hC hVolTail

/-- Sharp-constant third alternative from the named susceptibility bound. -/
theorem secondMoment_asymptotic_caseThree_of_susceptibilityBound
    (M : SourceModelData) (htop : M.uncutMean M.betaCrit = ⊤)
    (hTri : TriTail.openTriangleSelf M.kernel M.kernel_nonneg M.betaCrit 0 < ⊤)
    (hlogNabla : Analysis.IsLogErrorFunction
      (fun r : ℝ => (M.nablaTail r).toReal))
    (hlogH : Analysis.LogarithmicallyIntegrable M.p2H)
    {K : ℝ} (hK : 0 ≤ K) (hSus : M.SusceptibilityBound K) :
    ∃ A : ℝ, 0 < A ∧ Tendsto
      (fun r : ℝ => (M.cutMoment 2 r).toReal / r ^ (3 * M.α)) atTop (𝓝 A) := by
  have hsub := PropositionI42Source.subcriticalFiniteMean_of_susceptibilityBound M hSus
  have hP := (PropositionI42Source.caseThree M hsub htop hTri hlogNabla.2).2
  have hβR : 0 < (M.betaCrit : ℝ) := M.betaCrit_pos_of_firstMoment_asymptotic hP
  obtain ⟨C, hC, hVolTail⟩ := M.exists_criticalVolumeTail_at_source hK hβR hSus
  exact secondMoment_asymptotic_caseThree_logTail M hP hlogH hTri hlogNabla hC hVolTail

/-- The honest large-distance HD(3) specialization, deriving the finite
triangle and its vanishing tail from the completed convolution chain. -/
theorem regularlyVarying_two_of_case3HDLarge_susceptibilityBound
    (M : SourceModelData) (hHD3 : M.Case3HDLarge)
    (htop : M.uncutMean M.betaCrit = ⊤)
    {K : ℝ} (hK : 0 ≤ K) (hSus : M.SusceptibilityBound K) :
    Analysis.RegularlyVaryingAtTop (fun r : ℝ => (M.cutMoment 2 r).toReal)
      (3 * M.α) :=
  regularlyVarying_two_of_caseThree_susceptibilityBound M htop
    (M.openTriangleSelf_lt_top_of_case3HDLarge hHD3)
    (M.isLogErrorFunction_nablaTail_of_case3HDLarge hHD3).2 hK hSus

/-- Sharp-constant HD(3) specialization. `hlogH` is the only retained
first-moment asymptotic input; `hSus` supplies the cited critical tail through
the proved two-intensity comparison. -/
theorem secondMoment_asymptotic_case3HDLarge_of_susceptibilityBound
    (M : SourceModelData) (hHD3 : M.Case3HDLarge)
    (htop : M.uncutMean M.betaCrit = ⊤)
    (hlogH : Analysis.LogarithmicallyIntegrable M.p2H)
    {K : ℝ} (hK : 0 ≤ K) (hSus : M.SusceptibilityBound K) :
    ∃ A : ℝ, 0 < A ∧ Tendsto
      (fun r : ℝ => (M.cutMoment 2 r).toReal / r ^ (3 * M.α)) atTop (𝓝 A) :=
  secondMoment_asymptotic_caseThree_of_susceptibilityBound M htop
    (M.openTriangleSelf_lt_top_of_case3HDLarge hHD3)
    (M.isLogErrorFunction_nablaTail_of_case3HDLarge hHD3) hlogH hK hSus

/-- The Case-3 second-moment error itself is logarithmically integrable from
the actual triangle tail and the cited critical volume tail. This is the
quantitative input of the sharp power-law conclusion, exposed separately. -/
theorem logIntegrable_p2ExclError_caseThree_logTail (M : SourceModelData)
    (hmeas : Measurable M.p2ExclError)
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal
      / ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1))
    (hTri : TriTail.openTriangleSelf M.kernel M.kernel_nonneg M.betaCrit 0 < ⊤)
    (hlogNabla : Analysis.IsLogErrorFunction
      (fun r : ℝ => (M.nablaTail r).toReal))
    {C : ℝ} (hC : 0 ≤ C) (hVolTail : M.CriticalVolumeTail C) :
    Analysis.LogarithmicallyIntegrable M.p2ExclError := by
  have h2 : ∀ t : ℝ, (1 : ℝ) ≤ t → M.cutMoment 2 t ≠ ⊤ :=
    M.cutoffSecondMomentsFinite_of_firstMoment_asymptotic hP 1
  have h1 : ∀ t : ℝ, (1 : ℝ) ≤ t → M.cutMoment 1 t ≠ ⊤ :=
    fun t ht => M.cutMoment_one_ne_top_of_two (h2 t ht)
  obtain ⟨c3, hc3, hgm⟩ := M.exists_momentGap_of_volumeTail_soon
    (r₀ := (1 : ℝ)) hC hVolTail (fun t ht => h2 t (by simpa using ht))
  obtain ⟨c, Cp, hc, -, hCp, -, hW3, hP4⟩ :=
    Smwzlje3fM7.SourceModelData.exists_case3_bundle_of_tail M hP hTri hlogNabla.2
  have hlogdrv := Smwzlje3fM7.SourceModelData.logIntegrable_case3Driver_of_logTail
    M hc hlogNabla.1
  exact M.logIntegrable_p2ExclError_of_polygonBundle hCp hW3 hP4 hlogdrv
    hmeas h1 h2 hc3 hgm

/-- The normalized error `p2Ebar` of (I.4.15) is logarithmically integrable in
Case 3, with its two radial measurability obligations kept explicit. -/
theorem logIntegrable_p2Ebar_caseThree_logTail (M : SourceModelData)
    (hmeasE2 : Measurable M.p2ExclError) (hmeasEbar : Measurable M.p2Ebar)
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal
      / ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1))
    (hlogH : Analysis.LogarithmicallyIntegrable M.p2H)
    (hTri : TriTail.openTriangleSelf M.kernel M.kernel_nonneg M.betaCrit 0 < ⊤)
    (hlogNabla : Analysis.IsLogErrorFunction
      (fun r : ℝ => (M.nablaTail r).toReal))
    {C : ℝ} (hC : 0 ≤ C) (hVolTail : M.CriticalVolumeTail C) :
    Analysis.LogarithmicallyIntegrable M.p2Ebar := by
  have hE2 := logIntegrable_p2ExclError_caseThree_logTail M hmeasE2 hP hTri hlogNabla hC hVolTail
  exact M.logIntegrable_p2Ebar hmeasEbar hE2 hlogH (CaseOne.logIntegrable_cutE0 M)
    (M.p2H_tendsto_zero_of_hP hP)

/-- HD(3), sharp power-law asymptotic, from the explicit near-critical
differential input instead of a separately assumed susceptibility or volume
bound. The named differential inequality is not manufactured: it remains an
explicit hypothesis. Its proved consumers supply the susceptibility bound and
then, through the finite-source two-intensity comparison, the critical tail. -/
theorem secondMoment_asymptotic_case3HDLarge_of_nearCritical_derivative
    (M : SourceModelData) (hHD3 : M.Case3HDLarge)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    (hlogH : Analysis.LogarithmicallyIntegrable M.p2H)
    {Δ χ' : ℝ → ℝ} {a D : ℝ}
    (ha : 0 < a) (habc : a < (M.betaCrit : ℝ))
    (hΔ : ∀ x ∈ Ico a (M.betaCrit : ℝ), 1 ≤ Δ x ∧ Δ x ≤ D)
    (hderiv : ∀ x ∈ Ico a (M.betaCrit : ℝ),
      HasDerivAt (fun t : ℝ => (M.lawSusceptibility t.toNNReal).toReal) (χ' x) x)
    (hbound : ∀ x ∈ Ico a (M.betaCrit : ℝ),
      (M.lawSusceptibility x.toNNReal).toReal *
          ((M.lawSusceptibility x.toNNReal).toReal - Δ x) /
          (3 * x ^ 2 * (Δ x) ^ 2) ≤ χ' x)
    (hcont : ContinuousOn χ' (Ico a (M.betaCrit : ℝ))) :
    ∃ A : ℝ, 0 < A ∧ Tendsto
      (fun r : ℝ => (M.cutMoment 2 r).toReal / r ^ (3 * M.α)) atTop (𝓝 A) := by
  have hβcR : 0 < (M.betaCrit : ℝ) :=
    PowerLawI42.betaCrit_pos_of_uncutMean_eq_top M htop
  have hβc : 0 < M.betaCrit := by exact_mod_cast hβcR
  obtain ⟨K, hK, hSus⟩ := M.exists_susceptibilityBound_of_nearCritical_derivative
    hβc hsub htop ha habc hΔ hderiv hbound hcont
  exact secondMoment_asymptotic_case3HDLarge_of_susceptibilityBound
    M hHD3 htop hlogH hK hSus

end PercLib.CriticalLRP.PropositionI415
