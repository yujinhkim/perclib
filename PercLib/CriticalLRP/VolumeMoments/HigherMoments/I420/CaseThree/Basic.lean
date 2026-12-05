
module

public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.Russo.Source
public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I420Case3.SplitPolygon.AllMoments
public import PercLib.CriticalLRP.Analysis.SecondMomentCase3.RadialRegularity.TailRoute
public import PercLib.CriticalLRP.Analysis.SecondMomentCase3.TriangleFromHD.LargeDistance.Bridge
public import PercLib.CriticalLRP.Analysis.SecondMomentCase3.CriticalVolumeTail.NearCriticalAdapters

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Topology BigOperators

/-!
Case 3 of Proposition I.4.20: the all-order second induction at the actual
normalized cutoff model, with integrated Russo regularity supplied from the
first-moment asymptotic.
-/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.unusedSectionVars false

namespace PercLib.CriticalLRP.Orchestration

open PercLib.CriticalLRP
open PercLib.CriticalLRP.VolumeMoments.HigherMoments

/-- All higher-moment asymptotics in the triangle-condition case, conditional
only on the ordinary-moment integrated Russo regularity data and the source's
triangle and critical-volume-tail inputs.  Second-moment regular variation is
derived by the actual Case-3 `TailRoute`, rather than assumed separately. -/
theorem case3_moment_asymptotic_all_of_derivative (M : SourceModelData)
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal
      / ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1))
    (hTri : TriTail.openTriangleSelf M.kernel M.kernel_nonneg M.betaCrit 0 < ⊤)
    (hTail : Tendsto (fun r : ℝ => (M.nablaTail r).toReal) atTop (𝓝 0))
    {C : ℝ} (hC : 0 ≤ C) (hVolTail : M.CriticalVolumeTail C)
    {r₀ : ℝ}
    (hSm : ∀ p : ℕ, 3 ≤ p → Measurable (fun r =>
      ((M.betaCrit : ℝ) * |deriv M.K r|) *
        ∑ ℓ ∈ Finset.range p, ((p.choose ℓ : ℕ) : ℝ) *
          I420Case1.mixedExclR (M.cutProb r) (0 : M.V) (ℓ + 1) (p - ℓ)
            (BallAverage.ball_finite M r).toFinset))
    (hac : ∀ p : ℕ, 3 ≤ p → Analysis.AE.AbsolutelyContinuousOnTail
      (fun r => I420Case3.momOf (fun r => M.cutProb r) (0 : M.V) p r) r₀)
    (hderiv : ∀ p : ℕ, 3 ≤ p → ∀ᵐ r ∂(volume.restrict (Set.Ici r₀)),
      HasDerivAt (fun s => I420Case3.momOf (fun s => M.cutProb s) (0 : M.V) p s)
        (((M.betaCrit : ℝ) * |deriv M.K r|) *
          ∑ ℓ ∈ Finset.range p, ((p.choose ℓ : ℕ) : ℝ) *
            I420Case1.mixedExclR (M.cutProb r) (0 : M.V) (ℓ + 1) (p - ℓ)
              (BallAverage.ball_finite M r).toFinset) r) :
    ∀ p : ℕ, 1 ≤ p →
      Tendsto (fun r => I420Case3.momOf (fun r => M.cutProb r) (0 : M.V) p r /
        mixedMoment p (fun m r =>
          I420Case3.momOf (fun r => M.cutProb r) (0 : M.V) m r) r)
        atTop (𝓝 1) ∧
      Analysis.RegularlyVaryingAtTop
        (fun r => I420Case3.momOf (fun r => M.cutProb r) (0 : M.V) p r)
        ((2 * (p : ℝ) - 1) * M.α) := by
  have h1fin : ∀ r : ℝ, M.cutMoment 1 r ≠ ⊤ :=
    M.cutMoment_one_ne_top_of_asymptotic hP
  have h2fin : ∀ t : ℝ, 1 ≤ t → M.cutMoment 2 t ≠ ⊤ := by
    intro t ht
    exact M.allCutoffMomentsFinite_of_firstMoment_asymptotic hP t
      (lt_of_lt_of_le one_pos ht) 2 (by omega)
  obtain ⟨c3, hc3, hgm⟩ := I420Case3.case3_hgm_of_tail M hC hVolTail h2fin
  have hgm' : ∀ᶠ r : ℝ in atTop,
      c3 * (M.cutMassAt r 0).toReal ^ 3 ≤ (M.cutMoment 2 r).toReal := by
    filter_upwards [hgm] with r hr
    simpa only [I420Case3.momOf_cutProb_eq_toReal_cutMoment,
      M.cutMassAt_zero_eq_cutMoment] using hr
  have hβ : (M.betaCrit : ℝ) ≠ 0 :=
    (M.betaCrit_pos_of_firstMoment_asymptotic hP).ne'
  have h2 : Analysis.RegularlyVaryingAtTop
      (fun r => I420Case3.momOf (fun r => M.cutProb r) (0 : M.V) 2 r) (3 * M.α) :=
    Smwzlje3fM7.SourceModelData.rv2_momOf_cutProb_of_tail M one_pos hβ h2fin
      hP hTri hTail hc3 hgm'
  have hpm : ∀ p : ℕ, 3 ≤ p → Measurable
      (fun r => I420Case3.momOf (fun r => M.cutProb r) (0 : M.V) p r) :=
    fun p _ => momOf_measurable_all_of_hP M hP p
  have hmass : ∀ p : ℕ, 3 ≤ p → ∀ r : ℝ, 0 < r →
      I420Case1.mixedExclR (M.cutProb r) (0 : M.V) ((p - 1) + 1)
          (p - (p - 1)) (BallAverage.ball_finite M r).toFinset =
        I420Case1.mixedExclR (M.cutProb r) (0 : M.V) (0 + 1) (p - 0)
          (BallAverage.ball_finite M r).toFinset := by
    intro p hp r _
    have hp1 : 1 ≤ p := by omega
    have hpred : p - (p - 1) = 1 := by omega
    simp only [Nat.sub_add_cancel hp1, hpred, zero_add, Nat.sub_zero]
    exact (I420Case3.mixedExclR_cutProb_swap M r 1 p _).symm
  refine secondInduction_all_of_three
    (mom := fun m r => I420Case3.momOf (fun r => M.cutProb r) (0 : M.V) m r)
    (A := fun p ℓ r => I420Case1.mixedExclR (M.cutProb r) (0 : M.V)
      (ℓ + 1) (p - ℓ) (BallAverage.ball_finite M r).toFinset)
    (Bcard := fun _ r => ((BallAverage.ball_finite M r).toFinset.card : ℝ))
    (c := fun _ r => (M.betaCrit : ℝ) * |deriv M.K r|)
    M.hα (M.momOf_pos_of_hP hP)
    (M.momOf_measurable_one_two hP).1 (M.momOf_measurable_one_two hP).2
    (M.momOf_one_regularlyVarying M.hα hβ hP) h2
    (fun _ _ r hr => I420Case3.ballCard_pos M hr) hmass hpm (r₀ := r₀) hSm hac hderiv
    ?_ ?_ ?_
  · intro p hp
    have hdec := I420Case3.case3_hAend_hAmid_cutPoly_source_of_tail_of_first M hP hTri
      Percolation.edgeExhaustion Percolation.edgeExhaustion_mono
      Percolation.edgeExhaustion_cover p hp (θ := (1 : ℝ) / 2) (by norm_num) (by norm_num)
      hTail hC hVolTail (fun r _ => h1fin r)
    simpa only [zero_add, Nat.sub_zero, I420Case3.ballCard] using hdec.1
  · intro p hp ℓ hℓ1 hℓ2
    have hdec := I420Case3.case3_hAend_hAmid_cutPoly_source_of_tail_of_first M hP hTri
      Percolation.edgeExhaustion Percolation.edgeExhaustion_mono
      Percolation.edgeExhaustion_cover p hp (θ := (1 : ℝ) / 2) (by norm_num) (by norm_num)
      hTail hC hVolTail (fun r _ => h1fin r)
    simpa only [I420Case3.ballCard] using hdec.2 ℓ hℓ1 hℓ2
  · intro p _
    exact tendsto_higherMoment_normalization M hP

end PercLib.CriticalLRP.Orchestration

namespace PercLib.CriticalLRP.HigherMomentRusso

open Orchestration
open PercLib.CriticalLRP.VolumeMoments.HigherMoments

/-- Case 3 of Proposition I.4.20, all orders, with every integrated Russo
regularity input discharged from the first-moment asymptotic.  The retained
inputs are the actual first-moment limit, finite triangle, vanishing open
triangle tail and the cited uncut critical volume-tail envelope. -/
theorem case3_moment_asymptotic_all_of_russo (M : SourceModelData)
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal
      / ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1))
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
  let := Encodable.ofCountable (Sym2 M.V)
  obtain ⟨R, hR⟩ := Orchestration.Smwyvlg99M1.exists_coeffRHS_bound_of_deriv_decay M
  have hr₀' : R ≤ max R 1 := le_max_left _ _
  have hrmax : 0 < max R 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  apply Orchestration.case3_moment_asymptotic_all_of_derivative M hP hTri hTail hC hVolTail
    (r₀ := max R 1) ?_ ?_ ?_
  · intro p hp3
    obtain ⟨Q, hQpos, hQ⟩ := exists_momOf_regularity_tail M p (by omega)
      (cutMoment_add_two_ne_top_of_firstMoment_asymptotic M p hP)
      Percolation.edgeExhaustion Percolation.edgeExhaustion_mono Percolation.edgeExhaustion_cover
    have hmarked := (hQ (max Q (max R 1)) (le_max_left _ _) (by positivity)).1
    change Measurable (markedDeriv M p)
    exact hmarked
  · rintro p hp3 R' hR'
    obtain ⟨D, hD0, hD⟩ := hR (max R 1) R' hr₀' hrmax hR'
    have h := (ac_and_ae_cutMomentReal M p (by omega) hrmax hR'
      Percolation.edgeExhaustion Percolation.edgeExhaustion_mono Percolation.edgeExhaustion_cover
      (cutMoment_add_two_ne_top_of_firstMoment_asymptotic M p hP (R' + 1)
        (lt_of_lt_of_le hrmax hR' |>.trans_le (by linarith))) hD0 hD).1
    simpa only [I420Case3.momOf_cutProb_eq_toReal_cutMoment,
      SourceModelData.cutMomentReal] using h
  · intro p hp3
    have hall : ∀ n : ℕ, ∀ᵐ t : ℝ ∂volume, t ∈ Set.Ioo (max R 1) (max R 1 + n) →
        HasDerivAt (fun r => I420Case3.momOf (fun r => M.cutProb r) (0 : M.V) p r)
          ((markedDeriv M p) t) t := by
      intro n
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
      have hn : max R 1 ≤ max R 1 + (n : ℝ) := by linarith
      obtain ⟨D, hD0, hD⟩ := hR (max R 1) (max R 1 + n) hr₀' hrmax hn
      have hae := (ac_and_ae_cutMomentReal M p (by omega) hrmax hn
        Percolation.edgeExhaustion Percolation.edgeExhaustion_mono Percolation.edgeExhaustion_cover
        (cutMoment_add_two_ne_top_of_firstMoment_asymptotic M p hP (max R 1 + n + 1)
          (by positivity)) hD0 hD).2
      filter_upwards [hae] with t ht hmem
      have hpos : 0 < t := lt_trans hrmax hmem.1
      have hft : M.cutMoment (p + 2) t ≠ ⊤ :=
        cutMoment_add_two_ne_top_of_firstMoment_asymptotic M p hP t hpos
      rw [markedDeriv_eq_rhsScalar M p hpos hft]
      simpa only [I420Case3.momOf_cutProb_eq_toReal_cutMoment,
        SourceModelData.cutMomentReal] using ht hmem
    rw [ae_restrict_iff' measurableSet_Ici]
    have hne : ∀ᵐ t : ℝ, t ≠ max R 1 := by
      rw [ae_iff]
      simp
    filter_upwards [MeasureTheory.ae_all_iff.mpr hall, hne] with t ht htr hmem
    have hlt : max R 1 < t := lt_of_le_of_ne hmem (Ne.symm htr)
    obtain ⟨n, hn⟩ := exists_nat_gt (t - max R 1)
    exact ht n ⟨hlt, by linarith⟩

/-- The large-distance form of HD(3) supplies the finite-triangle and
open-triangle-tail inputs.  No short-distance reading of the printed logarithm
is used. -/
theorem case3_moment_asymptotic_all_of_case3HDLarge (M : SourceModelData)
    (hHD3 : M.Case3HDLarge)
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal
      / ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1))
    {C : ℝ} (hC : 0 ≤ C) (hVolTail : M.CriticalVolumeTail C) :
    ∀ p : ℕ, 1 ≤ p →
      Tendsto (fun r => I420Case3.momOf (fun r => M.cutProb r) (0 : M.V) p r /
        mixedMoment p (fun m r =>
          I420Case3.momOf (fun r => M.cutProb r) (0 : M.V) m r) r)
        atTop (𝓝 1) ∧
      Analysis.RegularlyVaryingAtTop
        (fun r => I420Case3.momOf (fun r => M.cutProb r) (0 : M.V) p r)
        ((2 * (p : ℝ) - 1) * M.α) := by
  exact case3_moment_asymptotic_all_of_russo M hP
    (M.openTriangleSelf_lt_top_of_case3HDLarge hHD3)
    (M.isLogErrorFunction_nablaTail_of_case3HDLarge hHD3).2 hC hVolTail

/-- The cited critical volume tail may alternatively be supplied by the named
near-critical mean-field susceptibility bound.  Its constant is existentially
quantified, exactly as in the source's `⪯` notation. -/
theorem case3_moment_asymptotic_all_of_case3HDLarge_of_susceptibilityBound
    (M : SourceModelData) (hHD3 : M.Case3HDLarge)
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal
      / ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1))
    {K : ℝ} (hK : 0 ≤ K) (hSus : M.SusceptibilityBound K) :
    ∀ p : ℕ, 1 ≤ p →
      Tendsto (fun r => I420Case3.momOf (fun r => M.cutProb r) (0 : M.V) p r /
        mixedMoment p (fun m r =>
          I420Case3.momOf (fun r => M.cutProb r) (0 : M.V) m r) r)
        atTop (𝓝 1) ∧
      Analysis.RegularlyVaryingAtTop
        (fun r => I420Case3.momOf (fun r => M.cutProb r) (0 : M.V) p r)
        ((2 * (p : ℝ) - 1) * M.α) := by
  obtain ⟨C, hC, hVolTail⟩ := M.exists_criticalVolumeTail_at_source hK
    (M.betaCrit_pos_of_firstMoment_asymptotic hP) hSus
  exact case3_moment_asymptotic_all_of_case3HDLarge M hHD3 hP hC hVolTail

end PercLib.CriticalLRP.HigherMomentRusso
