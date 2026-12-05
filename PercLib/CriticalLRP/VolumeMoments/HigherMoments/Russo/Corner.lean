/- Arbitrary compact intervals and the exact higher-moment AC/a.e. consumer interface. -/
module

public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.Russo.WindowMajorant
public import PercLib.CriticalLRP.Analysis.SecondMomentAllWindowAe
public import PercLib.CriticalLRP.Analysis.SecondMomentPrimitiveConsistency
public import PercLib.CriticalLRP.Analysis.SecondMomentCornerIdentity
public import PercLib.CriticalLRP.Analysis.AEHigherMoments.Defs
public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I420Case3.SplitPolygon.TailLower

/-!
# Higher-moment integrated Russo analysis: Corner.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Topology BigOperators

namespace PercLib.CriticalLRP.HigherMomentRusso

open Orchestration

variable (M : SourceModelData)

attribute [local instance] Classical.propDecidable

/-- The marked derivative is exactly the higher Russo RHS at positive radius. -/
theorem markedDeriv_eq_rhsScalar (p : ℕ) {r : ℝ} (hr : 0 < r)
    (hfin : M.cutMoment (p + 2) r ≠ ⊤) : markedDeriv M p r = rhsScalar M p r := by
  have h1 : M.cutMassAt r (0 : M.V) ≠ ⊤ := cutMassAt_ne_top_of_cutMoment_add_two M p r hfin
  have hmass : rhsMass M p r = excludedSum M p r := rhsMass_eq_excludedSum M p r h1
  have hsumfin : excludedSum M p r ≠ ⊤ := excludedSum_ne_top M p r
    (ne_top_of_le_ne_top hfin (cutMoment_mono_order M (p + 1) (p + 2) (by omega) r))
  have hc : M.coeffRHS r = (M.betaCrit : ℝ) * |deriv M.K r| := by
    rw [SourceModelData.coeffRHS, ← abs_of_nonpos (M.deriv_K_nonpos hr)]
  rw [markedDeriv, rhsScalar, excludedSumReal_eq_toReal M p r hsumfin, ← hmass, hc]

/-- The integrated higher Russo identity on an arbitrary positive compact interval. -/
theorem integral_rhsScalar_eq_sub (p : ℕ) {r₀ R C : ℝ} (hp : 1 ≤ p)
    (hr₀ : 0 < r₀) (hR : r₀ ≤ R)
    (S : ℕ → Finset (Sym2 M.V)) (hSmono : Monotone S)
    (hSexh : ∀ e : Sym2 M.V, ∃ n, e ∈ S n)
    (hfin : M.cutMoment (p + 2) (R + 1) ≠ ⊤)
    (hC0 : 0 ≤ C) (hC : ∀ r ∈ Set.Icc r₀ R, |M.coeffRHS r| ≤ C) :
    ∀ x ∈ Set.Icc r₀ R, ∫ t in r₀..x, rhsScalar M p t =
      M.cutMomentReal p x - M.cutMomentReal p r₀ := by
  have hfinR : M.cutMoment (p + 2) R ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (M.cutMoment_monotone (p + 2) (by linarith))
  have hconv : ∀ t ∈ Set.Ioc r₀ R, Tendsto (fun n => windowFlux M p (S n) t) atTop
      (𝓝 (rhsScalar M p t)) := by
    intro t ht
    exact tendsto_windowFlux M p t (lt_trans hr₀ ht.1) S hSmono hSexh
      (ne_top_of_le_ne_top hfinR (M.cutMoment_monotone (p + 2) ht.2))
  have hm : AEStronglyMeasurable (rhsScalar M p) (volume.restrict (Set.uIoc r₀ R)) := by
    rw [Set.uIoc_of_le hR]
    exact aeStronglyMeasurable_rhsScalar_restrict M p S hconv
  have hInt : IntervalIntegrable (rhsScalar M p) volume r₀ R :=
    intervalIntegrable_rhsScalar M p hp hR hr₀ hm hC0 hC hfinR
  have hcont : ContinuousOn (fun r => M.cutMomentReal p r) (Set.Icc r₀ R) :=
    M.continuousOn_cutMomentReal p hp hr₀ (by linarith)
      (ne_top_of_le_ne_top hfin (cutMoment_mono_order M p (p + 2) (by omega) (R + 1)))
  have hfinite : (M.cornerRadii ∩ Set.Icc r₀ R).Finite :=
    Orchestration.SmwywszgoM5.finite_cornerRadii_inter_Icc M r₀ R
  apply Orchestration.SmwywszgoM5.integral_eq_sub_of_offCorner hR hfinite hInt hcont
  intro u v hru huv hvR hOff
  have huvpos : 0 < u := lt_of_lt_of_le hr₀ hru
  have huvle : u ≤ v := le_of_lt huv
  have hwin : M.IsOffCornerWindow u v := by
    refine ⟨huvpos, huvle, ?_⟩
    intro t ht htcorner
    have hmem : t ∈ Set.Icc u v ∩ (M.cornerRadii ∩ Set.Icc r₀ R) :=
      ⟨ht, ⟨htcorner, ⟨hru.trans ht.1, ht.2.trans hvR⟩⟩⟩
    rw [hOff] at hmem
    exact hmem
  exact integral_rhsScalar_eq_sub_offCorner M p hwin hp S hSmono hSexh
    (ne_top_of_le_ne_top hfinR (M.cutMoment_monotone (p + 2) hvR)) hC0
    (fun t ht => hC t ⟨hru.trans ht.1, ht.2.trans hvR⟩)

/-- Compact absolute continuity and the a.e. derivative on an arbitrary interval. -/
theorem ac_and_ae_cutMomentReal (p : ℕ) {r₀ R C : ℝ} (hp : 1 ≤ p)
    (hr₀ : 0 < r₀) (hR : r₀ ≤ R)
    (S : ℕ → Finset (Sym2 M.V)) (hSmono : Monotone S)
    (hSexh : ∀ e : Sym2 M.V, ∃ n, e ∈ S n)
    (hfin : M.cutMoment (p + 2) (R + 1) ≠ ⊤)
    (hC0 : 0 ≤ C) (hC : ∀ r ∈ Set.Icc r₀ R, |M.coeffRHS r| ≤ C) :
    AbsolutelyContinuousOnInterval (fun r => M.cutMomentReal p r) r₀ R ∧
      ∀ᵐ t ∂volume, t ∈ Set.Ioo r₀ R →
        HasDerivAt (fun r => M.cutMomentReal p r) (rhsScalar M p t) t := by
  have hfinR : M.cutMoment (p + 2) R ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (M.cutMoment_monotone (p + 2) (by linarith))
  have hconv : ∀ t ∈ Set.Ioc r₀ R, Tendsto (fun n => windowFlux M p (S n) t) atTop
      (𝓝 (rhsScalar M p t)) := by
    intro t ht
    exact tendsto_windowFlux M p t (lt_trans hr₀ ht.1) S hSmono hSexh
      (ne_top_of_le_ne_top hfinR (M.cutMoment_monotone (p + 2) ht.2))
  have hm : AEStronglyMeasurable (rhsScalar M p) (volume.restrict (Set.uIoc r₀ R)) := by
    rw [Set.uIoc_of_le hR]
    exact aeStronglyMeasurable_rhsScalar_restrict M p S hconv
  have hInt : IntervalIntegrable (rhsScalar M p) volume r₀ R :=
    intervalIntegrable_rhsScalar M p hp hR hr₀ hm hC0 hC hfinR
  have hid := integral_rhsScalar_eq_sub M p hp hr₀ hR S hSmono hSexh hfin hC0 hC
  have hprim : ∀ x ∈ Set.uIcc r₀ R, M.cutMomentReal p x =
      M.cutMomentReal p r₀ + ∫ t in r₀..x, rhsScalar M p t := by
    intro x hx
    rw [Set.uIcc_of_le hR] at hx
    have h := hid x hx
    linarith
  exact ⟨Orchestration.Smwyvlg99M1.absolutelyContinuousOnInterval_of_eq_add_integral hInt hprim,
    Orchestration.Smwyvlg99M1.ae_hasDerivAt_of_eq_add_integral hInt hprim⟩

/-- The complete source-data higher-moment regularity package on a positive tail. -/
theorem exists_higher_moment_regularity_tail (p : ℕ) (hp : 1 ≤ p)
    (hfin : ∀ x : ℝ, 0 < x → M.cutMoment (p + 2) x ≠ ⊤)
    (S : ℕ → Finset (Sym2 M.V)) (hSmono : Monotone S)
    (hSexh : ∀ e : Sym2 M.V, ∃ n, e ∈ S n) :
    ∃ R : ℝ, 0 < R ∧ ∀ r₀ : ℝ, R ≤ r₀ → 0 < r₀ →
      Measurable (markedDeriv M p) ∧
        Analysis.AE.AbsolutelyContinuousOnTail (fun r => M.cutMomentReal p r) r₀ ∧
        ∀ᵐ t ∂(volume.restrict (Set.Ici r₀)),
          HasDerivAt (fun r => M.cutMomentReal p r) (markedDeriv M p t) t := by
  obtain ⟨R, hR⟩ := Orchestration.Smwyvlg99M1.exists_coeffRHS_bound_of_deriv_decay M
  refine ⟨max R 1, by positivity, ?_⟩
  intro r₀ hr₀ hr₀pos
  have hmeas : Measurable (markedDeriv M p) := by
    have hm := measurable_rhsScalar M p hfin S hSmono hSexh
    have heq : markedDeriv M p = rhsScalar M p := by
      funext t
      by_cases ht : 0 < t
      · exact markedDeriv_eq_rhsScalar M p ht (hfin t ht)
      · have hft : M.cutMoment (p + 2) t ≠ ⊤ := by
          have h := hfin 1 zero_lt_one
          exact ne_top_of_le_ne_top h (M.cutMoment_monotone (p + 2) (by linarith))
        have hsumfin : excludedSum M p t ≠ ⊤ := excludedSum_ne_top M p t
          (ne_top_of_le_ne_top hft (cutMoment_mono_order M (p + 1) (p + 2) (by omega) t))
        have hzero : excludedSum M p t = 0 := by
          rw [← rhsMass_eq_excludedSum M p t (cutMassAt_ne_top_of_cutMoment_add_two M p t hft)]
          exact rhsMass_eq_zero_of_nonpos M p (le_of_not_gt ht)
        rw [markedDeriv, excludedSumReal_eq_toReal M p t hsumfin, hzero]
        simp only [ENNReal.toReal_zero, mul_zero]
        exact (rhsScalar_eq_zero_of_nonpos M p (le_of_not_gt ht)).symm
    rw [heq]
    exact hm
  have hr₀' : R ≤ r₀ := le_trans (le_max_left R 1) hr₀
  have hAC : Analysis.AE.AbsolutelyContinuousOnTail (fun r => M.cutMomentReal p r) r₀ := by
    intro R' hR'
    obtain ⟨C, hC0, hC⟩ := hR r₀ R' hr₀' hr₀pos hR'
    exact (ac_and_ae_cutMomentReal M p hp hr₀pos hR' S hSmono hSexh
      (hfin (R' + 1) (by linarith)) hC0 hC).1
  have hAE : ∀ᵐ t ∂(volume.restrict (Set.Ici r₀)),
      HasDerivAt (fun r => M.cutMomentReal p r) (markedDeriv M p t) t := by
    have hall : ∀ n : ℕ, ∀ᵐ t ∂volume, t ∈ Set.Ioo r₀ (r₀ + n) →
        HasDerivAt (fun r => M.cutMomentReal p r) (markedDeriv M p t) t := by
      intro n
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
      have hn : r₀ ≤ r₀ + (n : ℝ) := by linarith
      obtain ⟨C, hC0, hC⟩ := hR r₀ (r₀ + n) hr₀' hr₀pos hn
      have hae := (ac_and_ae_cutMomentReal M p hp hr₀pos hn S hSmono hSexh
        (hfin (r₀ + n + 1) (by positivity)) hC0 hC).2
      filter_upwards [hae] with t ht hmem
      have hpos : 0 < t := lt_trans hr₀pos hmem.1
      have hfinT : M.cutMoment (p + 2) t ≠ ⊤ := hfin t hpos
      rw [markedDeriv_eq_rhsScalar M p hpos hfinT]
      exact ht hmem
    rw [ae_restrict_iff' measurableSet_Ici]
    have hne : ∀ᵐ t : ℝ, t ≠ r₀ := by
      rw [ae_iff]
      simp
    filter_upwards [MeasureTheory.ae_all_iff.mpr hall, hne] with t ht htr hmem
    have hlt : r₀ < t := lt_of_le_of_ne hmem (Ne.symm htr)
    obtain ⟨n, hn⟩ := exists_nat_gt (t - r₀)
    exact ht n ⟨hlt, by linarith⟩
  exact ⟨hmeas, hAC, hAE⟩

/-- The same regularity in the actual `I420Case3.momOf` interface. -/
theorem exists_momOf_regularity_tail (p : ℕ) (hp : 1 ≤ p)
    (hfin : ∀ x : ℝ, 0 < x → M.cutMoment (p + 2) x ≠ ⊤)
    (S : ℕ → Finset (Sym2 M.V)) (hSmono : Monotone S)
    (hSexh : ∀ e : Sym2 M.V, ∃ n, e ∈ S n) :
    ∃ R : ℝ, 0 < R ∧ ∀ r₀ : ℝ, R ≤ r₀ → 0 < r₀ →
      Measurable (markedDeriv M p) ∧
        Analysis.AE.AbsolutelyContinuousOnTail
          (fun r => I420Case3.momOf (fun r => M.cutProb r) (0 : M.V) p r) r₀ ∧
        ∀ᵐ t ∂(volume.restrict (Set.Ici r₀)),
          HasDerivAt (fun r => I420Case3.momOf (fun r => M.cutProb r) (0 : M.V) p r)
            (markedDeriv M p t) t := by
  obtain ⟨R, hRpos, htail⟩ := exists_higher_moment_regularity_tail M p hp hfin S hSmono hSexh
  refine ⟨R, hRpos, fun r₀ hR₀ hr₀ => ?_⟩
  obtain ⟨hm, hac, hae⟩ := htail r₀ hR₀ hr₀
  refine ⟨hm, ?_, ?_⟩
  · simpa only [I420Case3.momOf_cutProb_eq_toReal_cutMoment,
      SourceModelData.cutMomentReal] using hac
  · simpa only [I420Case3.momOf_cutProb_eq_toReal_cutMoment,
      SourceModelData.cutMomentReal] using hae

end PercLib.CriticalLRP.HigherMomentRusso
