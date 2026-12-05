module
public import PercLib.CriticalLRP.Analysis.GyrationMoments.I52CaseOne.Interface

/-! Case 1 of Proposition I.5.2 in the regime `α < 2`. -/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public section

noncomputable section

open MeasureTheory Measure Finset Filter Topology Set
open scoped ENNReal NNReal Topology BigOperators

namespace PercLib.CriticalLRP.I52CaseOne

open PercLib.CriticalLRP Orchestration
open I513.CoefficientAssembly
open PercLib.CriticalLRP.I58FluxTransport I58Covariance
open I57CaseOneODE
open Analysis Analysis.Gyration

namespace SourceModelData

variable (M : SourceModelData)

/-- The directional I.5.2(1) asymptotic, its regular variation, and its exact
normalization by `r² χ`, all from the actual Case-1 capstone. -/
theorem caseOne_directional_lt (h3α : 3 * M.α < (M.d : ℝ))
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    {u : Fin M.d → ℝ} (hu : u ≠ 0) (hα2 : M.α < 2) :
    Analysis.RegularlyVaryingAtTop
        (fun r => (M2.displacementMoment M 1 r u).toReal) (max (2 * M.α) (2 + M.α)) ∧
      Tendsto (fun r => (M2.displacementMoment M 1 r u).toReal / r ^ (2 + M.α)) atTop
        (𝓝 ((M.α ^ 2 / (M.betaCrit : ℝ)) *
          M2.DirectionalCovariance.sourceBallMoment M.S u / (2 - M.α))) ∧
      Tendsto (fun r => (M2.displacementMoment M 1 r u).toReal /
        (r ^ (2 : ℝ) * (M.cutMoment 1 r).toReal)) atTop
        (𝓝 (M.α / (2 - M.α) * M2.DirectionalCovariance.sourceBallMoment M.S u)) := by
  have hβR : 0 < (M.betaCrit : ℝ) := PowerLawI42.betaCrit_pos_of_uncutMean_eq_top M htop
  have hβ : 0 < M.betaCrit := by exact_mod_cast hβR
  obtain ⟨R, δ, f', hR, hFm, hδerr, hf'm, hAC, hae, hode, hasym⟩ :=
    PercLib.CriticalLRP.I52CaseOne.SourceModelData.exists_caseOne_exact_error_interface
      M h3α hsub htop hu
  obtain ⟨Rp, hRp, hpos⟩ :=
    PercLib.CriticalLRP.I52CaseOne.exists_displacementMoment_one_pos_tail M hsub htop hu
  let F : ℝ → ℝ := fun r => (M2.displacementMoment M 1 r u).toReal
  let Q : ℝ := M2.DirectionalCovariance.sourceBallMoment M.S u
  let c : ℝ := M.α ^ 2 / (M.betaCrit : ℝ)
  let H : ℝ → ℝ := Gyration.driver M.α c Q
  let r₀ : ℝ := max R Rp
  let F₀ : ℝ → ℝ := fun r => if r₀ ≤ r then F r else F r₀
  have hRr₀ : R ≤ r₀ := le_max_left _ _
  have hRpr₀ : Rp ≤ r₀ := le_max_right _ _
  have hr₀ : 0 < r₀ := lt_of_lt_of_le hR hRr₀
  have hFpos (r : ℝ) (hr : r₀ ≤ r) : 0 < F r := hpos r (hRpr₀.trans hr)
  have hF₀pos : ∀ x : ℝ, 0 < x → 0 < F₀ x := by
    intro x hx
    by_cases hxr : r₀ ≤ x
    · simpa [F₀, hxr] using hFpos x hxr
    · simpa [F₀, hxr] using hFpos r₀ le_rfl
  have hF₀m : Measurable F₀ := by
    dsimp [F₀]
    exact Measurable.ite measurableSet_Ici hFm measurable_const
  have hAC₀ : ∀ b : ℝ, r₀ ≤ b → AbsolutelyContinuousOnInterval F₀ r₀ b := by
    intro b hb
    have hrebase : AbsolutelyContinuousOnInterval F r₀ b := by
      apply (hAC b (hRr₀.trans hb)).mono
      rw [Set.uIcc_of_le (hRr₀.trans hb), Set.uIcc_of_le hb]
      exact Set.Icc_subset_Icc hRr₀ le_rfl
    apply hrebase.congr
    intro x hx
    rw [Set.uIcc_of_le hb] at hx
    simp [F₀, hx.1]
  have hae₀ : ∀ᵐ x ∂(volume.restrict (Set.Ici r₀)), HasDerivAt F₀ (f' x) x := by
    have hbase : ∀ᵐ x ∂(volume.restrict (Set.Ici r₀)), HasDerivAt F (f' x) x :=
      ae_mono (Measure.restrict_mono (fun _ hx => hRr₀.trans hx) le_rfl) hae
    rw [ae_restrict_iff' measurableSet_Ici] at hbase ⊢
    have hne : ∀ᵐ x : ℝ, x ≠ r₀ := by rw [ae_iff]; simp
    filter_upwards [hbase, hne] with x hx hxne hxmem
    have hgt : r₀ < x := lt_of_le_of_ne hxmem (Ne.symm hxne)
    apply (hx hxmem).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hgt] with y hy
    simp [F₀, hy.le]
  have hQ : 0 < Q := M2.DirectionalCovariance.sourceBallMoment_pos M.S (by
    have hd := M.hd
    omega) hu
  have hc : 0 < c := by
    dsimp [c]
    exact div_pos (sq_pos_of_pos M.hα) hβR
  have hcQ : 0 < c * Q := mul_pos hc hQ
  have hHm : Measurable H := Gyration.measurable_driver (by linarith [M.hα])
  have hHpos : ∀ x : ℝ, 0 < x → 0 < H x := Gyration.driver_pos hcQ
  have hHrv : Analysis.RegularlyVaryingAtTop H (2 + M.α) :=
    Gyration.driver_rv hcQ.ne'
  have hD : Analysis.RVPosData H (2 + M.α) :=
    Analysis.RVPosData.of (by linarith [M.hα]) hHm hHrv
      (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx; exact hHpos x hx)
  have hL (r : ℝ) (hr : 0 < r) : sourceLeading M u r = (2 * M.α * F r + H r) / r := by
    have hdiv : r ^ (2 + M.α) / r = r ^ (M.α + 1) := by
      calc
        r ^ (2 + M.α) / r = r ^ (2 + M.α) / r ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = r ^ ((2 + M.α) - 1) := by rw [Real.rpow_sub hr]
        _ = r ^ (M.α + 1) := by congr 1; ring
    dsimp [H, F, Q, c, Gyration.driver, sourceLeading]
    rw [add_div, show (M.α ^ 2 / (M.betaCrit : ℝ)) *
      M2.DirectionalCovariance.sourceBallMoment M.S u * r ^ (2 + M.α) / r =
      (M.α ^ 2 / (M.betaCrit : ℝ)) * M2.DirectionalCovariance.sourceBallMoment M.S u *
        (r ^ (2 + M.α) / r) by ring, hdiv]
    ring
  have hasym₀ : Tendsto (fun r => f' r / ((2 * M.α * F₀ r + H r) / r)) atTop (𝓝 1) := by
    apply hasym.congr'
    filter_upwards [eventually_ge_atTop r₀, eventually_gt_atTop (0 : ℝ)] with r hr hrpos
    rw [show F₀ r = F r by simp [F₀, hr], ← hL r hrpos]
  have hlim₀ := Analysis.AEDriving.lemma_I_4_21_tendsto_of_ae hD
    (a := 2 * M.α) (by linarith [M.hα]) (by linarith) hHpos hF₀pos hF₀m hf'm hAC₀ hae₀ hasym₀
  have hrv₀ := Analysis.AEDriving.lemma_I_4_21_regularlyVarying_of_ae hD
    (a := 2 * M.α) (by linarith [M.hα]) (by linarith) hHpos hF₀pos hF₀m hf'm hAC₀ hae₀ hasym₀
  have hFlim₀ : Tendsto (fun r => F₀ r / r ^ (2 + M.α)) atTop (𝓝 (c * Q / (2 - M.α))) := by
    have hscaled := hlim₀.const_mul (c * Q / (2 - M.α))
    rw [mul_one] at hscaled
    apply hscaled.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hrpow : 0 < r ^ (2 + M.α) := Real.rpow_pos_of_pos hr _
    have hba : 2 + M.α - 2 * M.α = 2 - M.α := by ring
    rw [hba]
    dsimp [H, Gyration.driver]
    field_simp [hc.ne', hQ.ne', hrpow.ne']
  have hFlim : Tendsto (fun r => F r / r ^ (2 + M.α)) atTop (𝓝 (c * Q / (2 - M.α))) := by
    apply hFlim₀.congr'
    filter_upwards [eventually_ge_atTop r₀] with r hr
    simp [F₀, hr]
  have hFrv : Analysis.RegularlyVaryingAtTop F (2 + M.α) :=
    hrv₀.congr_of_eventuallyEq (by filter_upwards [eventually_ge_atTop r₀] with r hr; simp [F₀, hr])
  have hrv : Analysis.RegularlyVaryingAtTop F (max (2 * M.α) (2 + M.α)) := by
    rw [max_eq_right (by linarith : 2 * M.α ≤ 2 + M.α)]
    exact hFrv
  obtain ⟨_, hP, _⟩ := PropositionI42Source.caseOne M h3α hsub htop
  have hG : Tendsto (fun r => (M.cutMoment 1 r).toReal / r ^ M.α) atTop
      (𝓝 (M.α / (M.betaCrit : ℝ))) := by
    have hscaled := hP.const_mul (M.α / (M.betaCrit : ℝ))
    rw [mul_one] at hscaled
    apply hscaled.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hrpow : 0 < r ^ M.α := Real.rpow_pos_of_pos hr _
    simp only [SourceModelData.cutMassReal, SourceModelData.cutMassAt_zero_eq_cutMoment]
    field_simp [M.hα.ne', hβR.ne', hrpow.ne']
  have hnorm := Gyration.tendsto_xi2sq_of_lt hβR hα2 hQ M.hα hFlim hG
  exact ⟨hrv, hFlim, hnorm⟩

end SourceModelData
end PercLib.CriticalLRP.I52CaseOne
