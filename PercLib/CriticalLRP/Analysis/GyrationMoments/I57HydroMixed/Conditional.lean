module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I57HydroMixed.Mixed

/-! # Exact remaining second-window obligation for marginal Hydro -/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.hashCommand false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Topology BigOperators Asymptotics

namespace PercLib.CriticalLRP.I57CaseFour

open PercLib.CriticalLRP Orchestration
open MeasureTheory PercLib.Probability PercLib.Percolation.Bond
open PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS

/-- The exact second-window estimate is the only remaining quantitative input
needed to turn the proved Cauchy/product and normalized first-moment bounds
into convergence of the actual mixed spatial ratio.  This theorem does not
prove `hSecond`; in particular `(Hydro)` is retained explicitly rather than
being silently replaced by it. -/
theorem mixedSpatialRatio_tendsto_zero_of_secondWindow (M : SourceModelData)
    (u : Fin M.d → ℝ)
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal /
      ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1))
    (hd : (M.d : ℝ) = 3 * M.α) (hH : Hydro M)
    (hSecond : Tendsto (fun r : ℝ =>
      (∫⁻ ω, clusterVolIn ω (0 : M.V) (M.ball r) ^ 2 *
          spatialMomentENN (fun x => M2.dot (toVec x) u ^ 2) (0 : M.V) ω
        ∂(M.cutLaw r)).toReal /
        (r ^ (4 * M.α) * max (M2.displacementMoment M 1 r u).toReal
          (r ^ 2 * (M.cutMoment 1 r).toReal))) atTop (𝓝 0)) :
    Tendsto (I57Case1Mixed.Orchestration.SourceModelData.mixedSpatialRatio M u)
      atTop (𝓝 0) := by
  let χ : ℝ → ℝ := fun r => (M.cutMoment 1 r).toReal
  let F : ℝ → ℝ := fun r => (M2.displacementMoment M 1 r u).toReal
  let D : ℝ → ℝ := fun r => max (F r) (r ^ 2 * χ r)
  let B : ℝ → ℝ := fun r =>
    (∫⁻ ω, clusterVolIn ω (0 : M.V) (M.ball r) ^ 2 *
        spatialMomentENN (fun x => M2.dot (toVec x) u ^ 2) (0 : M.V) ω
      ∂(M.cutLaw r)).toReal
  let H : ℝ → ℝ := fun r =>
    (∫⁻ ω, clusterVol ω (0 : M.V) * clusterVolIn ω (0 : M.V) (M.ball r) *
        spatialMomentENN (fun x => M2.dot (toVec x) u ^ 2) (0 : M.V) ω
      ∂(M.cutLaw r)).toReal
  let G₁ : ℝ → ℝ := fun r => Real.sqrt (27 * χ r ^ 4 * F r) /
    (r ^ M.α * χ r * Real.sqrt (D r))
  let G₂ : ℝ → ℝ := fun r => Real.sqrt (B r) / (r ^ (2 * M.α) * Real.sqrt (D r))
  let κ : ℝ := M.α / (M.betaCrit : ℝ)
  have hκ : 0 < κ := div_pos M.hα (M.betaCrit_pos_of_firstMoment_asymptotic hP)
  have h1 (r : ℝ) : M.cutMoment 1 r ≠ ⊤ := M.cutMoment_one_ne_top_of_asymptotic hP r
  have hχ (r : ℝ) : 0 < χ r :=
    lt_of_lt_of_le one_pos (M.one_le_cutMoment_one_toReal r (h1 r))
  have hFfin (r : ℝ) (hr : 0 ≤ r) : M2.displacementMoment M 1 r u ≠ ⊤ :=
    M.displacementMoment_one_ne_top_of_asymptotic hP r hr u
  have hD (r : ℝ) (hr : 0 < r) : 0 < D r := by
    exact lt_of_lt_of_le (mul_pos (pow_pos hr 2) (hχ r)) (le_max_right _ _)
  have hBfin (r : ℝ) (hr : 0 ≤ r) :
      (∫⁻ ω, clusterVolIn ω (0 : M.V) (M.ball r) ^ 2 *
          spatialMomentENN (fun x => M2.dot (toVec x) u ^ 2) (0 : M.V) ω
        ∂(M.cutLaw r)) ≠ ⊤ := by
    have hAfin : (27 : ℝ≥0∞) * M.cutMoment 1 r ^ 4 *
        M2.displacementMoment M 1 r u ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top (h1 r)))
        (hFfin r hr)
    apply ne_top_of_le_ne_top hAfin
    calc
      _ ≤ ∫⁻ ω, clusterVol ω (0 : M.V) ^ 2 *
          spatialMomentENN (fun x => M2.dot (toVec x) u ^ 2) (0 : M.V) ω
        ∂(M.cutLaw r) := by
        apply lintegral_mono
        intro ω
        dsimp only
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ zero_le
            (Percolation.clusterVolIn_le_clusterVol ω (0 : M.V) (M.ball r)) 2) bot_le
      _ ≤ _ := I57Case1Mixed.Orchestration.SourceModelData.clusterVol_sq_mul_spatialMomentENN_le
        M r u
  have hHreal : ∀ᶠ r : ℝ in atTop, H r ≤
      Real.sqrt (27 * χ r ^ 4 * F r) * Real.sqrt (B r) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hAfin : (27 : ℝ≥0∞) * M.cutMoment 1 r ^ 4 *
        M2.displacementMoment M 1 r u ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top (h1 r)))
        (hFfin r hr.le)
    have hcs := (mixedSpatialRemainder_le_sqrt_mul_sqrt M r u).trans
      (mul_le_mul_of_nonneg_right
        (ENNReal.rpow_le_rpow
          (I57Case1Mixed.Orchestration.SourceModelData.clusterVol_sq_mul_spatialMomentENN_le
            M r u) (by norm_num)) bot_le)
    have htop : ((27 : ℝ≥0∞) * M.cutMoment 1 r ^ 4 *
        M2.displacementMoment M 1 r u) ^ (1 / 2 : ℝ) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by norm_num) hAfin
    have htopB :
        (∫⁻ ω, clusterVolIn ω (0 : M.V) (M.ball r) ^ 2 *
            spatialMomentENN (fun x => M2.dot (toVec x) u ^ 2) (0 : M.V) ω
          ∂(M.cutLaw r)) ^ (1 / 2 : ℝ) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by norm_num) (hBfin r hr.le)
    have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top htop htopB) hcs
    simpa only [H, B, χ, F, ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
      Real.sqrt_eq_rpow, ENNReal.toReal_pow, ENNReal.toReal_ofNat] using hreal
  have hG₂ : Tendsto G₂ atTop (𝓝 0) := by
    have hlim := Real.continuous_sqrt.continuousAt.tendsto.comp hSecond
    rw [Real.sqrt_zero] at hlim
    apply hlim.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hDpos := hD r hr
    have hdenα : 0 ≤ r ^ (4 * M.α) := (Real.rpow_pos_of_pos hr _).le
    have hD0 : 0 ≤ D r := hDpos.le
    have hB0 : 0 ≤ B r := ENNReal.toReal_nonneg
    dsimp [G₂]
    rw [Real.sqrt_div hB0, Real.sqrt_mul hdenα,
      show Real.sqrt (r ^ (4 * M.α)) = r ^ (2 * M.α) by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hr.le]
        congr 1
        ring]
  have hupper : ∀ᶠ r : ℝ in atTop, χ r ≤ (2 * κ) * r ^ M.α := by
    have h := (tendsto_order.1 hP).2 2 (by norm_num)
    filter_upwards [h, eventually_gt_atTop (0 : ℝ)] with r hr hpos
    have hden : 0 < κ * r ^ M.α := mul_pos hκ (Real.rpow_pos_of_pos hpos _)
    rw [div_lt_iff₀ hden] at hr
    dsimp [χ, κ]
    rw [← M.cutMassAt_zero_eq_cutMoment]
    convert hr.le using 1
    ring
  have hG₁nonneg : ∀ᶠ r : ℝ in atTop, 0 ≤ G₁ r := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact div_nonneg (Real.sqrt_nonneg _) (by
      exact mul_nonneg (mul_nonneg (Real.rpow_pos_of_pos hr _).le (hχ r).le)
        (Real.sqrt_nonneg _))
  have hG₂nonneg : ∀ᶠ r : ℝ in atTop, 0 ≤ G₂ r := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact div_nonneg (Real.sqrt_nonneg _) (by
      exact mul_nonneg (Real.rpow_pos_of_pos hr _).le (Real.sqrt_nonneg _))
  have hG₁bound : ∀ᶠ r : ℝ in atTop, G₁ r ≤ 2 * Real.sqrt 27 * κ := by
    filter_upwards [hupper, eventually_gt_atTop (0 : ℝ)] with r hup hr
    have hF0 : 0 ≤ F r := ENNReal.toReal_nonneg
    have hD0 : 0 ≤ D r := ENNReal.toReal_nonneg.trans (le_max_left _ _)
    have hFD : F r ≤ D r := le_max_left _ _
    have hsqrt : Real.sqrt (27 * χ r ^ 4 * F r) ≤
        Real.sqrt 27 * χ r ^ 2 * Real.sqrt (D r) := by
      calc
        _ ≤ Real.sqrt (27 * χ r ^ 4 * D r) := by gcongr
        _ = _ := by
          rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 27 * χ r ^ 4),
            Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 27)]
          have hχpow : Real.sqrt (χ r ^ 4) = χ r ^ 2 := by
            rw [show χ r ^ 4 = (χ r ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
          rw [hχpow]
    have hmain : G₁ r ≤ Real.sqrt 27 * (χ r / r ^ M.α) := by
      have hden : 0 < r ^ M.α * χ r * Real.sqrt (D r) := by
        have hs : 0 < Real.sqrt (D r) := Real.sqrt_pos.mpr (hD r hr)
        exact mul_pos (mul_pos (Real.rpow_pos_of_pos hr _) (hχ r)) hs
      apply (div_le_iff₀ hden).2
      calc
        _ ≤ Real.sqrt 27 * χ r ^ 2 * Real.sqrt (D r) := hsqrt
        _ = (Real.sqrt 27 * (χ r / r ^ M.α)) *
            (r ^ M.α * χ r * Real.sqrt (D r)) := by
          field_simp [(Real.rpow_pos_of_pos hr M.α).ne', (hχ r).ne']
    refine hmain.trans ?_
    have hchi : χ r / r ^ M.α ≤ 2 * κ := by
      apply (div_le_iff₀ (Real.rpow_pos_of_pos hr _)).2
      exact hup
    have hfactor : 0 ≤ Real.sqrt 27 := Real.sqrt_nonneg _
    exact (mul_le_mul_of_nonneg_left hchi hfactor).trans_eq (by ring)
  have hprod : Tendsto (fun r => G₁ r * G₂ r) atTop (𝓝 0) := by
    have hmajor : Tendsto (fun r => (2 * Real.sqrt 27 * κ) * G₂ r) atTop (𝓝 0) := by
      simpa using hG₂.const_mul (2 * Real.sqrt 27 * κ)
    refine squeeze_zero' ((hG₁nonneg.and hG₂nonneg).mono ?_)
      ((hG₁bound.and hG₂nonneg).mono ?_) hmajor
    · intro r hr'
      exact mul_nonneg hr'.1 hr'.2
    · intro r hr'
      exact mul_le_mul_of_nonneg_right hr'.1 hr'.2
  apply squeeze_zero' (by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact I57Case1Mixed.Orchestration.SourceModelData.mixedSpatialRatio_nonneg_of_pos M u hr) ?_
    hprod
  filter_upwards [hHreal, eventually_gt_atTop (0 : ℝ)] with r hhr hr
  have hden : 0 < r ^ M.d * χ r * D r := by
    exact mul_pos (mul_pos (pow_pos hr M.d) (hχ r)) (hD r hr)
  have hfactor : 0 < r ^ M.α * χ r * Real.sqrt (D r) := by
    exact mul_pos (mul_pos (Real.rpow_pos_of_pos hr _) (hχ r))
      (Real.sqrt_pos.mpr (hD r hr))
  have hfactor₂ : 0 < r ^ (2 * M.α) * Real.sqrt (D r) := by
    exact mul_pos (Real.rpow_pos_of_pos hr _) (Real.sqrt_pos.mpr (hD r hr))
  change H r / (r ^ M.d * χ r * D r) ≤ G₁ r * G₂ r
  apply (div_le_iff₀ hden).2
  calc
    H r ≤ Real.sqrt (27 * χ r ^ 4 * F r) * Real.sqrt (B r) := hhr
    _ = (G₁ r * G₂ r) * (r ^ M.d * χ r * D r) := by
      dsimp [G₁, G₂]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
      have hp : r ^ M.d = r ^ M.α * r ^ (2 * M.α) := by
        rw [← Real.rpow_natCast r M.d, ← Real.rpow_add hr]
        congr 1
        push_cast
        rw [hd]
        ring
      rw [hp]
      have hsqrtne : Real.sqrt (D r) ≠ 0 := (Real.sqrt_pos.mpr (hD r hr)).ne'
      have hsq : Real.sqrt (D r) * Real.sqrt (D r) = D r :=
        Real.mul_self_sqrt (hD r hr).le
      field_simp [(Real.rpow_pos_of_pos hr M.α).ne',
        (Real.rpow_pos_of_pos hr (2 * M.α)).ne', (hχ r).ne', hsqrtne]
      rw [Real.sq_sqrt (hD r hr).le]


/-- Sharpness-facing form of `mixedSpatialRatio_tendsto_zero_of_secondWindow`.
The normalized first-moment limit is obtained from the actual Case-2/Hydro
proof; the second-window limit remains a separate, unproved input here. -/
theorem mixedSpatialRatio_tendsto_zero_of_secondWindow_of_sharpness
    (M : SourceModelData) (u : Fin M.d → ℝ)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    (hd : (M.d : ℝ) = 3 * M.α) (hH : Hydro M)
    (hSecond : Tendsto (fun r : ℝ =>
      (∫⁻ ω, clusterVolIn ω (0 : M.V) (M.ball r) ^ 2 *
          spatialMomentENN (fun x => M2.dot (toVec x) u ^ 2) (0 : M.V) ω
        ∂(M.cutLaw r)).toReal /
        (r ^ (4 * M.α) * max (M2.displacementMoment M 1 r u).toReal
          (r ^ 2 * (M.cutMoment 1 r).toReal))) atTop (𝓝 0)) :
    Tendsto (I57Case1Mixed.Orchestration.SourceModelData.mixedSpatialRatio M u)
      atTop (𝓝 0) := by
  obtain ⟨_, _, hP⟩ := PropositionI42Source.caseTwo M hsub htop hd hH
  exact mixedSpatialRatio_tendsto_zero_of_secondWindow M u hP hd hH hSecond

end PercLib.CriticalLRP.I57CaseFour
