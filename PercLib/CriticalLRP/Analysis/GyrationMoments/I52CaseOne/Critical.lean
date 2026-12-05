module
public import PercLib.CriticalLRP.Analysis.GyrationMoments.I52CaseOne.LongRange
public import PercLib.CriticalLRP.Analysis.CriticalLog

/-! Case 1 of Proposition I.5.2 in the critical regime `α = 2`. -/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public section

noncomputable section

open Filter Set MeasureTheory Real
open scoped Topology ENNReal NNReal BigOperators

namespace PercLib.CriticalLRP.I52CaseOne

open PercLib.CriticalLRP Orchestration
open Analysis Analysis.Gyration Analysis.AE

namespace Analysis

/-- The real logarithm is slowly varying at infinity. -/
theorem regularlyVaryingAtTop_log : RegularlyVaryingAtTop Real.log 0 := by
  constructor
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with r hr
    exact (Real.log_pos hr).ne'
  · intro l hl
    simp only [Real.rpow_zero]
    have hscale : Tendsto (fun r : ℝ => l * r) atTop atTop :=
      (tendsto_const_mul_atTop_of_pos hl).2 tendsto_id
    have hlogscale : Tendsto (fun r : ℝ => Real.log (l * r)) atTop atTop :=
      Real.tendsto_log_atTop.comp hscale
    have hconst : Tendsto (fun r : ℝ => Real.log l / Real.log r) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        Real.tendsto_log_atTop.inv_tendsto_atTop.const_mul (Real.log l)
    have hone := (tendsto_const_nhds (x := (1 : ℝ))).add hconst
    rw [add_zero] at hone
    apply hone.congr'
    filter_upwards [eventually_gt_atTop (1 : ℝ), hscale.eventually (eventually_gt_atTop (1 : ℝ))]
      with r hr hlr
    have hr0 : 0 < r := zero_lt_one.trans hr
    have hlr0 : 0 < l * r := zero_lt_one.trans hlr
    rw [Real.log_mul hl.ne' hr0.ne']
    field_simp [(Real.log_pos hr).ne']
    ring

end Analysis

open I513.CoefficientAssembly I57CaseOneODE

namespace SourceModelData

variable (M : SourceModelData)

/-- The directional I.5.2(2) asymptotic at `α = 2`, including regular variation
and normalization by `r² log r · χ`. -/
theorem caseOne_directional_two (h3α : 3 * M.α < (M.d : ℝ))
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    {u : Fin M.d → ℝ} (hu : u ≠ 0) (hαeq : M.α = 2) :
    Analysis.RegularlyVaryingAtTop
        (fun r => (M2.displacementMoment M 1 r u).toReal) (max (2 * M.α) (2 + M.α)) ∧
      Tendsto (fun r => (M2.displacementMoment M 1 r u).toReal /
        (r ^ (4 : ℝ) * Real.log r)) atTop
        (𝓝 ((4 / (M.betaCrit : ℝ)) * M2.DirectionalCovariance.sourceBallMoment M.S u)) ∧
      Tendsto (fun r => (M2.displacementMoment M 1 r u).toReal /
        (r ^ (2 : ℝ) * Real.log r * (M.cutMoment 1 r).toReal)) atTop
        (𝓝 (2 * M2.DirectionalCovariance.sourceBallMoment M.S u)) := by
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
  let a : ℝ := 2 * M.α
  let b : ℝ := 2 + M.α
  have ha : 0 < a := by dsimp [a]; linarith [M.hα]
  have hab : a = b := by dsimp [a, b]; rw [hαeq]; norm_num
  have hQ : 0 < Q := M2.DirectionalCovariance.sourceBallMoment_pos M.S (by
    have hd := M.hd
    omega) hu
  have hc : 0 < c := div_pos (sq_pos_of_pos M.hα) hβR
  have hcQ : 0 < c * Q := mul_pos hc hQ
  have hHm : Measurable H := Gyration.measurable_driver (by linarith [M.hα])
  have hHpos : ∀ x : ℝ, 0 < x → 0 < H x := Gyration.driver_pos hcQ
  have hHrv : RegularlyVaryingAtTop H b := Gyration.driver_rv hcQ.ne'
  have hD : RVPosData H b := RVPosData.of (by rw [← hab]; exact ha) hHm hHrv
    (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx; exact hHpos x hx)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hδerr.2 1 one_pos
  let r₀ : ℝ := max (max R Rp) (max N hD.threshold)
  let F₀ : ℝ → ℝ := fun r => if r₀ ≤ r then F r else F r₀
  have hRr₀ : R ≤ r₀ := le_trans (le_max_left _ _) (le_max_left _ _)
  have hRpr₀ : Rp ≤ r₀ := le_trans (le_max_right _ _) (le_max_left _ _)
  have hNr₀ : N ≤ r₀ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hDr₀ : hD.threshold ≤ r₀ := le_trans (le_max_right _ _) (le_max_right _ _)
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
  have hδ1 (r : ℝ) (hr : r₀ ≤ r) : |δ r| ≤ 1 := by
    have h := hN r (hNr₀.trans hr)
    rw [Real.dist_eq, sub_zero] at h
    exact h.le
  have hAC₀ : ∀ R' : ℝ, r₀ ≤ R' → AbsolutelyContinuousOnInterval F₀ r₀ R' := by
    intro R' hR'
    have hrebase : AbsolutelyContinuousOnInterval F r₀ R' := by
      apply (hAC R' (hRr₀.trans hR')).mono
      rw [Set.uIcc_of_le (hRr₀.trans hR'), Set.uIcc_of_le hR']
      exact Set.Icc_subset_Icc hRr₀ le_rfl
    apply hrebase.congr
    intro x hx
    rw [Set.uIcc_of_le hR'] at hx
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
  have hL (r : ℝ) (hr : 0 < r) : sourceLeading M u r = (a * F r + H r) / r := by
    have hdiv : r ^ b / r = r ^ (M.α + 1) := by
      calc
        r ^ b / r = r ^ b / r ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = r ^ (b - 1) := by rw [Real.rpow_sub hr]
        _ = r ^ (M.α + 1) := by dsimp [b]; congr 1; ring
    dsimp [a, b, H, F, Q, c, Gyration.driver, sourceLeading]
    rw [add_div, show (M.α ^ 2 / (M.betaCrit : ℝ)) *
      M2.DirectionalCovariance.sourceBallMoment M.S u * r ^ b / r =
      (M.α ^ 2 / (M.betaCrit : ℝ)) * M2.DirectionalCovariance.sourceBallMoment M.S u *
        (r ^ b / r) by ring, hdiv]
    ring
  have hode₀ : ∀ x, r₀ ≤ x → f' x = (1 - δ x) * (a * F₀ x + H x) / x := by
    intro x hx
    have hxpos : 0 < x := hr₀.trans_le hx
    rw [hode x, hL x hxpos, show F₀ x = F x by simp [F₀, hx]]
    ring
  let w := powerExpWeight r₀ a δ
  let v : ℝ → ℝ := fun s => H s / w s
  let g : ℝ → ℝ := fun s => v s / s
  let U : ℝ → ℝ := fun s => (1 - δ s) * g s
  let q : ℝ → ℝ := fun r => F₀ r * (w r)⁻¹
  have hwrv : RegularlyVaryingAtTop w a :=
    regularlyVarying_powerExpWeight ha hr₀ hδerr.1.1 hδerr.2 hδ1
  have hwm : Measurable w := measurable_powerExpWeight hr₀ hδerr.1.1 hδ1
  have hwpos : ∀ s, 0 < s → 0 < w s := by
    intro s hs
    dsimp [w, powerExpWeight]
    exact mul_pos (Real.rpow_pos_of_pos hs a) (Real.exp_pos _)
  have hvm : Measurable v := hHm.div hwm
  have hgm : Measurable g := hvm.div measurable_id
  obtain ⟨W, hW, hwlim⟩ := tendsto_powerExpWeight_div_rpow (a := a)
    hr₀ hδerr.1.1 hδ1 hδerr.1
  have hwcont : ContinuousOn w (Ici r₀) := by
    intro s hs
    have hs0 : 0 < s := lt_of_lt_of_le hr₀ hs
    have he : ContinuousAt (fun r => Real.exp (-(a * ∫ t in r₀..r, errorTail r₀ δ t / t))) s := by
      apply Real.continuous_exp.continuousAt.comp
      exact ((continuous_errorIntegral hr₀ hδerr.1.1 hδ1).continuousAt.const_mul a).neg
    change ContinuousWithinAt
      (fun r => r ^ a * Real.exp (-(a * ∫ t in r₀..r, errorTail r₀ δ t / t))) (Ici r₀) s
    have hfun : (fun r : ℝ => r ^ a * Real.exp (-(a * ∫ t in r₀..r, errorTail r₀ δ t / t))) =
        (fun r => r ^ a) *
          (fun r => Real.exp (-(a * ∫ t in r₀..r, errorTail r₀ δ t / t))) := by rfl
    rw [hfun]
    exact ((Real.continuousAt_rpow_const s a (Or.inl hs0.ne')).mul he).continuousWithinAt
  have hgint : ∀ x y : ℝ, r₀ ≤ x → x ≤ y → IntervalIntegrable g volume x y := by
    intro x y hx hxy
    obtain ⟨C, hC⟩ := hD.bddAbove_Icc y
    have hh : IntervalIntegrable H volume x y := by
      refine intervalIntegrable_of_bound (C := C) hHm.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_uIcc] with s hs
      rw [uIcc_of_le hxy] at hs
      rw [Real.norm_eq_abs, abs_of_pos (hHpos s (lt_of_lt_of_le hr₀ (le_trans hx hs.1)))]
      exact hC s (le_trans hDr₀ hx |>.trans hs.1) hs.2
    have hIc : IntegrableOn H (Icc x y) volume :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hxy (by finiteness)).1 hh
    have hcont : ContinuousOn (fun s => (s * w s)⁻¹) (Icc x y) := by
      apply (continuousOn_id.mul (hwcont.mono (fun s hs => le_trans hx hs.1))).inv₀
      intro s hs
      have hs0 : 0 < s := (lt_of_lt_of_le hr₀ hx).trans_le hs.1
      exact (mul_pos hs0 (hwpos s hs0)).ne'
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hxy (by simp)]
    simpa [g, v, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using
      hIc.mul_continuousOn hcont isCompact_Icc
  have hUint_of_le : ∀ x y : ℝ, r₀ ≤ x → x ≤ y → IntervalIntegrable U volume x y := by
    intro x y hx hxy
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hxy (by simp)]
    have hgi : IntegrableOn g (Icc x y) volume :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hxy (by simp)).1 (hgint x y hx hxy)
    have hmae : AEStronglyMeasurable (fun s => 1 - δ s) (volume.restrict (Icc x y)) :=
      (measurable_const.sub hδerr.1.1).aestronglyMeasurable
    have hbdd : ∀ᵐ s ∂(volume.restrict (Icc x y)), ‖1 - δ s‖ ≤ 2 := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      have hd := hδ1 s (hx.trans hs.1)
      calc ‖1 - δ s‖ = |1 - δ s| := Real.norm_eq_abs _
        _ ≤ |1| + |δ s| := abs_sub _ _
        _ ≤ 2 := by rw [abs_one]; linarith
    exact hgi.bdd_mul hmae hbdd
  have hUint := hUint_of_le
  have hvlim : Tendsto v atTop (𝓝 (c * Q / W)) := by
    have hinv := hwlim.inv₀ hW.ne'
    have hscaled := hinv.const_mul (c * Q)
    apply hscaled.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hrpow : 0 < r ^ a := Real.rpow_pos_of_pos hr _
    have hwr : 0 < w r := hwpos r hr
    dsimp [v, H, Gyration.driver]
    field_simp [hwr.ne', hrpow.ne', hW.ne']
    change r ^ a * w r * (w r)⁻¹ = r ^ (2 + M.α)
    rw [mul_assoc, mul_inv_cancel₀ hwr.ne', mul_one, hab]
  have hAlim : 0 < c * Q / W := div_pos hcQ hW
  have hUA : Tendsto (fun s => U s / ((c * Q / W) / s)) atTop (𝓝 1) := by
    have hfac : Tendsto (fun s => (1 - δ s) * v s) atTop (𝓝 (c * Q / W)) := by
      have hone : Tendsto (fun s => 1 - δ s) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hδerr.2
      have h := hone.mul hvlim
      simpa using h
    have hdiv := hfac.div_const (c * Q / W)
    rw [div_self hAlim.ne'] at hdiv
    apply hdiv.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    dsimp [U, g]
    field_simp [hs.ne', hAlim.ne']
  have hlog := tendsto_intervalIntegral_div_mul_log (U := U)
    hr₀ hAlim hUA hUint
  have hIntLog : Tendsto (fun r => (∫ s in r₀..r, U s) / Real.log r) atTop
      (𝓝 (c * Q / W)) := by
    have hscaled := hlog.const_mul (c * Q / W)
    rw [mul_one] at hscaled
    apply hscaled.congr'
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with r hr
    have hlogne : Real.log r ≠ 0 := (Real.log_pos hr).ne'
    field_simp [hAlim.ne', hlogne]
  have hqinc : ∀ᶠ R' in atTop, q R' - q r₀ = ∫ s in r₀..R', U s := by
    filter_upwards [eventually_ge_atTop r₀] with R' hR'
    simpa [q, U, g, v, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      Analysis.AEDriving.normalized_increment_of_driving_ode_ae
        (D := hD) (a := a) (r₀ := r₀) (R := R') ha hr₀ hR' hDr₀ (hAC₀ R' hR')
        (ae_restrict_Icc_of_ae_restrict_Ici hae₀) hδerr.1.1 hδ1 hode₀
  have hqdiff : Tendsto (fun r => (q r - q r₀) / Real.log r) atTop (𝓝 (c * Q / W)) := by
    apply hIntLog.congr'
    filter_upwards [hqinc] with r hr
    rw [hr]
  have hqzero : Tendsto (fun r => q r₀ / Real.log r) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using Real.tendsto_log_atTop.inv_tendsto_atTop.const_mul (q r₀)
  have hqLog : Tendsto (fun r => q r / Real.log r) atTop (𝓝 (c * Q / W)) := by
    have h := hqdiff.add hqzero
    rw [add_zero] at h
    apply h.congr'
    filter_upwards with r
    ring
  have hlim₀ : Tendsto (fun r => F₀ r / (r ^ a * Real.log r)) atTop (𝓝 (c * Q)) := by
    have hprod := hwlim.mul hqLog
    have hWcancel : W * (c * Q / W) = c * Q := by field_simp [hW.ne']
    rw [hWcancel] at hprod
    apply hprod.congr'
    filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_ge_atTop r₀] with r hr1 hrr₀
    have hr0 : 0 < r := zero_lt_one.trans hr1
    have hrpow : 0 < r ^ a := Real.rpow_pos_of_pos hr0 _
    have hwr : 0 < w r := hwpos r hr0
    have hlogpos : 0 < Real.log r := Real.log_pos hr1
    dsimp [q]
    field_simp [hwr.ne', hrpow.ne', hlogpos.ne']
    ring
  have hlim : Tendsto (fun r => F r / (r ^ a * Real.log r)) atTop (𝓝 (c * Q)) := by
    apply hlim₀.congr'
    filter_upwards [eventually_ge_atTop r₀] with r hr
    simp [F₀, hr]
  have hpowrv : RegularlyVaryingAtTop (fun r : ℝ => (c * Q) * r ^ a * Real.log r) a := by
    have hleft := Gyration.regularlyVarying_const_mul_rpow (A := c * Q) (p := a) hcQ.ne'
    have hmul := hleft.mul I52CaseOne.Analysis.regularlyVaryingAtTop_log
    simpa using hmul
  have hlimunit : Tendsto (fun r => F r / ((c * Q) * r ^ a * Real.log r)) atTop (𝓝 1) := by
    have hdiv := hlim.div_const (c * Q)
    rw [div_self hcQ.ne'] at hdiv
    apply hdiv.congr'
    filter_upwards with r
    field_simp [hcQ.ne']
  have hrv : RegularlyVaryingAtTop F (max a b) := by
    simpa only [hab, max_self] using RegularlyVaryingAtTop.of_tendsto_div hpowrv hlimunit
  obtain ⟨_, hP, _⟩ := PropositionI42Source.caseOne M h3α hsub htop
  have hG : Tendsto (fun r => (M.cutMoment 1 r).toReal / r ^ (2 : ℝ)) atTop
      (𝓝 (2 / (M.betaCrit : ℝ))) := by
    have hG' : Tendsto (fun r => (M.cutMoment 1 r).toReal / r ^ M.α) atTop
        (𝓝 (M.α / (M.betaCrit : ℝ))) := by
      have hscaled := hP.const_mul (M.α / (M.betaCrit : ℝ))
      rw [mul_one] at hscaled
      apply hscaled.congr'
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      have hrpow : 0 < r ^ M.α := Real.rpow_pos_of_pos hr _
      simp only [SourceModelData.cutMassReal, SourceModelData.cutMassAt_zero_eq_cutMoment]
      field_simp [M.hα.ne', hβR.ne', hrpow.ne']
    simpa only [hαeq] using hG'
  have hlim4 : Tendsto (fun r => F r / (r ^ (4 : ℝ) * Real.log r)) atTop
      (𝓝 ((4 / (M.betaCrit : ℝ)) * Q)) := by
    simpa only [a, c, hαeq, show (2 : ℝ) * 2 = 4 by norm_num,
      show (2 : ℝ) ^ 2 = 4 by norm_num] using hlim
  have hnorm := Gyration.tendsto_xi2sq_of_two hβR hQ hlim4 hG
  exact ⟨hrv, hlim4, hnorm⟩

end SourceModelData
end PercLib.CriticalLRP.I52CaseOne
