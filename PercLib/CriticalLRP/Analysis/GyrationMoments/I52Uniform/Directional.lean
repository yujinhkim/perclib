module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I57Uniform.Main
public import PercLib.CriticalLRP.Analysis.GyrationMoments.I52CaseOne.Assembly
public import PercLib.CriticalLRP.Analysis.GyrationMoments.I54.Assembly
public import PercLib.CriticalLRP.Analysis.GyrationMoments.WeightedTriangle.I512.FirstMomentHD

/-! # All-regime directional assembly for Proposition I.5.2

The analytic theorems consume the corrected compact-AC/a.e. I.5.7 interface,
not an every-attained-radius derivative.  Source wrappers derive that interface
and the normalized first moment from the accepted predecessor packages.
-/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public section

noncomputable section

open Filter Set MeasureTheory Real
open scoped Topology ENNReal NNReal BigOperators

namespace PercLib.CriticalLRP.I52Uniform

open PercLib.CriticalLRP Orchestration
open Analysis Analysis.Gyration Analysis.AE
open I513.CoefficientAssembly I57CaseOneODE

namespace SourceModelData

variable (M : SourceModelData)

/-- The normalized I.4.2 first-moment limit on the three HD alternatives. -/
theorem firstMoment_ratio_of_HD (hreg : HD M)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤) :
    Tendsto (fun r : ℝ => M.cutMassReal r /
      (M.α / (M.betaCrit : ℝ) * r ^ M.α)) atTop (𝓝 1) := by
  rcases hreg with h₁ | h₂ | h₃
  · exact (PropositionI42Source.caseOne M h₁ hsub htop).2.1
  · exact I512.tendsto_cutMassReal_ratio_of_HD23 M (Or.inl h₂) hsub htop
  · exact I512.tendsto_cutMassReal_ratio_of_HD23 M (Or.inr h₃) hsub htop

/-- The normalized I.4.2 first-moment limit on every HD+ alternative. -/
theorem firstMoment_ratio_of_HDplus (hreg : HDplus M)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤) :
    Tendsto (fun r : ℝ => M.cutMassReal r /
      (M.α / (M.betaCrit : ℝ) * r ^ M.α)) atTop (𝓝 1) := by
  rcases hreg with hHD | hboundary
  · exact firstMoment_ratio_of_HD M hHD hsub htop
  · exact (PropositionI42Source.caseTwo M hsub htop hboundary.1 hboundary.2.2).2.2

/-- Convert the ratio-one I.4.2 form to the quotient used by the gyration lemmas. -/
theorem firstMoment_of_ratio (htop : M.uncutMean M.betaCrit = ⊤)
    (hP : Tendsto (fun r : ℝ => M.cutMassReal r /
      (M.α / (M.betaCrit : ℝ) * r ^ M.α)) atTop (𝓝 1)) :
    Tendsto (fun r => (M.cutMoment 1 r).toReal / r ^ M.α) atTop
      (𝓝 (M.α / (M.betaCrit : ℝ))) := by
  have hβR : 0 < (M.betaCrit : ℝ) :=
    PowerLawI42.betaCrit_pos_of_uncutMean_eq_top M htop
  have hscaled := hP.const_mul (M.α / (M.betaCrit : ℝ))
  rw [mul_one] at hscaled
  apply hscaled.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hrpow : 0 < r ^ M.α := Real.rpow_pos_of_pos hr _
  simp only [SourceModelData.cutMassReal, SourceModelData.cutMassAt_zero_eq_cutMoment]
  field_simp [M.hα.ne', hβR.ne', hrpow.ne']

/-- The first-moment quotient on the three HD alternatives. -/
theorem firstMoment_of_HD (hreg : HD M)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤) :
    Tendsto (fun r => (M.cutMoment 1 r).toReal / r ^ M.α) atTop
      (𝓝 (M.α / (M.betaCrit : ℝ))) :=
  firstMoment_of_ratio M htop (firstMoment_ratio_of_HD M hreg hsub htop)

/-- The first-moment quotient on every HD+ alternative. -/
theorem firstMoment_of_HDplus (hreg : HDplus M)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤) :
    Tendsto (fun r => (M.cutMoment 1 r).toReal / r ^ M.α) atTop
      (𝓝 (M.α / (M.betaCrit : ℝ))) :=
  firstMoment_of_ratio M htop (firstMoment_ratio_of_HDplus M hreg hsub htop)

/-- If `α ≥ 2`, the fourth HD+ clause is dimensionally impossible. -/
theorem hd_of_HDplus_of_two_le (hreg : HDplus M) (hα2 : 2 ≤ M.α) : HD M := by
  rcases hreg with hHD | hboundary
  · exact hHD
  · exfalso
    have hlt := hboundary.2.1
    rw [hboundary.1] at hlt
    linarith

theorem directional_two_of_logErrorInterface
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    {u : Fin M.d → ℝ} (hu : u ≠ 0) (hαeq : M.α = 2)
    (hfirst : Tendsto (fun r : ℝ => M.cutMassReal r /
      (M.α / (M.betaCrit : ℝ) * r ^ M.α)) atTop (𝓝 1))
    (hInt : ∃ (R : ℝ) (δ f' : ℝ → ℝ), 0 < R ∧
      Measurable (fun r => (M2.displacementMoment M 1 r u).toReal) ∧
      Analysis.IsLogErrorFunction δ ∧ Measurable f' ∧
      (∀ b : ℝ, R ≤ b → AbsolutelyContinuousOnInterval
        (fun r => (M2.displacementMoment M 1 r u).toReal) R b) ∧
      (∀ᵐ x ∂(volume.restrict (Set.Ici R)),
        HasDerivAt (fun r => (M2.displacementMoment M 1 r u).toReal) (f' x) x) ∧
      (∀ r : ℝ, f' r = (1 - δ r) * sourceLeading M u r) ∧
      Tendsto (fun r => f' r / sourceLeading M u r) atTop (𝓝 1)) :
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
    hInt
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
  have hP := hfirst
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

theorem directional_gt_of_logErrorInterface
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    {u : Fin M.d → ℝ} (hu : u ≠ 0) (hα2 : 2 < M.α)
    (hfirst : Tendsto (fun r : ℝ => M.cutMassReal r /
      (M.α / (M.betaCrit : ℝ) * r ^ M.α)) atTop (𝓝 1))
    (hInt : ∃ (R : ℝ) (δ f' : ℝ → ℝ), 0 < R ∧
      Measurable (fun r => (M2.displacementMoment M 1 r u).toReal) ∧
      Analysis.IsLogErrorFunction δ ∧ Measurable f' ∧
      (∀ b : ℝ, R ≤ b → AbsolutelyContinuousOnInterval
        (fun r => (M2.displacementMoment M 1 r u).toReal) R b) ∧
      (∀ᵐ x ∂(volume.restrict (Set.Ici R)),
        HasDerivAt (fun r => (M2.displacementMoment M 1 r u).toReal) (f' x) x) ∧
      (∀ r : ℝ, f' r = (1 - δ r) * sourceLeading M u r) ∧
      Tendsto (fun r => f' r / sourceLeading M u r) atTop (𝓝 1)) :
    ∃ A : ℝ, 0 < A ∧
      Analysis.RegularlyVaryingAtTop
        (fun r => (M2.displacementMoment M 1 r u).toReal) (max (2 * M.α) (2 + M.α)) ∧
      Tendsto (fun r => (M2.displacementMoment M 1 r u).toReal / r ^ (2 * M.α)) atTop (𝓝 A) ∧
      Tendsto (fun r => (M2.displacementMoment M 1 r u).toReal /
        (r ^ M.α * (M.cutMoment 1 r).toReal)) atTop
        (𝓝 (A * (M.betaCrit : ℝ) / M.α)) := by
  have hβR : 0 < (M.betaCrit : ℝ) := PowerLawI42.betaCrit_pos_of_uncutMean_eq_top M htop
  have hβ : 0 < M.betaCrit := by exact_mod_cast hβR
  obtain ⟨R, δ, f', hR, hFm, hδerr, hf'm, hAC, hae, hode, hasym⟩ :=
    hInt
  obtain ⟨Rp, hRp, hpos⟩ :=
    PercLib.CriticalLRP.I52CaseOne.exists_displacementMoment_one_pos_tail M hsub htop hu
  let F : ℝ → ℝ := fun r => (M2.displacementMoment M 1 r u).toReal
  let Q : ℝ := M2.DirectionalCovariance.sourceBallMoment M.S u
  let c : ℝ := M.α ^ 2 / (M.betaCrit : ℝ)
  let H : ℝ → ℝ := Gyration.driver M.α c Q
  let a : ℝ := 2 * M.α
  let b : ℝ := 2 + M.α
  have ha : 0 < a := by dsimp [a]; linarith [M.hα]
  have hba : b < a := by dsimp [a, b]; linarith
  have hQ : 0 < Q := M2.DirectionalCovariance.sourceBallMoment_pos M.S (by
    have hd := M.hd
    omega) hu
  have hc : 0 < c := div_pos (sq_pos_of_pos M.hα) hβR
  have hcQ : 0 < c * Q := mul_pos hc hQ
  have hHm : Measurable H := Gyration.measurable_driver (by linarith [M.hα])
  have hHpos : ∀ x : ℝ, 0 < x → 0 < H x := Gyration.driver_pos hcQ
  have hHrv : RegularlyVaryingAtTop H b := Gyration.driver_rv hcQ.ne'
  have hD : RVPosData H b := RVPosData.of (by dsimp [b]; linarith [M.hα]) hHm hHrv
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
  obtain ⟨hrv₀, hf0⟩ := I52CaseOne.Analysis.subdominant_driver_properties_ae
    hD ha hba hr₀ hDr₀ hHpos hF₀pos hF₀m hf'm hAC₀ hae₀ hδerr.1.1 hδerr.2 hδ1 hode₀
  have hratioRV : RegularlyVaryingAtTop (fun r => H r / F₀ r) (b - a) := by
    have h := hHrv.mul hrv₀.inv
    have hidx : b + -a = b - a := by ring
    rw [hidx] at h
    simpa [div_eq_mul_inv] using h
  have hratioLog : IsLogErrorFunction (fun r => H r / F₀ r) :=
    isLogErrorFunction_of_regularlyVarying (by dsimp [a, b]; linarith)
      (hHm.div hF₀m) hratioRV
  let g₀ : ℝ → ℝ := fun r => a⁻¹ * (H r / F₀ r)
  have hg₀ : IsLogErrorFunction g₀ := isLogErrorFunction_const_mul hratioLog a⁻¹
  have hprod : IsLogErrorFunction (fun r => δ r * g₀ r) :=
    CornerSafe.isLogErrorFunction_mul_right_bounded hg₀ hδerr.1.1 hδ1
  let E : ℝ → ℝ := fun r => δ r - (g₀ r - δ r * g₀ r)
  have hEm : Measurable E := hδerr.1.1.sub (hg₀.1.1.sub (hδerr.1.1.mul hg₀.1.1))
  have hEerr : IsLogErrorFunction E := by
    have hmain := isLogErrorFunction_add hδerr
      (isLogErrorFunction_neg (isLogErrorFunction_add hg₀ (isLogErrorFunction_neg hprod)))
    apply isLogErrorFunction_congr hmain _ hEm
    filter_upwards with r
    dsimp [E]
    ring
  have hEode : ∀ᵐ x ∂(volume.restrict (Ici r₀)),
      f' x = a * (1 - E x) * F₀ x / x := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
    rw [hode₀ x hx]
    dsimp [E, g₀]
    have hposx : F₀ x ≠ 0 := by
      by_cases hxr : r₀ ≤ x
      · simpa [F₀, hxr] using (hFpos x hxr).ne'
      · simpa [F₀, hxr] using (hFpos r₀ le_rfl).ne'
    field_simp [ha.ne', hposx]
    ring
  obtain ⟨A, hA, hlim₀⟩ := SecondMomentRV.tendsto_div_of_ae_linear_ode
    (f' := f') ha hr₀ hAC₀ (fun x hx => by
      by_cases hxr : r₀ ≤ x
      · exact (hFpos x hxr).trans_le (by simp [F₀, hxr])
      · simpa [F₀, hxr] using hFpos r₀ le_rfl) hae₀ hEode hEm hEerr.2 hEerr.1
  have hlim : Tendsto (fun r => F r / r ^ a) atTop (𝓝 A) := by
    apply hlim₀.congr'
    filter_upwards [eventually_ge_atTop r₀] with r hr
    simp [F₀, hr]
  have hFrv : RegularlyVaryingAtTop F a :=
    hrv₀.congr_of_eventuallyEq (by filter_upwards [eventually_ge_atTop r₀] with r hr; simp [F₀, hr])
  have hrv : RegularlyVaryingAtTop F (max a b) := by
    rw [max_eq_left hba.le]
    exact hFrv
  have hP := hfirst
  have hG : Tendsto (fun r => (M.cutMoment 1 r).toReal / r ^ M.α) atTop
      (𝓝 (M.α / (M.betaCrit : ℝ))) := by
    have hscaled := hP.const_mul (M.α / (M.betaCrit : ℝ))
    rw [mul_one] at hscaled
    apply hscaled.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hrpow : 0 < r ^ M.α := Real.rpow_pos_of_pos hr _
    simp only [SourceModelData.cutMassReal, SourceModelData.cutMassAt_zero_eq_cutMoment]
    field_simp [M.hα.ne', hβR.ne', hrpow.ne']
  have hnorm := Gyration.tendsto_xi2sq_of_gt hβR M.hα
    (show Tendsto (fun r => F r / r ^ (2 * M.α)) atTop (𝓝 A) from hlim) hG
  exact ⟨A, hA, hrv, hlim, hnorm⟩


/-- Source-faithful `α = 2` wrapper on HD. -/
theorem directional_two_of_HD (hreg : HD M)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    {u : Fin M.d → ℝ} (hu : u ≠ 0)
    (hLower : (M.Case2HD ∨ M.Case3HD) → I57Uniform.DirectionalGyrationLower M u)
    (hαeq : M.α = 2) :
    Analysis.RegularlyVaryingAtTop
        (fun r => (M2.displacementMoment M 1 r u).toReal) (max (2 * M.α) (2 + M.α)) ∧
      Tendsto (fun r => (M2.displacementMoment M 1 r u).toReal /
        (r ^ (4 : ℝ) * Real.log r)) atTop
        (𝓝 ((4 / (M.betaCrit : ℝ)) * M2.DirectionalCovariance.sourceBallMoment M.S u)) ∧
      Tendsto (fun r => (M2.displacementMoment M 1 r u).toReal /
        (r ^ (2 : ℝ) * Real.log r * (M.cutMoment 1 r).toReal)) atTop
        (𝓝 (2 * M2.DirectionalCovariance.sourceBallMoment M.S u)) := by
  exact directional_two_of_logErrorInterface M hsub htop hu hαeq
    (firstMoment_ratio_of_HD M hreg hsub htop)
    (I57Uniform.exists_i57_logError_interface_of_HD M hreg hsub htop hu hLower)

/-- Source-faithful `α > 2` wrapper on HD. -/
theorem directional_gt_of_HD (hreg : HD M)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    {u : Fin M.d → ℝ} (hu : u ≠ 0)
    (hLower : (M.Case2HD ∨ M.Case3HD) → I57Uniform.DirectionalGyrationLower M u)
    (hα2 : 2 < M.α) :
    ∃ A : ℝ, 0 < A ∧
      Analysis.RegularlyVaryingAtTop
        (fun r => (M2.displacementMoment M 1 r u).toReal) (max (2 * M.α) (2 + M.α)) ∧
      Tendsto (fun r => (M2.displacementMoment M 1 r u).toReal / r ^ (2 * M.α)) atTop (𝓝 A) ∧
      Tendsto (fun r => (M2.displacementMoment M 1 r u).toReal /
        (r ^ M.α * (M.cutMoment 1 r).toReal)) atTop
        (𝓝 (A * (M.betaCrit : ℝ) / M.α)) := by
  exact directional_gt_of_logErrorInterface M hsub htop hu hα2
    (firstMoment_ratio_of_HD M hreg hsub htop)
    (I57Uniform.exists_i57_logError_interface_of_HD M hreg hsub htop hu hLower)

/-- The `α < 2` directional package on all four HD+ alternatives. -/
theorem directional_lt_of_HDplus (hreg : HDplus M)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    {u : Fin M.d → ℝ} (hu : u ≠ 0)
    (hLower : (M.Case2HD ∨ M.Case3HD) → I57Uniform.DirectionalGyrationLower M u)
    (hDistinct : ((M.d : ℝ) = 3 * M.α ∧ (M.d : ℝ) < 6 ∧ Hydro M) →
      I54Boundary.DistinctSecondWindowLimit M u)
    (hα2 : M.α < 2) :
    Analysis.RegularlyVaryingAtTop
        (fun r => (M2.displacementMoment M 1 r u).toReal) (max (2 * M.α) (2 + M.α)) ∧
      Tendsto (fun r => (M2.displacementMoment M 1 r u).toReal / r ^ (2 + M.α)) atTop
        (𝓝 ((M.α ^ 2 / (M.betaCrit : ℝ)) *
          M2.DirectionalCovariance.sourceBallMoment M.S u / (2 - M.α))) ∧
      Tendsto (fun r => (M2.displacementMoment M 1 r u).toReal /
        (r ^ (2 : ℝ) * (M.cutMoment 1 r).toReal)) atTop
        (𝓝 (M.α / (2 - M.α) * M2.DirectionalCovariance.sourceBallMoment M.S u)) := by
  rcases I54Assembly.strict_or_boundary_of_hdplus_of_alpha_lt M hreg hα2 with hstrict | hb
  · exact I52CaseOne.SourceModelData.caseOne_directional_lt M hstrict hsub htop hu hα2
  · apply I54Boundary.boundary_directional_lt_of_secondWindow M hsub htop hb.1 hb.2.2 hu hα2
    exact I54Boundary.secondWindowLimit_of_distinct M u hsub htop hb.1 hb.2.2
      (hDistinct ⟨hb.1, hb.2.1, hb.2.2⟩)

/-- Every nonzero directional second moment has the source RV index on HD+. -/
theorem directional_regularlyVarying_of_HDplus (hreg : HDplus M)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    {u : Fin M.d → ℝ} (hu : u ≠ 0)
    (hLower : (M.Case2HD ∨ M.Case3HD) → I57Uniform.DirectionalGyrationLower M u)
    (hDistinct : ((M.d : ℝ) = 3 * M.α ∧ (M.d : ℝ) < 6 ∧ Hydro M) →
      I54Boundary.DistinctSecondWindowLimit M u) :
    Analysis.RegularlyVaryingAtTop
      (fun r => (M2.displacementMoment M 1 r u).toReal) (max (2 * M.α) (2 + M.α)) := by
  rcases lt_trichotomy M.α 2 with hlt | heq | hgt
  · exact (directional_lt_of_HDplus M hreg hsub htop hu hLower hDistinct hlt).1
  · exact (directional_two_of_HD M (hd_of_HDplus_of_two_le M hreg (by linarith [heq]))
      hsub htop hu hLower heq).1
  · obtain ⟨A, hA, hrv, hlim, hnorm⟩ := directional_gt_of_HD M
      (hd_of_HDplus_of_two_le M hreg hgt.le) hsub htop hu hLower hgt
    exact hrv

end SourceModelData
end PercLib.CriticalLRP.I52Uniform
