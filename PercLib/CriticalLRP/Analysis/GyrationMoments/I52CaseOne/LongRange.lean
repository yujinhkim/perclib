module
public import PercLib.CriticalLRP.Analysis.GyrationMoments.I52CaseOne.ShortRange
public import PercLib.CriticalLRP.Analysis.Lemma_I_5_5
public import PercLib.CriticalLRP.VolumeMoments.FirstMoment.CornerSafe

/-! Case 1 of Proposition I.5.2 in the regime `α > 2`. -/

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
open Analysis
open Analysis.Gyration
open Analysis.AE

namespace Analysis

/-- The subdominant-driver case of I.5.5 with compact absolute continuity and
an a.e. derivative.  The exact displayed error is supplied directly. -/
theorem subdominant_driver_properties_ae {f f' h δ : ℝ → ℝ} {a b r₀ : ℝ}
    (D : RVPosData h b) (ha : 0 < a) (hab : b < a) (hr₀ : 0 < r₀)
    (hrD : D.threshold ≤ r₀) (hpos : ∀ x, 0 < x → 0 < h x)
    (hfpos : ∀ x, 0 < x → 0 < f x) (hfm : Measurable f) (hf'm : Measurable f')
    (hac : AbsolutelyContinuousOnTail f r₀) (hae : AeHasDerivAtOnTail f f' r₀)
    (hδm : Measurable δ) (hδ0 : Tendsto δ atTop (𝓝 0))
    (hδ1 : ∀ x, r₀ ≤ x → |δ x| ≤ 1)
    (hode : ∀ x, r₀ ≤ x → f' x = (1 - δ x) * (a * f x + h x) / x) :
    RegularlyVaryingAtTop f a ∧ Tendsto (fun r => h r / f r) atTop (𝓝 0) := by
  let w := powerExpWeight r₀ a δ
  let v : ℝ → ℝ := fun s => h s / w s
  let g : ℝ → ℝ := fun s => v s / s
  let T : ℝ → ℝ := (Ioi r₀).indicator g
  let q : ℝ → ℝ := fun r => f r * (w r)⁻¹
  have hr₀pos : 0 < r₀ := hr₀
  have hwrv : RegularlyVaryingAtTop w a := regularlyVarying_powerExpWeight ha hr₀ hδm hδ0 hδ1
  have hwm : Measurable w := measurable_powerExpWeight hr₀ hδm hδ1
  have hwpos : ∀ s, 0 < s → 0 < w s := by
    intro s hs
    dsimp [w, powerExpWeight]
    exact mul_pos (Real.rpow_pos_of_pos hs a) (Real.exp_pos _)
  have hvr : RegularlyVaryingAtTop v (b - a) := by
    have hh := D.rv.mul hwrv.inv
    have hidx : b + -a = b - a := by ring
    rw [hidx] at hh
    simpa [v, div_eq_mul_inv] using hh
  have hvm : Measurable v := D.measurable_f.div hwm
  have hgrv : RegularlyVaryingAtTop g (b - a - 1) := by
    have hh := hvr.mul (regularlyVaryingAtTop_rpow 1).inv
    have hidx : b - a + -1 = b - a - 1 := by ring
    rw [hidx] at hh
    simpa [g, v, div_eq_mul_inv, Real.rpow_one] using hh
  have hgm : Measurable g := hvm.div measurable_id
  have hgp : ∀ᶠ s in atTop, 0 < g s := by
    filter_upwards [eventually_ge_atTop r₀] with s hs
    exact div_pos (div_pos (hpos s (lt_of_lt_of_le hr₀ hs)) (hwpos s (lt_of_lt_of_le hr₀ hs)))
      (lt_of_lt_of_le hr₀ hs)
  have hwcont : ContinuousOn w (Ici r₀) := by
    intro s hs
    have hs0 : 0 < s := lt_of_lt_of_le hr₀ hs
    have he : ContinuousAt (fun r => Real.exp (-(a * ∫ t in r₀..r, errorTail r₀ δ t / t))) s := by
      apply Real.continuous_exp.continuousAt.comp
      exact ((continuous_errorIntegral hr₀ hδm hδ1).continuousAt.const_mul a).neg
    change ContinuousWithinAt
      (fun r => r ^ a * Real.exp (-(a * ∫ t in r₀..r, errorTail r₀ δ t / t))) (Ici r₀) s
    have hfun : (fun r : ℝ => r ^ a * Real.exp (-(a * ∫ t in r₀..r, errorTail r₀ δ t / t))) =
        (fun r => r ^ a) *
          (fun r => Real.exp (-(a * ∫ t in r₀..r, errorTail r₀ δ t / t))) := by rfl
    rw [hfun]
    exact ((Real.continuousAt_rpow_const s a (Or.inl hs0.ne')).mul he).continuousWithinAt
  have hgint : ∀ x y : ℝ, r₀ ≤ x → x ≤ y → IntervalIntegrable g volume x y := by
    intro x y hx hxy
    obtain ⟨C, hC⟩ := D.bddAbove_Icc y
    have hh : IntervalIntegrable h volume x y := by
      refine intervalIntegrable_of_bound (C := C) D.measurable_f.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_uIcc] with s hs
      rw [uIcc_of_le hxy] at hs
      rw [Real.norm_eq_abs, abs_of_pos (hpos s (lt_of_lt_of_le hr₀ (le_trans hx hs.1)))]
      exact hC s (le_trans hrD hx |>.trans hs.1) hs.2
    have hIc : IntegrableOn h (Icc x y) volume :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hxy (by finiteness)).1 hh
    have hcont : ContinuousOn (fun s => (s * w s)⁻¹) (Icc x y) := by
      apply (continuousOn_id.mul (hwcont.mono (fun s hs => le_trans hx hs.1))).inv₀
      intro s hs
      have hs0 : 0 < s := (lt_of_lt_of_le hr₀ hx).trans_le hs.1
      exact (mul_pos hs0 (hwpos s hs0)).ne'
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hxy (by simp)]
    simpa [g, v, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using
      hIc.mul_continuousOn hcont isCompact_Icc
  have hTloc : LocallyIntegrableOn T (Ioi 0) :=
    locallyIntegrableOn_indicator_Ioi_of_intervalIntegrable hgint
  have hTrv : RegularlyVaryingAtTop T (b - a - 1) := by
    simpa [T] using regularlyVarying_indicator_Ioi hgrv
  have hTm : Measurable T := hgm.indicator measurableSet_Ioi
  have hbase : IntegrableOn T (Ioi r₀) :=
    integrableOn_Ioi_of_regularlyVarying (by linarith : b - a - 1 < -1) hTm hTloc hTrv r₀ hr₀
  have hdom : IntegrableOn (fun s => 2 * ‖T s‖) (Ioi r₀) := hbase.norm.const_mul 2
  have hbound : ∀ x, r₀ < x → ‖(1 - δ x) * g x‖ ≤ 2 * ‖T x‖ := by
    intro x hx
    have hd := hδ1 x hx.le
    have hfac : |1 - δ x| ≤ 2 := by
      calc |1 - δ x| ≤ |1| + |δ x| := abs_sub _ _
        _ ≤ 2 := by rw [abs_one]; linarith
    rw [show T x = g x by simp [T, hx]]
    calc ‖(1 - δ x) * g x‖ = |1 - δ x| * ‖g x‖ := norm_mul _ _
      _ ≤ 2 * ‖g x‖ := mul_le_mul_of_nonneg_right hfac (norm_nonneg _)
  have hweighted : IntegrableOn (fun s => (1 - δ s) * g s) (Ioi r₀) := by
    apply Integrable.mono' hdom ((measurable_const.sub hδm).mul hgm).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    simpa only [Pi.sub_apply, Pi.one_apply, Pi.mul_apply, Real.norm_eq_abs, abs_mul,
      abs_of_pos (show (0 : ℝ) < 2 by norm_num), abs_of_nonneg (norm_nonneg _)] using hbound x hx
  have hlimint : Tendsto (fun r => ∫ s in r₀..r, (1 - δ s) * g s) atTop
      (𝓝 (∫ s in Ioi r₀, (1 - δ s) * g s)) :=
    intervalIntegral_tendsto_integral_Ioi r₀ hweighted tendsto_id
  have hqinc : ∀ᶠ R in atTop, q R - q r₀ = ∫ s in r₀..R, (1 - δ s) * g s := by
    filter_upwards [eventually_ge_atTop r₀] with R hR
    simpa [q, g, v, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      Analysis.AEDriving.normalized_increment_of_driving_ode_ae
        (D := D) (a := a) (r₀ := r₀) (R := R) ha hr₀ hR hrD (hac R hR)
        (ae_restrict_Icc_of_ae_restrict_Ici hae) hδm hδ1 hode
  have hlimq : Tendsto q atTop (𝓝 (q r₀ + ∫ s in Ioi r₀, (1 - δ s) * g s)) := by
    have hdiff : Tendsto (fun r => q r - q r₀) atTop (𝓝 (∫ s in Ioi r₀, (1 - δ s) * g s)) :=
      hlimint.congr' (by filter_upwards [hqinc] with r hr; exact hr.symm)
    simpa using hdiff.const_add (q r₀)
  have hq0 : 0 < q r₀ := by
    dsimp [q]
    exact mul_pos (hfpos r₀ hr₀) (inv_pos.mpr (hwpos r₀ hr₀))
  have hgpos : ∀ s, 0 < s → 0 < g s := by
    intro s hs
    exact div_pos (div_pos (hpos s hs) (hwpos s hs)) hs
  have htail : 0 ≤ ∫ s in Ioi r₀, (1 - δ s) * g s := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : r₀ < s := hs
    have hd := (abs_le.1 (hδ1 s hs0.le)).2
    have hs_pos : 0 < s := lt_of_lt_of_le hr₀ (le_of_lt hs)
    exact mul_nonneg (sub_nonneg.mpr hd) (hgpos s hs_pos).le
  have hqpos : 0 < q r₀ + ∫ s in Ioi r₀, (1 - δ s) * g s :=
    add_pos_of_pos_of_nonneg hq0 htail
  have hqrv : RegularlyVaryingAtTop q 0 := regularlyVarying_of_tendsto_pos hqpos hlimq
  have hwprod : RegularlyVaryingAtTop (fun r => w r * q r) a := by
    simpa using hwrv.mul hqrv
  have hfrv : RegularlyVaryingAtTop f a := hwprod.congr_of_eventuallyEq (by
    filter_upwards [hwrv.1] with r hr
    dsimp [q]
    field_simp [hr])
  have hf0 : Tendsto (fun r => h r / f r) atTop (𝓝 0) := by
    have hratio : RegularlyVaryingAtTop (fun r => h r / f r) (b - a) := by
      have hd := D.rv.mul hfrv.inv
      have hi : b + -a = b - a := by ring
      rw [hi] at hd
      simpa [div_eq_mul_inv] using hd
    exact (isLogErrorFunction_of_regularlyVarying (by linarith : b - a < 0)
      (D.measurable_f.div hfm) hratio).2
  exact ⟨hfrv, hf0⟩

end Analysis

open I513.CoefficientAssembly I57CaseOneODE

namespace SourceModelData

variable (M : SourceModelData)

/-- The directional I.5.2(3) power limit and its normalization by `r^α χ`.
The limiting coefficient is produced by the ODE, not assumed. -/
theorem caseOne_directional_gt (h3α : 3 * M.α < (M.d : ℝ))
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    {u : Fin M.d → ℝ} (hu : u ≠ 0) (hα2 : 2 < M.α) :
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
  have hnorm := Gyration.tendsto_xi2sq_of_gt hβR M.hα
    (show Tendsto (fun r => F r / r ^ (2 * M.α)) atTop (𝓝 A) from hlim) hG
  exact ⟨A, hA, hrv, hlim, hnorm⟩

end SourceModelData
end PercLib.CriticalLRP.I52CaseOne
