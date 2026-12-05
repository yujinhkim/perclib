module

public import PercLib.CriticalLRP.Analysis.Lemma_I_4_21
public import PercLib.CriticalLRP.Analysis.AEHigherMoments.Increment
public import PercLib.CriticalLRP.Analysis.AEHigherMoments.Defs

/-! # Lemma I.4.21 with absolute continuity and an a.e. derivative -/

/-!
# Higher-moment integrated Russo analysis: AE.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped Topology

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.unusedSectionVars false

namespace PercLib.CriticalLRP.Analysis.AEDriving

open PercLib.CriticalLRP.Analysis
open PercLib.CriticalLRP.Analysis.AE

/-- Shared error construction for a measurable displayed derivative.  The ODE
is an algebraic identity for this displayed function; differentiability is
needed only later, and only almost everywhere. -/
theorem exists_shared_error_of_tendsto_measurable {f f' h : ℝ → ℝ} {b r₀ : ℝ}
    (D : RVPosData h b) {a : ℝ} (ha : 0 < a)
    (hpos : ∀ x, 0 < x → 0 < h x) (hfpos : ∀ x, 0 < x → 0 < f x)
    (hfm : Measurable f) (hf'm : Measurable f')
    (hasym : Tendsto (fun r => f' r / ((a * f r + h r) / r)) atTop (𝓝 1)) :
    ∃ R₀ δ, r₀ ≤ R₀ ∧ 0 < R₀ ∧ 1 ≤ R₀ ∧ D.threshold ≤ R₀ ∧ Measurable δ ∧
      Tendsto δ atTop (𝓝 0) ∧ (∀ x, R₀ ≤ x → |δ x| ≤ 1) ∧
      ∀ x, R₀ ≤ x → f' x = (1 - δ x) * (a * f x + h x) / x := by
  let q : ℝ → ℝ := fun r => f' r / ((a * f r + h r) / r)
  have hqp : Tendsto q atTop (𝓝 1) := hasym
  have hraw0 : Tendsto (fun r => 1 - q r) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hqp
  let δ : ℝ → ℝ := (Ioi 0).indicator (fun r => 1 - q r)
  have hδm : Measurable δ := by
    apply Measurable.indicator _ measurableSet_Ioi
    exact measurable_const.sub (hf'm.div
      (((hfm.const_mul a).add D.measurable_f).div measurable_id))
  have hδ0 : Tendsto δ atTop (𝓝 0) := by
    apply hraw0.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    simp [δ, hx]
  have hode : ∀ x, 0 < x → f' x = (1 - δ x) * (a * f x + h x) / x := by
    intro x hx
    have hden : 0 < a * f x + h x := add_pos (mul_pos ha (hfpos x hx)) (hpos x hx)
    have hδx : δ x = 1 - f' x / ((a * f x + h x) / x) := by simp [δ, q, hx]
    rw [hδx]
    field_simp [hden, hx]
    ring
  obtain ⟨B, hB⟩ := Metric.tendsto_atTop.1 hδ0 1 one_pos
  let R₀ := max (max (max 1 D.threshold) B) r₀
  have hR₀1 : 1 ≤ R₀ := by
    dsimp [R₀]
    exact le_trans (le_max_left 1 D.threshold) (le_trans (le_max_left _ B) (le_max_left _ _))
  have hR₀D : D.threshold ≤ R₀ := by
    dsimp [R₀]
    exact le_trans (le_max_right 1 D.threshold) (le_trans (le_max_left _ B) (le_max_left _ _))
  have hR₀pos : 0 < R₀ := lt_of_lt_of_le one_pos hR₀1
  have hR₀B : B ≤ R₀ := le_trans (le_max_right (max 1 D.threshold) B) (le_max_left _ _)
  have hr₀R₀ : r₀ ≤ R₀ := le_max_right _ _
  refine ⟨R₀, δ, hr₀R₀, hR₀pos, hR₀1, hR₀D, hδm, hδ0, ?_, ?_⟩
  · intro x hx
    have hb := hB x (le_trans hR₀B hx)
    rw [Real.dist_eq, sub_zero] at hb
    linarith
  · intro x hx
    exact hode x (lt_of_lt_of_le hR₀pos hx)

/-- The normalized increment with only interval AC and an a.e. derivative. -/
theorem normalized_increment_of_driving_ode_ae {f f' h : ℝ → ℝ} {b : ℝ} {δ : ℝ → ℝ}
    (D : RVPosData h b) {a r₀ R : ℝ} (ha : 0 < a) (hr₀ : 0 < r₀) (hR : r₀ ≤ R)
    (_hrD : D.threshold ≤ r₀)
    (hac : AbsolutelyContinuousOnInterval f r₀ R)
    (hae : ∀ᵐ x ∂(volume.restrict (Icc r₀ R)), HasDerivAt f (f' x) x)
    (hδm : Measurable δ) (hδ1 : ∀ x, r₀ ≤ x → |δ x| ≤ 1)
    (hode : ∀ x, r₀ ≤ x → f' x = (1 - δ x) * (a * f x + h x) / x) :
    (f R * (powerExpWeight r₀ a δ R)⁻¹) - (f r₀ * (powerExpWeight r₀ a δ r₀)⁻¹) =
      ∫ s in r₀..R, (1 - δ s) * (h s / (s * powerExpWeight r₀ a δ s)) := by
  let w := powerExpWeight r₀ a δ
  let H : ℝ → ℝ := fun r => ∫ s in r₀..r, errorTail r₀ δ s / s
  let q : ℝ → ℝ := fun r => f r * (w r)⁻¹
  have hHint := intervalIntegrable_errorTail_div hr₀ hδm hδ1 r₀ R
  have hHac : AbsolutelyContinuousOnInterval H r₀ R :=
    hHint.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  obtain ⟨B, hB⟩ := hHac.exists_bound
  have hACexp : ∀ c : ℝ, AbsolutelyContinuousOnInterval (fun x => Real.exp (c * H x)) r₀ R := by
    intro c
    apply absolutelyContinuousOnInterval_exp_of_bound (B := |c| * B) (hHac.const_mul c)
    intro x hx
    have hb := hB x hx
    rw [Real.norm_eq_abs] at hb
    calc |c * H x| = |c| * |H x| := abs_mul _ _
      _ ≤ |c| * B := mul_le_mul_of_nonneg_left hb (abs_nonneg c)
  have hwAC : AbsolutelyContinuousOnInterval w r₀ R := by
    change AbsolutelyContinuousOnInterval (fun x => x ^ a * Real.exp (-(a * H x))) r₀ R
    have hfun : (fun x : ℝ => x ^ a * Real.exp (-(a * H x))) =
        (fun x : ℝ => x ^ a) * (fun x => Real.exp (-(a * H x))) := by rfl
    rw [hfun]
    exact (absolutelyContinuousOnInterval_rpow hr₀ hR (α := a)).mul
      (by simpa only [neg_mul] using hACexp (-a))
  have hwiAC : AbsolutelyContinuousOnInterval
      (fun x => x ^ (-a) * Real.exp (a * H x)) r₀ R :=
    (absolutelyContinuousOnInterval_rpow hr₀ hR (α := -a)).mul (hACexp a)
  have hwi : EqOn (fun x => x ^ (-a) * Real.exp (a * H x))
      (fun x => (w x)⁻¹) (uIcc r₀ R) := by
    intro x hx
    rw [uIcc_of_le hR] at hx
    have hx0 : 0 < x := lt_of_lt_of_le hr₀ hx.1
    change x ^ (-a) * Real.exp (a * H x) = (x ^ a * Real.exp (-(a * H x)))⁻¹
    calc x ^ (-a) * Real.exp (a * H x)
        = (x ^ a)⁻¹ * (Real.exp (-(a * H x)))⁻¹ := by
          rw [Real.rpow_neg hx0.le]
          congr 1
          field_simp [Real.exp_ne_zero]
          rw [← Real.exp_add]
          simp
      _ = (x ^ a * Real.exp (-(a * H x)))⁻¹ := by rw [mul_inv_rev]; ring
  have hqAC : AbsolutelyContinuousOnInterval q r₀ R := by
    apply (hac.mul hwiAC).congr
    intro x hx
    dsimp [q]
    exact congrArg (fun z => f x * z) (hwi hx)
  have hae' : ∀ᵐ x, x ∈ Icc r₀ R → HasDerivAt f (f' x) x :=
    (ae_restrict_iff' measurableSet_Icc).mp hae
  have hqderiv : ∀ᵐ x, x ∈ Ioc r₀ R →
      deriv q x = (1 - δ x) * (h x / (x * w x)) := by
    filter_upwards [ae_hasDerivAt_powerExpWeight ha hr₀ hR hδm hδ1, hae'] with x hw hf
    intro hxmem
    have hxpos : 0 < x := lt_of_lt_of_le hr₀ hxmem.1.le
    have hwpos : 0 < w x := by
      dsimp [w, powerExpWeight]
      exact mul_pos (Real.rpow_pos_of_pos hxpos a) (Real.exp_pos _)
    have hw' := hw hxmem
    have hq := (hf ⟨hxmem.1.le, hxmem.2⟩).mul (hw'.inv hwpos.ne')
    have hqd : deriv q x = f' x * (w x)⁻¹ +
        f x * (-(a * (1 - δ x) * w x / x) / (w x) ^ 2) := hq.deriv
    rw [hqd, hode x hxmem.1.le]
    field_simp [hxpos.ne', hwpos.ne']
    ring
  calc (f R * (powerExpWeight r₀ a δ R)⁻¹) - (f r₀ * (powerExpWeight r₀ a δ r₀)⁻¹)
      = ∫ s in r₀..R, deriv q s := hqAC.integral_deriv_eq_sub.symm
    _ = ∫ s in r₀..R, (1 - δ s) * (h s / (s * powerExpWeight r₀ a δ s)) := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards [hqderiv] with x hx
        intro hxmem
        exact hx (by rwa [uIoc_of_le hR] at hxmem)

theorem tendsto_div_of_driving_ode_ae {f f' h : ℝ → ℝ} {b : ℝ} {δ : ℝ → ℝ}
    (D : RVPosData h b)
    {a r₀ : ℝ} (ha : 0 < a) (hab : a < b) (hr₀ : 0 < r₀) (hr₀1 : 1 ≤ r₀)
    (hrD : D.threshold ≤ r₀)
    (hac : AbsolutelyContinuousOnTail f r₀)
    (hae : AeHasDerivAtOnTail f f' r₀)
    (hδm : Measurable δ) (hδ0 : Tendsto δ atTop (𝓝 0))
    (hδ1 : ∀ x, r₀ ≤ x → |δ x| ≤ 1)
    (hode : ∀ x, r₀ ≤ x → f' x = (1 - δ x) * (a * f x + h x) / x) :
    Tendsto (fun r => f r / h r) atTop (𝓝 (1 / (b - a))) := by
  let w := powerExpWeight r₀ a δ
  let v : ℝ → ℝ := fun s => h s / w s
  let g : ℝ → ℝ := fun s => v s / s
  let q : ℝ → ℝ := fun r => f r * (w r)⁻¹
  have hwrv : RegularlyVaryingAtTop w a := regularlyVarying_powerExpWeight ha hr₀ hδm hδ0 hδ1
  have hwm : Measurable w := measurable_powerExpWeight hr₀ hδm hδ1
  have hwpos : ∀ s, 0 < s → 0 < w s := by
    intro s hs
    dsimp [w, powerExpWeight]
    exact mul_pos (Real.rpow_pos_of_pos hs a) (Real.exp_pos _)
  have hvrv : RegularlyVaryingAtTop v (b - a) := by
    have h := D.rv.mul hwrv.inv
    have hidx : b + -a = b - a := by ring
    rw [hidx] at h
    simpa [v, div_eq_mul_inv] using h
  have hvm : Measurable v := D.measurable_f.div hwm
  have hvpos : ∀ᶠ s in atTop, 0 < v s := by
    filter_upwards [eventually_ge_atTop r₀] with s hs
    exact div_pos (D.pos_above s (le_trans hrD hs)) (hwpos s (lt_of_lt_of_le hr₀ hs))
  have hgrv : RegularlyVaryingAtTop g (b - a - 1) := by
    have h := hvrv.mul (regularlyVaryingAtTop_rpow 1).inv
    have hidx : b - a + -1 = b - a - 1 := by ring
    rw [hidx] at h
    simpa [g, v, div_eq_mul_inv, Real.rpow_one] using h
  have hgm : Measurable g := hvm.div measurable_id
  have hgp : ∀ᶠ s in atTop, 0 < g s := by
    filter_upwards [hvpos, eventually_gt_atTop (0 : ℝ)] with s hs hs0
    exact div_pos hs hs0
  have hwcont : ContinuousOn w (Ici r₀) := by
    intro s hs
    have hs0 : 0 < s := lt_of_lt_of_le hr₀ hs
    have he : ContinuousAt (fun r => Real.exp (-(a * ∫ t in r₀..r, errorTail r₀ δ t / t))) s := by
      apply Real.continuous_exp.continuousAt.comp
      exact ((continuous_errorIntegral hr₀ hδm hδ1).continuousAt.const_mul a).neg
    change ContinuousWithinAt
      (fun r => r ^ a * Real.exp (-(a * ∫ t in r₀..r, errorTail r₀ δ t / t)))
      (Ici r₀) s
    have hfun : (fun r : ℝ => r ^ a * Real.exp (-(a * ∫ t in r₀..r, errorTail r₀ δ t / t))) =
        (fun r : ℝ => r ^ a) *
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
      rw [Real.norm_eq_abs, abs_of_pos (D.pos_above s (le_trans hrD hx |>.trans hs.1))]
      exact hC s (le_trans hrD hx |>.trans hs.1) hs.2
    have hIc : IntegrableOn h (Icc x y) volume :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hxy (by simp)).1 hh
    have hcont : ContinuousOn (fun s => (s * w s)⁻¹) (Icc x y) := by
      apply (continuousOn_id.mul (hwcont.mono (fun s hs => le_trans hx hs.1))).inv₀
      intro s hs
      have hs0 : 0 < s := (lt_of_lt_of_le hr₀ hx).trans_le hs.1
      exact (mul_pos hs0 (hwpos s hs0)).ne'
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hxy (by simp)]
    simpa [g, v, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using
      hIc.mul_continuousOn hcont isCompact_Icc
  have hK : Tendsto (fun r => (∫ s in r₀..r, (1 - δ s) * g s) / (r * g r))
      atTop (𝓝 (1 / (b - a))) := by
    have hk := tendsto_mul_one_sub_karamata_integral_tail (by linarith : -1 < b - a - 1)
      hr₀ hr₀1 hgm hgrv hgp (fun x y hx hxy => hgint x y hx hxy)
      hδm hδ0 (fun x hx => hδ1 x hx)
    convert hk using 1; ring
  have hvD : RVPosData v (b - a) := RVPosData.of (by linarith) hvm hvrv hvpos
  have hvinf : Tendsto v atTop atTop := hvD.tendsto_atTop_self
  have hq0 : Tendsto (fun r => q r₀ / (r * g r)) atTop (𝓝 0) := by
    have hq0' : Tendsto (fun r => q r₀ / v r) atTop (𝓝 0) := by
      have hi := hvinf.inv_tendsto_atTop.const_mul (q r₀)
      simpa [div_eq_mul_inv] using hi
    apply hq0'.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    dsimp [g]
    field_simp [hr.ne']
  have hinc : ∀ᶠ r in atTop, q r - q r₀ = ∫ s in r₀..r, (1 - δ s) * g s := by
    filter_upwards [eventually_ge_atTop r₀] with r hr
    simpa [q, g, v, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      normalized_increment_of_driving_ode_ae (D := D) (a := a) (r₀ := r₀) (R := r)
        ha hr₀ hr hrD (hac r hr) (ae_restrict_Icc_of_ae_restrict_Ici hae) hδm hδ1 hode
  have hqdiff : Tendsto (fun r => (q r - q r₀) / (r * g r)) atTop (𝓝 (1 / (b - a))) := by
    apply hK.congr'
    filter_upwards [hinc] with r hr
    rw [hr]
  have hq : Tendsto (fun r => q r / (r * g r)) atTop (𝓝 (1 / (b - a))) := by
    have hl := hqdiff.add hq0
    rw [add_zero] at hl
    apply hl.congr'
    filter_upwards [hgp, eventually_gt_atTop (0 : ℝ)] with r hr hr0
    field_simp
    ring
  apply hq.congr'
  filter_upwards [hvpos, hgp, eventually_ge_atTop r₀] with r hv hg hr
  have hrpos : 0 < r := lt_of_lt_of_le hr₀ hr
  have hw := hwpos r hrpos
  have hhr := D.pos_above r (le_trans hrD hr)
  have hrg : r * g r = v r := by dsimp [g]; field_simp [hrpos.ne']
  calc q r / (r * g r) = q r / v r := by rw [hrg]
    _ = f r / h r := by dsimp [q, v]; field_simp [hw.ne', hhr.ne']

/-- Lemma I.4.21 in ratio form, with interval absolute continuity and an
almost-everywhere derivative on a positive tail. -/
theorem lemma_I_4_21_tendsto_of_ae {f f' h : ℝ → ℝ} {b r₀ : ℝ}
    (D : RVPosData h b) {a : ℝ} (ha : 0 < a) (hab : a < b)
    (hpos : ∀ x, 0 < x → 0 < h x) (hfpos : ∀ x, 0 < x → 0 < f x)
    (hfm : Measurable f) (hf'm : Measurable f')
    (hac : AbsolutelyContinuousOnTail f r₀) (hae : AeHasDerivAtOnTail f f' r₀)
    (hasym : Tendsto (fun r => f' r / ((a * f r + h r) / r)) atTop (𝓝 1)) :
    Tendsto (fun r => f r / (h r / (b - a))) atTop (𝓝 1) := by
  obtain ⟨R₀, δ, hr₀R₀, hR₀, hR₀1, hRD, hδm, hδ0, hδ1, hode⟩ :=
    exists_shared_error_of_tendsto_measurable D ha hpos hfpos hfm hf'm hasym
  have hac' : AbsolutelyContinuousOnTail f R₀ := by
    intro R hR
    refine AbsolutelyContinuousOnInterval.mono (hac R (le_trans hr₀R₀ hR)) ?_
    rw [uIcc_of_le hR, uIcc_of_le (le_trans hr₀R₀ hR)]
    exact Icc_subset_Icc hr₀R₀ le_rfl
  have hae' : AeHasDerivAtOnTail f f' R₀ :=
    ae_mono (Measure.restrict_mono (fun _ hx => le_trans hr₀R₀ hx) le_rfl) hae
  have hlim := tendsto_div_of_driving_ode_ae D ha hab hR₀ hR₀1 hRD
    hac' hae' hδm hδ0 hδ1 hode
  have hmul := hlim.const_mul (b - a)
  have hne : b - a ≠ 0 := ne_of_gt (sub_pos.mpr hab)
  have hmul' : (b - a) * (1 / (b - a)) = 1 := by field_simp [hne]
  rw [hmul'] at hmul
  apply hmul.congr'
  filter_upwards [D.rv.1] with r hr
  field_simp [hr, hne]

/-- Regular variation from the a.e. form of Lemma I.4.21. -/
theorem lemma_I_4_21_regularlyVarying_of_ae {f f' h : ℝ → ℝ} {b r₀ : ℝ}
    (D : RVPosData h b) {a : ℝ} (ha : 0 < a) (hab : a < b)
    (hpos : ∀ x, 0 < x → 0 < h x) (hfpos : ∀ x, 0 < x → 0 < f x)
    (hfm : Measurable f) (hf'm : Measurable f')
    (hac : AbsolutelyContinuousOnTail f r₀) (hae : AeHasDerivAtOnTail f f' r₀)
    (hasym : Tendsto (fun r => f' r / ((a * f r + h r) / r)) atTop (𝓝 1)) :
    RegularlyVaryingAtTop f b := by
  have hne : b - a ≠ 0 := ne_of_gt (sub_pos.mpr hab)
  have hGrv : RegularlyVaryingAtTop (fun r => h r / (b - a)) b := by
    constructor
    · filter_upwards [D.rv.1] with r hr
      exact div_ne_zero hr hne
    · intro l hl
      apply (D.rv.2 l hl).congr'
      filter_upwards [D.rv.1] with r hr
      field_simp [hr, hne]
  exact RegularlyVaryingAtTop.of_tendsto_div hGrv
    (lemma_I_4_21_tendsto_of_ae D ha hab hpos hfpos hfm hf'm hac hae hasym)

#print axioms exists_shared_error_of_tendsto_measurable
#print axioms normalized_increment_of_driving_ode_ae
#print axioms tendsto_div_of_driving_ode_ae
#print axioms lemma_I_4_21_tendsto_of_ae
#print axioms lemma_I_4_21_regularlyVarying_of_ae

end PercLib.CriticalLRP.Analysis.AEDriving
