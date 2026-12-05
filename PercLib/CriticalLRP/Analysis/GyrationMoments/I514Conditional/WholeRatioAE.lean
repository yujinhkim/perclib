module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.LaplaceAE.AsymptoticDriver.Main

/-! # A whole-ratio driven ODE on an absolutely continuous tail -/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.style.longLine false
set_option linter.style.multiGoal false
set_option linter.unusedSectionVars false

@[expose] public section

open Filter Set MeasureTheory
open scoped Topology

namespace PercLib.CriticalLRP.I514

open PercLib.CriticalLRP.Analysis
open PercLib.CriticalLRP.EvenMoment

noncomputable section

/-- Restrict a tail a.e. derivative statement to a later tail. -/
theorem ae_tail_mono {r₀ r₁ : ℝ} {F f' : ℝ → ℝ} (hr : r₀ ≤ r₁)
    (h : ∀ᵐ r ∂(volume.restrict (Ici r₀)), HasDerivAt F (f' r) r) :
    ∀ᵐ r ∂(volume.restrict (Ici r₁)), HasDerivAt F (f' r) r :=
  ae_restrict_of_ae_restrict_of_subset (Ici_subset_Ici.mpr hr) h

theorem normalized_increment_of_driving_ode_ae {f f' h δ : ℝ → ℝ} {b : ℝ}
    (D : RVPosData h b)
    {a r₀ R : ℝ} (ha : 0 < a) (hr₀ : 0 < r₀) (hR : r₀ ≤ R)
    (_hrD : D.threshold ≤ r₀)
    (hac : AbsolutelyContinuousOnInterval f r₀ R)
    (hae : ∀ᵐ x ∂(volume.restrict (Ici r₀)), HasDerivAt f (f' x) x)
    (hδm : Measurable δ) (hδ1 : ∀ x, r₀ ≤ x → |δ x| ≤ 1)
    (hode : ∀ x, r₀ ≤ x → f' x = (1 - δ x) * (a * f x + h x) / x) :
    (f R * (powerExpWeight r₀ a δ R)⁻¹) - (f r₀ * (powerExpWeight r₀ a δ r₀)⁻¹) =
      ∫ s in r₀..R, (1 - δ s) * (h s / (s * powerExpWeight r₀ a δ s)) := by
  let w := powerExpWeight r₀ a δ
  let H : ℝ → ℝ := fun r => ∫ s in r₀..r, errorTail r₀ δ s / s
  let q : ℝ → ℝ := fun r => f r * (w r)⁻¹
  have hHac : AbsolutelyContinuousOnInterval H r₀ R :=
    (intervalIntegrable_errorTail_div hr₀ hδm hδ1 r₀ R).absolutelyContinuousOnInterval_intervalIntegral
      left_mem_uIcc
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
  have hfAC : AbsolutelyContinuousOnInterval f r₀ R := hac
  have hwi : EqOn (fun x => x ^ (-a) * Real.exp (a * H x))
      (fun x => (w x)⁻¹) (uIcc r₀ R) := by
    intro x hx
    rw [uIcc_of_le hR] at hx
    have hx0 : 0 < x := lt_of_lt_of_le hr₀ hx.1
    change x ^ (-a) * Real.exp (a * H x) =
      (x ^ a * Real.exp (-(a * H x)))⁻¹
    calc x ^ (-a) * Real.exp (a * H x)
        = (x ^ a)⁻¹ * (Real.exp (-(a * H x)))⁻¹ := by
          rw [Real.rpow_neg hx0.le]
          congr 1
          field_simp [Real.exp_ne_zero]
          rw [← Real.exp_add]
          simp
      _ = (x ^ a * Real.exp (-(a * H x)))⁻¹ := by rw [mul_inv_rev]; ring
  have hqAC : AbsolutelyContinuousOnInterval q r₀ R := by
    apply (hfAC.mul hwiAC).congr
    intro x hx
    dsimp [q]
    exact congrArg (fun z => f x * z) (hwi hx)
  have hqderiv : ∀ᵐ x, x ∈ Ioc r₀ R →
      deriv q x = (1 - δ x) * (h x / (x * w x)) := by
    have hfae : ∀ᵐ x, x ∈ Ici r₀ → HasDerivAt f (f' x) x :=
      (ae_restrict_iff' measurableSet_Ici).1 hae
    filter_upwards [ae_hasDerivAt_powerExpWeight ha hr₀ hR hδm hδ1, hfae] with x hx hf
    intro hxmem
    have hxpos : 0 < x := lt_of_lt_of_le hr₀ hxmem.1.le
    have hwpos : 0 < w x := by
      dsimp [w, powerExpWeight]
      exact mul_pos (Real.rpow_pos_of_pos hxpos a) (Real.exp_pos _)
    have hw := hx hxmem
    have hq := (hf hxmem.1.le).mul (hw.inv hwpos.ne')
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

theorem tendsto_div_of_shared_error_ae {f f' h δ : ℝ → ℝ} {b : ℝ}
    (D : RVPosData h b)
    {a r₀ : ℝ} (ha : 0 < a) (hab : a < b) (hr₀ : 0 < r₀) (hr₀1 : 1 ≤ r₀)
    (hrD : D.threshold ≤ r₀)
    (hac : ∀ R, r₀ ≤ R → AbsolutelyContinuousOnInterval f r₀ R)
    (hae : ∀ᵐ x ∂(volume.restrict (Ici r₀)), HasDerivAt f (f' x) x)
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
    change ContinuousWithinAt (fun r => r ^ a * Real.exp (-(a * ∫ t in r₀..r, errorTail r₀ δ t / t))) (Ici r₀) s
    have hfun : (fun r : ℝ => r ^ a * Real.exp (-(a * ∫ t in r₀..r, errorTail r₀ δ t / t))) =
        (fun r : ℝ => r ^ a) * (fun r => Real.exp (-(a * ∫ t in r₀..r, errorTail r₀ δ t / t))) := by rfl
    rw [hfun]
    exact ((Real.continuousAt_rpow_const s a (Or.inl hs0.ne')).mul he).continuousWithinAt
  have hgint : ∀ x y : ℝ, r₀ ≤ x → x ≤ y → IntervalIntegrable g volume x y := by
    intro x y hx hxy
    obtain ⟨C, hC⟩ := D.bddAbove_Icc y
    have hh : IntervalIntegrable h volume x y := by
      apply intervalIntegrable_of_bound D.measurable_f.aestronglyMeasurable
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
    simpa [g, v, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hIc.mul_continuousOn hcont isCompact_Icc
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
        ha hr₀ hr hrD (hac r hr) hae hδm hδ1 hode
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


/-- The whole-ratio driven ODE, with no every-attained-corner derivative
hypothesis.  The measurable error is constructed from the given ratio. -/
theorem tendsto_div_of_whole_ratio_ae {f f' h : ℝ → ℝ} {b : ℝ}
    (D : RVPosData h b) {a r₀ : ℝ} (ha : 0 < a) (hab : a < b)
    (hr₀ : 0 < r₀) (hr₀1 : 1 ≤ r₀) (hrD : D.threshold ≤ r₀)
    (hfnonneg : ∀ r, 0 ≤ f r) (hfm : Measurable f) (hf'm : Measurable f')
    (hac : ∀ R, r₀ ≤ R → AbsolutelyContinuousOnInterval f r₀ R)
    (hae : ∀ᵐ r ∂(volume.restrict (Ici r₀)), HasDerivAt f (f' r) r)
    (hratio : Tendsto (fun r => f' r / ((a * f r + h r) / r)) atTop (𝓝 1)) :
    Tendsto (fun r => f r / (h r / (b - a))) atTop (𝓝 1) := by
  let q : ℝ → ℝ := fun r => f' r / ((a * f r + h r) / r)
  let δ : ℝ → ℝ := fun r => 1 - q r
  have hqm : Measurable q := by
    exact hf'm.div (((measurable_const.mul hfm).add D.measurable_f).div measurable_id)
  have hδm : Measurable δ := measurable_const.sub hqm
  have hδ0 : Tendsto δ atTop (𝓝 0) := by
    have ht : Tendsto q atTop (𝓝 1) := hratio
    simpa [δ] using (tendsto_const_nhds (x := (1 : ℝ))).sub ht
  obtain ⟨B, hB⟩ := Metric.tendsto_atTop.1 hδ0 1 one_pos
  let r₁ := max r₀ B
  have hr₁ : r₀ ≤ r₁ := le_max_left _ _
  have hr₁pos : 0 < r₁ := hr₀.trans_le hr₁
  have hr₁one : 1 ≤ r₁ := hr₀1.trans hr₁
  have hr₁D : D.threshold ≤ r₁ := hrD.trans hr₁
  have hδ1 : ∀ x, r₁ ≤ x → |δ x| ≤ 1 := by
    intro x hx
    have hb := hB x ((le_max_right r₀ B).trans hx)
    rw [Real.dist_eq, sub_zero] at hb
    exact hb.le
  have hode : ∀ x, r₁ ≤ x → f' x =
      (1 - δ x) * (a * f x + h x) / x := by
    intro x hx
    have hx0 : 0 < x := hr₁pos.trans_le hx
    have hxD : D.threshold ≤ x := hr₁D.trans hx
    have hnum : 0 < a * f x + h x :=
      add_pos_of_nonneg_of_pos (mul_nonneg ha.le (hfnonneg x)) (D.pos_above x hxD)
    dsimp [δ, q]
    field_simp [hnum.ne', hx0.ne']
    ring
  have hac₁ : ∀ R, r₁ ≤ R → AbsolutelyContinuousOnInterval f r₁ R := by
    intro R hR
    exact (hac R (hr₁.trans hR)).mono (by
      intro x hx
      rw [uIcc_of_le hR] at hx
      rw [uIcc_of_le (hr₁.trans hR)]
      exact Icc_subset_Icc hr₁ le_rfl hx)
  have hlim := tendsto_div_of_shared_error_ae D ha hab hr₁pos hr₁one hr₁D
    hac₁ (ae_tail_mono hr₁ hae) hδm hδ0 hδ1 hode
  have hmul := hlim.const_mul (b - a)
  have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  rw [show (b - a) * (1 / (b - a)) = 1 by field_simp] at hmul
  apply hmul.congr'
  filter_upwards [D.rv.1] with r hr
  field_simp [hr, hne]

end
end PercLib.CriticalLRP.I514

#print axioms PercLib.CriticalLRP.I514.ae_tail_mono
#print axioms PercLib.CriticalLRP.I514.normalized_increment_of_driving_ode_ae
#print axioms PercLib.CriticalLRP.I514.tendsto_div_of_shared_error_ae
#print axioms PercLib.CriticalLRP.I514.tendsto_div_of_whole_ratio_ae
