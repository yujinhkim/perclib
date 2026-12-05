module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I52Uniform.Directional
public import PercLib.CriticalLRP.Analysis.GyrationMoments.I53.Basic

/-! # Vanishing-error spatial ODE assembly for Proposition I.5.3

The critical-driver theorem below is the a.e. form of Lemma I.5.5 at `a = b`.
It uses compact absolute continuity and a genuine derivative almost everywhere,
with only a measurable vanishing error; logarithmic integrability is not needed
for regular variation or negligibility of the driver. -/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.style.multiGoal false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public section

noncomputable section

open Filter Set MeasureTheory Real
open scoped Topology ENNReal NNReal BigOperators

namespace PercLib.CriticalLRP.I53Uniform

open PercLib.CriticalLRP Orchestration
open Analysis Analysis.Gyration Analysis.AE
open I513.CoefficientAssembly I57CaseOneODE

/-- Critical-driver Lemma I.5.5 with an a.e. derivative and vanishing error. -/
theorem critical_driver_properties_ae {f f' h δ : ℝ → ℝ} {a b r₀ : ℝ}
    (D : RVPosData h b) (hab : b = a) (ha : 0 < a) (hr₀ : 0 < r₀)
    (hrD : D.threshold ≤ r₀) (hpos : ∀ x, 0 < x → 0 < h x)
    (hfpos : ∀ x, 0 < x → 0 < f x) (hfm : Measurable f) (hf'm : Measurable f')
    (hac : AbsolutelyContinuousOnTail f r₀) (hae : AeHasDerivAtOnTail f f' r₀)
    (hδm : Measurable δ) (hδ0 : Tendsto δ atTop (𝓝 0))
    (hδ1 : ∀ x, r₀ ≤ x → |δ x| ≤ 1)
    (hode : ∀ x, r₀ ≤ x → f' x = (1 - δ x) * (a * f x + h x) / x) :
    RegularlyVaryingAtTop f a ∧ Tendsto (fun r => h r / f r) atTop (𝓝 0) ∧
      Tendsto (fun r => f' r / (a * f r / r)) atTop (𝓝 1) := by
  subst b
  let w := powerExpWeight r₀ a δ
  let v : ℝ → ℝ := fun s => h s / w s
  let g : ℝ → ℝ := fun s => v s / s
  let F : ℝ → ℝ := fun s => (1 - δ s) * g s
  let q : ℝ → ℝ := fun r => f r * (w r)⁻¹
  have hwrv : RegularlyVaryingAtTop w a :=
    regularlyVarying_powerExpWeight ha hr₀ hδm hδ0 hδ1
  have hwm : Measurable w := measurable_powerExpWeight hr₀ hδm hδ1
  have hwpos : ∀ s, 0 < s → 0 < w s := by
    intro s hs
    dsimp [w, powerExpWeight]
    exact mul_pos (Real.rpow_pos_of_pos hs a) (Real.exp_pos _)
  have hvrv : RegularlyVaryingAtTop v 0 := by
    have hh := D.rv.mul hwrv.inv
    have hidx : a + -a = 0 := by ring
    rw [hidx] at hh
    simpa [v, div_eq_mul_inv] using hh
  have hvm : Measurable v := D.measurable_f.div hwm
  have hvpos : ∀ x, r₀ ≤ x → 0 < v x := by
    intro x hx
    exact div_pos (D.pos_above x (hrD.trans hx)) (hwpos x (hr₀.trans_le hx))
  have hgm : Measurable g := hvm.div measurable_id
  have hwcont : ContinuousOn w (Ici r₀) := by
    intro s hs
    have hs0 : 0 < s := hr₀.trans_le hs
    have he : ContinuousAt (fun r => Real.exp (-(a * ∫ t in r₀..r, errorTail r₀ δ t / t))) s := by
      apply Real.continuous_exp.continuousAt.comp
      exact ((continuous_errorIntegral hr₀ hδm hδ1).continuousAt.const_mul a).neg
    change ContinuousWithinAt
      (fun r => r ^ a * Real.exp (-(a * ∫ t in r₀..r, errorTail r₀ δ t / t))) (Ici r₀) s
    have hfun : (fun r : ℝ => r ^ a * Real.exp (-(a * ∫ t in r₀..r, errorTail r₀ δ t / t))) =
        (fun r => r ^ a) * (fun r => Real.exp (-(a * ∫ t in r₀..r, errorTail r₀ δ t / t))) := by rfl
    rw [hfun]
    exact ((Real.continuousAt_rpow_const s a (Or.inl hs0.ne')).mul he).continuousWithinAt
  have hgint : ∀ x y : ℝ, r₀ ≤ x → x ≤ y → IntervalIntegrable g volume x y := by
    intro x y hx hxy
    obtain ⟨C, hC⟩ := D.bddAbove_Icc y
    have hh : IntervalIntegrable h volume x y := by
      apply intervalIntegrable_of_bound D.measurable_f.aestronglyMeasurable
      filter_upwards [ae_restrict_mem measurableSet_uIcc] with s hs
      rw [uIcc_of_le hxy] at hs
      rw [Real.norm_eq_abs, abs_of_pos (hpos s (hr₀.trans_le (hx.trans hs.1)))]
      exact hC s ((hrD.trans hx).trans hs.1) hs.2
    have hIc : IntegrableOn h (Icc x y) volume :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hxy (by finiteness)).1 hh
    have hcont : ContinuousOn (fun s => (s * w s)⁻¹) (Icc x y) := by
      apply (continuousOn_id.mul (hwcont.mono (fun s hs => hx.trans hs.1))).inv₀
      intro s hs
      have hs0 : 0 < s := (hr₀.trans_le hx).trans_le hs.1
      exact (mul_pos hs0 (hwpos s hs0)).ne'
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hxy (by simp)]
    simpa [g, v, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using
      hIc.mul_continuousOn hcont isCompact_Icc
  have hFint_of_le : ∀ x y : ℝ, r₀ ≤ x → x ≤ y → IntervalIntegrable F volume x y := by
    intro x y hx hxy
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hxy (by simp)]
    have hgi : IntegrableOn g (Icc x y) volume :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hxy (by simp)).1 (hgint x y hx hxy)
    have hmae : AEStronglyMeasurable (fun s => 1 - δ s) (volume.restrict (Icc x y)) :=
      (measurable_const.sub hδm).aestronglyMeasurable
    have hbdd : ∀ᵐ s ∂(volume.restrict (Icc x y)), ‖1 - δ s‖ ≤ 2 := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      have hd := hδ1 s (hx.trans hs.1)
      calc ‖1 - δ s‖ = |1 - δ s| := Real.norm_eq_abs _
        _ ≤ |1| + |δ s| := abs_sub _ _
        _ ≤ 2 := by rw [abs_one]; linarith
    exact hgi.bdd_mul hmae hbdd
  have hFint : ∀ x y : ℝ, r₀ ≤ x → r₀ ≤ y → IntervalIntegrable F volume x y := by
    intro x y hx hy
    rcases le_total x y with hxy | hyx
    · exact hFint_of_le x y hx hxy
    · exact (hFint_of_le y x hy hyx).symm
  have hqinc : ∀ R, r₀ ≤ R → q R - q r₀ = ∫ s in r₀..R, F s := by
    intro R hR
    simpa [q, F, g, v, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      Analysis.AEDriving.normalized_increment_of_driving_ode_ae
        (D := D) (a := a) (r₀ := r₀) (R := R) ha hr₀ hR hrD (hac R hR)
        (Analysis.AE.ae_restrict_Icc_of_ae_restrict_Ici hae) hδm hδ1 hode
  have hq₀ : 0 < q r₀ := by
    dsimp [q]
    exact mul_pos (hfpos r₀ hr₀) (inv_pos.mpr (hwpos r₀ hr₀))
  obtain ⟨hqv, hvq, hqrv⟩ := critical_primitive_properties hr₀ hvm hvrv hvpos
    hδ0 hδ1 (fun x hx => rfl) hFint hq₀ hqinc
  have hwprod : RegularlyVaryingAtTop (fun r => w r * q r) a := by
    simpa using hwrv.mul hqrv
  have hfrv : RegularlyVaryingAtTop f a := hwprod.congr_of_eventuallyEq (by
    filter_upwards [hwrv.1] with r hr
    dsimp [q]
    field_simp [hr])
  have hf0 : Tendsto (fun r => h r / f r) atTop (𝓝 0) := by
    apply hvq.congr'
    filter_upwards [eventually_ge_atTop r₀] with r hr
    have hw := (hwpos r (hr₀.trans_le hr)).ne'
    have hh := (D.pos_above r (hrD.trans hr)).ne'
    dsimp [v, q]
    field_simp
  refine ⟨hfrv, hf0, ?_⟩
  have htotal : Tendsto (fun r => (a * f r + h r) / (a * f r)) atTop (𝓝 1) := by
    have hz : Tendsto (fun r => 1 + a⁻¹ * (h r / f r)) atTop (𝓝 1) := by
      simpa using (hf0.const_mul a⁻¹).const_add 1
    apply hz.congr'
    filter_upwards [hfrv.1] with r hr
    field_simp [ha.ne', hr]
  have hterm : Tendsto (fun r => (1 - δ r) * ((a * f r + h r) / (a * f r)))
      atTop (𝓝 1) := by
    have hd := (tendsto_const_nhds (x := (1 : ℝ))).sub hδ0
    have hm := hd.mul htotal
    simpa using hm
  apply hterm.congr'
  filter_upwards [eventually_ge_atTop r₀, hfrv.1] with r hr hfr
  have hrpos : 0 < r := hr₀.trans_le hr
  rw [hode r hr]
  field_simp [ha.ne', hfr, hrpos.ne']


/-- Regular variation and the I.5.3 divergence for one nonzero direction.  The
interface is the exact vanishing-error output of the marginal-Hydro I.5.7 proof. -/
theorem spatial_package_of_exactErrorInterface (M : SourceModelData)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    {u : Fin M.d → ℝ} (hu : u ≠ 0) (hα2 : 2 ≤ M.α)
    (hInt : ∃ (R : ℝ) (δ f' : ℝ → ℝ), 0 < R ∧
      Measurable (fun r => (M2.displacementMoment M 1 r u).toReal) ∧
      Measurable δ ∧ Tendsto δ atTop (𝓝 0) ∧ Measurable f' ∧
      (∀ b : ℝ, R ≤ b → AbsolutelyContinuousOnInterval
        (fun r => (M2.displacementMoment M 1 r u).toReal) R b) ∧
      (∀ᵐ x ∂(volume.restrict (Set.Ici R)),
        HasDerivAt (fun r => (M2.displacementMoment M 1 r u).toReal) (f' x) x) ∧
      (∀ r : ℝ, f' r = (1 - δ r) * sourceLeading M u r) ∧
      Tendsto (fun r => f' r / sourceLeading M u r) atTop (𝓝 1)) :
    RegularlyVaryingAtTop (fun r => (M2.displacementMoment M 1 r u).toReal) (2 * M.α) ∧
      Tendsto (fun r => (M2.displacementMoment M 1 r u).toReal / r ^ (M.α + 2))
        atTop atTop := by
  have hβR : 0 < (M.betaCrit : ℝ) := PowerLawI42.betaCrit_pos_of_uncutMean_eq_top M htop
  obtain ⟨R, δ, f', hR, hFm, hδm, hδzero, hf'm, hAC, hae, hode, hasym⟩ := hInt
  obtain ⟨Rp, hRp, hpos⟩ :=
    I52CaseOne.exists_displacementMoment_one_pos_tail M hsub htop hu
  let F : ℝ → ℝ := fun r => (M2.displacementMoment M 1 r u).toReal
  let Q : ℝ := M2.DirectionalCovariance.sourceBallMoment M.S u
  let c : ℝ := M.α ^ 2 / (M.betaCrit : ℝ)
  let H : ℝ → ℝ := Gyration.driver M.α c Q
  let a : ℝ := 2 * M.α
  let b : ℝ := 2 + M.α
  have ha : 0 < a := by dsimp [a]; linarith [M.hα]
  have hba : b ≤ a := by dsimp [a, b]; linarith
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
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hδzero 1 one_pos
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
  have hbase : RegularlyVaryingAtTop F₀ a ∧ Tendsto (fun r => H r / F₀ r) atTop (𝓝 0) := by
    rcases hα2.eq_or_lt with heq | hgt
    · have hαeq : M.α = 2 := heq.symm
      have hab : b = a := by dsimp [a, b]; rw [hαeq]; norm_num
      have hac' : AbsolutelyContinuousOnTail F₀ r₀ := hAC₀
      have hcritical := critical_driver_properties_ae hD hab ha hr₀ hDr₀
        hHpos hF₀pos hF₀m hf'm hac' hae₀ hδm hδzero hδ1 hode₀
      exact ⟨hcritical.1, hcritical.2.1⟩
    · have hba' : b < a := by dsimp [a, b]; linarith
      exact I52CaseOne.Analysis.subdominant_driver_properties_ae hD ha hba' hr₀ hDr₀
        hHpos hF₀pos hF₀m hf'm hAC₀ hae₀ hδm hδzero hδ1 hode₀
  have hrv : RegularlyVaryingAtTop F a :=
    hbase.1.congr_of_eventuallyEq (by
      filter_upwards [eventually_ge_atTop r₀] with r hr
      simp [F₀, hr])
  have hd0gt : Tendsto (fun r => H r / F₀ r) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hbase.2
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact div_pos (hHpos r hr) (hF₀pos r hr)
  have hinv := hd0gt.inv_tendsto_nhdsGT_zero
  have hmul := hinv.const_mul_atTop hcQ
  have htop₀ : Tendsto (fun r : ℝ => F₀ r / r ^ (M.α + 2)) atTop atTop := by
    apply hmul.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hrpow : 0 < r ^ (2 + M.α) := Real.rpow_pos_of_pos hr (2 + M.α)
    change c * Q * (H r / F₀ r)⁻¹ = F₀ r / r ^ (M.α + 2)
    rw [show M.α + 2 = 2 + M.α by ring]
    dsimp [H, Gyration.driver]
    field_simp [hcQ.ne', (hF₀pos r hr).ne', hrpow.ne']
  refine ⟨by simpa [a, F] using hrv, ?_⟩
  apply htop₀.congr'
  filter_upwards [eventually_ge_atTop r₀] with r hr
  simp [F₀, F, hr]

/-- Finite sums of eventually positive regularly varying functions with a common
index are regularly varying with that index.  No common slowly varying limit is
assumed. -/
theorem regularlyVaryingAtTop_sum {ι : Type*} [Fintype ι] [Nonempty ι]
    (f : ι → ℝ → ℝ) (a : ℝ)
    (hpos : ∀ i, ∀ᶠ r : ℝ in atTop, 0 < f i r)
    (hrv : ∀ i, RegularlyVaryingAtTop (f i) a) :
    RegularlyVaryingAtTop (fun r => ∑ i, f i r) a := by
  classical
  let i0 : ι := Classical.choice (inferInstance : Nonempty ι)
  have hposall : ∀ᶠ r : ℝ in atTop, ∀ i, 0 < f i r := Filter.eventually_all.mpr hpos
  constructor
  · filter_upwards [hposall] with r hr
    exact (Finset.sum_pos (fun i _ => hr i)
      ⟨i0, Finset.mem_univ i0⟩).ne'
  · intro l hl
    have hscale : Tendsto (fun r : ℝ => l * r) atTop atTop :=
      (tendsto_const_mul_atTop_of_pos hl).2 tendsto_id
    have hdiff (i : ι) : Tendsto (fun r : ℝ => f i (l * r) / f i r - l ^ a)
        atTop (𝓝 0) := by
      simpa using (hrv i).2 l hl |>.sub_const (l ^ a)
    have hsumzero : Tendsto (fun r : ℝ => ∑ i, |f i (l * r) / f i r - l ^ a|)
        atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ (fun i _ => (hdiff i).abs)
    have hbound : ∀ᶠ r : ℝ in atTop,
        |(∑ i, f i (l * r)) / (∑ i, f i r) - l ^ a| ≤
          ∑ i, |f i (l * r) / f i r - l ^ a| := by
      filter_upwards [hposall] with r hr
      have hS : 0 < ∑ i, f i r := Finset.sum_pos (fun i _ => hr i)
        ⟨i0, Finset.mem_univ i0⟩
      have hid : (∑ i, f i (l * r)) / (∑ i, f i r) - l ^ a =
          ∑ i, (f i r / (∑ j, f j r)) * (f i (l * r) / f i r - l ^ a) := by
        let S : ℝ := ∑ i, f i r
        calc
          (∑ i, f i (l * r)) / (∑ i, f i r) - l ^ a =
              (∑ i, f i (l * r)) / S - (∑ i, f i r) / S * l ^ a := by
            dsimp [S]
            rw [div_self hS.ne']
            ring
          _ = ∑ i, (f i (l * r) / S - (f i r / S) * l ^ a) := by
            rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_mul, ← Finset.sum_div]
          _ = _ := by
            apply Finset.sum_congr rfl
            intro i hi
            dsimp [S]
            field_simp [(hr i).ne', hS.ne']
      rw [hid]
      calc
        |∑ i, (f i r / (∑ j, f j r)) * (f i (l * r) / f i r - l ^ a)| ≤
            ∑ i, |(f i r / (∑ j, f j r)) * (f i (l * r) / f i r - l ^ a)| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i, |f i (l * r) / f i r - l ^ a| := by
          apply Finset.sum_le_sum
          intro i hi
          rw [abs_mul, abs_of_pos (div_pos (hr i) hS)]
          have hw : f i r / (∑ j, f j r) ≤ 1 :=
            (div_le_iff₀ hS).2 (by
              simpa using Finset.single_le_sum (fun j _ => (hr j).le) (Finset.mem_univ i))
          calc
            (f i r / (∑ j, f j r)) * |f i (l * r) / f i r - l ^ a| ≤
                1 * |f i (l * r) / f i r - l ^ a| :=
              mul_le_mul_of_nonneg_right hw (abs_nonneg _)
            _ = _ := one_mul _
    have habszero : Tendsto
        (fun r : ℝ => |(∑ i, f i (l * r)) / (∑ i, f i r) - l ^ a|)
        atTop (𝓝 0) := squeeze_zero'
      (by filter_upwards with r; exact abs_nonneg _) hbound hsumzero
    have hzero : Tendsto (fun r : ℝ => (∑ i, f i (l * r)) / (∑ i, f i r) - l ^ a)
        atTop (𝓝 0) := (tendsto_zero_iff_abs_tendsto_zero _).2 habszero
    simpa using hzero.const_add (l ^ a)

end PercLib.CriticalLRP.I53Uniform
