/-
Accepted and independently rebuilt from Ultramath `smx52mqyn`, member `m7`.
Production review base `2aa944bc412e387592af74a505c0c93eb3896598`;
reviewed scratch source `.ultramath/smx52mqyn/m7/Basic.lean`.

Brownian stopped-density packet for Hutchcroft (I.5.43), swarm smx52mqyn/m7.
Production base: e2d8db9dc6fd4e35cfa4ab1ca013ca41ffd21944.
No production file is modified by this packet.
-/
module

public import PercLib.CriticalLRP.LevyAnalysis.BrownianHeat.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Explicit real Brownian time-mixture densities

For a positive-time measure `ρ`, we integrate the literal real Gaussian heat
density in time and prove that this function is a density of the corresponding
time-space Gaussian pushforward. This is the actual real one-dimensional
Brownian carrier used by `brownianResolvent`; it is not a generic RN wrapper.
-/

set_option autoImplicit false
set_option linter.hashCommand false

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology Pointwise MeasureTheory Convolution

namespace PercLib.CriticalLRP.LevyAnalysis

/-- The characteristic function of the actual positive-time exponential clock,
with its positive rate and unnormalised total mass retained. -/
theorem charFun_brownianResolventTime {a : ℝ} (ha : 0 < a) (u : ℝ) :
    charFun (brownianResolventTime a) u = ((a : ℂ) - (u : ℂ) * Complex.I)⁻¹ := by
  let _ : IsFiniteMeasure (brownianResolventTime a) := isFiniteMeasure_brownianResolventTime ha
  rw [charFun_apply_real, integral_brownianResolventTime]
  have hcombine : ∀ t : ℝ,
      ((Real.exp (-(a * t)) : ℝ) : ℂ) * Complex.exp ((u : ℂ) * (t : ℂ) * Complex.I) =
        Complex.exp ((-(a : ℂ) + (u : ℂ) * Complex.I) * (t : ℂ)) := by
    intro t
    push_cast
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi (fun t _ => hcombine t)]
  rw [integral_exp_mul_complex_Ioi (a := -(a : ℂ) + (u : ℂ) * Complex.I)
    (by simpa using ha) 0]
  rw [show -(a : ℂ) + (u : ℂ) * Complex.I = -((a : ℂ) - (u : ℂ) * Complex.I) by ring]
  simp only [neg_sub, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  simp only [div_eq_mul_inv, neg_mul, one_mul]
  rw [show (u : ℂ) * Complex.I - (a : ℂ) = -((a : ℂ) - (u : ℂ) * Complex.I) by ring,
    inv_neg, neg_neg]

/-- Differentiation of the exponential-clock integral in its real rate.  The
local bound is the integrable function `t * exp (-t/2)` on the positive axis. -/
theorem hasDerivAt_integral_clockExp (u : ℝ) :
    HasDerivAt (fun a : ℝ => ∫ t in Ioi (0 : ℝ),
      Complex.exp ((-(a : ℂ) + (u : ℂ) * Complex.I) * (t : ℂ)))
    (∫ t in Ioi (0 : ℝ), -(t : ℂ) *
      Complex.exp ((-(1 : ℂ) + (u : ℂ) * Complex.I) * (t : ℂ))) 1 := by
  let F : ℝ → ℝ → ℂ := fun a t =>
    Complex.exp ((-(a : ℂ) + (u : ℂ) * Complex.I) * (t : ℂ))
  let F' : ℝ → ℝ → ℂ := fun a t => -(t : ℂ) * F a t
  have hs : Ioo (1 / 2 : ℝ) (3 / 2) ∈ 𝓝 (1 : ℝ) :=
    isOpen_Ioo.mem_nhds ⟨by norm_num, by norm_num⟩
  have hF_meas : ∀ᶠ a in 𝓝 (1 : ℝ),
      AEStronglyMeasurable (F a) (volume.restrict (Ioi (0 : ℝ))) := by
    filter_upwards [] with a
    exact (by fun_prop)
  have hF_int : Integrable (F 1) (volume.restrict (Ioi (0 : ℝ))) := by
    exact integrableOn_exp_mul_complex_Ioi (a := -(1 : ℂ) + (u : ℂ) * Complex.I)
      (by simp) 0
  have hF'_meas : AEStronglyMeasurable (F' 1) (volume.restrict (Ioi (0 : ℝ))) := by
    exact (by fun_prop)
  have hbound : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), ∀ a ∈ Ioo (1 / 2 : ℝ) (3 / 2),
      ‖F' a t‖ ≤ t * Real.exp (-(1 / 2 : ℝ) * t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have htpos : 0 < t := mem_Ioi.mp ht
    intro a ha
    have hre : ((-(a : ℂ) + (u : ℂ) * Complex.I) * (t : ℂ)).re = -(a * t) := by
      simp [Complex.mul_re]
    simp only [F', F, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos ht, Complex.norm_exp, hre]
    apply mul_le_mul_of_nonneg_left _ ht.le
    apply Real.exp_le_exp.mpr
    have ha' : 1 / 2 < a := ha.1
    have hmul := mul_lt_mul_of_pos_right ha' htpos
    nlinarith
  have hbound_int : Integrable (fun t : ℝ => t * Real.exp (-(1 / 2 : ℝ) * t))
      (volume.restrict (Ioi (0 : ℝ))) := by
    change IntegrableOn (fun t : ℝ => t * Real.exp (-(1 / 2 : ℝ) * t)) (Ioi (0 : ℝ)) volume
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow
      (p := (1 : ℝ)) (s := (1 : ℝ)) (b := (1 / 2 : ℝ))
      (by norm_num) (by norm_num) (by norm_num)
    simpa only [Real.rpow_one, neg_mul] using h
  have hdiff : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), ∀ a ∈ Ioo (1 / 2 : ℝ) (3 / 2),
      HasDerivAt (fun b => F b t) (F' a t) a := by
    filter_upwards [] with t
    intro a _ha
    have hlin : HasDerivAt (fun b : ℝ => (-(b : ℂ) + (u : ℂ) * Complex.I) * (t : ℂ))
        (-(t : ℂ)) a := by
      convert (((hasDerivAt_id a).ofReal_comp.neg.add_const ((u : ℂ) * Complex.I)).mul_const
        (t : ℂ)) using 1 <;> simp
    have hexp := hlin.cexp
    dsimp [F, F']
    convert hexp using 1
    ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int hF'_meas
    hbound hbound_int hdiff).2

/-- The real-rate derivative of the exponential clock's characteristic function,
computed from its explicit rational formula on `0 < a`. -/
theorem hasDerivAt_charFun_brownianResolventTime_rate (u : ℝ) :
    HasDerivAt (fun a : ℝ => charFun (brownianResolventTime a) u)
      (-(((1 : ℂ) - (u : ℂ) * Complex.I)⁻¹ ^ 2)) 1 := by
  have hlin : HasDerivAt (fun a : ℝ => (a : ℂ) - (u : ℂ) * Complex.I) 1 1 := by
    convert (hasDerivAt_id (1 : ℝ)).ofReal_comp.sub_const ((u : ℂ) * Complex.I) using 1
    simp
  have hne : (1 : ℂ) - (u : ℂ) * Complex.I ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    simp at hr
  have hrational : HasDerivAt (fun a : ℝ => ((a : ℂ) - (u : ℂ) * Complex.I)⁻¹)
      (-(((1 : ℂ) - (u : ℂ) * Complex.I)⁻¹ ^ 2)) 1 := by
    convert hlin.inv hne using 1
    norm_num [neg_div, one_div, inv_pow]
  apply hrational.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with a ha
  rw [charFun_brownianResolventTime ha u]

/-- The characteristic function of the actual Gamma(2,1) clock.  It is obtained
by differentiating the exponential clock in the rate, not asserted from its
name or from a mass projection. -/
theorem charFun_gammaTwoTime (u : ℝ) :
    charFun gammaTwoTime u = ((1 : ℂ) - (u : ℂ) * Complex.I)⁻¹ ^ 2 := by
  have hd := hasDerivAt_integral_clockExp u
  have hc := hasDerivAt_charFun_brownianResolventTime_rate u
  have heq : (fun a : ℝ => ∫ t in Ioi (0 : ℝ),
      Complex.exp ((-(a : ℂ) + (u : ℂ) * Complex.I) * (t : ℂ))) =
      (fun a : ℝ => charFun (brownianResolventTime a) u) := by
    funext a
    rw [charFun_apply_real, integral_brownianResolventTime]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t _ht
    push_cast
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [heq] at hd
  have hder := hd.unique hc
  rw [charFun_apply_real, integral_gammaTwoTime]
  have hcongr : (∫ t in Ioi (0 : ℝ), ((t * Real.exp (-t) : ℝ) : ℂ) *
      Complex.exp ((u : ℂ) * (t : ℂ) * Complex.I)) =
      -(∫ t in Ioi (0 : ℝ), -(t : ℂ) *
        Complex.exp ((-(1 : ℂ) + (u : ℂ) * Complex.I) * (t : ℂ))) := by
    rw [← integral_neg]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t _ht
    push_cast
    rw [mul_assoc, ← Complex.exp_add]
    ring_nf
  rw [hcongr, hder, neg_neg]

/-- The exponential clock convolved with itself is exactly the production
Gamma(2,1) time measure. -/
theorem brownianResolventTime_one_conv :
    brownianResolventTime 1 ∗ brownianResolventTime 1 = gammaTwoTime := by
  let _ : IsFiniteMeasure (brownianResolventTime 1) :=
    isFiniteMeasure_brownianResolventTime zero_lt_one
  let _ : IsFiniteMeasure gammaTwoTime := isFiniteMeasure_gammaTwoTime
  apply Measure.ext_of_charFun
  funext u
  rw [charFun_conv, charFun_gammaTwoTime,
    charFun_brownianResolventTime zero_lt_one]
  norm_num [pow_two]

/-- The pointwise `ENNReal` heat density integrated against a time measure. -/
noncomputable def gaussianTimeMixtureDensity (ρ : Measure ℝ) (x : ℝ) : ℝ≥0∞ :=
  ∫⁻ t, gaussianPDF 0 t.toNNReal x ∂ρ

lemma measurable_gaussianPDF_time_space :
    Measurable (fun p : ℝ × ℝ => gaussianPDF 0 p.1.toNNReal p.2) := by
  unfold gaussianPDF
  fun_prop

lemma measurable_gaussianTimeMixtureDensity (ρ : Measure ℝ) [SFinite ρ] :
    Measurable (gaussianTimeMixtureDensity ρ) := by
  unfold gaussianTimeMixtureDensity
  have h : Measurable (Function.uncurry
      (fun (x : ℝ) (t : ℝ) => gaussianPDF 0 t.toNNReal x)) := by
    change Measurable ((fun p : ℝ × ℝ => gaussianPDF 0 p.1.toNNReal p.2) ∘ Prod.swap)
    exact measurable_gaussianPDF_time_space.comp measurable_swap
  exact h.lintegral_prod_right

lemma ae_pos_brownianResolventTime (a : ℝ) :
    ∀ᵐ t : ℝ ∂brownianResolventTime a, 0 < t := by
  exact (withDensity_absolutelyContinuous _ _).ae_le
    (ae_restrict_mem measurableSet_Ioi)

lemma ae_pos_gammaTwoTime : ∀ᵐ t : ℝ ∂gammaTwoTime, 0 < t := by
  exact (withDensity_absolutelyContinuous _ _).ae_le
    (ae_restrict_mem measurableSet_Ioi)

/-- Scaling the standard real Gaussian by `√t` gives the heat law of variance `t`. -/
lemma map_sqrt_smul_gaussianReal_zero_one {t : ℝ} (ht : 0 < t) :
    Measure.map (Real.sqrt t • ·) (gaussianReal 0 1) = gaussianReal 0 t.toNNReal := by
  have h := gaussianReal_map_const_mul (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) (Real.sqrt t)
  rw [show (Real.sqrt t • ·) = (Real.sqrt t * ·) by
    funext x
    rfl]
  rw [h]
  congr 2
  · simp
  · apply NNReal.eq
    simp [Real.sq_sqrt ht.le, Real.coe_toNNReal _ ht.le]

/-- Tonelli identifies the explicit time integral as a density of the actual
time-space Gaussian mixture whenever zero time is null. -/
theorem gaussianTimeMixture_eq_withDensity (ρ : Measure ℝ) [SFinite ρ]
    (hρ : ∀ᵐ t : ℝ ∂ρ, 0 < t) :
    (ρ.prod (gaussianReal 0 1)).map (fun p : ℝ × ℝ => Real.sqrt p.1 • p.2) =
      volume.withDensity (gaussianTimeMixtureDensity ρ) := by
  ext s hs
  rw [Measure.map_apply measurable_expGaussianMixture_map hs,
    Measure.prod_apply (measurable_expGaussianMixture_map hs),
    withDensity_apply _ hs]
  calc
    (∫⁻ t, (gaussianReal 0 1) ((fun p : ℝ × ℝ => Real.sqrt p.1 • p.2) ∘
        (fun x : ℝ => (t, x)) ⁻¹' s) ∂ρ) =
        ∫⁻ (t : ℝ), (∫⁻ (x : ℝ) in s, gaussianPDF 0 t.toNNReal x) ∂ρ := by
      refine lintegral_congr_ae (μ := ρ)
        (f := fun t : ℝ => (gaussianReal 0 1)
          (((fun p : ℝ × ℝ => Real.sqrt p.1 • p.2) ∘ fun x : ℝ => (t, x)) ⁻¹' s))
        (g := fun t : ℝ => ∫⁻ (x : ℝ) in s, gaussianPDF 0 t.toNNReal x) ?_
      filter_upwards [hρ] with t ht
      change (gaussianReal 0 1) ((fun z : ℝ => Real.sqrt t • z) ⁻¹' s) = _
      rw [← Measure.map_apply (measurable_const_smul (Real.sqrt t)) hs,
        map_sqrt_smul_gaussianReal_zero_one ht]
      exact gaussianReal_apply 0 (by simpa [Real.toNNReal_eq_zero] using ht) s
    _ = ∫⁻ x in s, gaussianTimeMixtureDensity ρ x := by
      unfold gaussianTimeMixtureDensity
      simpa only [Function.uncurry] using
        (lintegral_lintegral_swap (μ := ρ) (ν := volume.restrict s)
          (f := fun (t : ℝ) (x : ℝ) => gaussianPDF 0 t.toNNReal x)
          measurable_gaussianPDF_time_space.aemeasurable)

/-- The actual unnormalised real Brownian resolvent has the explicit stopped
heat density, pointwise as an `ENNReal` function. -/
theorem brownianResolvent_gaussianReal_eq_withDensity {a : ℝ} (ha : 0 < a) :
    brownianResolvent (gaussianReal 0 1) a =
      volume.withDensity (gaussianTimeMixtureDensity (brownianResolventTime a)) := by
  let _ : IsFiniteMeasure (brownianResolventTime a) :=
    isFiniteMeasure_brownianResolventTime ha
  exact gaussianTimeMixture_eq_withDensity _ (ae_pos_brownianResolventTime a)

/-- The actual real Gamma(2,1)-timed Gaussian law has the corresponding explicit
time-integrated heat density. -/
theorem gammaTwoGaussianMixture_gaussianReal_eq_withDensity :
    gammaTwoGaussianMixture (gaussianReal 0 1) =
      volume.withDensity (gaussianTimeMixtureDensity gammaTwoTime) := by
  let _ : IsFiniteMeasure gammaTwoTime := isFiniteMeasure_gammaTwoTime
  exact gaussianTimeMixture_eq_withDensity _ ae_pos_gammaTwoTime

/-- Finiteness of a time measure makes its explicit spatial heat density finite
almost everywhere.  No everywhere-finiteness assertion is made. -/
theorem gaussianTimeMixtureDensity_ae_lt_top
    (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hρ : ∀ᵐ t : ℝ ∂ρ, 0 < t) :
    ∀ᵐ x : ℝ, gaussianTimeMixtureDensity ρ x < ∞ := by
  let _ : IsFiniteMeasure
      ((ρ.prod (gaussianReal 0 1)).map (fun p : ℝ × ℝ => Real.sqrt p.1 • p.2)) := by
    infer_instance
  have hu : ((ρ.prod (gaussianReal 0 1)).map
      (fun p : ℝ × ℝ => Real.sqrt p.1 • p.2)) univ < ∞ :=
    IsFiniteMeasure.measure_univ_lt_top
  rw [gaussianTimeMixture_eq_withDensity ρ hρ, withDensity_apply _ MeasurableSet.univ,
    setLIntegral_univ] at hu
  exact ae_lt_top (measurable_gaussianTimeMixtureDensity ρ) hu.ne

/-- On the full-measure set where the explicit `ENNReal` density is finite, its
`toReal` representative reconstructs it exactly. -/
theorem gaussianTimeMixtureDensity_ofReal_toReal_ae
    (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hρ : ∀ᵐ t : ℝ ∂ρ, 0 < t) :
    (fun x => ENNReal.ofReal (gaussianTimeMixtureDensity ρ x).toReal) =ᵐ[volume]
      gaussianTimeMixtureDensity ρ := by
  filter_upwards [gaussianTimeMixtureDensity_ae_lt_top ρ hρ] with x hx
  exact ENNReal.ofReal_toReal hx.ne

/-- A genuine real-valued, globally measurable RN representative of the actual
Gaussian time mixture, with finiteness used only almost everywhere. -/
theorem gaussianTimeMixture_eq_withDensity_ofReal_toReal
    (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hρ : ∀ᵐ t : ℝ ∂ρ, 0 < t) :
    (ρ.prod (gaussianReal 0 1)).map (fun p : ℝ × ℝ => Real.sqrt p.1 • p.2) =
      volume.withDensity (fun x => ENNReal.ofReal (gaussianTimeMixtureDensity ρ x).toReal) := by
  calc
    _ = volume.withDensity (gaussianTimeMixtureDensity ρ) :=
      gaussianTimeMixture_eq_withDensity ρ hρ
    _ = volume.withDensity (fun x => ENNReal.ofReal (gaussianTimeMixtureDensity ρ x).toReal) :=
      (withDensity_congr_ae (gaussianTimeMixtureDensity_ofReal_toReal_ae ρ hρ)).symm

lemma measurable_gaussianTimeMixtureDensity_toReal (ρ : Measure ℝ) [SFinite ρ] :
    Measurable (fun x => (gaussianTimeMixtureDensity ρ x).toReal) :=
  (measurable_gaussianTimeMixtureDensity ρ).ennreal_toReal

/-- The real stopped Brownian law therefore has the explicit real RN representative
`x ↦ κ(x).toReal`; equality with the time-integrated `ENNReal` density is only
claimed almost everywhere. -/
theorem brownianResolvent_gaussianReal_eq_withDensity_ofReal_toReal {a : ℝ} (ha : 0 < a) :
    brownianResolvent (gaussianReal 0 1) a = volume.withDensity
      (fun x => ENNReal.ofReal
        (gaussianTimeMixtureDensity (brownianResolventTime a) x).toReal) := by
  let _ : IsFiniteMeasure (brownianResolventTime a) := isFiniteMeasure_brownianResolventTime ha
  exact gaussianTimeMixture_eq_withDensity_ofReal_toReal _ (ae_pos_brownianResolventTime a)

/-- **Pointwise Tonelli/heat-semigroup identity.**  Convolution of the explicit
spatial densities integrates the pointwise heat semigroup over the two actual
time measures.  No finiteness or domination hypothesis is needed because every
integrand is `ENNReal`-valued and measurable. -/
theorem gaussianTimeMixtureDensity_lconvolution_doubleIntegral
    (ρ σ : Measure ℝ) [SFinite ρ] [SFinite σ]
    (hρ : ∀ᵐ t : ℝ ∂ρ, 0 < t) (hσ : ∀ᵐ t : ℝ ∂σ, 0 < t) (x : ℝ) :
    (gaussianTimeMixtureDensity ρ ⋆ₗ gaussianTimeMixtureDensity σ) x =
      ∫⁻ (u : ℝ), (∫⁻ (v : ℝ),
        gaussianPDF 0 (u.toNNReal + v.toNNReal) x ∂σ) ∂ρ := by
  rw [lconvolution_def]
  unfold gaussianTimeMixtureDensity
  calc
    (∫⁻ (z : ℝ), (∫⁻ (u : ℝ), gaussianPDF 0 u.toNNReal z ∂ρ) *
        (∫⁻ (v : ℝ), gaussianPDF 0 v.toNNReal (-z + x) ∂σ)) =
        ∫⁻ (z : ℝ), (∫⁻ (u : ℝ), (∫⁻ (v : ℝ),
          gaussianPDF 0 u.toNNReal z * gaussianPDF 0 v.toNNReal (-z + x) ∂σ) ∂ρ) := by
      apply lintegral_congr
      intro z
      exact (lintegral_lintegral_mul (by fun_prop) (by fun_prop)).symm
    _ = ∫⁻ (u : ℝ), (∫⁻ (z : ℝ), (∫⁻ (v : ℝ),
          gaussianPDF 0 u.toNNReal z * gaussianPDF 0 v.toNNReal (-z + x) ∂σ)) ∂ρ := by
      exact lintegral_lintegral_swap (μ := volume) (ν := ρ)
        (f := fun (z u : ℝ) => ∫⁻ (v : ℝ),
          gaussianPDF 0 u.toNNReal z * gaussianPDF 0 v.toNNReal (-z + x) ∂σ)
        (by fun_prop)
    _ = ∫⁻ (u : ℝ), (∫⁻ (v : ℝ), (∫⁻ (z : ℝ),
          gaussianPDF 0 u.toNNReal z * gaussianPDF 0 v.toNNReal (-z + x)) ∂σ) ∂ρ := by
      apply lintegral_congr
      intro u
      exact lintegral_lintegral_swap (μ := volume) (ν := σ)
        (f := fun (z v : ℝ) =>
          gaussianPDF 0 u.toNNReal z * gaussianPDF 0 v.toNNReal (-z + x))
        (by fun_prop)
    _ = ∫⁻ (u : ℝ), (∫⁻ (v : ℝ),
          gaussianPDF 0 (u.toNNReal + v.toNNReal) x ∂σ) ∂ρ := by
      apply lintegral_congr_ae
      filter_upwards [hρ] with u hu
      apply lintegral_congr_ae
      filter_upwards [hσ] with v hv
      have hu0 : u.toNNReal ≠ 0 := by simpa [Real.toNNReal_eq_zero] using hu
      have hv0 : v.toNNReal ≠ 0 := by simpa [Real.toNNReal_eq_zero] using hv
      simpa only [lconvolution_def, add_zero] using
        congrFun (gaussianPDF_lconvolution 0 0 hu0 hv0) x

/-- The time integral of a heat density against an actual convolution of two
positive-time measures is the corresponding double-time heat integral. -/
theorem gaussianTimeMixtureDensity_conv
    (ρ σ : Measure ℝ) [SFinite ρ] [SFinite σ]
    (hρ : ∀ᵐ t : ℝ ∂ρ, 0 < t) (hσ : ∀ᵐ t : ℝ ∂σ, 0 < t) (x : ℝ) :
    gaussianTimeMixtureDensity (ρ ∗ σ) x =
      ∫⁻ u, ∫⁻ v, gaussianPDF 0 (u.toNNReal + v.toNNReal) x ∂σ ∂ρ := by
  unfold gaussianTimeMixtureDensity
  rw [Measure.lintegral_conv (by fun_prop)]
  apply lintegral_congr_ae
  filter_upwards [hρ] with u hu
  apply lintegral_congr_ae
  filter_upwards [hσ] with v hv
  congr 2
  apply NNReal.eq
  simp [Real.coe_toNNReal _ hu.le, Real.coe_toNNReal _ hv.le,
    Real.coe_toNNReal _ (add_nonneg hu.le hv.le)]

/-- The two preceding Tonelli steps combine into a literal pointwise
`κρ * κσ = κ(ρ*σ)` identity for the explicit Brownian densities. -/
theorem gaussianTimeMixtureDensity_lconvolution
    (ρ σ : Measure ℝ) [SFinite ρ] [SFinite σ]
    (hρ : ∀ᵐ t : ℝ ∂ρ, 0 < t) (hσ : ∀ᵐ t : ℝ ∂σ, 0 < t) (x : ℝ) :
    (gaussianTimeMixtureDensity ρ ⋆ₗ gaussianTimeMixtureDensity σ) x =
      gaussianTimeMixtureDensity (ρ ∗ σ) x := by
  rw [gaussianTimeMixtureDensity_lconvolution_doubleIntegral ρ σ hρ hσ x,
    gaussianTimeMixtureDensity_conv ρ σ hρ hσ x]

/-- Unit-rate Brownian `κ * κ`, pointwise, with the time convolution retained
explicitly rather than identified with an unproved event or density wrapper. -/
theorem unitBrownianDensity_self_lconvolution (x : ℝ) :
    (gaussianTimeMixtureDensity (brownianResolventTime 1) ⋆ₗ
      gaussianTimeMixtureDensity (brownianResolventTime 1)) x =
    gaussianTimeMixtureDensity
      (brownianResolventTime 1 ∗ brownianResolventTime 1) x := by
  let _ : IsFiniteMeasure (brownianResolventTime 1) :=
    isFiniteMeasure_brownianResolventTime zero_lt_one
  exact gaussianTimeMixtureDensity_lconvolution _ _
    (ae_pos_brownianResolventTime 1) (ae_pos_brownianResolventTime 1) x

/-- The exact pointwise unit Brownian `κ * κ` is the Gamma(2,1)-timed heat
density.  This uses the proved clock identity, not merely measure-level Fourier
uniqueness for the spatial mixtures. -/
theorem unitBrownianDensity_self_lconvolution_gammaTwo (x : ℝ) :
    (gaussianTimeMixtureDensity (brownianResolventTime 1) ⋆ₗ
      gaussianTimeMixtureDensity (brownianResolventTime 1)) x =
    gaussianTimeMixtureDensity gammaTwoTime x := by
  rw [unitBrownianDensity_self_lconvolution, brownianResolventTime_one_conv]

/-- The source's factor two retained in the pointwise density identity. -/
theorem two_mul_unitBrownianDensity_self_lconvolution_gammaTwo (x : ℝ) :
    2 * (gaussianTimeMixtureDensity (brownianResolventTime 1) ⋆ₗ
      gaussianTimeMixtureDensity (brownianResolventTime 1)) x =
    2 * gaussianTimeMixtureDensity gammaTwoTime x := by
  rw [unitBrownianDensity_self_lconvolution_gammaTwo]

/-- The real stopped heat integral, defined pointwise without an RN existence
hypothesis.  Its relation to the `ENNReal` density is proved below under `a>0`. -/
noncomputable def realBrownianResolventDensity (a x : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), Real.exp (-(a * t)) * gaussianPDFReal 0 t.toNNReal x

/-- The real heat integral with the exact Gamma(2,1) time weight. -/
noncomputable def realGammaTwoGaussianDensity (x : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), (t * Real.exp (-t)) * gaussianPDFReal 0 t.toNNReal x

lemma gaussianPDFReal_toNNReal_eq {t : ℝ} (ht : 0 < t) (x : ℝ) :
    gaussianPDFReal 0 t.toNNReal x = (Real.sqrt (2 * Real.pi))⁻¹ * t ^ (-1 / 2 : ℝ) *
      Real.exp (-(x ^ 2) / (2 * t)) := by
  rw [gaussianPDFReal, Real.coe_toNNReal _ ht.le, sub_zero]
  rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi) t, Real.sqrt_eq_rpow t,
    Real.sqrt_eq_rpow (2 * Real.pi), mul_inv, ← Real.rpow_neg ht.le]
  ring_nf

lemma exp_neg_sq_div_two_mul_le_one {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Real.exp (-(x ^ 2) / (2 * t)) ≤ 1 := by
  rw [Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x)) (by positivity)

lemma norm_clockHeat_le {a t : ℝ} (ha : 1 / 2 ≤ a) (ht : 0 < t) (x : ℝ) :
    ‖Real.exp (-(a * t)) * gaussianPDFReal 0 t.toNNReal x‖ ≤
      (Real.sqrt (2 * Real.pi))⁻¹ * (t ^ (-1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * t)) := by
  have hnonneg : 0 ≤ Real.exp (-(a * t)) * gaussianPDFReal 0 t.toNNReal x :=
    mul_nonneg (Real.exp_pos _).le (gaussianPDFReal_nonneg _ _ _)
  rw [Real.norm_of_nonneg hnonneg, gaussianPDFReal_toNNReal_eq ht x]
  have hrate : Real.exp (-(a * t)) ≤ Real.exp (-(1 / 2 : ℝ) * t) := by
    apply Real.exp_le_exp.mpr
    have hmul := mul_le_mul_of_nonneg_right ha ht.le
    linarith
  have hspace := exp_neg_sq_div_two_mul_le_one ht x
  calc
    Real.exp (-(a * t)) * ((Real.sqrt (2 * Real.pi))⁻¹ * t ^ (-1 / 2 : ℝ) *
        Real.exp (-(x ^ 2) / (2 * t))) =
        (Real.sqrt (2 * Real.pi))⁻¹ * t ^ (-1 / 2 : ℝ) *
          (Real.exp (-(a * t)) * Real.exp (-(x ^ 2) / (2 * t))) := by ring
    _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * t ^ (-1 / 2 : ℝ) *
          (Real.exp (-(1 / 2 : ℝ) * t) * 1) := by
      apply mul_le_mul_of_nonneg_left _
        (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (Real.rpow_nonneg ht.le _))
      exact mul_le_mul hrate hspace (Real.exp_pos _).le (Real.exp_pos _).le
    _ = (Real.sqrt (2 * Real.pi))⁻¹ *
          (t ^ (-1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * t)) := by ring

lemma norm_clockHeat_rateDeriv_le {a t : ℝ} (ha : 1 / 2 ≤ a) (ht : 0 < t) (x : ℝ) :
    ‖-(t : ℝ) * (Real.exp (-(a * t)) * gaussianPDFReal 0 t.toNNReal x)‖ ≤
      (Real.sqrt (2 * Real.pi))⁻¹ * (t ^ (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * t)) := by
  have hnonneg : 0 ≤ Real.exp (-(a * t)) * gaussianPDFReal 0 t.toNNReal x :=
    mul_nonneg (Real.exp_pos _).le (gaussianPDFReal_nonneg _ _ _)
  rw [norm_mul, norm_neg, Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg ht.le,
    gaussianPDFReal_toNNReal_eq ht x]
  have hrate : Real.exp (-(a * t)) ≤ Real.exp (-(1 / 2 : ℝ) * t) := by
    apply Real.exp_le_exp.mpr
    have hmul := mul_le_mul_of_nonneg_right ha ht.le
    linarith
  have hspace := exp_neg_sq_div_two_mul_le_one ht x
  have htpow : t * t ^ (-1 / 2 : ℝ) = t ^ (1 / 2 : ℝ) := by
    calc
      t * t ^ (-1 / 2 : ℝ) = t ^ (1 : ℝ) * t ^ (-1 / 2 : ℝ) := by rw [Real.rpow_one]
      _ = t ^ ((1 : ℝ) + (-1 / 2 : ℝ)) := (Real.rpow_add ht 1 (-1 / 2)).symm
      _ = t ^ (1 / 2 : ℝ) := by norm_num
  calc
    t * (Real.exp (-(a * t)) * ((Real.sqrt (2 * Real.pi))⁻¹ * t ^ (-1 / 2 : ℝ) *
        Real.exp (-(x ^ 2) / (2 * t)))) =
        (Real.sqrt (2 * Real.pi))⁻¹ * t ^ (1 / 2 : ℝ) *
          (Real.exp (-(a * t)) * Real.exp (-(x ^ 2) / (2 * t))) := by
      rw [← htpow]
      ring
    _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * t ^ (1 / 2 : ℝ) *
          (Real.exp (-(1 / 2 : ℝ) * t) * 1) := by
      apply mul_le_mul_of_nonneg_left _
        (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (Real.rpow_nonneg ht.le _))
      exact mul_le_mul hrate hspace (Real.exp_pos _).le (Real.exp_pos _).le
    _ = (Real.sqrt (2 * Real.pi))⁻¹ *
          (t ^ (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * t)) := by ring

lemma integrable_clockHeat {a : ℝ} (ha : 1 / 2 ≤ a) (x : ℝ) :
    IntegrableOn (fun t : ℝ => Real.exp (-(a * t)) * gaussianPDFReal 0 t.toNNReal x)
      (Ioi (0 : ℝ)) := by
  have hb := (integrableOn_rpow_mul_exp_neg_mul_rpow
    (p := (1 : ℝ)) (s := (-1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)).const_mul (Real.sqrt (2 * Real.pi))⁻¹
  simp only [Real.rpow_one] at hb
  refine Integrable.mono' hb (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact norm_clockHeat_le ha (mem_Ioi.mp ht) x

lemma integrable_clockHeat_rateDeriv {a : ℝ} (ha : 1 / 2 ≤ a) (x : ℝ) :
    IntegrableOn (fun t : ℝ => -(t : ℝ) *
      (Real.exp (-(a * t)) * gaussianPDFReal 0 t.toNNReal x)) (Ioi (0 : ℝ)) := by
  have hb := (integrableOn_rpow_mul_exp_neg_mul_rpow
    (p := (1 : ℝ)) (s := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)).const_mul (Real.sqrt (2 * Real.pi))⁻¹
  simp only [Real.rpow_one] at hb
  refine Integrable.mono' hb (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact norm_clockHeat_rateDeriv_le ha (mem_Ioi.mp ht) x

lemma integrable_gammaTwoHeat (x : ℝ) :
    IntegrableOn (fun t : ℝ => (t * Real.exp (-t)) * gaussianPDFReal 0 t.toNNReal x)
      (Ioi (0 : ℝ)) := by
  have h := (integrable_clockHeat_rateDeriv (a := (1 : ℝ)) (by norm_num) x).neg
  apply h.congr
  filter_upwards [] with t
  simp only [Pi.neg_apply, one_mul]
  ring

lemma ofReal_realBrownianResolventDensity {a : ℝ} (ha : 1 / 2 ≤ a) (x : ℝ) :
    ENNReal.ofReal (realBrownianResolventDensity a x) =
      gaussianTimeMixtureDensity (brownianResolventTime a) x := by
  have ha0 : 0 < a := lt_of_lt_of_le (by norm_num) ha
  rw [realBrownianResolventDensity, ofReal_integral_eq_lintegral_ofReal
    (integrable_clockHeat ha x)]
  · unfold gaussianTimeMixtureDensity brownianResolventTime
    rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _ht
    simp only [Pi.mul_apply, gaussianPDF_def]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  · exact ae_restrict_of_forall_mem measurableSet_Ioi fun t _ht =>
      mul_nonneg (Real.exp_pos _).le (gaussianPDFReal_nonneg _ _ _)

lemma ofReal_realGammaTwoGaussianDensity (x : ℝ) :
    ENNReal.ofReal (realGammaTwoGaussianDensity x) =
      gaussianTimeMixtureDensity gammaTwoTime x := by
  rw [realGammaTwoGaussianDensity, ofReal_integral_eq_lintegral_ofReal
    (integrable_gammaTwoHeat x)]
  · unfold gaussianTimeMixtureDensity gammaTwoTime
    rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simp only [Pi.mul_apply, gaussianPDF_def]
    rw [← ENNReal.ofReal_mul (mul_nonneg ht.le (Real.exp_pos _).le)]
  · exact ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
      mul_nonneg (mul_nonneg ht.le (Real.exp_pos _).le) (gaussianPDFReal_nonneg _ _ _)

/-- The actual stopped law has the explicit real heat-integral density everywhere
in the local rate range used for differentiation. -/
theorem brownianResolvent_gaussianReal_eq_withDensity_realDensity {a : ℝ}
    (ha : 1 / 2 ≤ a) :
    brownianResolvent (gaussianReal 0 1) a =
      volume.withDensity (fun x => ENNReal.ofReal (realBrownianResolventDensity a x)) := by
  have ha0 : 0 < a := lt_of_lt_of_le (by norm_num) ha
  rw [brownianResolvent_gaussianReal_eq_withDensity ha0]
  apply withDensity_congr_ae
  exact ae_of_all _ fun x => (ofReal_realBrownianResolventDensity ha x).symm

/-- The actual Gamma(2,1)-timed spatial law also has the explicit real heat
integral as a pointwise density. -/
theorem gammaTwoGaussianMixture_gaussianReal_eq_withDensity_realDensity :
    gammaTwoGaussianMixture (gaussianReal 0 1) =
      volume.withDensity (fun x => ENNReal.ofReal (realGammaTwoGaussianDensity x)) := by
  rw [gammaTwoGaussianMixture_gaussianReal_eq_withDensity]
  apply withDensity_congr_ae
  exact ae_of_all _ fun x => (ofReal_realGammaTwoGaussianDensity x).symm

/-- Rate differentiation of the real stopped heat integrand, with a dominating
function given by the already integrable derivative at rate `1/2`. -/
theorem hasDerivAt_integral_clockHeat (x : ℝ) :
    HasDerivAt (fun a : ℝ => ∫ t in Ioi (0 : ℝ),
      Real.exp (-(a * t)) * gaussianPDFReal 0 t.toNNReal x)
    (∫ t in Ioi (0 : ℝ), -(t : ℝ) *
      (Real.exp (-(1 * t)) * gaussianPDFReal 0 t.toNNReal x)) 1 := by
  let F : ℝ → ℝ → ℝ := fun a t => Real.exp (-(a * t)) * gaussianPDFReal 0 t.toNNReal x
  let F' : ℝ → ℝ → ℝ := fun a t => -(t : ℝ) * F a t
  have hs : Ioo (1 / 2 : ℝ) (3 / 2) ∈ 𝓝 (1 : ℝ) :=
    isOpen_Ioo.mem_nhds ⟨by norm_num, by norm_num⟩
  have hF_meas : ∀ᶠ a in 𝓝 (1 : ℝ),
      AEStronglyMeasurable (F a) (volume.restrict (Ioi (0 : ℝ))) := by
    filter_upwards [] with a
    exact (by fun_prop)
  have hF_int : Integrable (F 1) (volume.restrict (Ioi (0 : ℝ))) :=
    integrable_clockHeat (by norm_num) x
  have hF'_meas : AEStronglyMeasurable (F' 1) (volume.restrict (Ioi (0 : ℝ))) := by
    exact (by fun_prop)
  have hbound : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), ∀ a ∈ Ioo (1 / 2 : ℝ) (3 / 2),
      ‖F' a t‖ ≤ ‖F' (1 / 2) t‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    intro a ha
    have htpos : 0 < t := mem_Ioi.mp ht
    simp only [F', F, norm_mul, norm_neg, Real.norm_of_nonneg htpos.le,
      Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (gaussianPDFReal_nonneg _ _ _))]
    apply mul_le_mul_of_nonneg_left _ htpos.le
    apply mul_le_mul_of_nonneg_right _ (gaussianPDFReal_nonneg _ _ _)
    apply Real.exp_le_exp.mpr
    have hmul := mul_lt_mul_of_pos_right ha.1 htpos
    linarith
  have hbound_int : Integrable (fun t => ‖F' (1 / 2) t‖)
      (volume.restrict (Ioi (0 : ℝ))) := by
    exact (integrable_clockHeat_rateDeriv (a := (1 / 2 : ℝ)) (by norm_num) x).norm
  have hdiff : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), ∀ a ∈ Ioo (1 / 2 : ℝ) (3 / 2),
      HasDerivAt (fun b => F b t) (F' a t) a := by
    filter_upwards [] with t
    intro a _ha
    have hr : HasDerivAt (fun b : ℝ => -(b * t)) (-t) a := by
      convert (hasDerivAt_id a).neg.mul_const t using 1
      · funext b
        simp only [id_eq, Pi.neg_apply]
        ring
      · ring
    have hreal := hr.exp.mul_const (gaussianPDFReal 0 t.toNNReal x)
    dsimp [F, F']
    convert hreal using 1
    ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int hF'_meas
    hbound hbound_int hdiff).2

/-- The derivative in the actual rate `a` is minus the real Gamma(2,1)-timed
heat integral. -/
theorem hasDerivAt_realBrownianResolventDensity_rate (x : ℝ) :
    HasDerivAt (fun a => realBrownianResolventDensity a x)
      (-realGammaTwoGaussianDensity x) 1 := by
  have h := hasDerivAt_integral_clockHeat x
  unfold realBrownianResolventDensity realGammaTwoGaussianDensity
  convert h using 1
  rw [← integral_neg]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _ht
  ring

/-- **Pointwise one-dimensional Brownian spatial derivative.**  For every real
`x`, the explicit real stopped density at rate `λ⁻²` differentiates to exactly
twice the real Gamma(2,1)-timed heat density at `λ=1`. -/
theorem hasDerivAt_realBrownianResolventDensity_inv_sq (x : ℝ) :
    HasDerivAt (fun lam : ℝ => realBrownianResolventDensity (lam ^ 2)⁻¹ x)
      (2 * realGammaTwoGaussianDensity x) 1 := by
  have hsq : HasDerivAt (fun lam : ℝ => lam ^ 2) 2 1 := by
    convert (hasDerivAt_id (1 : ℝ)).pow 2 using 1
    · ext lam
      rfl
    · norm_num
  have hinvsq : HasDerivAt (fun lam : ℝ => (lam ^ 2)⁻¹) (-2) 1 := by
    convert hsq.inv (by norm_num : (1 : ℝ) ^ 2 ≠ 0) using 1
    norm_num
  have hrate : HasDerivAt (fun a => realBrownianResolventDensity a x)
      (-realGammaTwoGaussianDensity x) ((1 : ℝ) ^ 2)⁻¹ := by
    norm_num
    exact hasDerivAt_realBrownianResolventDensity_rate x
  have hcomp := hrate.comp 1 hinvsq
  convert hcomp using 1
  · ext lam
    rfl
  · ring

lemma realGammaTwoGaussianDensity_nonneg (x : ℝ) : 0 ≤ realGammaTwoGaussianDensity x := by
  unfold realGammaTwoGaussianDensity
  exact setIntegral_nonneg measurableSet_Ioi fun t ht =>
    mul_nonneg (mul_nonneg ht.le (Real.exp_pos _).le) (gaussianPDFReal_nonneg _ _ _)

lemma realBrownianResolventDensity_nonneg {a : ℝ} (x : ℝ) :
    0 ≤ realBrownianResolventDensity a x := by
  unfold realBrownianResolventDensity
  exact setIntegral_nonneg measurableSet_Ioi fun t _ht =>
    mul_nonneg (Real.exp_pos _).le (gaussianPDFReal_nonneg _ _ _)

/-- The `ENNReal` stopped density is finite everywhere in the local rate range,
and its `toReal` is exactly the real Bochner time integral. -/
theorem gaussianTimeMixtureDensity_toReal_eq_realBrownianDensity {a : ℝ}
    (ha : 1 / 2 ≤ a) (x : ℝ) :
    (gaussianTimeMixtureDensity (brownianResolventTime a) x).toReal =
      realBrownianResolventDensity a x := by
  rw [← ofReal_realBrownianResolventDensity ha x, ENNReal.toReal_ofReal
    (realBrownianResolventDensity_nonneg x)]

/-- The real derivative's right-hand side is also the `toReal` of the actual
pointwise `ENNReal` self-convolution, with factor two. -/
theorem realGammaTwoGaussianDensity_eq_toReal_lconvolution (x : ℝ) :
    realGammaTwoGaussianDensity x =
      ((gaussianTimeMixtureDensity (brownianResolventTime 1) ⋆ₗ
        gaussianTimeMixtureDensity (brownianResolventTime 1)) x).toReal := by
  rw [unitBrownianDensity_self_lconvolution_gammaTwo,
    ← ofReal_realGammaTwoGaussianDensity, ENNReal.toReal_ofReal
      (realGammaTwoGaussianDensity_nonneg x)]

/-- Exact derivative statement with the stopped self-convolution retained. -/
theorem hasDerivAt_realBrownianResolventDensity_inv_sq_toReal_lconvolution (x : ℝ) :
    HasDerivAt (fun lam : ℝ => realBrownianResolventDensity (lam ^ 2)⁻¹ x)
      (2 * ((gaussianTimeMixtureDensity (brownianResolventTime 1) ⋆ₗ
        gaussianTimeMixtureDensity (brownianResolventTime 1)) x).toReal) 1 := by
  simpa only [realGammaTwoGaussianDensity_eq_toReal_lconvolution] using
    hasDerivAt_realBrownianResolventDensity_inv_sq x

#print axioms realBrownianResolventDensity
#print axioms realGammaTwoGaussianDensity
#print axioms gaussianPDFReal_toNNReal_eq
#print axioms exp_neg_sq_div_two_mul_le_one
#print axioms norm_clockHeat_le
#print axioms norm_clockHeat_rateDeriv_le
#print axioms integrable_clockHeat
#print axioms integrable_clockHeat_rateDeriv
#print axioms integrable_gammaTwoHeat
#print axioms ofReal_realBrownianResolventDensity
#print axioms ofReal_realGammaTwoGaussianDensity
#print axioms brownianResolvent_gaussianReal_eq_withDensity_realDensity
#print axioms gammaTwoGaussianMixture_gaussianReal_eq_withDensity_realDensity
#print axioms hasDerivAt_integral_clockHeat
#print axioms hasDerivAt_realBrownianResolventDensity_rate
#print axioms hasDerivAt_realBrownianResolventDensity_inv_sq
#print axioms realGammaTwoGaussianDensity_nonneg
#print axioms realBrownianResolventDensity_nonneg
#print axioms gaussianTimeMixtureDensity_toReal_eq_realBrownianDensity
#print axioms realGammaTwoGaussianDensity_eq_toReal_lconvolution
#print axioms hasDerivAt_realBrownianResolventDensity_inv_sq_toReal_lconvolution
#print axioms PercLib.CriticalLRP.LevyAnalysis.charFun_brownianResolventTime
#print axioms hasDerivAt_integral_clockExp
#print axioms hasDerivAt_charFun_brownianResolventTime_rate
#print axioms charFun_gammaTwoTime
#print axioms brownianResolventTime_one_conv
#print axioms PercLib.CriticalLRP.LevyAnalysis.measurable_gaussianTimeMixtureDensity
#print axioms PercLib.CriticalLRP.LevyAnalysis.map_sqrt_smul_gaussianReal_zero_one
#print axioms PercLib.CriticalLRP.LevyAnalysis.gaussianTimeMixture_eq_withDensity
#print axioms PercLib.CriticalLRP.LevyAnalysis.brownianResolvent_gaussianReal_eq_withDensity
#print axioms PercLib.CriticalLRP.LevyAnalysis.gammaTwoGaussianMixture_gaussianReal_eq_withDensity
#print axioms PercLib.CriticalLRP.LevyAnalysis.gaussianTimeMixtureDensity_ae_lt_top
#print axioms PercLib.CriticalLRP.LevyAnalysis.gaussianTimeMixtureDensity_ofReal_toReal_ae
#print axioms PercLib.CriticalLRP.LevyAnalysis.gaussianTimeMixture_eq_withDensity_ofReal_toReal
#print axioms PercLib.CriticalLRP.LevyAnalysis.measurable_gaussianTimeMixtureDensity_toReal
#print axioms brownianResolvent_gaussianReal_eq_withDensity_ofReal_toReal
#print axioms gaussianTimeMixtureDensity_lconvolution_doubleIntegral
#print axioms PercLib.CriticalLRP.LevyAnalysis.gaussianTimeMixtureDensity_conv
#print axioms PercLib.CriticalLRP.LevyAnalysis.gaussianTimeMixtureDensity_lconvolution
#print axioms PercLib.CriticalLRP.LevyAnalysis.unitBrownianDensity_self_lconvolution
#print axioms unitBrownianDensity_self_lconvolution_gammaTwo
#print axioms two_mul_unitBrownianDensity_self_lconvolution_gammaTwo

end PercLib.CriticalLRP.LevyAnalysis
