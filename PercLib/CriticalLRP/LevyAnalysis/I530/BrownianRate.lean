/-
Proposition I.5.30, Brownian branch: the parameter derivative of the stopped
heat kernel at *every* positive cutoff.

The accepted packet `BrownianStoppedDensity/Basic` proves the source's (I.5.43)
identity only at rate one.  The recurrence `spatial_recurrence_of_scaling` needs
`∀ t z, HasDerivAt (fun u => K u z) (D t z) t` on a whole neighbourhood of one,
which is exactly what is supplied here for the one-dimensional unit-variance
Brownian carrier: the rate derivative at an arbitrary positive rate, then the
chain rule through `rate = t⁻²`.
-/
module

public import PercLib.CriticalLRP.LevyAnalysis.BrownianStoppedDensity.Basic

/-!
# The stopped heat kernel as a differentiable family in the cutoff

All results are for the actual real stopped heat integral
`realBrownianResolventDensity`, not a generic representative.  The domination
used for rate differentiation is the rate-halved derivative, exactly as in the
accepted rate-one proof.
-/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology Pointwise MeasureTheory Convolution

namespace PercLib.CriticalLRP.LevyAnalysis

/-- Rate-parametrised heat comparison: above any positive lower bound `b` on the
rate, the clock exponential is dominated by the one at rate `b`. -/
lemma norm_clockHeat_le_of {a b t : ℝ} (_hb : 0 < b) (ha : b ≤ a) (ht : 0 < t) (x : ℝ) :
    ‖Real.exp (-(a * t)) * gaussianPDFReal 0 t.toNNReal x‖ ≤
      (Real.sqrt (2 * Real.pi))⁻¹ * (t ^ (-1 / 2 : ℝ) * Real.exp (-b * t)) := by
  have hnonneg : 0 ≤ Real.exp (-(a * t)) * gaussianPDFReal 0 t.toNNReal x :=
    mul_nonneg (Real.exp_pos _).le (gaussianPDFReal_nonneg _ _ _)
  rw [Real.norm_of_nonneg hnonneg, gaussianPDFReal_toNNReal_eq ht x]
  have hrate : Real.exp (-(a * t)) ≤ Real.exp (-b * t) := by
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
          (Real.exp (-b * t) * 1) := by
      apply mul_le_mul_of_nonneg_left _
        (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (Real.rpow_nonneg ht.le _))
      exact mul_le_mul hrate hspace (Real.exp_pos _).le (Real.exp_pos _).le
    _ = (Real.sqrt (2 * Real.pi))⁻¹ *
          (t ^ (-1 / 2 : ℝ) * Real.exp (-b * t)) := by ring

/-- The same comparison for the rate derivative `t ↦ -t F(a,t)`. -/
lemma norm_clockHeat_rateDeriv_le_of {a b t : ℝ} (_hb : 0 < b) (ha : b ≤ a)
    (ht : 0 < t) (x : ℝ) :
    ‖-(t : ℝ) * (Real.exp (-(a * t)) * gaussianPDFReal 0 t.toNNReal x)‖ ≤
      (Real.sqrt (2 * Real.pi))⁻¹ * (t ^ (1 / 2 : ℝ) * Real.exp (-b * t)) := by
  have hnonneg : 0 ≤ Real.exp (-(a * t)) * gaussianPDFReal 0 t.toNNReal x :=
    mul_nonneg (Real.exp_pos _).le (gaussianPDFReal_nonneg _ _ _)
  rw [norm_mul, norm_neg, Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg ht.le,
    gaussianPDFReal_toNNReal_eq ht x]
  have hrate : Real.exp (-(a * t)) ≤ Real.exp (-b * t) := by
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
          (Real.exp (-b * t) * 1) := by
      apply mul_le_mul_of_nonneg_left _
        (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (Real.rpow_nonneg ht.le _))
      exact mul_le_mul hrate hspace (Real.exp_pos _).le (Real.exp_pos _).le
    _ = (Real.sqrt (2 * Real.pi))⁻¹ *
          (t ^ (1 / 2 : ℝ) * Real.exp (-b * t)) := by ring

lemma integrable_clockHeat_of {a b : ℝ} (hb : 0 < b) (ha : b ≤ a) (x : ℝ) :
    IntegrableOn (fun t : ℝ => Real.exp (-(a * t)) * gaussianPDFReal 0 t.toNNReal x)
      (Ioi (0 : ℝ)) := by
  have hb' := (integrableOn_rpow_mul_exp_neg_mul_rpow
    (p := (1 : ℝ)) (s := (-1 / 2 : ℝ)) (b := b)
    (by norm_num) (by norm_num) hb).const_mul (Real.sqrt (2 * Real.pi))⁻¹
  simp only [Real.rpow_one] at hb'
  refine Integrable.mono' hb' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact norm_clockHeat_le_of hb ha (mem_Ioi.mp ht) x

lemma integrable_clockHeat_rateDeriv_of {a b : ℝ} (hb : 0 < b) (ha : b ≤ a) (x : ℝ) :
    IntegrableOn (fun t : ℝ => -(t : ℝ) *
      (Real.exp (-(a * t)) * gaussianPDFReal 0 t.toNNReal x)) (Ioi (0 : ℝ)) := by
  have hb' := (integrableOn_rpow_mul_exp_neg_mul_rpow
    (p := (1 : ℝ)) (s := (1 / 2 : ℝ)) (b := b)
    (by norm_num) (by norm_num) hb).const_mul (Real.sqrt (2 * Real.pi))⁻¹
  simp only [Real.rpow_one] at hb'
  refine Integrable.mono' hb' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact norm_clockHeat_rateDeriv_le_of hb ha (mem_Ioi.mp ht) x

/-- The Gamma(2) time-weighted heat integral at an arbitrary positive rate: the
rate derivative of the stopped heat kernel. -/
noncomputable def realGammaTwoGaussianDensityAt (a x : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), (t * Real.exp (-(a * t))) * gaussianPDFReal 0 t.toNNReal x

/-- **Rate derivative of the stopped heat kernel at every positive rate.** -/
theorem hasDerivAt_integral_clockHeat_of (a₀ : ℝ) (ha₀ : 0 < a₀) (x : ℝ) :
    HasDerivAt (fun a : ℝ => ∫ t in Ioi (0 : ℝ),
      Real.exp (-(a * t)) * gaussianPDFReal 0 t.toNNReal x)
      (∫ t in Ioi (0 : ℝ), -(t : ℝ) *
        (Real.exp (-(a₀ * t)) * gaussianPDFReal 0 t.toNNReal x)) a₀ := by
  let F : ℝ → ℝ → ℝ := fun a t => Real.exp (-(a * t)) * gaussianPDFReal 0 t.toNNReal x
  let F' : ℝ → ℝ → ℝ := fun a t => -(t : ℝ) * F a t
  have hb : 0 < a₀ / 2 := by linarith
  have hs : Ioo (a₀ / 2) (3 * a₀ / 2) ∈ 𝓝 a₀ :=
    isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
  have hF_meas : ∀ᶠ a in 𝓝 a₀,
      AEStronglyMeasurable (F a) (volume.restrict (Ioi (0 : ℝ))) := by
    filter_upwards [] with a
    exact (by fun_prop)
  have hF_int : Integrable (F a₀) (volume.restrict (Ioi (0 : ℝ))) :=
    integrable_clockHeat_of hb (by linarith : a₀ / 2 ≤ a₀) x
  have hF'_meas : AEStronglyMeasurable (F' a₀) (volume.restrict (Ioi (0 : ℝ))) := by
    exact (by fun_prop)
  have hbound : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      ∀ a ∈ Ioo (a₀ / 2) (3 * a₀ / 2), ‖F' a t‖ ≤ ‖F' (a₀ / 2) t‖ := by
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
  have hbound_int : Integrable (fun t => ‖F' (a₀ / 2) t‖)
      (volume.restrict (Ioi (0 : ℝ))) := by
    exact (integrable_clockHeat_rateDeriv_of (a := a₀ / 2) hb (le_refl _) x).norm
  have hdiff : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      ∀ a ∈ Ioo (a₀ / 2) (3 * a₀ / 2), HasDerivAt (fun b => F b t) (F' a t) a := by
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

/-- The same statement in terms of the explicit time-weighted density. -/
theorem hasDerivAt_realBrownianResolventDensity_rateAt (a₀ : ℝ) (ha₀ : 0 < a₀) (x : ℝ) :
    HasDerivAt (fun a => realBrownianResolventDensity a x)
      (-realGammaTwoGaussianDensityAt a₀ x) a₀ := by
  have h := hasDerivAt_integral_clockHeat_of a₀ ha₀ x
  unfold realBrownianResolventDensity realGammaTwoGaussianDensityAt
  convert h using 1
  rw [← integral_neg]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _ht
  ring

/-- The stopped heat kernel at cutoff `lam`: the source's parameter family
`Q_lam(z) = ∫_0^∞ e^{-lam^{-2} s} p^1_s(z) ds` in the `α ≥ 2` branch. -/
noncomputable def brownianStoppedKernel (lam x : ℝ) : ℝ :=
  realBrownianResolventDensity (lam ^ 2)⁻¹ x

/-- The parameter derivative of the stopped heat kernel (the source's `D`). -/
noncomputable def brownianStoppedKernelSlope (lam x : ℝ) : ℝ :=
  2 * (lam ^ 3)⁻¹ * realGammaTwoGaussianDensityAt ((lam ^ 2)⁻¹) x

/-- **The `hK` input of the recurrence, for the one-dimensional Brownian stopped
kernel, at every positive cutoff**: the parameter family is differentiable in
the cutoff with the explicit slope, so the dominated-integral differentiation of
`spatial_recurrence_of_scaling` has its pointwise derivative hypothesis on a
whole neighbourhood of every `lam > 0` (in particular of `lam = 1`). -/
theorem hasDerivAt_brownianStoppedKernel (lam : ℝ) (hlam : 0 < lam) (x : ℝ) :
    HasDerivAt (fun l => brownianStoppedKernel l x) (brownianStoppedKernelSlope lam x) lam := by
  have h2 : HasDerivAt (fun l : ℝ => l ^ 2) (2 * lam) lam := by
    have h := hasDerivAt_pow 2 lam
    norm_num at h
    exact h
  have hinv : HasDerivAt (fun l : ℝ => (l ^ 2)⁻¹) (-(2 * lam) / (lam ^ 2) ^ 2) lam := by
    have h := h2.inv (pow_ne_zero 2 hlam.ne')
    exact h
  have hpos : 0 < (lam ^ 2)⁻¹ := by positivity
  have hrate := hasDerivAt_realBrownianResolventDensity_rateAt ((lam ^ 2)⁻¹) hpos x
  have hcomp := hrate.comp lam hinv
  have hval : -realGammaTwoGaussianDensityAt ((lam ^ 2)⁻¹) x *
      (-(2 * lam) / (lam ^ 2) ^ 2) = brownianStoppedKernelSlope lam x := by
    simp only [brownianStoppedKernelSlope]
    field_simp
  rw [hval] at hcomp
  exact hcomp

/-- At cutoff one the explicit slope is exactly the accepted (I.5.43) value
`2 · (κ * κ)`, the latter expressed as the source's Gamma(2,1)-timed
self-convolution. -/
theorem brownianStoppedKernelSlope_one (x : ℝ) :
    brownianStoppedKernelSlope 1 x = 2 * realGammaTwoGaussianDensity x := by
  simp [brownianStoppedKernelSlope, realGammaTwoGaussianDensityAt,
    realGammaTwoGaussianDensity]

/-- Cutoff one of the stopped family is the source kernel `κ`. -/
theorem brownianStoppedKernel_one (x : ℝ) :
    brownianStoppedKernel 1 x = realBrownianResolventDensity 1 x := by
  simp [brownianStoppedKernel]

end PercLib.CriticalLRP.LevyAnalysis

#print axioms PercLib.CriticalLRP.LevyAnalysis.norm_clockHeat_le_of
#print axioms PercLib.CriticalLRP.LevyAnalysis.integrable_clockHeat_rateDeriv_of
#print axioms PercLib.CriticalLRP.LevyAnalysis.hasDerivAt_integral_clockHeat_of
#print axioms PercLib.CriticalLRP.LevyAnalysis.hasDerivAt_realBrownianResolventDensity_rateAt
#print axioms PercLib.CriticalLRP.LevyAnalysis.hasDerivAt_brownianStoppedKernel
#print axioms PercLib.CriticalLRP.LevyAnalysis.brownianStoppedKernelSlope_one
#print axioms PercLib.CriticalLRP.LevyAnalysis.brownianStoppedKernel_one
