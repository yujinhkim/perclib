/-
Arbitrary positive-definite covariance transport for Hutchcroft I.5.30/I.5.38.
Independent overlay; production sources and dependency pins are unchanged.
-/
module

public import PercLib.CriticalLRP.LevyAnalysis.I530.Brownian.Basic
public import PercLib.CriticalLRP.LevyAnalysis.I530.BrownianPackaging.Basic

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set WithLp
open scoped ENNReal NNReal Topology Pointwise BigOperators MatrixOrder

namespace PercLib.CriticalLRP.LevyAnalysis

open PercLib.CriticalLRP.TreeRecurrence

/-- The Gamma(2)-timed heat integral at an arbitrary stopping rate. -/
noncomputable def realEuclideanGammaTwoGaussianDensityAt
    {ι : Type*} [Fintype ι] (a : ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  ∫ t in Ioi (0 : ℝ), (t * Real.exp (-(a * t))) * euclideanGaussianPDFReal t.toNNReal x

/-- The arbitrary-rate Gamma(2) heat integral is nonnegative. -/
theorem realEuclideanGammaTwoGaussianDensityAt_nonneg
    {ι : Type*} [Fintype ι] (a : ℝ) (x : EuclideanSpace ℝ ι) :
    0 ≤ realEuclideanGammaTwoGaussianDensityAt a x := by
  unfold realEuclideanGammaTwoGaussianDensityAt
  exact setIntegral_nonneg measurableSet_Ioi fun t ht =>
    mul_nonneg (mul_nonneg ht.le (Real.exp_pos _).le) (euclideanGaussianPDFReal_nonneg _ _)

/-- Joint time-space measurability descends to the arbitrary-rate Gamma(2) integral. -/
theorem measurable_realEuclideanGammaTwoGaussianDensityAt
    {ι : Type*} [Fintype ι] (a : ℝ) :
    Measurable (realEuclideanGammaTwoGaussianDensityAt (ι := ι) a) := by
  unfold realEuclideanGammaTwoGaussianDensityAt
  have hm : Measurable (fun p : EuclideanSpace ℝ ι × ℝ =>
      (p.2 * Real.exp (-(a * p.2))) * euclideanGaussianPDFReal p.2.toNNReal p.1) := by
    unfold euclideanGaussianPDFReal piGaussianPDFReal
    fun_prop
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

/-- Positive-rate integrability of the arbitrary-rate Gamma(2) heat integrand. -/
theorem integrableOn_realEuclideanGammaTwoHeatAt
    {ι : Type*} [Fintype ι] {a : ℝ} (ha : 0 < a)
    {x : EuclideanSpace ℝ ι} (hx : x ≠ 0) :
    IntegrableOn (fun t : ℝ => (t * Real.exp (-(a * t))) *
      euclideanGaussianPDFReal t.toNNReal x) (Ioi (0 : ℝ)) := by
  have h := (integrable_euclidean_clockHeat_rateDeriv ha hx).neg
  convert h using 1
  ext t
  simp only [Pi.neg_apply]
  ring

/-- A nonzero Euclidean vector supplies a coordinate. -/
theorem nonempty_fintype_of_euclidean_ne_zero
    {ι : Type*} {x : EuclideanSpace ℝ ι} (hx : x ≠ 0) : Nonempty ι := by
  classical
  by_contra hι
  let _ : IsEmpty ι := not_nonempty_iff.mp hι
  exact hx (Subsingleton.elim _ _)

/-- The Euclidean stopped heat integral is decreasing in its stopping rate away
from the spatial origin. -/
theorem realEuclideanBrownianResolventDensity_mono_of_ne_zero
    {ι : Type*} [Fintype ι] {a b : ℝ} (hba : b ≤ a) (hb : 0 < b)
    {x : EuclideanSpace ℝ ι} (hx : x ≠ 0) :
    realEuclideanBrownianResolventDensity a x ≤ realEuclideanBrownianResolventDensity b x := by
  let _ : Nonempty ι := nonempty_fintype_of_euclidean_ne_zero hx
  have ha : 0 < a := hb.trans_le hba
  unfold realEuclideanBrownianResolventDensity
  refine integral_mono (integrable_euclidean_clockHeat ha hx)
    (integrable_euclidean_clockHeat hb hx) ?_
  intro t
  by_cases ht : 0 < t
  · exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (by nlinarith)) (euclideanGaussianPDFReal_nonneg _ _)
  · simp [Real.toNNReal_eq_zero.mpr (le_of_not_gt ht), euclideanGaussianPDFReal,
      piGaussianPDFReal, gaussianPDFReal_zero_var]

/-- The arbitrary-rate Gamma(2) heat integral is decreasing in its stopping rate
away from the spatial origin. -/
theorem realEuclideanGammaTwoGaussianDensityAt_mono_of_ne_zero
    {ι : Type*} [Fintype ι] {a b : ℝ} (hba : b ≤ a) (hb : 0 < b)
    {x : EuclideanSpace ℝ ι} (hx : x ≠ 0) :
    realEuclideanGammaTwoGaussianDensityAt a x ≤
      realEuclideanGammaTwoGaussianDensityAt b x := by
  let _ : Nonempty ι := nonempty_fintype_of_euclidean_ne_zero hx
  have ha : 0 < a := hb.trans_le hba
  unfold realEuclideanGammaTwoGaussianDensityAt
  refine integral_mono (integrableOn_realEuclideanGammaTwoHeatAt ha hx)
    (integrableOn_realEuclideanGammaTwoHeatAt hb hx) ?_
  intro t
  by_cases ht : 0 < t
  · have he : Real.exp (-(a * t)) ≤ Real.exp (-(b * t)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    exact mul_le_mul (mul_le_mul_of_nonneg_left he ht.le) le_rfl
      (euclideanGaussianPDFReal_nonneg _ _)
      (mul_nonneg ht.le (Real.exp_pos _).le)
  · simp [Real.toNNReal_eq_zero.mpr (le_of_not_gt ht), euclideanGaussianPDFReal,
      piGaussianPDFReal, gaussianPDFReal_zero_var]

/-- Differentiation of the stopped heat time integral at every positive rate. -/
theorem hasDerivAt_integral_euclidean_clockHeat_at
    {ι : Type*} [Fintype ι] {a₀ : ℝ} (ha₀ : 0 < a₀)
    {x : EuclideanSpace ℝ ι} (hx : x ≠ 0) :
    HasDerivAt (fun a : ℝ => ∫ t in Ioi (0 : ℝ),
      Real.exp (-(a * t)) * euclideanGaussianPDFReal t.toNNReal x)
      (∫ t in Ioi (0 : ℝ), -(t : ℝ) *
        (Real.exp (-(a₀ * t)) * euclideanGaussianPDFReal t.toNNReal x)) a₀ := by
  let F : ℝ → ℝ → ℝ := fun a t =>
    Real.exp (-(a * t)) * euclideanGaussianPDFReal t.toNNReal x
  let F' : ℝ → ℝ → ℝ := fun a t => -(t : ℝ) * F a t
  have hb : 0 < a₀ / 2 := by linarith
  have hs : Ioo (a₀ / 2) (3 * a₀ / 2) ∈ 𝓝 a₀ :=
    isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
  have hF_meas : ∀ᶠ a in 𝓝 a₀,
      AEStronglyMeasurable (F a) (volume.restrict (Ioi (0 : ℝ))) := by
    filter_upwards [] with a
    dsimp [F]
    unfold euclideanGaussianPDFReal piGaussianPDFReal
    fun_prop
  have hF_int : Integrable (F a₀) (volume.restrict (Ioi (0 : ℝ))) :=
    integrable_euclidean_clockHeat ha₀ hx
  have hF'_meas : AEStronglyMeasurable (F' a₀) (volume.restrict (Ioi (0 : ℝ))) := by
    dsimp [F', F]
    unfold euclideanGaussianPDFReal piGaussianPDFReal
    fun_prop
  have hbound : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      ∀ a ∈ Ioo (a₀ / 2) (3 * a₀ / 2), ‖F' a t‖ ≤ ‖F' (a₀ / 2) t‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    intro a ha
    have htpos : 0 < t := mem_Ioi.mp ht
    simp only [F', F, norm_mul, norm_neg, Real.norm_of_nonneg htpos.le,
      Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le
        (euclideanGaussianPDFReal_nonneg _ _))]
    apply mul_le_mul_of_nonneg_left _ htpos.le
    apply mul_le_mul_of_nonneg_right _ (euclideanGaussianPDFReal_nonneg _ _)
    apply Real.exp_le_exp.mpr
    have hmul := mul_lt_mul_of_pos_right ha.1 htpos
    linarith
  have hbound_int : Integrable (fun t => ‖F' (a₀ / 2) t‖)
      (volume.restrict (Ioi (0 : ℝ))) :=
    (integrable_euclidean_clockHeat_rateDeriv hb hx).norm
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
    have hreal := hr.exp.mul_const (euclideanGaussianPDFReal t.toNNReal x)
    dsimp [F, F']
    convert hreal using 1
    ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int
    hF'_meas hbound hbound_int hdiff).2

/-- Arbitrary positive-rate form of the higher-dimensional Brownian rate derivative. -/
theorem hasDerivAt_realEuclideanBrownianResolventDensity_rateAt
    {ι : Type*} [Fintype ι] {a₀ : ℝ} (ha₀ : 0 < a₀)
    {x : EuclideanSpace ℝ ι} (hx : x ≠ 0) :
    HasDerivAt (fun a => realEuclideanBrownianResolventDensity a x)
      (-realEuclideanGammaTwoGaussianDensityAt a₀ x) a₀ := by
  have h := hasDerivAt_integral_euclidean_clockHeat_at ha₀ hx
  unfold realEuclideanBrownianResolventDensity realEuclideanGammaTwoGaussianDensityAt
  convert h using 1
  rw [← integral_neg]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _ht
  ring

/-- The literal cutoff derivative of the Euclidean stopped heat kernel, at every
positive cutoff and every nonzero spatial point. -/
theorem hasDerivAt_realEuclideanBrownianClock_at
    {ι : Type*} [Fintype ι] {lam : ℝ} (hlam : 0 < lam)
    {x : EuclideanSpace ℝ ι} (hx : x ≠ 0) :
    HasDerivAt (fun l : ℝ => realEuclideanBrownianResolventDensity (l ^ 2)⁻¹ x)
      (2 * (lam ^ 3)⁻¹ * realEuclideanGammaTwoGaussianDensityAt ((lam ^ 2)⁻¹) x) lam := by
  have h2 : HasDerivAt (fun l : ℝ => l ^ 2) (2 * lam) lam := by
    have h := hasDerivAt_pow 2 lam
    norm_num at h
    exact h
  have hinv : HasDerivAt (fun l : ℝ => (l ^ 2)⁻¹) (-(2 * lam) / (lam ^ 2) ^ 2) lam :=
    h2.inv (pow_ne_zero 2 hlam.ne')
  have hrate := hasDerivAt_realEuclideanBrownianResolventDensity_rateAt
    (a₀ := (lam ^ 2)⁻¹) (by positivity) hx
  have hcomp := hrate.comp lam hinv
  convert hcomp using 1
  · rfl
  · field_simp

/-- The square-root transported Gamma(2)-timed density at an arbitrary rate. -/
noncomputable def posDefBrownianGammaTwoDensityAt
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (a : ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  linearTransportDensity (posDefSqrtLinearEquiv hS)
    (realEuclideanGammaTwoGaussianDensityAt a) x

/-- Measurability of the transported arbitrary-rate Gamma(2) density. -/
theorem measurable_posDefBrownianGammaTwoDensityAt
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (a : ℝ) :
    Measurable (posDefBrownianGammaTwoDensityAt hS a) := by
  unfold posDefBrownianGammaTwoDensityAt linearTransportDensity
  exact measurable_const.mul ((measurable_realEuclideanGammaTwoGaussianDensityAt a).comp
    (posDefSqrtLinearEquiv hS).symm.toContinuousLinearEquiv.continuous.measurable)

/-- Nonnegativity of the transported arbitrary-rate Gamma(2) density. -/
theorem posDefBrownianGammaTwoDensityAt_nonneg
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (a : ℝ) (x : EuclideanSpace ℝ ι) :
    0 ≤ posDefBrownianGammaTwoDensityAt hS a x := by
  unfold posDefBrownianGammaTwoDensityAt linearTransportDensity
  exact mul_nonneg (abs_nonneg _) (realEuclideanGammaTwoGaussianDensityAt_nonneg _ _)

/-- The arbitrary-rate cutoff derivative transports with the exact Jacobian. -/
theorem hasDerivAt_posDefBrownianClock_at_aux
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) {lam : ℝ} (hlam : 0 < lam)
    {x : EuclideanSpace ℝ ι} (hx : x ≠ 0) :
    HasDerivAt (fun l => posDefBrownianClockKernel hS l x)
      (2 * (lam ^ 3)⁻¹ * posDefBrownianGammaTwoDensityAt hS ((lam ^ 2)⁻¹) x) lam := by
  let e := posDefSqrtLinearEquiv hS
  have hxe : e.symm x ≠ 0 := by
    intro hzero
    apply hx
    apply e.symm.injective
    simpa using hzero
  have h := hasDerivAt_realEuclideanBrownianClock_at (x := e.symm x) hlam hxe
  have hm := h.const_mul |(LinearMap.det (e : EuclideanSpace ℝ ι →ₗ[ℝ]
    EuclideanSpace ℝ ι))⁻¹|
  unfold posDefBrownianClockKernel posDefBrownianResolventDensity
  unfold posDefBrownianGammaTwoDensityAt linearTransportDensity
  convert hm using 1
  all_goals ring

/-- Unit-rate Gamma(2) density is the transported real self-convolution away from zero. -/
theorem posDefBrownianGammaTwoDensityAt_one_eq_selfConvolution
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) {x : EuclideanSpace ℝ ι} (hx : x ≠ 0) :
    posDefBrownianGammaTwoDensityAt hS 1 x = posDefBrownianSelfConvolution hS x := by
  let e := posDefSqrtLinearEquiv hS
  have hxe : e.symm x ≠ 0 := by
    intro hzero
    apply hx
    apply e.symm.injective
    simpa using hzero
  have hreal : realEuclideanGammaTwoGaussianDensityAt (ι := ι) 1 =
      realEuclideanGammaTwoGaussianDensity := by
    funext y
    unfold realEuclideanGammaTwoGaussianDensityAt realEuclideanGammaTwoGaussianDensity
    simp
  unfold posDefBrownianGammaTwoDensityAt posDefBrownianSelfConvolution
  rw [hreal]
  calc
    linearTransportDensity e realEuclideanGammaTwoGaussianDensity x =
        linearTransportDensity e
          (conv volume (realEuclideanBrownianResolventDensity 1)
            (realEuclideanBrownianResolventDensity 1)) x := by
      unfold linearTransportDensity
      rw [realEuclideanGammaTwoGaussianDensity_eq_real_conv hxe]
    _ = _ := linearTransportDensity_conv volume e _ _ x

/-- The totalized cutoff slope. Its value on a zero edge is chosen to agree with
self-convolution at cutoff one; zero edges are null in every tree integral. -/
noncomputable def posDefBrownianClockSlope
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (lam : ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  if x = 0 then 2 * posDefBrownianSelfConvolution hS x
  else 2 * (lam ^ 3)⁻¹ * posDefBrownianGammaTwoDensityAt hS ((lam ^ 2)⁻¹) x

/-- The totalized slope has the literal positive-cutoff derivative away from zero. -/
theorem hasDerivAt_posDefBrownianClockKernel_at
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) {lam : ℝ} (hlam : 0 < lam)
    {x : EuclideanSpace ℝ ι} (hx : x ≠ 0) :
    HasDerivAt (fun l => posDefBrownianClockKernel hS l x)
      (posDefBrownianClockSlope hS lam x) lam := by
  rw [posDefBrownianClockSlope, ite_eq_right hx]
  exact hasDerivAt_posDefBrownianClock_at_aux hS hlam hx

/-- At cutoff one the totalized slope is exactly twice the self-convolution. -/
theorem posDefBrownianClockSlope_one
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    posDefBrownianClockSlope hS 1 = fun x => 2 * posDefBrownianSelfConvolution hS x := by
  funext x
  by_cases hx : x = 0
  · simp [posDefBrownianClockSlope, hx]
  · rw [posDefBrownianClockSlope, ite_eq_right hx]
    norm_num [posDefBrownianGammaTwoDensityAt_one_eq_selfConvolution hS hx]

/-- Rate rescaling of the isotropic stopped density.  The coefficient is left in
inverse-square-root form so no identity for negative bases is used. -/
theorem realEuclideanBrownianResolventDensity_rate_scaling
    {ι : Type*} [Fintype ι] {a : ℝ} (ha : 0 < a) (x : EuclideanSpace ℝ ι) :
    realEuclideanBrownianResolventDensity a x =
      ((Real.sqrt a)⁻¹) ^ (2 - (Fintype.card ι : ℝ)) *
        realEuclideanBrownianResolventDensity 1 (Real.sqrt a • x) := by
  have hr : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have harg : (Real.sqrt a)⁻¹ • (Real.sqrt a • x) = x := by
    rw [← mul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  have hrate : (((Real.sqrt a)⁻¹) ^ 2)⁻¹ = a := by
    rw [← inv_pow, inv_inv, Real.sq_sqrt ha.le]
  have hscale := realEuclideanBrownianResolventDensity_scaling
    (ι := ι) (lam := (Real.sqrt a)⁻¹) (inv_pos.mpr hr) (Real.sqrt a • x)
  rw [harg, hrate] at hscale
  rw [hscale, ← mul_assoc, ← Real.rpow_add (inv_pos.mpr hr)]
  convert one_mul (realEuclideanBrownianResolventDensity a x) using 1
  · ring
  · simp

/-- The same rate rescaling after positive-definite covariance transport. -/
theorem posDefBrownianResolventDensity_rate_scaling
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) {a : ℝ} (ha : 0 < a)
    (x : EuclideanSpace ℝ ι) :
    posDefBrownianResolventDensity hS a x =
      ((Real.sqrt a)⁻¹) ^ (2 - (Fintype.card ι : ℝ)) *
        posDefBrownianResolventDensity hS 1 (Real.sqrt a • x) := by
  have hr := realEuclideanBrownianResolventDensity_rate_scaling (ι := ι) ha
    ((posDefSqrtLinearEquiv hS).symm x)
  have hsm : (posDefSqrtLinearEquiv hS).symm (Real.sqrt a • x) =
      Real.sqrt a • (posDefSqrtLinearEquiv hS).symm x :=
    map_smul (posDefSqrtLinearEquiv hS).symm _ _
  unfold posDefBrownianResolventDensity linearTransportDensity
  rw [hsm, hr]
  ring

/-- The exact unit-MGF domain pulled back by the rate-rescaling adjoint. -/
def posDefBrownianRateMGFDomain
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (_hS : S.PosDef) (a : ℝ) : Set (EuclideanSpace ℝ ι) :=
  {u | (Real.sqrt a)⁻¹ • u ∈ brownianStoppedMGFDomain
    (multivariateGaussian (0 : EuclideanSpace ℝ ι) S)}

/-- Every rate-rescaled MGF domain is a neighbourhood of the origin. -/
theorem posDefBrownianRateMGFDomain_mem_nhds
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (a : ℝ) :
    posDefBrownianRateMGFDomain hS a ∈ 𝓝 0 := by
  have hD : brownianStoppedMGFDomain
      (multivariateGaussian (0 : EuclideanSpace ℝ ι) S) ∈
      𝓝 ((Real.sqrt a)⁻¹ • (0 : EuclideanSpace ℝ ι)) := by
    simpa only [smul_zero] using brownianStoppedMGFDomain_mem_nhds
      (multivariateGaussian (0 : EuclideanSpace ℝ ι) S)
  have hpre := (by fun_prop : ContinuousAt
      (fun u : EuclideanSpace ℝ ι => (Real.sqrt a)⁻¹ • u) 0).preimage_mem_nhds hD
  exact hpre

/-- Weighted exponential integrability of every positive-rate covariance density,
transported from the completed unit-rate MGF package. -/
theorem integrable_exp_mul_posDefBrownianResolventDensity_at_rate
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) {a : ℝ} (ha : 0 < a)
    {u : EuclideanSpace ℝ ι} (hu : u ∈ posDefBrownianRateMGFDomain hS a) :
    Integrable (fun x => posDefBrownianResolventDensity hS a x *
      Real.exp (inner ℝ x u)) volume := by
  have hr : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hbase := integrable_exp_mul_posDefBrownianResolventDensity hS hu
  have hcomp := hbase.comp_smul (R := Real.sqrt a) hr.ne'
  let C : ℝ := ((Real.sqrt a)⁻¹) ^ (2 - (Fintype.card ι : ℝ))
  refine Integrable.congr (hcomp.const_mul C) (ae_of_all _ fun x => ?_)
  dsimp only
  change C * (posDefBrownianResolventDensity hS 1 (Real.sqrt a • x) *
      Real.exp (inner ℝ (Real.sqrt a • x) ((Real.sqrt a)⁻¹ • u))) = _
  have hi : inner ℝ (Real.sqrt a • x) ((Real.sqrt a)⁻¹ • u) = inner ℝ x u := by
    simp only [real_inner_smul_left, real_inner_smul_right]
    rw [← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
  rw [hi, posDefBrownianResolventDensity_rate_scaling hS ha x]
  dsimp [C]
  ring

/-- Elementary clock bound: `t exp (-a t)` is dominated by a fixed multiple of
`exp (-(a/2) t)` on positive times. -/
theorem mul_exp_neg_le_const_mul_exp_neg_half
    {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    t * Real.exp (-(a * t)) ≤
      (2 * a⁻¹ * Real.exp (-1)) * Real.exp (-((a / 2) * t)) := by
  let X : ℝ := Real.exp (-(a * t / 2))
  have hX : 0 < X := Real.exp_pos _
  have hexp : Real.exp (-(a * t)) = X * X := by
    dsimp [X]
    rw [← Real.exp_add]
    congr 2
    ring
  have hhalf : -((a / 2) * t) = -(a * t / 2) := by ring
  have h := Real.mul_exp_neg_le_exp_neg_one (a * t / 2)
  have hm := mul_le_mul_of_nonneg_right h (mul_nonneg (by positivity : 0 ≤ 2 * a⁻¹) hX.le)
  change a * t / 2 * X * (2 * a⁻¹ * X) ≤ Real.exp (-1) * (2 * a⁻¹ * X) at hm
  rw [hexp, hhalf]
  change t * (X * X) ≤ 2 * a⁻¹ * Real.exp (-1) * X
  calc
    t * (X * X) = a * t / 2 * X * (2 * a⁻¹ * X) := by
      field_simp [ha.ne']
    _ ≤ Real.exp (-1) * (2 * a⁻¹ * X) := hm
    _ = 2 * a⁻¹ * Real.exp (-1) * X := by ring

/-- Gamma(2) heat mass at rate `a` is dominated by the stopped resolvent at rate
`a/2`, away from the spatial origin. -/
theorem realEuclideanGammaTwoGaussianDensityAt_le_rateHalf
    {ι : Type*} [Fintype ι] {a : ℝ} (ha : 0 < a)
    {x : EuclideanSpace ℝ ι} (hx : x ≠ 0) :
    realEuclideanGammaTwoGaussianDensityAt a x ≤
      (2 * a⁻¹ * Real.exp (-1)) * realEuclideanBrownianResolventDensity (a / 2) x := by
  let _ : Nonempty ι := nonempty_fintype_of_euclidean_ne_zero hx
  unfold realEuclideanGammaTwoGaussianDensityAt realEuclideanBrownianResolventDensity
  rw [← MeasureTheory.integral_const_mul]
  refine integral_mono (integrableOn_realEuclideanGammaTwoHeatAt ha hx)
    ((integrable_euclidean_clockHeat (by linarith : 0 < a / 2) hx).const_mul _) ?_
  intro t
  by_cases ht : 0 < t
  · simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
      (mul_exp_neg_le_const_mul_exp_neg_half (a := a) (t := t) ha ht)
      (euclideanGaussianPDFReal_nonneg (ι := ι) t.toNNReal x)
  · simp [Real.toNNReal_eq_zero.mpr (le_of_not_gt ht), euclideanGaussianPDFReal,
      piGaussianPDFReal, gaussianPDFReal_zero_var]

/-- Covariance transport preserves lower-rate resolvent domination. -/
theorem posDefBrownianResolventDensity_mono_of_ne_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) {a b : ℝ} (hba : b ≤ a) (hb : 0 < b)
    {x : EuclideanSpace ℝ ι} (hx : x ≠ 0) :
    posDefBrownianResolventDensity hS a x ≤ posDefBrownianResolventDensity hS b x := by
  let e := posDefSqrtLinearEquiv hS
  have hxe : e.symm x ≠ 0 := by
    intro hzero
    apply hx
    apply e.symm.injective
    simpa using hzero
  unfold posDefBrownianResolventDensity linearTransportDensity
  exact mul_le_mul_of_nonneg_left
    (realEuclideanBrownianResolventDensity_mono_of_ne_zero hba hb hxe) (abs_nonneg _)

/-- Covariance transport preserves Gamma(2) rate monotonicity. -/
theorem posDefBrownianGammaTwoDensityAt_mono_of_ne_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) {a b : ℝ} (hba : b ≤ a) (hb : 0 < b)
    {x : EuclideanSpace ℝ ι} (hx : x ≠ 0) :
    posDefBrownianGammaTwoDensityAt hS a x ≤ posDefBrownianGammaTwoDensityAt hS b x := by
  let e := posDefSqrtLinearEquiv hS
  have hxe : e.symm x ≠ 0 := by
    intro hzero
    apply hx
    apply e.symm.injective
    simpa using hzero
  unfold posDefBrownianGammaTwoDensityAt linearTransportDensity
  exact mul_le_mul_of_nonneg_left
    (realEuclideanGammaTwoGaussianDensityAt_mono_of_ne_zero hba hb hxe) (abs_nonneg _)

/-- The half-rate resolvent bound transports with the same scalar constant. -/
theorem posDefBrownianGammaTwoDensityAt_le_rateHalf
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) {a : ℝ} (ha : 0 < a)
    {x : EuclideanSpace ℝ ι} (hx : x ≠ 0) :
    posDefBrownianGammaTwoDensityAt hS a x ≤
      (2 * a⁻¹ * Real.exp (-1)) * posDefBrownianResolventDensity hS (a / 2) x := by
  let e := posDefSqrtLinearEquiv hS
  have hxe : e.symm x ≠ 0 := by
    intro hzero
    apply hx
    apply e.symm.injective
    simpa using hzero
  have h := realEuclideanGammaTwoGaussianDensityAt_le_rateHalf ha hxe
  unfold posDefBrownianGammaTwoDensityAt posDefBrownianResolventDensity linearTransportDensity
  calc
    |(LinearMap.det (e : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι))⁻¹| *
        realEuclideanGammaTwoGaussianDensityAt a (e.symm x) ≤
      |(LinearMap.det (e : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι))⁻¹| *
        ((2 * a⁻¹ * Real.exp (-1)) * realEuclideanBrownianResolventDensity (a / 2)
          (e.symm x)) := mul_le_mul_of_nonneg_left h (abs_nonneg _)
    _ = _ := by ring

/-- Product of arbitrary inner-product atoms assigned to one tree vertex. -/
noncomputable def vertexInnerMonomial
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k τ : Type*} [Fintype k] (s : Finset τ) (v : τ → k)
    (u : τ → E) (a : τ → ℕ) (i : k) (x : E) : ℝ := by
  classical
  exact ∏ q ∈ s with v q = i, (inner ℝ (u q) x) ^ (a q)

/-- Total exponent of the inner-product atoms assigned to one vertex. -/
noncomputable def vertexInnerMonomialDegree
    {k τ : Type*} [Fintype k] (s : Finset τ) (v : τ → k) (a : τ → ℕ) (i : k) : ℕ := by
  classical
  exact ∑ q ∈ s with v q = i, a q

/-- The grouped inner-product monomial on the plain coordinate carrier. -/
noncomputable def plainVertexInnerMonomial
    {d : ℕ} {k τ : Type*} [Fintype k] (s : Finset τ) (v : τ → k)
    (u : τ → EuclideanSpace ℝ (Fin d)) (a : τ → ℕ) (i : k) (x : Fin d → ℝ) : ℝ :=
  vertexInnerMonomial s v u a i (toLp 2 x)

/-- Vertex degrees sum to the total number of monomial atoms, with multiplicity. -/
theorem sum_vertexInnerMonomialDegree
    {k τ : Type*} [Fintype k]
    (s : Finset τ) (v : τ → k) (a : τ → ℕ) :
    (∑ i, vertexInnerMonomialDegree s v a i) = ∑ q ∈ s, a q := by
  classical
  simpa only [vertexInnerMonomialDegree] using (Finset.sum_fiberwise s v a)

/-- Exact homogeneity of an arbitrary grouped inner-product monomial. -/
theorem vertexInnerMonomial_smul
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k τ : Type*} [Fintype k]
    (s : Finset τ) (v : τ → k) (u : τ → E) (a : τ → ℕ) (i : k)
    (c : ℝ) (x : E) :
    vertexInnerMonomial s v u a i (c • x) =
      c ^ vertexInnerMonomialDegree s v a i * vertexInnerMonomial s v u a i x := by
  classical
  simp only [vertexInnerMonomial, vertexInnerMonomialDegree, real_inner_smul_right,
    mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

/-- Plain-carrier homogeneity, through the genuine `toLp` linear isometry. -/
theorem plainVertexInnerMonomial_smul
    {d : ℕ} {k τ : Type*} [Fintype k]
    (s : Finset τ) (v : τ → k) (u : τ → EuclideanSpace ℝ (Fin d)) (a : τ → ℕ)
    (i : k) (c : ℝ) (x : Fin d → ℝ) :
    plainVertexInnerMonomial s v u a i (c • x) =
      c ^ vertexInnerMonomialDegree s v a i * plainVertexInnerMonomial s v u a i x := by
  unfold plainVertexInnerMonomial
  rw [WithLp.toLp_smul, vertexInnerMonomial_smul]

/-- Plain arbitrary-rate Gamma(2) density. -/
noncomputable def plainPosDefBrownianGammaTwoDensityAt
    {d : ℕ} [DecidableEq (Fin d)] {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) (a : ℝ) (x : Fin d → ℝ) : ℝ :=
  posDefBrownianGammaTwoDensityAt hS a (toLp 2 x)

/-- Plain totalized cutoff slope. -/
noncomputable def plainPosDefBrownianClockSlope
    {d : ℕ} [DecidableEq (Fin d)] {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) (lam : ℝ) (x : Fin d → ℝ) : ℝ :=
  if x = 0 then 2 * plainPosDefBrownianSelfConvolution hS x
  else 2 * (lam ^ 3)⁻¹ * plainPosDefBrownianGammaTwoDensityAt hS ((lam ^ 2)⁻¹) x

/-- Plain positive-cutoff derivative away from a zero edge. -/
theorem hasDerivAt_plainPosDefBrownianClockKernel_at
    {d : ℕ} [Nonempty (Fin d)] [DecidableEq (Fin d)]
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) {lam : ℝ} (hlam : 0 < lam)
    {x : Fin d → ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun l => plainPosDefBrownianClockKernel hS l x)
      (plainPosDefBrownianClockSlope hS lam x) lam := by
  have hx' : (toLp 2 x : EuclideanSpace ℝ (Fin d)) ≠ 0 := by simpa using hx
  rw [plainPosDefBrownianClockSlope, ite_eq_right hx]
  exact hasDerivAt_posDefBrownianClock_at_aux hS hlam hx'

/-- Plain cutoff-one derivative identification, globally after totalization. -/
theorem plainPosDefBrownianClockSlope_one
    {d : ℕ} [Nonempty (Fin d)] [DecidableEq (Fin d)]
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    plainPosDefBrownianClockSlope hS 1 =
      fun x => 2 * plainPosDefBrownianSelfConvolution hS x := by
  funext x
  by_cases hx : x = 0
  · simp [plainPosDefBrownianClockSlope, hx]
  · have hx' : (toLp 2 x : EuclideanSpace ℝ (Fin d)) ≠ 0 := by simpa using hx
    rw [plainPosDefBrownianClockSlope, ite_eq_right hx]
    norm_num [plainPosDefBrownianGammaTwoDensityAt,
      plainPosDefBrownianSelfConvolution]
    exact posDefBrownianGammaTwoDensityAt_one_eq_selfConvolution hS hx'

/-- Lower-rate resolvent domination on the plain carrier. -/
theorem plainPosDefBrownianResolventDensity_mono_of_ne_zero
    {d : ℕ} [DecidableEq (Fin d)] {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) {a b : ℝ} (hba : b ≤ a) (hb : 0 < b)
    {x : Fin d → ℝ} (hx : x ≠ 0) :
    plainPosDefBrownianResolventDensity hS a x ≤
      plainPosDefBrownianResolventDensity hS b x := by
  exact posDefBrownianResolventDensity_mono_of_ne_zero hS hba hb (by simpa using hx)

/-- Every cutoff in the standard neighbourhood is bounded by the rate-`8/25`
resolvent, away from a zero edge. -/
theorem plainPosDefBrownianClockKernel_le_lowerRate
    {d : ℕ} [DecidableEq (Fin d)] {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) {t : ℝ} (ht : t ∈ brownianCutoffNhd)
    {x : Fin d → ℝ} (hx : x ≠ 0) :
    plainPosDefBrownianClockKernel hS t x ≤
      plainPosDefBrownianResolventDensity hS (8 / 25) x := by
  unfold plainPosDefBrownianClockKernel
  exact plainPosDefBrownianResolventDensity_mono_of_ne_zero hS
    ((show (8 / 25 : ℝ) ≤ 16 / 25 by norm_num).trans (inv_sq_ge_sixteen ht))
    (by norm_num) hx

/-- The explicit constant in the covariance Brownian local dominant. -/
noncomputable def plainPosDefBrownianDominantConstant : ℝ :=
  (128 / 27) * (2 * (16 / 25 : ℝ)⁻¹ * Real.exp (-1))

/-- Uniform lower-rate domination of the plain cutoff slope on the standard
neighbourhood, away from a zero edge. -/
theorem norm_plainPosDefBrownianClockSlope_le_lowerRate
    {d : ℕ} [Nonempty (Fin d)] [DecidableEq (Fin d)]
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) {t : ℝ}
    (ht : t ∈ brownianCutoffNhd) {x : Fin d → ℝ} (hx : x ≠ 0) :
    ‖plainPosDefBrownianClockSlope hS t x‖ ≤ plainPosDefBrownianDominantConstant *
      plainPosDefBrownianResolventDensity hS (8 / 25) x := by
  have ht0 : 0 < t := lt_trans (by norm_num) ht.1
  have ht3 : (3 : ℝ) / 4 ≤ t := ht.1.le
  have hcube : ((3 : ℝ) / 4) ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ (by norm_num) ht3 3
  have hinv : (t ^ 3)⁻¹ ≤ (((3 : ℝ) / 4) ^ 3)⁻¹ :=
    (inv_le_inv₀ (by positivity) (by positivity)).mpr hcube
  have h64 : (((3 : ℝ) / 4) ^ 3)⁻¹ = 64 / 27 := by norm_num
  have hcoef : (2 : ℝ) * (t ^ 3)⁻¹ ≤ 128 / 27 := by nlinarith [hinv, h64]
  have hgamma : plainPosDefBrownianGammaTwoDensityAt hS (t ^ 2)⁻¹ x ≤
      plainPosDefBrownianGammaTwoDensityAt hS (16 / 25) x :=
    posDefBrownianGammaTwoDensityAt_mono_of_ne_zero hS (inv_sq_ge_sixteen ht)
      (by norm_num) (by simpa using hx)
  have hhalf : plainPosDefBrownianGammaTwoDensityAt hS (16 / 25) x ≤
      (2 * (16 / 25 : ℝ)⁻¹ * Real.exp (-1)) *
        plainPosDefBrownianResolventDensity hS (8 / 25) x := by
    have h := posDefBrownianGammaTwoDensityAt_le_rateHalf hS
      (x := (toLp 2 x : EuclideanSpace ℝ (Fin d)))
      (by norm_num : (0 : ℝ) < 16 / 25) (by simpa using hx)
    have hrate : (16 / 25 : ℝ) / 2 = 8 / 25 := by norm_num
    rw [hrate] at h
    exact h
  have hgnn : 0 ≤ plainPosDefBrownianGammaTwoDensityAt hS (t ^ 2)⁻¹ x :=
    posDefBrownianGammaTwoDensityAt_nonneg hS _ _
  have hone : 0 ≤ 2 * (t ^ 3)⁻¹ * plainPosDefBrownianGammaTwoDensityAt hS (t ^ 2)⁻¹ x :=
    mul_nonneg (mul_nonneg (by norm_num) (by positivity)) hgnn
  rw [plainPosDefBrownianClockSlope, ite_eq_right hx, Real.norm_eq_abs,
    abs_of_nonneg hone]
  calc
    2 * (t ^ 3)⁻¹ * plainPosDefBrownianGammaTwoDensityAt hS (t ^ 2)⁻¹ x ≤
        (128 / 27) * plainPosDefBrownianGammaTwoDensityAt hS (t ^ 2)⁻¹ x :=
      mul_le_mul_of_nonneg_right hcoef hgnn
    _ ≤ (128 / 27) * plainPosDefBrownianGammaTwoDensityAt hS (16 / 25) x :=
      mul_le_mul_of_nonneg_left hgamma (by norm_num)
    _ ≤ (128 / 27) * ((2 * (16 / 25 : ℝ)⁻¹ * Real.exp (-1)) *
        plainPosDefBrownianResolventDensity hS (8 / 25) x) :=
      mul_le_mul_of_nonneg_left hhalf (by norm_num)
    _ = _ := by
      unfold plainPosDefBrownianDominantConstant
      ring

/-- Vertex-grouped inner-product products regroup into one product over atoms. -/
theorem prod_vertexInnerMonomial
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k τ : Type*} [Fintype k] (s : Finset τ) (v : τ → k)
    (u : τ → E) (a : τ → ℕ) (x : k → E) :
    (∏ i, vertexInnerMonomial s v u a i (x i)) =
      ∏ q ∈ s, (inner ℝ (u q) (x (v q))) ^ (a q) := by
  classical
  unfold vertexInnerMonomial
  calc
    (∏ i, ∏ q ∈ s with v q = i, (inner ℝ (u q) (x i)) ^ (a q)) =
        ∏ i, ∏ q ∈ s with v q = i, (inner ℝ (u q) (x (v q))) ^ (a q) := by
      apply Finset.prod_congr rfl
      intro i _hi
      apply Finset.prod_congr rfl
      intro q hq
      rw [(Finset.mem_filter.mp hq).2]
    _ = _ := Finset.prod_fiberwise s v
      (fun q => inner ℝ (u q) (x (v q)) ^ (a q))

/-- All-tree/all-grouped-monomial integrability at any positive stopping rate. -/
theorem integrable_posDefBrownianRate_spatialIntegrand
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) {a₀ : ℝ} (ha₀ : 0 < a₀)
    {k : ℕ} {G : SimpleGraph (Fin (k + 1))} (hG : G.IsTree)
    {τ : Type*} (s : Finset τ) (v : τ → Fin k)
    (u : τ → EuclideanSpace ℝ ι) (a : τ → ℕ) :
    Integrable (spatialIntegrand G (posDefBrownianResolventDensity hS a₀)
      (vertexInnerMonomial s v u a))
      (Measure.pi (fun _ : Fin k => (volume : Measure (EuclideanSpace ℝ ι)))) := by
  classical
  have h := integrable_tree_diagram_of_mgf
    (posDefBrownianResolventDensity hS a₀)
    (measurable_posDefBrownianResolventDensity hS a₀)
    (posDefBrownianResolventDensity_nonneg hS a₀)
    (posDefBrownianRateMGFDomain hS a₀) (posDefBrownianRateMGFDomain_mem_nhds hS a₀)
    (fun _ hu => integrable_exp_mul_posDefBrownianResolventDensity_at_rate hS ha₀ hu)
    hG (orderedEdgesFinEquiv hG) s v u a
  refine h.congr (ae_of_all _ fun x => ?_)
  change (∏ q ∈ orderedEdges G, posDefBrownianResolventDensity hS a₀
      (rootExtend x q.1 - rootExtend x q.2)) *
      (∏ q ∈ s, (inner ℝ (u q) (x (v q))) ^ (a q)) =
    spatialIntegrand G (posDefBrownianResolventDensity hS a₀)
      (vertexInnerMonomial s v u a) x
  unfold spatialIntegrand
  rw [prod_vertexInnerMonomial]

/-- Plain-carrier version of arbitrary-rate tree/monomial integrability. -/
theorem integrable_plainPosDefBrownianRate_spatialIntegrand
    {d : ℕ} [Nonempty (Fin d)] [DecidableEq (Fin d)]
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) {a₀ : ℝ} (ha₀ : 0 < a₀)
    {k : ℕ} {G : SimpleGraph (Fin (k + 1))} (hG : G.IsTree)
    {τ : Type*} (s : Finset τ) (v : τ → Fin k)
    (u : τ → EuclideanSpace ℝ (Fin d)) (a : τ → ℕ) :
    Integrable (spatialIntegrand G (plainPosDefBrownianResolventDensity hS a₀)
      (plainVertexInnerMonomial s v u a)) (piLebesgue d k) := by
  classical
  have hE := integrable_posDefBrownianRate_spatialIntegrand hS ha₀ hG s v u a
  have hp := measurePreserving_toEuclideanTree.integrable_comp_of_integrable hE
  apply hp.congr
  filter_upwards with x
  simp only [Function.comp_apply]
  unfold spatialIntegrand plainVertexInnerMonomial plainPosDefBrownianResolventDensity
  simp_rw [rootExtend_toEuclideanTree_sub]
  simp only [toEuclideanTree]

end PercLib.CriticalLRP.LevyAnalysis

namespace PercLib.CriticalLRP.LevyAnalysis

open PercLib.CriticalLRP.TreeRecurrence

/-- Nonnegativity of the fixed dominant constant. -/
theorem plainPosDefBrownianDominantConstant_nonneg :
    0 ≤ plainPosDefBrownianDominantConstant := by
  unfold plainPosDefBrownianDominantConstant
  positivity

/-- One edge replacement has a single lower-rate spatial dominant on the
neighbourhood, provided all tree edge differences are nonzero. -/
theorem norm_parametricReplacedIntegrand_plainPosDef_le
    {d : ℕ} [Nonempty (Fin d)] [DecidableEq (Fin d)]
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) {k : ℕ}
    (G : SimpleGraph (Fin (k + 1))) {τ : Type*} (s : Finset τ) (v : τ → Fin k)
    (u : τ → EuclideanSpace ℝ (Fin d)) (a : τ → ℕ) {t : ℝ}
    (ht : t ∈ brownianCutoffNhd) (x : Fin k → (Fin d → ℝ))
    (hx : ∀ e ∈ orderedEdges G, rootExtend x e.1 - rootExtend x e.2 ≠ 0)
    {e : Fin (k + 1) × Fin (k + 1)} (he : e ∈ orderedEdges G) :
    ‖parametricReplacedIntegrand G (plainPosDefBrownianClockKernel hS)
        (plainPosDefBrownianClockSlope hS) (plainVertexInnerMonomial s v u a) e t x‖ ≤
      plainPosDefBrownianDominantConstant *
        ‖spatialIntegrand G (plainPosDefBrownianResolventDensity hS (8 / 25))
          (plainVertexInnerMonomial s v u a) x‖ := by
  classical
  have hK (e' : Fin (k + 1) × Fin (k + 1))
      (he' : e' ∈ (orderedEdges G).erase e) :
      ‖plainPosDefBrownianClockKernel hS t
          (rootExtend x e'.1 - rootExtend x e'.2)‖ ≤
        plainPosDefBrownianResolventDensity hS (8 / 25)
          (rootExtend x e'.1 - rootExtend x e'.2) := by
    have hnon : 0 ≤ plainPosDefBrownianClockKernel hS t
        (rootExtend x e'.1 - rootExtend x e'.2) :=
      posDefBrownianResolventDensity_nonneg hS _ _
    rw [Real.norm_of_nonneg hnon]
    exact plainPosDefBrownianClockKernel_le_lowerRate hS ht
      (hx e' (Finset.mem_of_mem_erase he'))
  have hKprod :
      (∏ e' ∈ (orderedEdges G).erase e,
        ‖plainPosDefBrownianClockKernel hS t
          (rootExtend x e'.1 - rootExtend x e'.2)‖) ≤
      ∏ e' ∈ (orderedEdges G).erase e,
        plainPosDefBrownianResolventDensity hS (8 / 25)
          (rootExtend x e'.1 - rootExtend x e'.2) :=
    Finset_prod_le_prod_of_nonneg _ (fun _ _ => norm_nonneg _) hK
  have hD := norm_plainPosDefBrownianClockSlope_le_lowerRate hS ht (hx e he)
  have hPnn : (0 : ℝ) ≤ ∏ i, ‖plainVertexInnerMonomial s v u a i (x i)‖ :=
    Finset.prod_nonneg fun _ _ => norm_nonneg _
  have hHerase : (0 : ℝ) ≤ ∏ e' ∈ (orderedEdges G).erase e,
      plainPosDefBrownianResolventDensity hS (8 / 25)
        (rootExtend x e'.1 - rootExtend x e'.2) :=
    Finset.prod_nonneg fun _ _ => posDefBrownianResolventDensity_nonneg hS _ _
  have hHall : (0 : ℝ) ≤ ∏ e' ∈ orderedEdges G,
      plainPosDefBrownianResolventDensity hS (8 / 25)
        (rootExtend x e'.1 - rootExtend x e'.2) :=
    Finset.prod_nonneg fun _ _ => posDefBrownianResolventDensity_nonneg hS _ _
  have hHer :
      plainPosDefBrownianResolventDensity hS (8 / 25)
          (rootExtend x e.1 - rootExtend x e.2) *
        (∏ e' ∈ (orderedEdges G).erase e,
          plainPosDefBrownianResolventDensity hS (8 / 25)
            (rootExtend x e'.1 - rootExtend x e'.2)) =
      ∏ e' ∈ orderedEdges G, plainPosDefBrownianResolventDensity hS (8 / 25)
        (rootExtend x e'.1 - rootExtend x e'.2) :=
    Finset.mul_prod_erase (orderedEdges G)
      (fun e' : Fin (k + 1) × Fin (k + 1) =>
        plainPosDefBrownianResolventDensity hS (8 / 25)
          (rootExtend x e'.1 - rootExtend x e'.2)) he
  have hnorm :
      ‖spatialIntegrand G (plainPosDefBrownianResolventDensity hS (8 / 25))
          (plainVertexInnerMonomial s v u a) x‖ =
        (∏ e' ∈ orderedEdges G, plainPosDefBrownianResolventDensity hS (8 / 25)
          (rootExtend x e'.1 - rootExtend x e'.2)) *
        ∏ i, ‖plainVertexInnerMonomial s v u a i (x i)‖ := by
    unfold spatialIntegrand
    rw [norm_mul, norm_prod, norm_prod]
    congr 1
    apply Finset.prod_congr rfl
    intro e' _he'
    exact Real.norm_of_nonneg (posDefBrownianResolventDensity_nonneg hS _ _)
  rw [parametricReplacedIntegrand, norm_mul, norm_mul, norm_prod, norm_prod, hnorm]
  have h1 :
      ‖plainPosDefBrownianClockSlope hS t (rootExtend x e.1 - rootExtend x e.2)‖ *
          (∏ e' ∈ (orderedEdges G).erase e,
            ‖plainPosDefBrownianClockKernel hS t
              (rootExtend x e'.1 - rootExtend x e'.2)‖) ≤
        (plainPosDefBrownianDominantConstant *
          plainPosDefBrownianResolventDensity hS (8 / 25)
            (rootExtend x e.1 - rootExtend x e.2)) *
        ∏ e' ∈ (orderedEdges G).erase e,
          plainPosDefBrownianResolventDensity hS (8 / 25)
            (rootExtend x e'.1 - rootExtend x e'.2) := by
    apply mul_le_mul hD hKprod (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    exact mul_nonneg plainPosDefBrownianDominantConstant_nonneg
      (posDefBrownianResolventDensity_nonneg hS _ _)
  have h2 := mul_le_mul h1 (le_refl (∏ i, ‖plainVertexInnerMonomial s v u a i (x i)‖))
    hPnn (mul_nonneg (mul_nonneg plainPosDefBrownianDominantConstant_nonneg
      (posDefBrownianResolventDensity_nonneg hS _ _)) hHerase)
  apply h2.trans_eq
  calc
    ((plainPosDefBrownianDominantConstant *
          plainPosDefBrownianResolventDensity hS (8 / 25)
            (rootExtend x e.1 - rootExtend x e.2)) *
        (∏ e' ∈ (orderedEdges G).erase e,
          plainPosDefBrownianResolventDensity hS (8 / 25)
            (rootExtend x e'.1 - rootExtend x e'.2))) *
        (∏ i, ‖plainVertexInnerMonomial s v u a i (x i)‖) =
      (plainPosDefBrownianDominantConstant *
        ((plainPosDefBrownianResolventDensity hS (8 / 25)
            (rootExtend x e.1 - rootExtend x e.2)) *
          ∏ e' ∈ (orderedEdges G).erase e,
            plainPosDefBrownianResolventDensity hS (8 / 25)
              (rootExtend x e'.1 - rootExtend x e'.2))) *
        (∏ i, ‖plainVertexInnerMonomial s v u a i (x i)‖) := by ring
    _ = _ := by rw [hHer]; ring

/-- The common integrable local dominant for all edge replacements. -/
noncomputable def plainPosDefBrownianDominant
    {d : ℕ} [DecidableEq (Fin d)] {S : Matrix (Fin d) (Fin d) ℝ}
    (_hS : S.PosDef) {k : ℕ} (G : SimpleGraph (Fin (k + 1)))
    {τ : Type*} (s : Finset τ) (v : τ → Fin k)
    (u : τ → EuclideanSpace ℝ (Fin d)) (a : τ → ℕ) (x : Fin k → (Fin d → ℝ)) : ℝ := by
  classical
  exact plainPosDefBrownianDominantConstant * ∑ _e ∈ orderedEdges G,
    ‖spatialIntegrand G (plainPosDefBrownianResolventDensity _hS (8 / 25))
      (plainVertexInnerMonomial s v u a) x‖

/-- Integrability of the exact lower-rate dominant. -/
theorem integrable_plainPosDefBrownianDominant
    {d : ℕ} [Nonempty (Fin d)] [DecidableEq (Fin d)]
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    {k : ℕ} {G : SimpleGraph (Fin (k + 1))} (hG : G.IsTree)
    {τ : Type*} (s : Finset τ) (v : τ → Fin k)
    (u : τ → EuclideanSpace ℝ (Fin d)) (a : τ → ℕ) :
    Integrable (plainPosDefBrownianDominant hS G s v u a) (piLebesgue d k) := by
  classical
  have hi := (integrable_plainPosDefBrownianRate_spatialIntegrand hS
    (by norm_num : (0 : ℝ) < 8 / 25) hG s v u a).norm
  unfold plainPosDefBrownianDominant
  exact (integrable_finsetSum (orderedEdges G) (fun _ _ => hi)).const_mul _

/-- The sum of all replacement derivatives is uniformly dominated on the
standard cutoff neighbourhood. -/
theorem norm_sum_parametricReplacedIntegrand_plainPosDef_le
    {d : ℕ} [Nonempty (Fin d)] [DecidableEq (Fin d)]
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) {k : ℕ}
    (G : SimpleGraph (Fin (k + 1))) {τ : Type*} (s : Finset τ) (v : τ → Fin k)
    (u : τ → EuclideanSpace ℝ (Fin d)) (a : τ → ℕ) {t : ℝ}
    (ht : t ∈ brownianCutoffNhd) (x : Fin k → (Fin d → ℝ))
    (hx : ∀ e ∈ orderedEdges G, rootExtend x e.1 - rootExtend x e.2 ≠ 0) :
    ‖∑ e ∈ orderedEdges G, parametricReplacedIntegrand G
      (plainPosDefBrownianClockKernel hS) (plainPosDefBrownianClockSlope hS)
      (plainVertexInnerMonomial s v u a) e t x‖ ≤
        plainPosDefBrownianDominant hS G s v u a x := by
  classical
  calc
    _ ≤ ∑ e ∈ orderedEdges G, ‖parametricReplacedIntegrand G
        (plainPosDefBrownianClockKernel hS) (plainPosDefBrownianClockSlope hS)
        (plainVertexInnerMonomial s v u a) e t x‖ := norm_sum_le _ _
    _ ≤ ∑ _e ∈ orderedEdges G, plainPosDefBrownianDominantConstant *
        ‖spatialIntegrand G (plainPosDefBrownianResolventDensity hS (8 / 25))
          (plainVertexInnerMonomial s v u a) x‖ := by
      apply Finset.sum_le_sum
      intro e he
      exact norm_parametricReplacedIntegrand_plainPosDef_le hS G s v u a ht x hx he
    _ = _ := by rw [plainPosDefBrownianDominant, Finset.mul_sum]

/-- Almost-everywhere form of the uniform replacement dominant. -/
theorem ae_norm_sum_parametricReplacedIntegrand_plainPosDef_le
    {d : ℕ} [Nonempty (Fin d)] [DecidableEq (Fin d)]
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) {k : ℕ}
    (G : SimpleGraph (Fin (k + 1))) {τ : Type*} (s : Finset τ) (v : τ → Fin k)
    (u : τ → EuclideanSpace ℝ (Fin d)) (a : τ → ℕ) {t : ℝ}
    (ht : t ∈ brownianCutoffNhd) :
    ∀ᵐ x ∂piLebesgue d k, ‖∑ e ∈ orderedEdges G,
      parametricReplacedIntegrand G (plainPosDefBrownianClockKernel hS)
        (plainPosDefBrownianClockSlope hS) (plainVertexInnerMonomial s v u a) e t x‖ ≤
      plainPosDefBrownianDominant hS G s v u a x := by
  filter_upwards [ae_orderedEdges_difference_ne_zero G] with x hx
  exact norm_sum_parametricReplacedIntegrand_plainPosDef_le hS G s v u a ht x hx

/-- Measurability of the plain clock-parametric tree integrand at every cutoff. -/
theorem measurable_parametricIntegrand_plainPosDefBrownian
    {d : ℕ} [Nonempty (Fin d)] [DecidableEq (Fin d)]
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) {k : ℕ}
    (G : SimpleGraph (Fin (k + 1))) {τ : Type*} (s : Finset τ) (v : τ → Fin k)
    (u : τ → EuclideanSpace ℝ (Fin d)) (a : τ → ℕ) (t : ℝ) :
    Measurable (parametricIntegrand G (plainPosDefBrownianClockKernel hS)
      (plainVertexInnerMonomial s v u a) t) := by
  classical
  have hroot (i : Fin (k + 1)) :
      Measurable (fun x : Fin k → (Fin d → ℝ) => rootExtend x i) := by
    induction i using Fin.cases with
    | zero => exact measurable_const
    | succ j => exact measurable_pi_apply j
  have hed (e : Fin (k + 1) × Fin (k + 1)) :
      Measurable (fun x : Fin k → (Fin d → ℝ) => rootExtend x e.1 - rootExtend x e.2) :=
    (hroot e.1).sub (hroot e.2)
  apply Measurable.mul
  · apply Finset.measurable_prod
    intro e _he
    exact (measurable_posDefBrownianResolventDensity hS _).comp (by fun_prop)
  · apply Finset.measurable_prod
    intro i _hi
    unfold plainVertexInnerMonomial vertexInnerMonomial
    fun_prop

/-- Plain `hF_int` and `hR_int`, transported from the completed covariance
unit-cutoff package, for every grouped source monomial. -/
theorem integrable_plainPosDefBrownian_clock_tree_and_replacements
    {d : ℕ} [Nonempty (Fin d)] [DecidableEq (Fin d)]
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    {k : ℕ} {G : SimpleGraph (Fin (k + 1))} (hG : G.IsTree)
    {τ : Type*} (s : Finset τ) (v : τ → Fin k)
    (u : τ → EuclideanSpace ℝ (Fin d)) (a : τ → ℕ) :
    Integrable (parametricIntegrand G (plainPosDefBrownianClockKernel hS)
      (plainVertexInnerMonomial s v u a) 1) (piLebesgue d k) ∧
      ∀ e ∈ orderedEdges G,
        Integrable (parametricReplacedIntegrand G (plainPosDefBrownianClockKernel hS)
          (plainPosDefBrownianClockSlope hS) (plainVertexInnerMonomial s v u a) e 1)
          (piLebesgue d k) := by
  classical
  have hboth := integrable_posDefBrownian_clock_tree_and_replacements hS hG s v u a
  constructor
  · have hp := measurePreserving_toEuclideanTree.integrable_comp_of_integrable hboth.1
    apply hp.congr
    filter_upwards with x
    simp only [Function.comp_apply]
    unfold parametricIntegrand plainVertexInnerMonomial plainPosDefBrownianClockKernel
      plainPosDefBrownianResolventDensity vertexInnerMonomial
    simp_rw [rootExtend_toEuclideanTree_sub]
    simp only [toEuclideanTree]
    rw [posDefBrownianClockKernel_one]
    norm_num only [one_pow, inv_one]
    congr 2
    funext i
    apply Finset.prod_congr (by ext q; simp)
    intro q _hq
    rfl
  · intro e he
    have hp := measurePreserving_toEuclideanTree.integrable_comp_of_integrable
      (hboth.2 e he)
    apply hp.congr
    filter_upwards with x
    simp only [Function.comp_apply]
    unfold parametricReplacedIntegrand plainVertexInnerMonomial plainPosDefBrownianClockKernel
      plainPosDefBrownianResolventDensity vertexInnerMonomial
    rw [plainPosDefBrownianClockSlope_one]
    unfold plainPosDefBrownianSelfConvolution
    rw [posDefBrownianClockKernel_one]
    simp_rw [rootExtend_toEuclideanTree_sub]
    simp only [toEuclideanTree]
    norm_num only [one_pow, inv_one]
    congr 2
    funext i
    apply Finset.prod_congr (by ext q; simp)
    intro q _hq
    rfl

end PercLib.CriticalLRP.LevyAnalysis

namespace PercLib.CriticalLRP.TreeRecurrence

open MeasureTheory Set Filter
open scoped Topology BigOperators

/-- Tree Haar substitution for arbitrary homogeneous vertex weights.  This is
the source-scaling input for products of linear forms, without expanding them
into coordinate monomials. -/
theorem spatialIntegral_eq_scaled_parametricIntegral_of_kernel_scaling_homogeneous
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {k : ℕ} (G : SimpleGraph (Fin (k + 1))) (hG : G.IsTree)
    (κ : E → ℝ) (Q : ℝ → E → ℝ) (degree : Fin k → ℕ) (P : Fin k → E → ℝ)
    (p : ℕ) (hp : ∑ i, degree i = p)
    (hP : ∀ i c z, P i (c • z) = c ^ degree i * P i z)
    (μ : Measure (Fin k → E)) [μ.IsAddHaarMeasure]
    (lam : ℝ) (hlam : 0 < lam)
    (hkernel : ∀ z, κ z =
      lam ^ ((Module.finrank ℝ E : ℝ) - 2) * Q lam (lam • z)) :
    spatialIntegral G κ P μ =
      lam ^ (-((p : ℝ) + 2 * (k : ℝ))) * parametricIntegral G Q P μ lam := by
  classical
  have hpoint (z : Fin k → E) :
      spatialIntegrand G κ P (lam⁻¹ • z) =
        (lam ^ ((Module.finrank ℝ E : ℝ) - 2)) ^ k * (lam⁻¹) ^ p *
          parametricIntegrand G Q P lam z := by
    have hedge (e : Fin (k + 1) × Fin (k + 1)) :
        κ (rootExtend (lam⁻¹ • z) e.1 - rootExtend (lam⁻¹ • z) e.2) =
          lam ^ ((Module.finrank ℝ E : ℝ) - 2) *
            Q lam (rootExtend z e.1 - rootExtend z e.2) := by
      rw [rootExtend_smul_apply, rootExtend_smul_apply, ← smul_sub,
        hkernel, smul_inv_smul₀ hlam.ne']
    simp only [spatialIntegrand, parametricIntegrand]
    simp_rw [hedge]
    rw [Finset.prod_mul_distrib]
    simp only [Finset.prod_const, card_orderedEdges_of_isTree hG]
    change (lam ^ ((Module.finrank ℝ E : ℝ) - 2)) ^ k * _ *
        (∏ i, P i ((lam⁻¹ • z) i)) =
      (lam ^ ((Module.finrank ℝ E : ℝ) - 2)) ^ k * (lam⁻¹) ^ p *
        ((∏ e ∈ orderedEdges G, Q lam (rootExtend z e.1 - rootExtend z e.2)) *
          ∏ i, P i (z i))
    have hmono : (∏ i, P i ((lam⁻¹ • z) i)) =
        (lam⁻¹) ^ p * ∏ i, P i (z i) := by
      simp only [Pi.smul_apply, hP, Finset.prod_mul_distrib,
        Finset.prod_pow_eq_pow_sum, hp]
    rw [hmono]
    ring
  have hfin : Module.finrank ℝ (Fin k → E) = k * Module.finrank ℝ E := by
    rw [Module.finrank_pi_fintype]
    simp
  have haar := Measure.integral_comp_inv_smul_of_nonneg μ
    (spatialIntegrand G κ P) hlam.le
  rw [hfin, smul_eq_mul] at haar
  have hL : (lam ^ ((Module.finrank ℝ E : ℝ) - 2)) ^ k =
      lam ^ ((k : ℝ) * ((Module.finrank ℝ E : ℝ) - 2)) := by
    calc
      (lam ^ ((Module.finrank ℝ E : ℝ) - 2)) ^ k =
          (lam ^ ((Module.finrank ℝ E : ℝ) - 2)) ^ (k : ℝ) :=
        (Real.rpow_natCast _ _).symm
      _ = lam ^ (((Module.finrank ℝ E : ℝ) - 2) * (k : ℝ)) :=
        (Real.rpow_mul hlam.le _ _).symm
      _ = lam ^ ((k : ℝ) * ((Module.finrank ℝ E : ℝ) - 2)) := by
        congr 1
        ring
  have hInv : (lam⁻¹) ^ p = lam ^ (-(p : ℝ)) := by
    calc
      (lam⁻¹) ^ p = (lam⁻¹) ^ (p : ℝ) := (Real.rpow_natCast _ _).symm
      _ = (lam ^ (p : ℝ))⁻¹ := Real.inv_rpow hlam.le _
      _ = lam ^ (-(p : ℝ)) := (Real.rpow_neg hlam.le _).symm
  have hfactor : (lam ^ ((Module.finrank ℝ E : ℝ) - 2)) ^ k * (lam⁻¹) ^ p =
      lam ^ ((k * Module.finrank ℝ E : ℕ) : ℝ) *
        lam ^ (-((p : ℝ) + 2 * (k : ℝ))) := by
    rw [hL, hInv, ← Real.rpow_add hlam, ← Real.rpow_add hlam]
    congr 1
    push_cast
    ring
  have hint : lam ^ (k * Module.finrank ℝ E) * spatialIntegral G κ P μ =
      lam ^ (k * Module.finrank ℝ E) *
        (lam ^ (-((p : ℝ) + 2 * (k : ℝ))) * parametricIntegral G Q P μ lam) := by
    calc
      lam ^ (k * Module.finrank ℝ E) * spatialIntegral G κ P μ =
          ∫ z, spatialIntegrand G κ P (lam⁻¹ • z) ∂μ := haar.symm
      _ = ∫ z, (lam ^ ((Module.finrank ℝ E : ℝ) - 2)) ^ k * (lam⁻¹) ^ p *
          parametricIntegrand G Q P lam z ∂μ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall hpoint
      _ = (lam ^ ((Module.finrank ℝ E : ℝ) - 2)) ^ k * (lam⁻¹) ^ p *
          parametricIntegral G Q P μ lam := by
        unfold parametricIntegral
        simp only [MeasureTheory.integral_const_mul]
      _ = lam ^ (k * Module.finrank ℝ E) *
          (lam ^ (-((p : ℝ) + 2 * (k : ℝ))) * parametricIntegral G Q P μ lam) := by
        rw [← Real.rpow_natCast lam (k * Module.finrank ℝ E), hfactor,
          Real.rpow_natCast, mul_assoc]
  exact mul_left_cancel₀ (pow_ne_zero (k * Module.finrank ℝ E) hlam.ne') hint

end PercLib.CriticalLRP.TreeRecurrence

namespace PercLib.CriticalLRP.LevyAnalysis

open PercLib.CriticalLRP.TreeRecurrence

/-- Exact heat scaling of every grouped inner-product monomial tree integral. -/
theorem spatialIntegral_plainPosDefBrownian_scaling
    {d : ℕ} [Nonempty (Fin d)] [DecidableEq (Fin d)]
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    {k : ℕ} (G : SimpleGraph (Fin (k + 1))) (hG : G.IsTree)
    {τ : Type*} (s : Finset τ) (v : τ → Fin k)
    (u : τ → EuclideanSpace ℝ (Fin d)) (a : τ → ℕ)
    (p : ℕ) (hp : ∑ q ∈ s, a q = p) {lam : ℝ} (hlam : 0 < lam) :
    spatialIntegral G (plainPosDefBrownianResolventDensity hS 1)
        (plainVertexInnerMonomial s v u a) (piLebesgue d k) =
      lam ^ (-((p : ℝ) + 2 * (k : ℝ))) *
        parametricIntegral G (plainPosDefBrownianClockKernel hS)
          (plainVertexInnerMonomial s v u a) (piLebesgue d k) lam := by
  classical
  let _ : (piLebesgue d k).IsAddHaarMeasure := by
    unfold piLebesgue
    exact { lt_top_of_isCompact := fun _ hK => IsCompact.measure_lt_top hK }
  have hdeg : (∑ i, vertexInnerMonomialDegree s v a i) = p :=
    (sum_vertexInnerMonomialDegree s v a).trans hp
  exact spatialIntegral_eq_scaled_parametricIntegral_of_kernel_scaling_homogeneous
    G hG _ _ _ _ _ hdeg (fun _ _ _ => plainVertexInnerMonomial_smul s v u a _ _ _)
    (piLebesgue d k) lam hlam (fun z => by
      simpa only [Module.finrank_fin_fun] using plainPosDefBrownianClockKernel_scaling hS hlam z)

/-- Cutoff-one identification of the plain covariance clock. -/
theorem plainPosDefBrownianClockKernel_one
    {d : ℕ} [DecidableEq (Fin d)] {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) :
    plainPosDefBrownianClockKernel hS 1 = plainPosDefBrownianResolventDensity hS 1 := by
  funext x
  simp [plainPosDefBrownianClockKernel]

/-- Differentiation under the complete spatial tree integral at cutoff one.
Only nonzero tree edges are used for the pointwise heat derivatives. -/
theorem hasDerivAt_parametricIntegral_plainPosDefBrownian
    {d : ℕ} [Nonempty (Fin d)] [DecidableEq (Fin d)]
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    {k : ℕ} {G : SimpleGraph (Fin (k + 1))} (hG : G.IsTree)
    {τ : Type*} (s : Finset τ) (v : τ → Fin k)
    (u : τ → EuclideanSpace ℝ (Fin d)) (a : τ → ℕ) :
    HasDerivAt (parametricIntegral G (plainPosDefBrownianClockKernel hS)
      (plainVertexInnerMonomial s v u a) (piLebesgue d k))
      (∑ e ∈ orderedEdges G, ∫ x, parametricReplacedIntegrand G
        (plainPosDefBrownianClockKernel hS) (plainPosDefBrownianClockSlope hS)
        (plainVertexInnerMonomial s v u a) e 1 x ∂piLebesgue d k) 1 := by
  classical
  have hF_meas : ∀ᶠ t in 𝓝 (1 : ℝ), AEStronglyMeasurable
      (parametricIntegrand G (plainPosDefBrownianClockKernel hS)
        (plainVertexInnerMonomial s v u a) t) (piLebesgue d k) := by
    filter_upwards [] with t
    exact (measurable_parametricIntegrand_plainPosDefBrownian hS G s v u a t).aestronglyMeasurable
  have hboth := integrable_plainPosDefBrownian_clock_tree_and_replacements hS hG s v u a
  have hR_meas : AEStronglyMeasurable
      (fun x => ∑ e ∈ orderedEdges G, parametricReplacedIntegrand G
        (plainPosDefBrownianClockKernel hS) (plainPosDefBrownianClockSlope hS)
        (plainVertexInnerMonomial s v u a) e 1 x) (piLebesgue d k) := by
    simpa only [Finset.sum_apply] using
      (integrable_finsetSum (μ := piLebesgue d k) (orderedEdges G) hboth.2).aestronglyMeasurable
  have hdiff : ∀ᵐ x ∂piLebesgue d k, ∀ t ∈ brownianCutoffNhd,
      HasDerivAt (fun l => parametricIntegrand G (plainPosDefBrownianClockKernel hS)
        (plainVertexInnerMonomial s v u a) l x)
        (∑ e ∈ orderedEdges G, parametricReplacedIntegrand G
          (plainPosDefBrownianClockKernel hS) (plainPosDefBrownianClockSlope hS)
          (plainVertexInnerMonomial s v u a) e t x) t := by
    filter_upwards [ae_orderedEdges_difference_ne_zero G] with x hx
    intro t ht
    have ht0 : 0 < t := lt_trans (by norm_num) ht.1
    have hprod := HasDerivAt.fun_finsetProd
      (u := orderedEdges G)
      (f := fun e l => plainPosDefBrownianClockKernel hS l
        (rootExtend x e.1 - rootExtend x e.2))
      (f' := fun e => plainPosDefBrownianClockSlope hS t
        (rootExtend x e.1 - rootExtend x e.2))
      (fun e he => hasDerivAt_plainPosDefBrownianClockKernel_at hS ht0 (hx e he))
    unfold parametricIntegrand parametricReplacedIntegrand
    convert hprod.mul_const (∏ i, plainVertexInnerMonomial s v u a i (x i)) using 1
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro e he
    simp only [smul_eq_mul]
    ring
  have hbound : ∀ᵐ x ∂piLebesgue d k, ∀ t ∈ brownianCutoffNhd,
      ‖∑ e ∈ orderedEdges G, parametricReplacedIntegrand G
        (plainPosDefBrownianClockKernel hS) (plainPosDefBrownianClockSlope hS)
        (plainVertexInnerMonomial s v u a) e t x‖ ≤
          plainPosDefBrownianDominant hS G s v u a x := by
    filter_upwards [ae_orderedEdges_difference_ne_zero G] with x hx
    intro t ht
    exact norm_sum_parametricReplacedIntegrand_plainPosDef_le hS G s v u a ht x hx
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t x => parametricIntegrand G (plainPosDefBrownianClockKernel hS)
      (plainVertexInnerMonomial s v u a) t x)
    (F' := fun t x => ∑ e ∈ orderedEdges G, parametricReplacedIntegrand G
      (plainPosDefBrownianClockKernel hS) (plainPosDefBrownianClockSlope hS)
      (plainVertexInnerMonomial s v u a) e t x)
    brownianCutoffNhd_mem_nhds hF_meas hboth.1 hR_meas hbound
    (integrable_plainPosDefBrownianDominant hS hG s v u a) hdiff).2
  have hsum := MeasureTheory.integral_finsetSum (μ := piLebesgue d k)
    (orderedEdges G) hboth.2
  rw [hsum] at h
  exact h

/-- **Arbitrary positive-definite covariance Brownian recurrence (I.5.38).**
The source weights are arbitrary finite products of inner-product linear forms,
grouped by vertex, with total degree counted with multiplicity. -/
theorem posDef_brownian_tree_recurrence
    {d : ℕ} [Nonempty (Fin d)] [DecidableEq (Fin d)]
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    {k : ℕ} (G : SimpleGraph (Fin (k + 1))) (hG : G.IsTree)
    {τ : Type*} (s : Finset τ) (v : τ → Fin k)
    (u : τ → EuclideanSpace ℝ (Fin d)) (a : τ → ℕ)
    (p : ℕ) (hp : ∑ q ∈ s, a q = p) :
    ((p : ℝ) + 2 * (k : ℝ)) *
        spatialIntegral G (plainPosDefBrownianResolventDensity hS 1)
          (plainVertexInnerMonomial s v u a) (piLebesgue d k) =
      2 * ∑ e ∈ orderedEdges G,
        replacedIntegral G (plainPosDefBrownianResolventDensity hS 1)
          (plainPosDefBrownianSelfConvolution hS)
          (plainVertexInnerMonomial s v u a) (piLebesgue d k) e := by
  classical
  have hderiv := hasDerivAt_parametricIntegral_plainPosDefBrownian hS hG s v u a
  have hedge (e : Fin (k + 1) × Fin (k + 1)) :
      (∫ x, parametricReplacedIntegrand G (plainPosDefBrownianClockKernel hS)
        (plainPosDefBrownianClockSlope hS) (plainVertexInnerMonomial s v u a) e 1 x
        ∂piLebesgue d k) =
      2 * replacedIntegral G (plainPosDefBrownianResolventDensity hS 1)
        (plainPosDefBrownianSelfConvolution hS)
        (plainVertexInnerMonomial s v u a) (piLebesgue d k) e :=
    parametricReplacedIntegral_one_eq G (plainPosDefBrownianClockKernel hS)
      (plainPosDefBrownianClockSlope hS) (plainPosDefBrownianResolventDensity hS 1)
      (plainPosDefBrownianSelfConvolution hS) (plainVertexInnerMonomial s v u a)
      (piLebesgue d k) e 2 (plainPosDefBrownianClockKernel_one hS)
      (plainPosDefBrownianClockSlope_one hS)
  have hsum : (∑ e ∈ orderedEdges G,
      ∫ x, parametricReplacedIntegrand G (plainPosDefBrownianClockKernel hS)
        (plainPosDefBrownianClockSlope hS) (plainVertexInnerMonomial s v u a) e 1 x
        ∂piLebesgue d k) = 2 * ∑ e ∈ orderedEdges G,
        replacedIntegral G (plainPosDefBrownianResolventDensity hS 1)
          (plainPosDefBrownianSelfConvolution hS)
          (plainVertexInnerMonomial s v u a) (piLebesgue d k) e := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _he => hedge e
  rw [hsum] at hderiv
  have hone := parametricIntegral_one_eq_spatialIntegral G
    (plainPosDefBrownianClockKernel hS) (plainPosDefBrownianResolventDensity hS 1)
    (plainVertexInnerMonomial s v u a) (piLebesgue d k)
    (plainPosDefBrownianClockKernel_one hS)
  have hscale : ∀ lam : ℝ, 0 < lam →
      spatialIntegral G (plainPosDefBrownianResolventDensity hS 1)
          (plainVertexInnerMonomial s v u a) (piLebesgue d k) =
        lam ^ (-((p : ℝ) + 2 * (k : ℝ))) *
          parametricIntegral G (plainPosDefBrownianClockKernel hS)
            (plainVertexInnerMonomial s v u a) (piLebesgue d k) lam := by
    intro lam hlam
    exact spatialIntegral_plainPosDefBrownian_scaling hS G hG s v u a p hp hlam
  rw [← hone] at hscale
  rw [← hone]
  exact recurrence_of_scaled_constant
    (parametricIntegral G (plainPosDefBrownianClockKernel hS)
      (plainVertexInnerMonomial s v u a) (piLebesgue d k)) _ _ hderiv hscale

end PercLib.CriticalLRP.LevyAnalysis

