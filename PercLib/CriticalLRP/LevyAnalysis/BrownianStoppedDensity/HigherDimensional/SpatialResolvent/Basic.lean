/-
New work for Ultramath `smx58k2i8`, member `m8`.
Production base: commit `371f2ac671d4397ff3dc6f47be97d824a3a6fe57`.
-/

module

public import
  PercLib.CriticalLRP.LevyAnalysis.BrownianStoppedDensity.HigherDimensional.SpatialDerivative.Basic

/-!
# Spatial differentiation of the stopped isotropic Brownian resolvent

Source comparison: Hutchcroft, arXiv:2508.18807v1, Proposition I.5.30 and its
proof use transition densities integrated against exponential clocks. This module proves genuine
spatial Fréchet regularity of the already constructed finite-dimensional isotropic Brownian
resolvent at every nonzero spatial point. It does not prove the stable branch, the scale-parameter
derivative (I.5.43), the source covariance specialization, or the full tree recurrence I.5.30.
-/

set_option autoImplicit false
set_option linter.hashCommand false

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set WithLp
open scoped ENNReal NNReal Topology Pointwise BigOperators
open scoped RealInnerProductSpace InnerProductSpace

namespace PercLib.CriticalLRP.LevyAnalysis

/-- **Spatial derivative of the stopped higher-dimensional Brownian density.**

For positive stopping rate and `x ≠ 0`, differentiation under the positive-time integral is
justified on the ball of radius `‖x‖ / 2`. The spatial derivative is controlled there by the
integrable clock function with inverse-time Gaussian decay at that smaller radius. -/
theorem hasFDerivAt_realEuclideanBrownianResolventDensity_spatial
    {ι : Type*} [Fintype ι] {a : ℝ} (ha : 0 < a)
    {x : EuclideanSpace ℝ ι} (hx : x ≠ 0) :
    HasFDerivAt (realEuclideanBrownianResolventDensity a)
      (∫ t in Ioi (0 : ℝ),
        (Real.exp (-(a * t)) *
          ((-(t.toNNReal : ℝ)⁻¹) * euclideanGaussianPDFReal t.toNNReal x)) •
            innerSL ℝ x) x := by
  let F : EuclideanSpace ℝ ι → ℝ → ℝ := fun y t =>
    Real.exp (-(a * t)) * euclideanGaussianPDFReal t.toNNReal y
  let F' : EuclideanSpace ℝ ι → ℝ → (EuclideanSpace ℝ ι →L[ℝ] ℝ) := fun y t =>
    (Real.exp (-(a * t)) *
      ((-(t.toNNReal : ℝ)⁻¹) * euclideanGaussianPDFReal t.toNNReal y)) • innerSL ℝ y
  let C₀ : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ ^ Fintype.card ι
  let r : ℝ := -(Fintype.card ι : ℝ) / 2
  let R : ℝ := 3 * ‖x‖ / 2
  let c : ℝ := (‖x‖ / 2) ^ 2 / 2
  let bound : ℝ → ℝ := fun t =>
    (C₀ * R) * (t ^ (r - 1) * Real.exp (-a * t) * Real.exp (-c / t))
  have hxnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hC₀ : 0 ≤ C₀ := by
    dsimp [C₀]
    positivity
  have hR : 0 ≤ R := by
    dsimp [R]
    positivity
  have hc : 0 < c := by
    dsimp [c]
    positivity
  have hs : Metric.ball x (‖x‖ / 2) ∈ 𝓝 x :=
    Metric.ball_mem_nhds _ (by positivity)
  have hF_meas : ∀ᶠ y in 𝓝 x,
      AEStronglyMeasurable (F y) (volume.restrict (Ioi (0 : ℝ))) := by
    filter_upwards [] with y
    dsimp [F]
    unfold euclideanGaussianPDFReal piGaussianPDFReal
    fun_prop
  have hF_int : Integrable (F x) (volume.restrict (Ioi (0 : ℝ))) :=
    integrable_euclidean_clockHeat ha hx
  have hF'_meas : AEStronglyMeasurable (F' x) (volume.restrict (Ioi (0 : ℝ))) := by
    dsimp [F']
    unfold euclideanGaussianPDFReal piGaussianPDFReal
    fun_prop
  have hbound_int : Integrable bound (volume.restrict (Ioi (0 : ℝ))) := by
    exact (integrableOn_rpow_mul_exp_neg_mul_exp_neg_div
      (b := a) (c := c) (s := r - 1) ha hc).const_mul (C₀ * R)
  have hbound : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      ∀ y ∈ Metric.ball x (‖x‖ / 2), ‖F' y t‖ ≤ bound t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    intro y hy
    have ht0 : 0 < t := ht
    have hy_upper : ‖y‖ ≤ R := by
      have hxy : ‖y - x‖ < ‖x‖ / 2 := by
        simpa only [Metric.mem_ball, dist_eq_norm] using hy
      calc
        ‖y‖ = ‖(y - x) + x‖ := by congr 1; abel
        _ ≤ ‖y - x‖ + ‖x‖ := norm_add_le _ _
        _ ≤ R := by dsimp [R]; linarith
    have hy_lower : ‖x‖ / 2 ≤ ‖y‖ := by
      have hxy : ‖x - y‖ < ‖x‖ / 2 := by
        simpa only [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hy
      have htriangle : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by
        calc
          ‖x‖ = ‖(x - y) + y‖ := by congr 1; abel
          _ ≤ ‖x - y‖ + ‖y‖ := norm_add_le _ _
      linarith
    have hcy : c ≤ ‖y‖ ^ 2 / 2 := by
      have hsquare : (‖x‖ / 2) ^ 2 ≤ ‖y‖ ^ 2 := by
        have hnonneg : 0 ≤ (‖x‖ / 2 + ‖y‖) := by positivity
        have hdiff : 0 ≤ ‖y‖ - ‖x‖ / 2 := sub_nonneg.mpr hy_lower
        nlinarith [mul_nonneg hdiff hnonneg]
      exact div_le_div_of_nonneg_right hsquare (by norm_num)
    have hexp : Real.exp (-(‖y‖ ^ 2 / 2) / t) ≤ Real.exp (-c / t) := by
      apply Real.exp_le_exp.mpr
      exact div_le_div_of_nonneg_right (neg_le_neg hcy) ht0.le
    have hpow : (t : ℝ)⁻¹ * t ^ r = t ^ (r - 1) := by
      calc
        (t : ℝ)⁻¹ * t ^ r = t ^ (-1 : ℝ) * t ^ r := by
          rw [Real.rpow_neg ht0.le, Real.rpow_one]
        _ = t ^ (-1 + r) := (Real.rpow_add ht0 _ _).symm
        _ = t ^ (r - 1) := by congr 1; ring
    have hscalar_nonpos : Real.exp (-(a * t)) *
        ((-(t : ℝ)⁻¹) * euclideanGaussianPDFReal t.toNNReal y) ≤ 0 := by
      apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      exact mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (inv_nonneg.mpr ht0.le))
        (euclideanGaussianPDFReal_nonneg _ _)
    have hnorm : ‖F' y t‖ = Real.exp (-(a * t)) * (t : ℝ)⁻¹ *
        (C₀ * t ^ r * Real.exp (-(‖y‖ ^ 2 / 2) / t)) * ‖y‖ := by
      dsimp only [F']
      rw [norm_smul, innerSL_apply_norm, Real.coe_toNNReal _ ht0.le]
      rw [Real.norm_of_nonpos hscalar_nonpos, euclideanGaussianPDFReal_toNNReal_eq ht0 y]
      dsimp [C₀, r]
      ring
    rw [hnorm]
    calc
      Real.exp (-(a * t)) * (t : ℝ)⁻¹ *
          (C₀ * t ^ r * Real.exp (-(‖y‖ ^ 2 / 2) / t)) * ‖y‖ =
          (C₀ * ‖y‖) * (t ^ (r - 1) * Real.exp (-a * t) *
            Real.exp (-(‖y‖ ^ 2 / 2) / t)) := by
        rw [← hpow]
        ring_nf
      _ ≤ (C₀ * R) * (t ^ (r - 1) * Real.exp (-a * t) *
            Real.exp (-(‖y‖ ^ 2 / 2) / t)) := by
        gcongr
      _ ≤ (C₀ * R) * (t ^ (r - 1) * Real.exp (-a * t) * Real.exp (-c / t)) := by
        gcongr
      _ = bound t := by rfl
  have hdiff : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      ∀ y ∈ Metric.ball x (‖x‖ / 2), HasFDerivAt (F · t) (F' y t) y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    intro y _hy
    have ht0 : 0 < t := ht
    have hv : t.toNNReal ≠ 0 := by
      simpa [Real.toNNReal_eq_zero] using ht0
    simpa only [F, F', smul_smul] using
      (hasFDerivAt_euclideanGaussianPDFReal hv y).const_mul (Real.exp (-(a * t)))
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le hs hF_meas hF_int hF'_meas
    hbound hbound_int hdiff

/-- The same stopped-resolvent derivative as a scalar multiple of `innerSL ℝ x`.
The scalar is minus the time integral of the inverse-time weighted heat density. -/
theorem hasFDerivAt_realEuclideanBrownianResolventDensity_spatial'
    {ι : Type*} [Fintype ι] {a : ℝ} (ha : 0 < a)
    {x : EuclideanSpace ℝ ι} (hx : x ≠ 0) :
    HasFDerivAt (realEuclideanBrownianResolventDensity a)
      (-(∫ t in Ioi (0 : ℝ), (t.toNNReal : ℝ)⁻¹ *
        (Real.exp (-(a * t)) * euclideanGaussianPDFReal t.toNNReal x)) • innerSL ℝ x) x := by
  convert hasFDerivAt_realEuclideanBrownianResolventDensity_spatial ha hx using 1
  rw [integral_smul_const]
  congr 1
  rw [← integral_neg]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have ht0 : 0 < t := ht
  dsimp only
  rw [Real.coe_toNNReal _ ht0.le]
  ring

/-- Unit-rate specialization of spatial differentiation under the stopped heat integral. -/
theorem hasFDerivAt_realEuclideanBrownianResolventDensity_unitRate_spatial
    {ι : Type*} [Fintype ι] {x : EuclideanSpace ℝ ι} (hx : x ≠ 0) :
    HasFDerivAt (realEuclideanBrownianResolventDensity 1)
      (∫ t in Ioi (0 : ℝ),
        (Real.exp (-(1 * t)) *
          ((-(t.toNNReal : ℝ)⁻¹) * euclideanGaussianPDFReal t.toNNReal x)) •
            innerSL ℝ x) x :=
  hasFDerivAt_realEuclideanBrownianResolventDensity_spatial (by norm_num) hx

#print axioms hasFDerivAt_realEuclideanBrownianResolventDensity_spatial
#print axioms hasFDerivAt_realEuclideanBrownianResolventDensity_spatial'
#print axioms hasFDerivAt_realEuclideanBrownianResolventDensity_unitRate_spatial

end PercLib.CriticalLRP.LevyAnalysis
