/-
Accepted and independently rebuilt from Ultramath `smx54j170`, member `m4`.
Production review base `deb0ac22d0d6f02ea59b04ca385bde26cf2a619c`;
reviewed scratch source `.ultramath/smx54j170/m4/Basic.lean`.
-/

module

public import PercLib.CriticalLRP.LevyAnalysis.BrownianStoppedDensity.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Finite-dimensional isotropic Gaussian densities

The standard Gaussian on a finite-dimensional Euclidean space is a product of
real Gaussians in the standard coordinates. This module makes its density
explicit and transports the density through the volume-preserving `toLp`
equivalence. A positive-time mixture theorem then treats the actual stopped
isotropic Brownian law, without a discrete or Dirac surrogate.
-/

set_option autoImplicit false
set_option linter.hashCommand false

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set WithLp
open scoped ENNReal NNReal Topology Pointwise MeasureTheory Convolution

namespace PercLib.CriticalLRP.LevyAnalysis

variable {ι : Type*} [Fintype ι]

/-- The coordinate-product density of an isotropic Gaussian on `ι → ℝ`.
Zero variance is retained only as a real-function value; the Dirac law at time
zero is not confused with a Lebesgue density. -/
noncomputable def piGaussianPDFReal (v : ℝ≥0) (x : ι → ℝ) : ℝ :=
  ∏ i, gaussianPDFReal 0 v (x i)

/-- Its `ENNReal` representative. -/
noncomputable def piGaussianPDF (v : ℝ≥0) (x : ι → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (piGaussianPDFReal v x)

/-- The same isotropic density on the genuine finite-dimensional Euclidean carrier. -/
noncomputable def euclideanGaussianPDFReal (v : ℝ≥0) (x : EuclideanSpace ℝ ι) : ℝ :=
  piGaussianPDFReal v (WithLp.ofLp x)

/-- Its `ENNReal` representative on Euclidean space. -/
noncomputable def euclideanGaussianPDF (v : ℝ≥0) (x : EuclideanSpace ℝ ι) : ℝ≥0∞ :=
  ENNReal.ofReal (euclideanGaussianPDFReal v x)

lemma piGaussianPDFReal_nonneg (v : ℝ≥0) (x : ι → ℝ) :
    0 ≤ piGaussianPDFReal v x :=
  Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _

lemma euclideanGaussianPDFReal_nonneg (v : ℝ≥0) (x : EuclideanSpace ℝ ι) :
    0 ≤ euclideanGaussianPDFReal v x :=
  piGaussianPDFReal_nonneg v _

lemma measurable_piGaussianPDFReal (v : ℝ≥0) : Measurable (piGaussianPDFReal (ι := ι) v) := by
  unfold piGaussianPDFReal
  fun_prop

lemma measurable_piGaussianPDF (v : ℝ≥0) : Measurable (piGaussianPDF (ι := ι) v) :=
  (measurable_piGaussianPDFReal v).ennreal_ofReal

lemma measurable_euclideanGaussianPDFReal (v : ℝ≥0) :
    Measurable (euclideanGaussianPDFReal (ι := ι) v) :=
  (measurable_piGaussianPDFReal v).comp (WithLp.measurable_ofLp 2 (ι → ℝ))

lemma measurable_euclideanGaussianPDF (v : ℝ≥0) :
    Measurable (euclideanGaussianPDF (ι := ι) v) :=
  (measurable_euclideanGaussianPDFReal v).ennreal_ofReal

lemma integrable_piGaussianPDFReal (v : ℝ≥0) :
    Integrable (piGaussianPDFReal (ι := ι) v) := by
  unfold piGaussianPDFReal
  rw [volume_pi]
  exact Integrable.fintype_prod fun _ => integrable_gaussianPDFReal _ _

lemma integral_piGaussianPDFReal {v : ℝ≥0} (hv : v ≠ 0) :
    ∫ x, piGaussianPDFReal (ι := ι) v x = 1 := by
  unfold piGaussianPDFReal
  rw [volume_pi, integral_fintype_prod_eq_pow]
  simp [integral_gaussianPDFReal_eq_one _ hv]

lemma lintegral_piGaussianPDF {v : ℝ≥0} (hv : v ≠ 0) :
    ∫⁻ x, piGaussianPDF (ι := ι) v x = 1 := by
  unfold piGaussianPDF
  rw [← ofReal_integral_eq_lintegral_ofReal
    (integrable_piGaussianPDFReal v) (ae_of_all _ fun x => piGaussianPDFReal_nonneg v x),
    integral_piGaussianPDFReal hv, ENNReal.ofReal_one]

lemma isProbabilityMeasure_withDensity_piGaussianPDF {v : ℝ≥0} (hv : v ≠ 0) :
    IsProbabilityMeasure (volume.withDensity (piGaussianPDF (ι := ι) v)) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, lintegral_piGaussianPDF hv]

/-- The coordinate density has the same characteristic function as the product
of the one-dimensional Gaussian laws. -/
lemma charFun_withDensity_piGaussianPDF {v : ℝ≥0} (hv : v ≠ 0)
    (t : EuclideanSpace ℝ ι) :
    charFun ((volume.withDensity (piGaussianPDF (ι := ι) v)).map (toLp 2)) t =
      ∏ i, charFun (gaussianReal 0 v) (t i) := by
  rw [charFun_apply, ← MeasurableEquiv.coe_toLp, integral_map_equiv,
    integral_withDensity_eq_integral_toReal_smul (measurable_piGaussianPDF v)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [MeasurableEquiv.coe_toLp, PiLp.inner_apply]
  simp only [piGaussianPDF, ENNReal.toReal_ofReal
    (piGaussianPDFReal_nonneg _ _), Complex.real_smul]
  simp_rw [charFun_apply_real, integral_gaussianReal_eq_integral_smul hv,
    Complex.real_smul]
  rw [← integral_fintype_prod_eq_prod]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [piGaussianPDFReal, Complex.ofReal_prod, Complex.ofReal_sum,
    Finset.sum_mul, Complex.exp_sum, Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro i _hi
  simp [mul_comm]

/-- The finite product of real Gaussians has its literal coordinate-product density. -/
lemma pi_gaussian_eq_withDensity {v : ℝ≥0} (hv : v ≠ 0) :
    Measure.pi (fun _ : ι => gaussianReal 0 v) =
      volume.withDensity (piGaussianPDF (ι := ι) v) := by
  let _ : IsProbabilityMeasure (volume.withDensity (piGaussianPDF (ι := ι) v)) :=
    isProbabilityMeasure_withDensity_piGaussianPDF hv
  exact (charFun_eq_pi_iff.mp fun t => charFun_withDensity_piGaussianPDF hv t).symm

/-- Transport through `toLp` identifies the product heat law with the explicit
isotropic Euclidean density, with no Jacobian constant left implicit. -/
lemma map_toLp_pi_gaussian_eq_withDensity {v : ℝ≥0} (hv : v ≠ 0) :
    (Measure.pi (fun _ : ι => gaussianReal 0 v)).map (toLp 2) =
      volume.withDensity (euclideanGaussianPDF (ι := ι) v) := by
  rw [pi_gaussian_eq_withDensity hv]
  ext s hs
  rw [Measure.map_apply (WithLp.measurable_toLp 2 (ι → ℝ)) hs,
    withDensity_apply _ ((WithLp.measurable_toLp 2 (ι → ℝ)) hs),
    withDensity_apply _ hs]
  simpa only [euclideanGaussianPDF, euclideanGaussianPDFReal, piGaussianPDF,
    WithLp.ofLp_toLp] using
    (PiLp.volume_preserving_toLp ι).setLIntegral_comp_preimage hs
      (measurable_euclideanGaussianPDF v)

/-- Positive-time scaling of the actual standard Gaussian is the explicit
higher-dimensional isotropic heat law. -/
lemma map_sqrt_smul_stdGaussian {t : ℝ} (ht : 0 < t) :
    (stdGaussian (EuclideanSpace ℝ ι)).map (Real.sqrt t • ·) =
      volume.withDensity (euclideanGaussianPDF (ι := ι) t.toNNReal) := by
  have hscale : MeasurePreserving
      (fun (x : ι → ℝ) (i : ι) => Real.sqrt t * x i)
      (Measure.pi (fun _ : ι => gaussianReal 0 1))
      (Measure.pi (fun _ : ι => gaussianReal 0 t.toNNReal)) := by
    apply measurePreserving_pi
    intro i
    refine ⟨by fun_prop, ?_⟩
    simpa only [smul_eq_mul] using
      (map_sqrt_smul_gaussianReal_zero_one ht)
  have hcomp : (Real.sqrt t • ·) ∘ (toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) =
      (toLp 2) ∘ (fun (x : ι → ℝ) (i : ι) => Real.sqrt t * x i) := by
    rfl
  calc
    (stdGaussian (EuclideanSpace ℝ ι)).map (Real.sqrt t • ·) =
        ((Measure.pi (fun _ : ι => gaussianReal 0 1)).map (toLp 2)).map
          (Real.sqrt t • ·) := by rw [map_pi_eq_stdGaussian]
    _ = (Measure.pi (fun _ : ι => gaussianReal 0 1)).map
        ((Real.sqrt t • ·) ∘ (toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι)) :=
      Measure.map_map (measurable_const_smul _) (WithLp.measurable_toLp 2 (ι → ℝ))
    _ = (Measure.pi (fun _ : ι => gaussianReal 0 1)).map
        ((toLp 2) ∘ (fun (x : ι → ℝ) (i : ι) => Real.sqrt t * x i)) := by rw [hcomp]
    _ = ((Measure.pi (fun _ : ι => gaussianReal 0 1)).map
        (fun (x : ι → ℝ) (i : ι) => Real.sqrt t * x i)).map (toLp 2) :=
      (Measure.map_map (WithLp.measurable_toLp 2 (ι → ℝ)) (by fun_prop)).symm
    _ = (Measure.pi (fun _ : ι => gaussianReal 0 t.toNNReal)).map (toLp 2) := by
      rw [hscale.map_eq]
    _ = volume.withDensity (euclideanGaussianPDF (ι := ι) t.toNNReal) :=
      map_toLp_pi_gaussian_eq_withDensity (by simpa [Real.toNNReal_eq_zero] using ht)

/-- Explicit pointwise `ENNReal` time-mixture density on finite-dimensional
Euclidean space. -/
noncomputable def euclideanGaussianTimeMixtureDensity
    (ρ : Measure ℝ) (x : EuclideanSpace ℝ ι) : ℝ≥0∞ :=
  ∫⁻ t, euclideanGaussianPDF t.toNNReal x ∂ρ

lemma measurable_euclideanGaussianPDF_time_space :
    Measurable (fun p : ℝ × EuclideanSpace ℝ ι =>
      euclideanGaussianPDF p.1.toNNReal p.2) := by
  unfold euclideanGaussianPDF euclideanGaussianPDFReal piGaussianPDFReal
  fun_prop

lemma measurable_euclideanGaussianTimeMixtureDensity (ρ : Measure ℝ) [SFinite ρ] :
    Measurable (euclideanGaussianTimeMixtureDensity (ι := ι) ρ) := by
  unfold euclideanGaussianTimeMixtureDensity
  have h : Measurable (Function.uncurry
      (fun (x : EuclideanSpace ℝ ι) (t : ℝ) =>
        euclideanGaussianPDF t.toNNReal x)) := by
    change Measurable ((fun p : ℝ × EuclideanSpace ℝ ι =>
      euclideanGaussianPDF p.1.toNNReal p.2) ∘ Prod.swap)
    exact measurable_euclideanGaussianPDF_time_space.comp measurable_swap
  exact h.lintegral_prod_right

/-- The actual time-space isotropic Gaussian mixture has the explicit spatial
heat density. The only time hypothesis is that the positive-time heat law is
used almost surely; no spatial moment or density hypothesis is added. -/
theorem euclideanGaussianTimeMixture_eq_withDensity
    (ρ : Measure ℝ) [SFinite ρ] (hρ : ∀ᵐ t : ℝ ∂ρ, 0 < t) :
    (ρ.prod (stdGaussian (EuclideanSpace ℝ ι))).map
        (fun p : ℝ × EuclideanSpace ℝ ι => Real.sqrt p.1 • p.2) =
      volume.withDensity (euclideanGaussianTimeMixtureDensity ρ) := by
  ext s hs
  rw [Measure.map_apply measurable_expGaussianMixture_map hs,
    Measure.prod_apply (measurable_expGaussianMixture_map hs),
    withDensity_apply _ hs]
  calc
    (∫⁻ t, (stdGaussian (EuclideanSpace ℝ ι))
        (((fun p : ℝ × EuclideanSpace ℝ ι => Real.sqrt p.1 • p.2) ∘
          fun x : EuclideanSpace ℝ ι => (t, x)) ⁻¹' s) ∂ρ) =
        ∫⁻ (t : ℝ), (∫⁻ (x : EuclideanSpace ℝ ι) in s,
          euclideanGaussianPDF t.toNNReal x) ∂ρ := by
      refine lintegral_congr_ae ?_
      filter_upwards [hρ] with t ht
      change (stdGaussian (EuclideanSpace ℝ ι))
        ((fun z : EuclideanSpace ℝ ι => Real.sqrt t • z) ⁻¹' s) = _
      rw [← Measure.map_apply (measurable_const_smul (Real.sqrt t)) hs,
        map_sqrt_smul_stdGaussian ht]
      exact withDensity_apply _ hs
    _ = ∫⁻ x in s, euclideanGaussianTimeMixtureDensity ρ x := by
      unfold euclideanGaussianTimeMixtureDensity
      simpa only [Function.uncurry] using
        (lintegral_lintegral_swap (μ := ρ) (ν := volume.restrict s)
          (f := fun (t : ℝ) (x : EuclideanSpace ℝ ι) =>
            euclideanGaussianPDF t.toNNReal x)
          measurable_euclideanGaussianPDF_time_space.aemeasurable)

/-- The coordinate product is precisely the usual normalized isotropic Gaussian
exponential. The exponent is written with the Euclidean norm, not a surrogate
norm on a discrete or one-dimensional carrier. -/
lemma euclideanGaussianPDFReal_eq_normalized_exp (v : ℝ≥0) (x : EuclideanSpace ℝ ι) :
    euclideanGaussianPDFReal v x =
      (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ ^ Fintype.card ι *
        Real.exp (-(‖x‖ ^ 2) / (2 * (v : ℝ))) := by
  unfold euclideanGaussianPDFReal piGaussianPDFReal
  simp_rw [gaussianPDFReal, sub_zero]
  rw [Finset.prod_mul_distrib]
  simp only [Finset.prod_const, ← Real.exp_sum]
  congr 2
  rw [EuclideanSpace.real_norm_sq_eq]
  simp_rw [neg_div]
  rw [Finset.sum_neg_distrib, ← Finset.sum_div]

/-- The production unnormalised Brownian resolvent at unit covariance has the
explicit higher-dimensional heat-mixture density. -/
theorem brownianResolvent_stdGaussian_eq_withDensity {a : ℝ} (ha : 0 < a) :
    brownianResolvent (stdGaussian (EuclideanSpace ℝ ι)) a =
      volume.withDensity
        (euclideanGaussianTimeMixtureDensity (brownianResolventTime a)) := by
  let _ : IsFiniteMeasure (brownianResolventTime a) :=
    isFiniteMeasure_brownianResolventTime ha
  exact euclideanGaussianTimeMixture_eq_withDensity _ (ae_pos_brownianResolventTime a)

/-- The production Gamma(2,1)-timed unit-covariance Brownian law likewise has
its explicit finite-dimensional heat-mixture density. -/
theorem gammaTwoGaussianMixture_stdGaussian_eq_withDensity :
    gammaTwoGaussianMixture (stdGaussian (EuclideanSpace ℝ ι)) =
      volume.withDensity (euclideanGaussianTimeMixtureDensity gammaTwoTime) := by
  let _ : IsFiniteMeasure gammaTwoTime := isFiniteMeasure_gammaTwoTime
  exact euclideanGaussianTimeMixture_eq_withDensity _ ae_pos_gammaTwoTime

#print axioms PercLib.CriticalLRP.LevyAnalysis.euclideanGaussianPDFReal_eq_normalized_exp
#print axioms PercLib.CriticalLRP.LevyAnalysis.charFun_withDensity_piGaussianPDF
#print axioms PercLib.CriticalLRP.LevyAnalysis.pi_gaussian_eq_withDensity
#print axioms PercLib.CriticalLRP.LevyAnalysis.map_toLp_pi_gaussian_eq_withDensity
#print axioms PercLib.CriticalLRP.LevyAnalysis.map_sqrt_smul_stdGaussian
#print axioms PercLib.CriticalLRP.LevyAnalysis.euclideanGaussianTimeMixture_eq_withDensity
#print axioms PercLib.CriticalLRP.LevyAnalysis.brownianResolvent_stdGaussian_eq_withDensity
#print axioms PercLib.CriticalLRP.LevyAnalysis.gammaTwoGaussianMixture_stdGaussian_eq_withDensity

end PercLib.CriticalLRP.LevyAnalysis
