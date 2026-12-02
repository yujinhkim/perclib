/-
Independent source-fidelity overlay for Hutchcroft, arXiv:2508.18807v1,
Proposition I.5.30, specifically the Brownian part of (I.5.43).
-/
module

public import
  PercLib.CriticalLRP.LevyAnalysis.BrownianStoppedDensity.HigherDimensional.RateDerivative.Basic
public import PercLib.CriticalLRP.LevyAnalysis.GaussianCovariance.Basic
public import PercLib.CriticalLRP.Analysis.TreeRecurrence.Basic

/-!
# Covariance transport of the stopped Brownian clock derivative

The real unit-covariance resolvent is identified with its production heat-mixture
density away from the origin. Linear Haar transport then gives the self-convolution
formula and clock derivative for an arbitrary positive-definite matrix covariance.
No spatial-tree domination, stable-process derivative, or value at the origin is
asserted here.
-/

set_option autoImplicit false
set_option linter.hashCommand false

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set WithLp
open scoped ENNReal NNReal Topology Pointwise MeasureTheory Convolution MatrixOrder

namespace PercLib.CriticalLRP.LevyAnalysis

open PercLib.CriticalLRP.TreeRecurrence

/-- The real unit-rate Euclidean resolvent is the actual heat-mixture density at
every nonzero spatial point. -/
lemma ofReal_realEuclideanBrownianResolventDensity_unit
    {ι : Type*} [Fintype ι] {x : EuclideanSpace ℝ ι} (hx : x ≠ 0) :
    ENNReal.ofReal (realEuclideanBrownianResolventDensity 1 x) =
      euclideanGaussianTimeMixtureDensity (brownianResolventTime 1) x := by
  rw [realEuclideanBrownianResolventDensity, ofReal_integral_eq_lintegral_ofReal
    (integrable_euclidean_clockHeat (by norm_num) hx)]
  · unfold euclideanGaussianTimeMixtureDensity brownianResolventTime
    rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop)
      (measurable_euclideanGaussianPDF_toNNReal_time x)]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _ht
    simp only [Pi.mul_apply, euclideanGaussianPDF, one_mul]
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
  · exact ae_restrict_of_forall_mem measurableSet_Ioi fun t _ht =>
      mul_nonneg (Real.exp_pos _).le (euclideanGaussianPDFReal_nonneg _ _)

/-- The unnormalised real Brownian resolvent is nonnegative everywhere. -/
lemma realEuclideanBrownianResolventDensity_nonneg
    {ι : Type*} [Fintype ι] (a : ℝ) (x : EuclideanSpace ℝ ι) :
    0 ≤ realEuclideanBrownianResolventDensity a x := by
  unfold realEuclideanBrownianResolventDensity
  exact setIntegral_nonneg measurableSet_Ioi fun _t _ht =>
    mul_nonneg (Real.exp_pos _).le (euclideanGaussianPDFReal_nonneg _ _)

/-- Real unit-covariance form of the pointwise stopped self-convolution. -/
lemma realEuclideanGammaTwoGaussianDensity_eq_real_conv
    {ι : Type*} [Fintype ι] [Nonempty ι] {x : EuclideanSpace ℝ ι} (hx : x ≠ 0) :
    realEuclideanGammaTwoGaussianDensity x =
      conv volume (realEuclideanBrownianResolventDensity 1)
        (realEuclideanBrownianResolventDensity 1) x := by
  let K : EuclideanSpace ℝ ι → ℝ := realEuclideanBrownianResolventDensity 1
  have hK0 (y : EuclideanSpace ℝ ι) : 0 ≤ K y :=
    realEuclideanBrownianResolventDensity_nonneg 1 y
  have hK_meas : Measurable K := by
    have hmeas : Measurable (fun p : EuclideanSpace ℝ ι × ℝ =>
        Real.exp (-(1 * p.2)) * euclideanGaussianPDFReal p.2.toNNReal p.1) := by
      unfold euclideanGaussianPDFReal piGaussianPDFReal
      fun_prop
    exact hmeas.stronglyMeasurable.integral_prod_right'.measurable
  have hz0 : ∀ᵐ z : EuclideanSpace ℝ ι ∂volume, z ≠ 0 := by
    simp [ae_iff, measure_singleton]
  have hzx : ∀ᵐ z : EuclideanSpace ℝ ι ∂volume, z ≠ x := by
    simp [ae_iff, measure_singleton]
  rw [realEuclideanGammaTwoGaussianDensity_eq_toReal_lconvolution hx]
  unfold conv lconvolution
  change _ = ∫ z, K (x - z) * K z
  symm
  have hsub : Measurable (fun z : EuclideanSpace ℝ ι => x - z) :=
    measurable_const.sub measurable_id
  have hprod : AEStronglyMeasurable (fun z => K (x - z) * K z) volume :=
    ((hK_meas.comp hsub).mul hK_meas).aestronglyMeasurable
  rw [integral_eq_lintegral_of_nonneg_ae (f := fun z => K (x - z) * K z)
    (ae_of_all _ fun z => mul_nonneg (hK0 _) (hK0 _)) hprod]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [hz0, hzx] with z hz hzx'
  have hxz : x - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hzx')
  change ENNReal.ofReal (K (x - z) * K z) = _
  rw [ENNReal.ofReal_mul (hK0 _), show K (x - z) =
    realEuclideanBrownianResolventDensity 1 (x - z) from rfl,
    ofReal_realEuclideanBrownianResolventDensity_unit hxz,
    show K z = realEuclideanBrownianResolventDensity 1 z from rfl,
    ofReal_realEuclideanBrownianResolventDensity_unit hz]
  rw [show x - z = -z + x by abel, mul_comm]

/-- Density transport by a linear equivalence, with the exact inverse-determinant
Jacobian. -/
noncomputable def linearTransportDensity
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (e : E ≃ₗ[ℝ] E) (f : E → ℝ) (x : E) : ℝ :=
  |(LinearMap.det (e : E →ₗ[ℝ] E))⁻¹| * f (e.symm x)

/-- Haar change of variables by the inverse of a linear equivalence. -/
lemma integral_comp_linearEquiv_symm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (e : E ≃ₗ[ℝ] E) (f : E → ℝ) :
    (∫ y, f (e.symm y) ∂μ) =
      |(LinearMap.det (e : E →ₗ[ℝ] E))| • ∫ z, f z ∂μ := by
  let eC : E ≃L[ℝ] E := e.toContinuousLinearEquiv
  have hdet : LinearMap.det (e.symm : E →ₗ[ℝ] E) ≠ 0 :=
    e.symm.isUnit_det'.ne_zero
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar μ hdet
  calc
    (∫ y, f (e.symm y) ∂μ) =
        ∫ z, f z ∂Measure.map eC.symm μ :=
      (integral_map_equiv eC.symm.toHomeomorph.toMeasurableEquiv f).symm
    _ = ∫ z, f z ∂Measure.map (e.symm : E →ₗ[ℝ] E) μ := by
      rfl
    _ = |(LinearMap.det (e : E →ₗ[ℝ] E))| • ∫ z, f z ∂μ := by
      rw [hmap, integral_smul_measure, LinearEquiv.det_coe_symm]
      simp [ENNReal.toReal_ofReal, abs_nonneg]

/-- Real convolution commutes with exactly normalized linear density transport. -/
lemma linearTransportDensity_conv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (e : E ≃ₗ[ℝ] E) (f g : E → ℝ) (x : E) :
    linearTransportDensity e (conv μ f g) x =
      conv μ (linearTransportDensity e f) (linearTransportDensity e g) x := by
  let c : ℝ := |(LinearMap.det (e : E →ₗ[ℝ] E))⁻¹|
  let D : ℝ := |(LinearMap.det (e : E →ₗ[ℝ] E))|
  have hdet : LinearMap.det (e : E →ₗ[ℝ] E) ≠ 0 := e.isUnit_det'.ne_zero
  have hcD : c * D = 1 := by
    dsimp [c, D]
    rw [abs_inv]
    exact inv_mul_cancel₀ (abs_ne_zero.mpr hdet)
  have hchange := integral_comp_linearEquiv_symm μ e
    (fun y => f (e.symm x - y) * g y)
  unfold linearTransportDensity conv
  symm
  change (∫ y, (c * f (e.symm (x - y))) * (c * g (e.symm y)) ∂μ) =
    c * ∫ y, f (e.symm x - y) * g y ∂μ
  calc
    (∫ y, (c * f (e.symm (x - y))) * (c * g (e.symm y)) ∂μ) =
        c * c * ∫ y, f (e.symm x - e.symm y) * g (e.symm y) ∂μ := by
      rw [← MeasureTheory.integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with y
      rw [map_sub]
      ring
    _ = c * c * (D * ∫ y, f (e.symm x - y) * g y ∂μ) := by
      rw [hchange]
      rfl
    _ = c * ∫ y, f (e.symm x - y) * g y ∂μ := by
      calc
        c * c * (D * ∫ y, f (e.symm x - y) * g y ∂μ) =
            (c * (c * D)) * ∫ y, f (e.symm x - y) * g y ∂μ := by ring
        _ = c * ∫ y, f (e.symm x - y) * g y ∂μ := by rw [hcD]; ring

/-- The Brownian clock derivative transports to the corresponding self-convolution,
pointwise away from the origin. -/
theorem hasDerivAt_linearTransportDensity_resolvent_inv_sq
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (e : EuclideanSpace ℝ ι ≃ₗ[ℝ] EuclideanSpace ℝ ι)
    {x : EuclideanSpace ℝ ι} (hx : x ≠ 0) :
    HasDerivAt
      (fun lam : ℝ => linearTransportDensity e
        (realEuclideanBrownianResolventDensity (lam ^ 2)⁻¹) x)
      (2 * conv volume
        (linearTransportDensity e (realEuclideanBrownianResolventDensity 1))
        (linearTransportDensity e (realEuclideanBrownianResolventDensity 1)) x) 1 := by
  have hxe : e.symm x ≠ 0 := by
    intro hzero
    apply hx
    apply e.symm.injective
    simpa using hzero
  have htransport : linearTransportDensity e realEuclideanGammaTwoGaussianDensity x =
      conv volume (linearTransportDensity e (realEuclideanBrownianResolventDensity 1))
        (linearTransportDensity e (realEuclideanBrownianResolventDensity 1)) x := by
    calc
      linearTransportDensity e realEuclideanGammaTwoGaussianDensity x =
          linearTransportDensity e
            (conv volume (realEuclideanBrownianResolventDensity 1)
              (realEuclideanBrownianResolventDensity 1)) x := by
        unfold linearTransportDensity
        rw [realEuclideanGammaTwoGaussianDensity_eq_real_conv hxe]
      _ = _ := linearTransportDensity_conv volume e _ _ x
  rw [← htransport]
  unfold linearTransportDensity
  convert (hasDerivAt_realEuclideanBrownianResolventDensity_inv_sq hxe).const_mul
    |(LinearMap.det (e : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι))⁻¹| using 1
  ring

/-- The invertible square-root transport associated with a positive-definite
covariance matrix. -/
noncomputable def posDefSqrtLinearEquiv
    {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    EuclideanSpace ℝ ι ≃ₗ[ℝ] EuclideanSpace ℝ ι :=
  (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)
    (CFC.sqrt S)).toLinearMap.equivOfDetNeZero (det_sqrt_toEuclideanCLM_ne_zero hS)

/-- The canonical covariance-`S` Brownian resolvent density, transported from the
unit-covariance heat semigroup by the positive-definite matrix square root. -/
noncomputable def posDefBrownianResolventDensity
    {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (a : ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  linearTransportDensity (posDefSqrtLinearEquiv hS)
    (realEuclideanBrownianResolventDensity a) x

/-- Covariance square roots commute with the Brownian time mixture at the measure
level. -/
lemma brownianResolvent_multivariateGaussian_zero_map
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (a : ℝ) :
    brownianResolvent (multivariateGaussian (0 : EuclideanSpace ℝ ι) S) a =
      (brownianResolvent (stdGaussian (EuclideanSpace ℝ ι)) a).map
        (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (CFC.sqrt S)) := by
  let f : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι :=
    (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (CFC.sqrt S)).toLinearMap
  have hf : Measurable f := f.continuous_of_finiteDimensional.measurable
  have hmult : multivariateGaussian (0 : EuclideanSpace ℝ ι) S =
      (stdGaussian (EuclideanSpace ℝ ι)).map f := by
    simp [multivariateGaussian, f]
  have hprod : (brownianResolventTime a).prod
      ((stdGaussian (EuclideanSpace ℝ ι)).map f) =
      ((brownianResolventTime a).prod (stdGaussian (EuclideanSpace ℝ ι))).map
        (Prod.map id f) := by
    simpa using Measure.map_prod_map (brownianResolventTime a)
      (stdGaussian (EuclideanSpace ℝ ι)) measurable_id hf
  have hprodmeas : Measurable (Prod.map (id : ℝ → ℝ) (f : EuclideanSpace ℝ ι →
      EuclideanSpace ℝ ι)) := by fun_prop
  unfold brownianResolvent
  rw [hmult]
  change Measure.map (fun p : ℝ × EuclideanSpace ℝ ι => Real.sqrt p.1 • p.2)
      ((brownianResolventTime a).prod ((stdGaussian (EuclideanSpace ℝ ι)).map f)) = _
  calc
    Measure.map (fun p : ℝ × EuclideanSpace ℝ ι => Real.sqrt p.1 • p.2)
        ((brownianResolventTime a).prod ((stdGaussian (EuclideanSpace ℝ ι)).map f)) =
      Measure.map (fun p : ℝ × EuclideanSpace ℝ ι => Real.sqrt p.1 • p.2)
        (((brownianResolventTime a).prod (stdGaussian (EuclideanSpace ℝ ι))).map
          (Prod.map id f)) := by rw [hprod]
    _ = Measure.map ((fun p : ℝ × EuclideanSpace ℝ ι => Real.sqrt p.1 • p.2) ∘
        Prod.map id f)
        ((brownianResolventTime a).prod (stdGaussian (EuclideanSpace ℝ ι))) :=
      Measure.map_map measurable_expGaussianMixture_map hprodmeas
    _ = Measure.map (f ∘ fun p : ℝ × EuclideanSpace ℝ ι => Real.sqrt p.1 • p.2)
        ((brownianResolventTime a).prod (stdGaussian (EuclideanSpace ℝ ι))) := by
      apply congrArg (fun F : ℝ × EuclideanSpace ℝ ι → EuclideanSpace ℝ ι =>
        Measure.map F ((brownianResolventTime a).prod
          (stdGaussian (EuclideanSpace ℝ ι))))
      funext p
      exact (map_smul f (Real.sqrt p.1) p.2).symm
    _ = Measure.map f (Measure.map
        (fun p : ℝ × EuclideanSpace ℝ ι => Real.sqrt p.1 • p.2)
        ((brownianResolventTime a).prod (stdGaussian (EuclideanSpace ℝ ι)))) :=
      (Measure.map_map hf measurable_expGaussianMixture_map).symm

/-- The square-root transport has exactly the same Jacobian normalization as the
production nondegenerate multivariate Gaussian density. -/
lemma linearTransportDensity_posDefSqrt_eq
    {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (f : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    linearTransportDensity (posDefSqrtLinearEquiv hS) f x =
      (Real.sqrt S.det)⁻¹ * f ((posDefSqrtLinearEquiv hS).symm x) := by
  unfold linearTransportDensity
  congr 1
  change |(LinearMap.det (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)
    (CFC.sqrt S)).toLinearMap)⁻¹| = (Real.sqrt S.det)⁻¹
  rw [det_toEuclideanCLM, hS.posSemidef.det_sqrt, RCLike.sqrt_real,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg S.det))]

/-- The actual unit-rate covariance-`S` stopped Brownian law has the canonical
square-root transported real resolvent as its density. -/
theorem brownianResolvent_multivariateGaussian_zero_one_eq_withDensity
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    brownianResolvent (multivariateGaussian (0 : EuclideanSpace ℝ ι) S) 1 =
      volume.withDensity (fun x => ENNReal.ofReal
        (posDefBrownianResolventDensity hS 1 x)) := by
  let f : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι :=
    (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (CFC.sqrt S)).toLinearMap
  have hf : LinearMap.det f ≠ 0 := det_sqrt_toEuclideanCLM_ne_zero hS
  rw [brownianResolvent_multivariateGaussian_zero_map (S := S) 1,
    brownianResolvent_stdGaussian_eq_withDensity (by norm_num)]
  change (volume.withDensity
    (euclideanGaussianTimeMixtureDensity (brownianResolventTime 1))).map f = _
  rw [map_withDensity_linearMap_addHaar volume f hf]
  apply withDensity_congr_ae
  have hz0 : ∀ᵐ x : EuclideanSpace ℝ ι ∂volume, x ≠ 0 := by
    simp [ae_iff, measure_singleton]
  filter_upwards [hz0] with x hx
  have hxe : (f.equivOfDetNeZero hf).symm x ≠ 0 := by
    intro hzero
    apply hx
    apply (f.equivOfDetNeZero hf).symm.injective
    simpa using hzero
  change ENNReal.ofReal |(LinearMap.det f)⁻¹| *
      euclideanGaussianTimeMixtureDensity (brownianResolventTime 1)
        ((f.equivOfDetNeZero hf).symm x) =
    ENNReal.ofReal (|(LinearMap.det f)⁻¹| *
      realEuclideanBrownianResolventDensity 1 ((f.equivOfDetNeZero hf).symm x))
  rw [ENNReal.ofReal_mul (abs_nonneg _),
    ofReal_realEuclideanBrownianResolventDensity_unit hxe]

/-- The concrete canonical representative is therefore a density of the actual
`expGaussianMixture` from Definition I.5.16. -/
theorem expGaussianMixture_multivariateGaussian_zero_eq_withDensity_posDef
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    expGaussianMixture (multivariateGaussian (0 : EuclideanSpace ℝ ι) S) =
      volume.withDensity (fun x => ENNReal.ofReal
        (posDefBrownianResolventDensity hS 1 x)) := by
  rw [← brownianResolvent_one]
  exact brownianResolvent_multivariateGaussian_zero_one_eq_withDensity hS

/-- **Positive-definite covariance form of the Brownian part of (I.5.43).**
At every nonzero spatial point, the source stopped-clock parameter has derivative
twice the pointwise self-convolution of the same covariance density. -/
theorem hasDerivAt_posDefBrownianResolventDensity_inv_sq
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) {x : EuclideanSpace ℝ ι} (hx : x ≠ 0) :
    HasDerivAt
      (fun lam : ℝ => posDefBrownianResolventDensity hS (lam ^ 2)⁻¹ x)
      (2 * conv volume (posDefBrownianResolventDensity hS 1)
        (posDefBrownianResolventDensity hS 1) x) 1 := by
  unfold posDefBrownianResolventDensity
  exact hasDerivAt_linearTransportDensity_resolvent_inv_sq
    (posDefSqrtLinearEquiv hS) hx

end PercLib.CriticalLRP.LevyAnalysis

#print axioms PercLib.CriticalLRP.LevyAnalysis.ofReal_realEuclideanBrownianResolventDensity_unit
#print axioms PercLib.CriticalLRP.LevyAnalysis.realEuclideanGammaTwoGaussianDensity_eq_real_conv
#print axioms PercLib.CriticalLRP.LevyAnalysis.integral_comp_linearEquiv_symm
#print axioms PercLib.CriticalLRP.LevyAnalysis.linearTransportDensity_conv
#print axioms PercLib.CriticalLRP.LevyAnalysis.hasDerivAt_linearTransportDensity_resolvent_inv_sq
#print axioms PercLib.CriticalLRP.LevyAnalysis.linearTransportDensity_posDefSqrt_eq
#print axioms PercLib.CriticalLRP.LevyAnalysis.hasDerivAt_posDefBrownianResolventDensity_inv_sq
#print axioms PercLib.CriticalLRP.LevyAnalysis.brownianResolvent_multivariateGaussian_zero_map
open PercLib.CriticalLRP.LevyAnalysis
#print axioms
  brownianResolvent_multivariateGaussian_zero_one_eq_withDensity
#print axioms
  expGaussianMixture_multivariateGaussian_zero_eq_withDensity_posDef
