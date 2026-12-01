/-
Source: T. Hutchcroft, Critical long-range percolation I, arXiv:2508.18807v1.
Scope: Definition I.5.16 and the Gaussian branch of Lemma I.5.17.
Overlay: new general-covariance density and Haar-transport component.
-/

module

public import PercLib.CriticalLRP.LevyAnalysis.GaussianMixtureSupport
public import PercLib.CriticalLRP.LevyAnalysis.BrownianStoppedDensity.HigherDimensional.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Nondegenerate multivariate Gaussian densities

We transport the proved unit-covariance heat density through an invertible linear
map. The determinant factor is obtained from the exact additive-Haar scaling
law, rather than from a characteristic-function or normalization convention.
-/

set_option autoImplicit false
set_option linter.hashCommand false

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal MatrixOrder RealInnerProductSpace

namespace PercLib.CriticalLRP.LevyAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- Pushforward of a density by a continuous linear equivalence. -/
lemma map_withDensity_continuousLinearEquiv (μ : Measure E) (A : E ≃L[ℝ] E)
    (f : E → ℝ≥0∞) :
    (μ.withDensity f).map A =
      (μ.map A).withDensity (fun x => f (A.symm x)) := by
  ext s hs
  rw [Measure.map_apply A.continuous.measurable hs,
    withDensity_apply _ (A.continuous.measurable hs), withDensity_apply _ hs]
  let g : E → ℝ≥0∞ := fun x => f (A.symm x)
  have hmp : MeasurePreserving (A : E → E) μ (μ.map A) :=
    ⟨A.continuous.measurable, rfl⟩
  have h := hmp.setLIntegral_comp_preimage_emb
    A.toHomeomorph.measurableEmbedding g s
  simpa [g] using h

/-- Linear transport of a density with the exact additive-Haar Jacobian. -/
lemma map_withDensity_linearMap_addHaar (μ : Measure E) [μ.IsAddHaarMeasure]
    (f : E →ₗ[ℝ] E) (hf : LinearMap.det f ≠ 0) (g : E → ℝ≥0∞) :
    (μ.withDensity g).map f = μ.withDensity (fun x =>
      ENNReal.ofReal |(LinearMap.det f)⁻¹| * g ((f.equivOfDetNeZero hf).symm x)) := by
  let A : E ≃L[ℝ] E := (f.equivOfDetNeZero hf).toContinuousLinearEquiv
  have hmap : (μ.withDensity g).map f = (μ.withDensity g).map A := rfl
  rw [hmap, map_withDensity_continuousLinearEquiv]
  change ((μ.map f).withDensity _) = _
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar μ hf,
    withDensity_smul_measure,
    ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  apply congrArg (fun h : E → ℝ≥0∞ => μ.withDensity h) ?_
  funext x
  rfl

/-- The unit-time standard Gaussian is the already-proved unit heat law. -/
lemma stdGaussian_eq_withDensity_unit {ι : Type*} [Fintype ι] :
    stdGaussian (EuclideanSpace ℝ ι) =
      volume.withDensity (euclideanGaussianPDF (ι := ι) 1) := by
  have h := map_sqrt_smul_stdGaussian (ι := ι) (t := 1) zero_lt_one
  simpa using h

/-- The endomorphism determinant agrees with the matrix determinant. -/
lemma det_toEuclideanCLM {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) :
    LinearMap.det (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) A).toLinearMap = A.det := by
  change LinearMap.det (Matrix.toEuclideanLin A) = A.det
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
  exact LinearMap.det_toLin _ _

/-- Positive definiteness makes the matrix-square-root transport invertible. -/
lemma det_sqrt_toEuclideanCLM_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    LinearMap.det (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)
      (CFC.sqrt S)).toLinearMap ≠ 0 := by
  rw [det_toEuclideanCLM]
  exact (Matrix.isStrictlyPositive_iff_posDef.mp hS.isStrictlyPositive.sqrt).det_pos.ne'

/-- The centred Gaussian with positive-definite covariance has the explicitly
transported unit heat density, including its determinant normalization. -/
theorem multivariateGaussian_zero_eq_withDensity {ι : Type*} [Fintype ι]
    [DecidableEq ι] {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    multivariateGaussian 0 S = volume.withDensity (fun x =>
      ENNReal.ofReal (Real.sqrt S.det)⁻¹ * euclideanGaussianPDF (ι := ι) 1
        (((Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)
          (CFC.sqrt S)).toLinearMap.equivOfDetNeZero
            (det_sqrt_toEuclideanCLM_ne_zero hS)).symm x)) := by
  let f : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι :=
    (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (CFC.sqrt S)).toLinearMap
  have hf : LinearMap.det f ≠ 0 := det_sqrt_toEuclideanCLM_ne_zero hS
  rw [multivariateGaussian]
  simp only [zero_add]
  change Measure.map f (stdGaussian (EuclideanSpace ℝ ι)) = _
  rw [stdGaussian_eq_withDensity_unit, map_withDensity_linearMap_addHaar volume f hf]
  apply congrArg (fun h : EuclideanSpace ℝ ι → ℝ≥0∞ => volume.withDensity h) ?_
  funext x
  rw [show LinearMap.det f = (CFC.sqrt S).det from det_toEuclideanCLM _,
    hS.posSemidef.det_sqrt, RCLike.sqrt_real,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg S.det))]

/-- The displayed transported Gaussian density is genuinely measurable. -/
lemma measurable_multivariateGaussian_zero_density {ι : Type*} [Fintype ι]
    [DecidableEq ι] {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    Measurable (fun x => ENNReal.ofReal (Real.sqrt S.det)⁻¹ *
      euclideanGaussianPDF (ι := ι) 1
        (((Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)
          (CFC.sqrt S)).toLinearMap.equivOfDetNeZero
            (det_sqrt_toEuclideanCLM_ne_zero hS)).symm x)) := by
  let f : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι :=
    (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (CFC.sqrt S)).toLinearMap
  let e : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι :=
    (f.equivOfDetNeZero (det_sqrt_toEuclideanCLM_ne_zero hS)).toContinuousLinearEquiv
  change Measurable (fun x => ENNReal.ofReal (Real.sqrt S.det)⁻¹ *
    euclideanGaussianPDF (ι := ι) 1 (e.symm x))
  exact measurable_const.mul
    ((measurable_euclideanGaussianPDF 1).comp e.symm.continuous.measurable)

/-- Positive-definite covariance therefore gives Lebesgue absolute continuity. -/
theorem multivariateGaussian_zero_absolutelyContinuous {ι : Type*} [Fintype ι]
    [DecidableEq ι] {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    multivariateGaussian 0 S ≪ volume := by
  rw [multivariateGaussian_zero_eq_withDensity hS]
  exact withDensity_absolutelyContinuous _ _

/-- The actual exponential-time Gaussian dispersion is absolutely continuous
for every positive-definite covariance matrix. -/
theorem expGaussianMixture_multivariateGaussian_zero_absolutelyContinuous
    {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    expGaussianMixture (multivariateGaussian 0 S) ≪ volume :=
  expGaussianMixture_absolutelyContinuous volume (multivariateGaussian 0 S)
    (multivariateGaussian_zero_absolutelyContinuous hS)

/-- The same actual stopped law has a measurable Radon--Nikodym density. -/
theorem expGaussianMixture_multivariateGaussian_zero_exists_density
    {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    ∃ κ : EuclideanSpace ℝ ι → ℝ≥0∞, Measurable κ ∧
      volume.withDensity κ = expGaussianMixture (multivariateGaussian 0 S) :=
  expGaussianMixture_exists_density volume (multivariateGaussian 0 S)
    (multivariateGaussian_zero_absolutelyContinuous hS)

/-- The covariance assumptions have a compiled unit-matrix witness. -/
example {ι : Type*} [Fintype ι] [DecidableEq ι] :
    expGaussianMixture (multivariateGaussian 0 (1 : Matrix ι ι ℝ)) ≪ volume :=
  expGaussianMixture_multivariateGaussian_zero_absolutelyContinuous
    (Matrix.PosSemidef.one.posDef_iff_isUnit.mpr isUnit_one)

#print axioms map_withDensity_continuousLinearEquiv
#print axioms map_withDensity_linearMap_addHaar
#print axioms stdGaussian_eq_withDensity_unit
#print axioms det_toEuclideanCLM
#print axioms det_sqrt_toEuclideanCLM_ne_zero
#print axioms multivariateGaussian_zero_eq_withDensity
#print axioms measurable_multivariateGaussian_zero_density
#print axioms multivariateGaussian_zero_absolutelyContinuous
#print axioms expGaussianMixture_multivariateGaussian_zero_absolutelyContinuous
#print axioms expGaussianMixture_multivariateGaussian_zero_exists_density

end PercLib.CriticalLRP.LevyAnalysis
