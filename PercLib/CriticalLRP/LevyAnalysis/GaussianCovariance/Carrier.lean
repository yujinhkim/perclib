/-
Source: T. Hutchcroft, Critical long-range percolation I, arXiv:2508.18807v1.
Scope: the covariance-carrier identification in the Gaussian branch of Lemma I.5.17.
Work packet: Ultramath smx58k2i8, member m5, direction E.
-/

module

public import PercLib.CriticalLRP.LevyAnalysis.GaussianCovariance.Basic
public import PercLib.CriticalLRP.LevyAnalysis.GaussianCharFun

/-!
# The source Gaussian covariance carrier

The older `exists_laplaceMixture` interface characterizes the stopped Brownian law by its
characteristic function. This file identifies every such matrix-covariance carrier with the
explicit exponential--Gaussian mixture whose absolute continuity is proved in
`GaussianCovariance.Basic`. No convergence statement or source covariance construction is
assumed.
-/

set_option autoImplicit false
set_option linter.hashCommand false

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix MatrixOrder RealInnerProductSpace

namespace PercLib.CriticalLRP.LevyAnalysis

/-- The matrix quadratic form in the old Laplace-mixture interface is exactly the covariance
form of Mathlib's centred multivariate Gaussian. -/
lemma covarianceBilin_multivariateGaussian_zero_apply
    {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (u : EuclideanSpace ℝ ι) :
    covarianceBilin (multivariateGaussian (0 : EuclideanSpace ℝ ι) S) u u =
      inner ℝ ((Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) S) u) u := by
  rw [covarianceBilin_multivariateGaussian hS, real_inner_comm,
    Matrix.inner_toEuclideanCLM]

/-- The explicit stopped law has the characteristic function used by the old Gaussian
`nu_disp` interface, with the covariance matrix `S` retained exactly. -/
theorem charFun_expGaussianMixture_multivariateGaussian_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (u : EuclideanSpace ℝ ι) :
    charFun (expGaussianMixture (multivariateGaussian (0 : EuclideanSpace ℝ ι) S)) u =
      (1 + ((inner ℝ ((Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) S) u) u : ℝ) : ℂ) /
        2)⁻¹ := by
  rw [charFun_expGaussianMixture _ (by simp) u,
    covarianceBilin_multivariateGaussian_zero_apply hS]

/-- Characteristic-function uniqueness identifies an arbitrary old-interface stopped Gaussian
law with the concrete exponential--Gaussian mixture. -/
theorem eq_expGaussianMixture_multivariateGaussian_zero_of_charFun
    {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (ν : ProbabilityMeasure (EuclideanSpace ℝ ι))
    (hν : ∀ u : EuclideanSpace ℝ ι, charFun (ν : Measure (EuclideanSpace ℝ ι)) u =
      (1 + ((inner ℝ ((Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) S) u) u : ℝ) : ℂ) /
        2)⁻¹) :
    ν = ⟨expGaussianMixture (multivariateGaussian (0 : EuclideanSpace ℝ ι) S),
      inferInstance⟩ := by
  apply eq_expGaussianMixture_of_charFun _ (by simp) ν
  intro u
  calc
    charFun (ν : Measure (EuclideanSpace ℝ ι)) u =
        (1 + ((inner ℝ ((Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) S) u) u : ℝ) : ℂ) /
          2)⁻¹ := hν u
    _ = charFun (expGaussianMixture
        (multivariateGaussian (0 : EuclideanSpace ℝ ι) S)) u :=
      (charFun_expGaussianMixture_multivariateGaussian_zero hS u).symm
    _ = (1 + ((covarianceBilin
        (multivariateGaussian (0 : EuclideanSpace ℝ ι) S) u u : ℝ) : ℂ) / 2)⁻¹ :=
      charFun_expGaussianMixture _ (by simp) u

/-- **Gaussian branch of Lemma I.5.17 for the old covariance carrier.** Positive
definiteness is the nondegeneracy hypothesis supplied by the source covariance construction. -/
theorem absolutelyContinuous_of_charFun_multivariateGaussian_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℝ}
    (hS : S.PosDef) (ν : ProbabilityMeasure (EuclideanSpace ℝ ι))
    (hν : ∀ u : EuclideanSpace ℝ ι, charFun (ν : Measure (EuclideanSpace ℝ ι)) u =
      (1 + ((inner ℝ ((Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) S) u) u : ℝ) : ℂ) /
        2)⁻¹) :
    (ν : Measure (EuclideanSpace ℝ ι)) ≪ volume := by
  rw [eq_expGaussianMixture_multivariateGaussian_zero_of_charFun hS.posSemidef ν hν]
  exact expGaussianMixture_multivariateGaussian_zero_absolutelyContinuous hS

/-- The same old-interface Gaussian displacement law has a measurable Radon--Nikodym density
with respect to Lebesgue measure. -/
theorem exists_density_of_charFun_multivariateGaussian_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℝ}
    (hS : S.PosDef) (ν : ProbabilityMeasure (EuclideanSpace ℝ ι))
    (hν : ∀ u : EuclideanSpace ℝ ι, charFun (ν : Measure (EuclideanSpace ℝ ι)) u =
      (1 + ((inner ℝ ((Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) S) u) u : ℝ) : ℂ) /
        2)⁻¹) :
    ∃ κ : EuclideanSpace ℝ ι → ℝ≥0∞, Measurable κ ∧
      volume.withDensity κ = (ν : Measure (EuclideanSpace ℝ ι)) := by
  rw [eq_expGaussianMixture_multivariateGaussian_zero_of_charFun hS.posSemidef ν hν]
  exact expGaussianMixture_multivariateGaussian_zero_exists_density hS

/-- The old `exists_laplaceMixture` construction itself produces an absolutely continuous
source-covariance displacement law; no law satisfying the conclusion is supplied as a premise. -/
theorem exists_laplaceMixture_multivariateGaussian_zero_absolutelyContinuous
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {S : Matrix ι ι ℝ}
    (hS : S.PosDef) :
    ∃ ν : ProbabilityMeasure (EuclideanSpace ℝ ι),
      (∀ u : EuclideanSpace ℝ ι, charFun (ν : Measure (EuclideanSpace ℝ ι)) u =
        (1 + ((inner ℝ ((Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) S) u) u : ℝ) : ℂ) /
          2)⁻¹) ∧
      (ν : Measure (EuclideanSpace ℝ ι)) ≪ volume := by
  let A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
    Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) S
  have hA : ∀ u : EuclideanSpace ℝ ι, 0 ≤ inner ℝ (A u) u := by
    intro u
    change 0 ≤ inner ℝ ((Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) S) u) u
    rw [real_inner_comm, Matrix.inner_toEuclideanCLM]
    simpa using hS.posSemidef.dotProduct_mulVec_nonneg (fun i => u i)
  have hγ : ∀ u : EuclideanSpace ℝ ι,
      charFun (multivariateGaussian (0 : EuclideanSpace ℝ ι) S) u =
        Complex.exp (-((inner ℝ (A u) u : ℝ) : ℂ) / 2) := by
    intro u
    rw [charFun_multivariateGaussian hS.posSemidef]
    simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
    rw [show inner ℝ (A u) u = u ⬝ᵥ S *ᵥ u by
      change inner ℝ ((Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) S) u) u = _
      rw [real_inner_comm, Matrix.inner_toEuclideanCLM]]
    congr 1
    ring
  obtain ⟨ν, hν⟩ := exists_laplaceMixture
    (multivariateGaussian (0 : EuclideanSpace ℝ ι) S) A hA hγ
  exact ⟨ν, hν, absolutelyContinuous_of_charFun_multivariateGaussian_zero hS ν hν⟩

#print axioms
  covarianceBilin_multivariateGaussian_zero_apply
#print axioms
  charFun_expGaussianMixture_multivariateGaussian_zero
#print axioms
  eq_expGaussianMixture_multivariateGaussian_zero_of_charFun
#print axioms
  absolutelyContinuous_of_charFun_multivariateGaussian_zero
#print axioms
  exists_density_of_charFun_multivariateGaussian_zero
#print axioms
  exists_laplaceMixture_multivariateGaussian_zero_absolutelyContinuous

end PercLib.CriticalLRP.LevyAnalysis
