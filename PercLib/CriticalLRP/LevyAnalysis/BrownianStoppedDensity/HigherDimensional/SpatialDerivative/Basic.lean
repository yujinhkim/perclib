/-
New work for Ultramath `smx57g043`, member `m2`.
Production base: validated sources at commit `aede80a19b766338aed92a30e2ae13c91edf967c`.
-/

module

public import
  PercLib.CriticalLRP.LevyAnalysis.BrownianStoppedDensity.HigherDimensional.RateDerivative.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian

/-!
# Spatial derivatives of the isotropic Gaussian density

Source comparison: Hutchcroft, arXiv:2508.18807v1, uses the literal Gaussian
transition density in the Brownian regime. This packet proves only elementary spatial
regularity and heat-equation identities for production's explicit density. It does not
claim the stable dispersion theorem I.5.17 or the full clock recurrence I.5.43.
-/

set_option autoImplicit false
set_option linter.hashCommand false

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set WithLp
open scoped ENNReal NNReal Topology Pointwise BigOperators
open scoped RealInnerProductSpace InnerProductSpace Laplacian

namespace PercLib.CriticalLRP.LevyAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The spatial Fréchet derivative of a normalized radial Gaussian factor. -/
lemma hasFDerivAt_const_mul_exp_neg_norm_sq_div (C v : ℝ) (hv : v ≠ 0)
    (x : E) :
    HasFDerivAt (fun y : E => C * Real.exp (-(‖y‖ ^ 2) / (2 * v)))
      (((-v⁻¹) * (C * Real.exp (-(‖x‖ ^ 2) / (2 * v)))) • innerSL ℝ x) x := by
  have hq : HasFDerivAt (fun y : E => -(‖y‖ ^ 2) / (2 * v))
      ((-v⁻¹) • innerSL ℝ x) x := by
    have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.neg.const_mul (2 * v)⁻¹
    rw [show (fun y : E => -(‖y‖ ^ 2) / (2 * v)) =
        (fun y => (2 * v)⁻¹ * (-(‖y‖ ^ 2))) by
      funext y
      ring]
    convert h using 1
    ext y
    simp only [smul_apply, neg_apply, innerSL_apply_apply, smul_eq_mul]
    field_simp
    ring
  convert hq.exp.const_mul C using 1
  ext y
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
  ring

/-- The pure second Fréchet derivative of the same radial Gaussian factor. -/
lemma iteratedFDeriv_two_const_mul_exp_neg_norm_sq_div_apply
    (C v : ℝ) (hv : v ≠ 0) (x h w : E) :
    iteratedFDeriv ℝ 2
        (fun y : E => C * Real.exp (-(‖y‖ ^ 2) / (2 * v))) x ![h, w] =
      (v⁻¹) ^ 2 * (C * Real.exp (-(‖x‖ ^ 2) / (2 * v))) *
          inner ℝ x h * inner ℝ x w -
        v⁻¹ * (C * Real.exp (-(‖x‖ ^ 2) / (2 * v))) * inner ℝ h w := by
  let f : E → ℝ := fun y => C * Real.exp (-(‖y‖ ^ 2) / (2 * v))
  change iteratedFDeriv ℝ 2 f x ![h, w] =
    (v⁻¹) ^ 2 * f x * inner ℝ x h * inner ℝ x w - v⁻¹ * f x * inner ℝ h w
  have hf (y : E) : HasFDerivAt f (((-v⁻¹) * f y) • innerSL ℝ y) y :=
    hasFDerivAt_const_mul_exp_neg_norm_sq_div C v hv y
  have hfderiv : fderiv ℝ f = fun y => ((-v⁻¹) * f y) • innerSL ℝ y :=
    funext fun y => (hf y).fderiv
  have hc := (hf x).const_mul (-v⁻¹)
  have hD := hc.smul ((innerSL ℝ).hasFDerivAt (x := x))
  change HasFDerivAt (fun y => ((-v⁻¹) * f y) • innerSL ℝ y) _ x at hD
  rw [← hfderiv] at hD
  rw [iteratedFDeriv_two_apply, hD.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [innerSL_apply_apply ℝ h w, innerSL_apply_apply ℝ x w]
  ring

/-- The Laplacian of a radial Gaussian factor in any finite orthonormal basis. -/
lemma laplacian_const_mul_exp_neg_norm_sq_div
    {ι : Type*} [Fintype ι] [FiniteDimensional ℝ E]
    (b : OrthonormalBasis ι ℝ E) (C v : ℝ) (hv : v ≠ 0) (x : E) :
    (Δ (fun y : E => C * Real.exp (-(‖y‖ ^ 2) / (2 * v)))) x =
      (v⁻¹) ^ 2 * (C * Real.exp (-(‖x‖ ^ 2) / (2 * v))) * ‖x‖ ^ 2 -
        (Fintype.card ι : ℝ) * v⁻¹ *
          (C * Real.exp (-(‖x‖ ^ 2) / (2 * v))) := by
  let f : E → ℝ := fun y => C * Real.exp (-(‖y‖ ^ 2) / (2 * v))
  change (Δ f) x = (v⁻¹) ^ 2 * f x * ‖x‖ ^ 2 -
    (Fintype.card ι : ℝ) * v⁻¹ * f x
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f b]
  have hdiag (i : ι) : iteratedFDeriv ℝ 2 f x ![b i, b i] =
      (v⁻¹) ^ 2 * f x * (inner ℝ x (b i)) ^ 2 - v⁻¹ * f x := by
    have hb : inner ℝ (b i) (b i) = 1 := by
      rw [real_inner_self_eq_norm_sq, b.norm_eq_one, one_pow]
    dsimp [f]
    rw [iteratedFDeriv_two_const_mul_exp_neg_norm_sq_div_apply C v hv, hb]
    ring
  simp_rw [hdiag]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, b.sum_sq_inner_left]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- The production isotropic density has the expected spatial Fréchet derivative. -/
lemma hasFDerivAt_euclideanGaussianPDFReal
    {ι : Type*} [Fintype ι] {v : ℝ≥0} (hv : v ≠ 0)
    (x : EuclideanSpace ℝ ι) :
    HasFDerivAt (euclideanGaussianPDFReal (ι := ι) v)
      (((-(v : ℝ)⁻¹) * euclideanGaussianPDFReal v x) • innerSL ℝ x) x := by
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  rw [show euclideanGaussianPDFReal (ι := ι) v =
      (fun y => (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ ^ Fintype.card ι *
        Real.exp (-(‖y‖ ^ 2) / (2 * (v : ℝ)))) by
    funext y
    exact euclideanGaussianPDFReal_eq_normalized_exp v y]
  exact hasFDerivAt_const_mul_exp_neg_norm_sq_div
    ((Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ ^ Fintype.card ι) (v : ℝ) hv' x

/-- The exact spatial Laplacian of production's positive-variance isotropic density. -/
lemma laplacian_euclideanGaussianPDFReal
    {ι : Type*} [Fintype ι] {v : ℝ≥0} (hv : v ≠ 0)
    (x : EuclideanSpace ℝ ι) :
    (Δ (euclideanGaussianPDFReal (ι := ι) v)) x =
      ((v : ℝ)⁻¹) ^ 2 * euclideanGaussianPDFReal v x * ‖x‖ ^ 2 -
        (Fintype.card ι : ℝ) * (v : ℝ)⁻¹ * euclideanGaussianPDFReal v x := by
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  rw [show euclideanGaussianPDFReal (ι := ι) v =
      (fun y => (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ ^ Fintype.card ι *
        Real.exp (-(‖y‖ ^ 2) / (2 * (v : ℝ)))) by
    funext y
    exact euclideanGaussianPDFReal_eq_normalized_exp v y]
  exact laplacian_const_mul_exp_neg_norm_sq_div (EuclideanSpace.basisFun ι ℝ)
    ((Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ ^ Fintype.card ι) (v : ℝ) hv' x

/-- Positive-time derivative of a power-normalized inverse-time Gaussian factor. -/
lemma hasDerivAt_const_mul_rpow_mul_exp_neg_div (C r a t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => C * s ^ r * Real.exp (-(a / s)))
      ((C * t ^ r * Real.exp (-(a / t))) * (r / t + a / t ^ 2)) t := by
  have hp : HasDerivAt (fun s : ℝ => s ^ r) (r * t ^ (r - 1)) t := by
    simpa only [one_mul] using Real.hasDerivAt_rpow_const (x := t) (p := r) (Or.inl ht.ne')
  have ha : HasDerivAt (fun s : ℝ => -(a / s)) (a / t ^ 2) t := by
    convert ((hasDerivAt_const t a).div (hasDerivAt_id' t) ht.ne').neg using 1
    ring
  convert (hp.mul ha.exp).const_mul C using 1
  · funext s
    simp only [Pi.mul_apply]
    ring
  · rw [Real.rpow_sub_one ht.ne']
    field_simp

/-- The production isotropic density has its exact positive-time derivative. -/
lemma hasDerivAt_euclideanGaussianPDFReal_toNNReal
    {ι : Type*} [Fintype ι] {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ ι) :
    HasDerivAt (fun s : ℝ => euclideanGaussianPDFReal s.toNNReal x)
      (euclideanGaussianPDFReal t.toNNReal x *
        (-(Fintype.card ι : ℝ) / (2 * t) + ‖x‖ ^ 2 / (2 * t ^ 2))) t := by
  let C : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ ^ Fintype.card ι
  let r : ℝ := -(Fintype.card ι : ℝ) / 2
  let a : ℝ := ‖x‖ ^ 2 / 2
  have h := hasDerivAt_const_mul_rpow_mul_exp_neg_div C r a t ht
  have heq : (fun s : ℝ => euclideanGaussianPDFReal s.toNNReal x) =ᶠ[𝓝 t]
      (fun s : ℝ => C * s ^ r * Real.exp (-(a / s))) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    simpa only [C, r, a, neg_div] using euclideanGaussianPDFReal_toNNReal_eq hs x
  convert h.congr_of_eventuallyEq heq using 1
  rw [euclideanGaussianPDFReal_toNNReal_eq ht x]
  simp only [C, r, a, neg_div]
  ring

/-- **Positive-time isotropic heat equation** for the literal production density. -/
theorem hasDerivAt_euclideanGaussianPDFReal_toNNReal_eq_half_laplacian
    {ι : Type*} [Fintype ι] {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ ι) :
    HasDerivAt (fun s : ℝ => euclideanGaussianPDFReal s.toNNReal x)
      ((2 : ℝ)⁻¹ * (Δ (euclideanGaussianPDFReal (ι := ι) t.toNNReal)) x) t := by
  have hv : t.toNNReal ≠ 0 := by simpa [Real.toNNReal_eq_zero] using ht
  rw [laplacian_euclideanGaussianPDFReal hv, Real.coe_toNNReal _ ht.le]
  convert hasDerivAt_euclideanGaussianPDFReal_toNNReal ht x using 1
  field_simp
  ring

#print axioms hasFDerivAt_const_mul_exp_neg_norm_sq_div
#print axioms iteratedFDeriv_two_const_mul_exp_neg_norm_sq_div_apply
#print axioms laplacian_const_mul_exp_neg_norm_sq_div
#print axioms hasFDerivAt_euclideanGaussianPDFReal
#print axioms laplacian_euclideanGaussianPDFReal
#print axioms hasDerivAt_const_mul_rpow_mul_exp_neg_div
#print axioms hasDerivAt_euclideanGaussianPDFReal_toNNReal
#print axioms hasDerivAt_euclideanGaussianPDFReal_toNNReal_eq_half_laplacian

end PercLib.CriticalLRP.LevyAnalysis
