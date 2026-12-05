/-
Integrated from member packet `smx9hs04l/m4` after coordinator source review
and independent strict compilation. Detailed source mappings are retained in
the batch documentation. This is PARTIAL support, not a FULL promotion.
-/
module

public import PercLib.CriticalLRP.LevyAnalysis.I535.Basic

/-!
# Brownian Green kernels for Lemma I.5.34

The kernel is production's literal covariance-transported Brownian Green density,
with its Jacobian and covariance root unchanged.  The real scalar below is the
explicit Riesz-comparison constant obtained from the radial Brownian formula and
the elementary operator-norm bound for the covariance transport.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped ENNReal RealInnerProductSpace MatrixOrder

namespace PercLib.CriticalLRP.Orchestration.I534Brownian

open PercLib.CriticalLRP.LevyAnalysis.I535

variable {ι : Type*} [Fintype ι]

/-- The covariance-transported Brownian Green kernel `G(x,y)=G(x-y)`. -/
noncomputable def transportedBrownianGreenKernel
    (f : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) (hf : LinearMap.det f ≠ 0) :
    EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ≥0∞ :=
  fun x y => ENNReal.ofReal (transportedGreenReal f hf (x - y))

/-- An explicit finite scalar for comparison with the `β = 2` Riesz kernel.

The three factors are respectively the covariance Jacobian, the isotropic Green
value at a unit vector, and a norm-equivalence factor for the covariance root. -/
noncomputable def brownianRieszConstant
    (f : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) (hf : LinearMap.det f ≠ 0)
    (i : ι) : ℝ := by
  classical
  exact max 1 (covarianceDensityFactor f *
    isoGreenReal (EuclideanSpace.single i (1 : ℝ)) *
    (1 + ‖(covarianceRoot f hf :
      EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)‖) ^ ((Fintype.card ι : ℝ) - 2))

end PercLib.CriticalLRP.Orchestration.I534Brownian

end
