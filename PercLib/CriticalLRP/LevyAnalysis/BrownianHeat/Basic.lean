/-
Accepted and independently rebuilt from Ultramath `smx51hdph`, member `m1`.
Production review base `c788b269d1dc386fc0bca10f28d00862e1c8bce5`;
reviewed scratch source `.ultramath/smx51hdph/m1/Basic.lean`.

Pointwise real Gaussian heat-kernel prerequisites for the Brownian case of
Hutchcroft (I.5.43).
-/
module

public import PercLib.CriticalLRP.LevyAnalysis.BrownianResolvent.Basic
public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Pointwise Gaussian heat convolution

The measure semigroup identity and uniqueness of densities give an almost-everywhere
identity.  Boundedness and continuity of the explicit Gaussian densities upgrade it
to a pointwise identity, without a completing-the-square calculation.
-/

set_option autoImplicit false
set_option linter.hashCommand false

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology Pointwise MeasureTheory Convolution

namespace PercLib.CriticalLRP.LevyAnalysis

/-- The explicit real Gaussian density is continuous in space, including at variance zero. -/
lemma continuous_gaussianPDFReal_space (m : ℝ) (v : ℝ≥0) :
    Continuous (gaussianPDFReal m v) := by
  unfold gaussianPDFReal
  fun_prop

/-- The explicit real Gaussian density is bounded in space. -/
lemma bddAbove_norm_gaussianPDFReal (m : ℝ) (v : ℝ≥0) :
    BddAbove (range fun x => ‖gaussianPDFReal m v x‖) := by
  refine ⟨(Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹, ?_⟩
  rintro _ ⟨x, rfl⟩
  change ‖gaussianPDFReal m v x‖ ≤ _
  rw [Real.norm_of_nonneg (gaussianPDFReal_nonneg m v x)]
  have hexp : Real.exp (-(x - m) ^ 2 / (2 * (v : ℝ))) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sq_nonneg (x - m))) (by positivity)
  simpa only [gaussianPDFReal, mul_one] using
    mul_le_mul_of_nonneg_left hexp
      (inv_nonneg.mpr (Real.sqrt_nonneg (2 * Real.pi * (v : ℝ))))

/-- Pointwise integrability of the real Gaussian convolution integrand. -/
lemma integrable_gaussianPDFReal_convolution_integrand
    (m₁ m₂ : ℝ) (v₁ v₂ : ℝ≥0) (x : ℝ) :
    Integrable (fun z => gaussianPDFReal m₁ v₁ z * gaussianPDFReal m₂ v₂ (x - z)) := by
  obtain ⟨C, hC⟩ := bddAbove_norm_gaussianPDFReal m₂ v₂
  refine Integrable.mono' ((integrable_gaussianPDFReal m₁ v₁).norm.const_mul C) ?_ ?_
  · exact ((continuous_gaussianPDFReal_space m₁ v₁).mul
      ((continuous_gaussianPDFReal_space m₂ v₂).comp
        (continuous_const.sub continuous_id))).aestronglyMeasurable
  · filter_upwards with z
    rw [norm_mul]
    have hz : ‖gaussianPDFReal m₂ v₂ (x - z)‖ ≤ C := hC ⟨x - z, rfl⟩
    simpa only [mul_comm] using
      mul_le_mul_of_nonneg_left hz (norm_nonneg (gaussianPDFReal m₁ v₁ z))

/-- The real integral convolution is the `ofReal` form of the ENNReal density convolution. -/
lemma ofReal_convolution_gaussianPDFReal (m₁ m₂ : ℝ) (v₁ v₂ : ℝ≥0) (x : ℝ) :
    ENNReal.ofReal
        ((gaussianPDFReal m₁ v₁ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
          gaussianPDFReal m₂ v₂) x) =
      (gaussianPDF m₁ v₁ ⋆ₗ gaussianPDF m₂ v₂) x := by
  rw [convolution_mul, ofReal_integral_eq_lintegral_ofReal]
  · apply lintegral_congr
    intro z
    change ENNReal.ofReal (gaussianPDFReal m₁ v₁ z * gaussianPDFReal m₂ v₂ (x - z)) =
      ENNReal.ofReal (gaussianPDFReal m₁ v₁ z) *
        ENNReal.ofReal (gaussianPDFReal m₂ v₂ (-z + x))
    rw [ENNReal.ofReal_mul (gaussianPDFReal_nonneg m₁ v₁ z)]
    congr 2
    abel
  · exact integrable_gaussianPDFReal_convolution_integrand m₁ m₂ v₁ v₂ x
  · exact ae_of_all _ fun z => mul_nonneg (gaussianPDFReal_nonneg m₁ v₁ z)
      (gaussianPDFReal_nonneg m₂ v₂ (x - z))

/-- **Pointwise Chapman--Kolmogorov identity for the actual real heat densities.**
The positive variances exclude the time-zero Dirac boundary. -/
theorem gaussianPDFReal_convolution (m₁ m₂ : ℝ) {s t : ℝ≥0} (hs : s ≠ 0) (ht : t ≠ 0) :
    (gaussianPDFReal m₁ s ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] gaussianPDFReal m₂ t) =
      gaussianPDFReal (m₁ + m₂) (s + t) := by
  have hst : s + t ≠ 0 := by
    have hs' : 0 < s := pos_iff_ne_zero.mpr hs
    exact ne_of_gt (add_pos_of_pos_of_nonneg hs' t.2)
  have hmeasure : volume.withDensity (gaussianPDF m₁ s ⋆ₗ gaussianPDF m₂ t) =
      volume.withDensity (gaussianPDF (m₁ + m₂) (s + t)) := by
    rw [← conv_withDensity_eq_lconvolution (measurable_gaussianPDF m₁ s)
      (measurable_gaussianPDF m₂ t)]
    rw [← gaussianReal_of_var_ne_zero m₁ hs, ← gaussianReal_of_var_ne_zero m₂ ht,
      ← gaussianReal_of_var_ne_zero (m₁ + m₂) hst]
    exact gaussianReal_conv_gaussianReal
  have hae : (gaussianPDF m₁ s ⋆ₗ gaussianPDF m₂ t) =ᵐ[volume]
      gaussianPDF (m₁ + m₂) (s + t) :=
    (withDensity_eq_iff_of_sigmaFinite
      (measurable_lconvolution volume (measurable_gaussianPDF m₁ s)
        (measurable_gaussianPDF m₂ t)).aemeasurable
      (measurable_gaussianPDF (m₁ + m₂) (s + t)).aemeasurable).mp hmeasure
  have hrealae :
      (gaussianPDFReal m₁ s ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] gaussianPDFReal m₂ t)
        =ᵐ[volume] gaussianPDFReal (m₁ + m₂) (s + t) := by
    filter_upwards [hae] with x hx
    have hx' := congrArg ENNReal.toReal hx
    rw [← ofReal_convolution_gaussianPDFReal m₁ m₂ s t x] at hx'
    have hnonneg : 0 ≤
        (gaussianPDFReal m₁ s ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] gaussianPDFReal m₂ t) x := by
      rw [convolution_mul]
      exact integral_nonneg fun z => mul_nonneg (gaussianPDFReal_nonneg m₁ s z)
        (gaussianPDFReal_nonneg m₂ t (x - z))
    rw [ENNReal.toReal_ofReal hnonneg, toReal_gaussianPDF] at hx'
    exact hx'
  exact Measure.eq_of_ae_eq hrealae
    (BddAbove.continuous_convolution_right_of_integrable
      (ContinuousLinearMap.mul ℝ ℝ) (bddAbove_norm_gaussianPDFReal m₂ t)
      (integrable_gaussianPDFReal m₁ s) (continuous_gaussianPDFReal_space m₂ t))
    (continuous_gaussianPDFReal_space (m₁ + m₂) (s + t))

/-- The pointwise heat convolution in elementary integral notation. -/
theorem integral_gaussianPDFReal_mul (m₁ m₂ : ℝ) {s t : ℝ≥0} (hs : s ≠ 0) (ht : t ≠ 0)
    (x : ℝ) :
    ∫ z, gaussianPDFReal m₁ s z * gaussianPDFReal m₂ t (x - z) =
      gaussianPDFReal (m₁ + m₂) (s + t) x := by
  have h := congrFun (gaussianPDFReal_convolution m₁ m₂ hs ht) x
  exact h

/-- Centered form used by the source's real Brownian motion. -/
theorem integral_realBrownianHeatDensity_mul {s t : ℝ≥0} (hs : s ≠ 0) (ht : t ≠ 0)
    (x : ℝ) :
    ∫ z, gaussianPDFReal 0 s z * gaussianPDFReal 0 t (x - z) =
      gaussianPDFReal 0 (s + t) x := by
  simpa using integral_gaussianPDFReal_mul 0 0 hs ht x

/-- The normalized `ENNReal` heat densities also convolve pointwise. -/
theorem gaussianPDF_lconvolution (m₁ m₂ : ℝ) {s t : ℝ≥0} (hs : s ≠ 0) (ht : t ≠ 0) :
    (gaussianPDF m₁ s ⋆ₗ gaussianPDF m₂ t) = gaussianPDF (m₁ + m₂) (s + t) := by
  funext x
  rw [← ofReal_convolution_gaussianPDFReal m₁ m₂ s t x,
    gaussianPDFReal_convolution m₁ m₂ hs ht]
  rfl

/-- The two exponential weights in the Brownian case of (I.5.43), combined with
the pointwise heat convolution.  This is the inner spatial identity, not yet the
time integral or its derivative. -/
theorem integral_exp_gaussianPDFReal_mul (m : ℝ) {u v : ℝ≥0} (hu : u ≠ 0) (hv : v ≠ 0)
    (x : ℝ) :
    ∫ z, (Real.exp (-(u : ℝ)) * gaussianPDFReal m u z) *
        (Real.exp (-(v : ℝ)) * gaussianPDFReal m v (x - z)) =
      Real.exp (-((u + v : ℝ≥0) : ℝ)) * gaussianPDFReal (m + m) (u + v) x := by
  calc
    ∫ z, (Real.exp (-(u : ℝ)) * gaussianPDFReal m u z) *
        (Real.exp (-(v : ℝ)) * gaussianPDFReal m v (x - z)) =
        (Real.exp (-(u : ℝ)) * Real.exp (-(v : ℝ))) *
          ∫ z, gaussianPDFReal m u z * gaussianPDFReal m v (x - z) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with z
      ring
    _ = Real.exp (-((u + v : ℝ≥0) : ℝ)) * gaussianPDFReal (m + m) (u + v) x := by
      rw [integral_gaussianPDFReal_mul m m hu hv, ← Real.exp_add]
      congr 2
      push_cast
      ring

/-- The same inner identity with the source's Brownian factor `2` retained. -/
theorem two_mul_integral_exp_gaussianPDFReal_mul (m : ℝ) {u v : ℝ≥0}
    (hu : u ≠ 0) (hv : v ≠ 0) (x : ℝ) :
    2 * ∫ z, (Real.exp (-(u : ℝ)) * gaussianPDFReal m u z) *
        (Real.exp (-(v : ℝ)) * gaussianPDFReal m v (x - z)) =
      2 * (Real.exp (-((u + v : ℝ≥0) : ℝ)) * gaussianPDFReal (m + m) (u + v) x) := by
  rw [integral_exp_gaussianPDFReal_mul m hu hv]

#print axioms PercLib.CriticalLRP.LevyAnalysis.continuous_gaussianPDFReal_space
#print axioms PercLib.CriticalLRP.LevyAnalysis.bddAbove_norm_gaussianPDFReal
#print axioms PercLib.CriticalLRP.LevyAnalysis.integrable_gaussianPDFReal_convolution_integrand
#print axioms PercLib.CriticalLRP.LevyAnalysis.ofReal_convolution_gaussianPDFReal
#print axioms PercLib.CriticalLRP.LevyAnalysis.gaussianPDFReal_convolution
#print axioms PercLib.CriticalLRP.LevyAnalysis.integral_gaussianPDFReal_mul
#print axioms PercLib.CriticalLRP.LevyAnalysis.integral_realBrownianHeatDensity_mul
#print axioms PercLib.CriticalLRP.LevyAnalysis.gaussianPDF_lconvolution
#print axioms PercLib.CriticalLRP.LevyAnalysis.integral_exp_gaussianPDFReal_mul
#print axioms PercLib.CriticalLRP.LevyAnalysis.two_mul_integral_exp_gaussianPDFReal_mul

end PercLib.CriticalLRP.LevyAnalysis
