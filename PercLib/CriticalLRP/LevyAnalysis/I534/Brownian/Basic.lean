/-
Integrated from member packet `smx9hs04l/m4` after coordinator source review
and independent strict compilation. Detailed source mappings are retained in
the batch documentation. This is PARTIAL support, not a FULL promotion.
-/
module

public import PercLib.CriticalLRP.LevyAnalysis.I534.Brownian.Defs
public import PercLib.CriticalLRP.LevyAnalysis.I534.LabelledDiagram.Position

/-!
# Global Riesz comparison of the transported Brownian Green kernel

The isotropic Brownian Green density is exactly radial.  Covariance transport is
controlled by an operator-norm estimate, yielding a global finite scalar times
the `β = 2` Riesz kernel.  The value at the diagonal is checked separately; no
local-integrability or almost-everywhere substitution is used.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Pointwise RealInnerProductSpace MatrixOrder

namespace PercLib.CriticalLRP.Orchestration.I534Brownian

open PercLib.CriticalLRP.Orchestration
open PercLib.CriticalLRP.LevyAnalysis.I535

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- The Bochner-integral representative of the isotropic Green density vanishes
at zero.  Indeed, its positive-time heat integrand is a nonzero multiple of a
real power, which is not integrable on the whole positive time axis. -/
theorem isoGreenReal_zero : isoGreenReal (ι := ι) 0 = 0 := by
  let C : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ ^ Fintype.card ι
  have hC : C ≠ 0 := by
    dsimp only [C]
    positivity
  have hnot : ¬ IntegrableOn (fun t : ℝ => C * t ^ (-(Fintype.card ι : ℝ) / 2))
      (Ioi (0 : ℝ)) := by
    intro hint
    have h' := hint.const_mul C⁻¹
    have heq : (fun t : ℝ => C⁻¹ * (C * t ^ (-(Fintype.card ι : ℝ) / 2))) =
        fun t : ℝ => t ^ (-(Fintype.card ι : ℝ) / 2) := by
      funext t
      rw [← mul_assoc, inv_mul_cancel₀ hC, one_mul]
    rw [heq] at h'
    exact not_integrableOn_Ioi_rpow (-(Fintype.card ι : ℝ) / 2) h'
  unfold isoGreenReal isoResolventReal
  simp only [zero_mul, neg_zero, Real.exp_zero, one_mul]
  apply integral_undef
  intro hint
  apply hnot
  refine IntegrableOn.congr_fun_ae hint ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [isoHeatReal_eq_time_rpow ht]
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, neg_zero, Real.exp_zero, mul_one]
  rfl

/-- An inverse-power comparison for a value bounded below by `L⁻¹a`. -/
theorem rpow_neg_le_of_inv_mul_le {a b L q : ℝ} (hL : 0 < L) (ha : 0 < a)
    (hq : 0 < q) (h : L⁻¹ * a ≤ b) :
    b ^ (-q) ≤ L ^ q * a ^ (-q) := by
  have hLa : 0 < L⁻¹ * a := mul_pos (inv_pos.mpr hL) ha
  calc
    b ^ (-q) ≤ (L⁻¹ * a) ^ (-q) :=
      Real.rpow_le_rpow_of_nonpos hLa h (by linarith)
    _ = L ^ q * a ^ (-q) := by
      rw [Real.mul_rpow (inv_nonneg.mpr hL.le) ha.le, Real.inv_rpow hL.le,
        ← Real.rpow_neg hL.le, neg_neg]

/-- The same inverse-power comparison from the more usual bound `a ≤ L*b`. -/
theorem rpow_neg_le_of_le_mul {a b L q : ℝ} (hL : 0 < L) (ha : 0 < a)
    (hq : 0 < q) (h : a ≤ L * b) :
    b ^ (-q) ≤ L ^ q * a ^ (-q) := by
  apply rpow_neg_le_of_inv_mul_le hL ha hq
  rw [inv_mul_le_iff₀ hL]
  simpa only [mul_comm] using h

omit [DecidableEq ι] in
/-- The explicit comparison scalar is at least one. -/
theorem one_le_brownianRieszConstant
    (f : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) (hf : LinearMap.det f ≠ 0)
    (i : ι) : 1 ≤ brownianRieszConstant f hf i := by
  classical
  unfold brownianRieszConstant
  exact le_max_left _ _

omit [DecidableEq ι] in
/-- The explicit comparison scalar is nonnegative and finite. -/
theorem brownianRieszConstant_nonneg
    (f : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) (hf : LinearMap.det f ≠ 0)
    (i : ι) : 0 ≤ brownianRieszConstant f hf i := by
  exact zero_le_one.trans (one_le_brownianRieszConstant f hf i)

omit [DecidableEq ι] in
/-- Global real-valued Riesz comparison of the literal transported Green density. -/
theorem transportedGreenReal_le_brownianRieszConstant
    (hd : 2 < Fintype.card ι)
    (f : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) (hf : LinearMap.det f ≠ 0)
    (i : ι) (z : EuclideanSpace ℝ ι) :
    transportedGreenReal f hf z ≤
      brownianRieszConstant f hf i * ‖z‖ ^ (2 - (Fintype.card ι : ℝ)) := by
  classical
  by_cases hz : z = 0
  · subst z
    simp only [transportedGreenReal, map_zero, isoGreenReal_zero, mul_zero, norm_zero]
    exact mul_nonneg (brownianRieszConstant_nonneg f hf i)
      (Real.rpow_nonneg (le_refl 0) _)
  let A := covarianceRoot f hf
  let L : ℝ := 1 + ‖(A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)‖
  have hdR : (2 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast hd
  have hL : 0 < L := by dsimp only [L]; positivity
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hnorm : ‖z‖ ≤ L * ‖A.symm z‖ := by
    calc
      ‖z‖ = ‖A (A.symm z)‖ := by simp only [A, ContinuousLinearEquiv.apply_symm_apply]
      _ = ‖(A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) (A.symm z)‖ := rfl
      _ ≤ ‖(A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)‖ * ‖A.symm z‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ L * ‖A.symm z‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        dsimp only [L]
        linarith [norm_nonneg (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)]
  have hpow : ‖A.symm z‖ ^ (-((Fintype.card ι : ℝ) - 2)) ≤
      L ^ ((Fintype.card ι : ℝ) - 2) * ‖z‖ ^ (-((Fintype.card ι : ℝ) - 2)) :=
    rpow_neg_le_of_le_mul hL hzpos (by linarith) hnorm
  have hpow' : ‖A.symm z‖ ^ (2 - (Fintype.card ι : ℝ)) ≤
      L ^ ((Fintype.card ι : ℝ) - 2) * ‖z‖ ^ (2 - (Fintype.card ι : ℝ)) := by
    simpa only [show 2 - (Fintype.card ι : ℝ) = -((Fintype.card ι : ℝ) - 2) by ring]
      using hpow
  have hunit : 0 ≤ isoGreenReal (EuclideanSpace.single i (1 : ℝ)) :=
    isoResolventReal_nonneg 0 _
  have hJ : 0 ≤ covarianceDensityFactor f := by
    simp only [covarianceDensityFactor]
    positivity
  have hLpow : 0 ≤ L ^ ((Fintype.card ι : ℝ) - 2) := Real.rpow_nonneg hL.le _
  have hzpow : 0 ≤ ‖z‖ ^ (2 - (Fintype.card ι : ℝ)) :=
    Real.rpow_nonneg (norm_nonneg z) _
  have hsz : A.symm z ≠ 0 := by
    intro hzero
    apply hz
    have heq := congrArg A hzero
    simpa only [map_zero, ContinuousLinearEquiv.apply_symm_apply] using heq
  rw [transportedGreenReal]
  change covarianceDensityFactor f * isoGreenReal (A.symm z) ≤ _
  rw [isoGreenReal_eq_unit_mul hsz i]
  calc
    covarianceDensityFactor f *
        (‖A.symm z‖ ^ (2 - (Fintype.card ι : ℝ)) *
          isoGreenReal (EuclideanSpace.single i (1 : ℝ)))
      ≤ covarianceDensityFactor f *
        ((L ^ ((Fintype.card ι : ℝ) - 2) * ‖z‖ ^ (2 - (Fintype.card ι : ℝ))) *
          isoGreenReal (EuclideanSpace.single i (1 : ℝ))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hpow' hunit) hJ
    _ = (covarianceDensityFactor f * isoGreenReal (EuclideanSpace.single i (1 : ℝ)) *
          L ^ ((Fintype.card ι : ℝ) - 2)) * ‖z‖ ^ (2 - (Fintype.card ι : ℝ)) := by
      ring
    _ ≤ brownianRieszConstant f hf i * ‖z‖ ^ (2 - (Fintype.card ι : ℝ)) := by
      apply mul_le_mul_of_nonneg_right _ hzpow
      unfold brownianRieszConstant
      exact le_max_right _ _

omit [DecidableEq ι] in
/-- The literal covariance-transported Brownian Green kernel is globally bounded
by a finite scalar multiple of production's `β = 2` Riesz kernel. -/
theorem transportedBrownianGreenKernel_le_riesz
    (hd : 2 < Fintype.card ι)
    (f : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) (hf : LinearMap.det f ≠ 0)
    (i : ι) (x y : EuclideanSpace ℝ ι) :
    transportedBrownianGreenKernel f hf x y ≤
      ENNReal.ofReal (brownianRieszConstant f hf i) *
        I534.rieszKernel 2 x y := by
  have hreal := transportedGreenReal_le_brownianRieszConstant hd f hf i (x - y)
  have hC := brownianRieszConstant_nonneg f hf i
  unfold transportedBrownianGreenKernel I534.rieszKernel
  rw [finrank_euclideanSpace, ← ENNReal.ofReal_mul hC]
  apply ENNReal.ofReal_le_ofReal
  convert hreal using 1
  ring_nf

end PercLib.CriticalLRP.Orchestration.I534Brownian

end
