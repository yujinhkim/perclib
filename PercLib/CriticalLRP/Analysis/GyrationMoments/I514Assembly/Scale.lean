/-
Integration source:
`.ultramath/smx9xhkmx/m3/src/PercLib/CriticalLRP/Analysis/GyrationMoments/I514Assembly/Scale.lean`.
Production base: 02feb43807cc159ad3ae2fb37bae8b8dfab7a480; Lean 4.35.0.
Remaining source/maths inputs stay explicit at their conditional scope.
-/

module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I514Conditional.Main

/-! # Second-moment scale limits used by the Gaussian I.5.14 reduction -/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.unusedSectionVars false

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace PercLib.CriticalLRP.I514

open PercLib.CriticalLRP.Analysis

/-- A measurable regularly varying function of strictly negative index tends
to zero. The proof uses the uniform-convergence/Potter input; measurability is
an essential hypothesis, not an incidental convenience. -/
theorem tendsto_zero_of_regularlyVarying_neg {f : ℝ → ℝ} {ρ : ℝ}
    (hρ : ρ < 0) (hmeas : Measurable f) (hrv : RegularlyVaryingAtTop f ρ) :
    Tendsto f atTop (𝓝 0) := by
  apply (tendsto_zero_iff_abs_tendsto_zero f).2
  change Tendsto (fun x => |f x|) atTop (𝓝 0)
  let ε := -ρ / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨X, hX1, hbound⟩ := hasPotterBounds_of_regularlyVarying hmeas hrv ε hε
  let y := max X 1
  have hyX : X ≤ y := le_max_left _ _
  have hy0 : 0 < y := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hs : ρ + ε < 0 := by dsimp [ε]; linarith
  have hpow : Tendsto (fun x : ℝ => x ^ (ρ + ε)) atTop (𝓝 0) := by
    simpa only [neg_neg] using
      (_root_.tendsto_rpow_neg_atTop (y := -(ρ + ε)) (neg_pos.mpr hs))
  let C : ℝ := (1 + ε) * (y ^ (ρ + ε))⁻¹ * |f y|
  have hlim := hpow.const_mul C
  rw [mul_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall (fun x => abs_nonneg (f x))) ?_ hlim
  filter_upwards [eventually_ge_atTop y] with x hyx
  have hx0 : 0 < x := hy0.trans_le hyx
  calc
    |f x| ≤ (1 + ε) * (x / y) ^ (ρ + ε) * |f y| := (hbound x y hyX hyx).2
    _ = C * x ^ (ρ + ε) := by
      dsimp [C]
      rw [Real.div_rpow hx0.le hy0.le]
      field_simp [(Real.rpow_pos_of_pos hy0 (ρ + ε)).ne']

/-- The ratio controlling the positive-`c` Gaussian terms is regularly
varying of index `2-α` when the first and second moments have indices `α` and
`2α` respectively. -/
theorem gaussian_scale_regularlyVarying {F G : ℝ → ℝ} {α : ℝ}
    (hGrv : RegularlyVaryingAtTop G α)
    (hFrv : RegularlyVaryingAtTop F (2 * α)) :
    RegularlyVaryingAtTop (fun r => r ^ 2 * G r / F r) (2 - α) := by
  have hpow := regularlyVaryingAtTop_rpow (2 : ℝ)
  have h := (hpow.mul hGrv).mul hFrv.inv
  have hi : 2 + α + -(2 * α) = 2 - α := by ring
  rw [hi] at h
  simpa only [div_eq_mul_inv, Real.rpow_two] using h

/-- For `2 < α`, first/second-moment regular variation and measurability imply
the zero scale limit used to eliminate the positive-`c` terms. -/
theorem gaussian_scale_zero_of_gt {F G : ℝ → ℝ} {α : ℝ} (hα : 2 < α)
    (hGmeas : Measurable G) (hFmeas : Measurable F)
    (hGrv : RegularlyVaryingAtTop G α)
    (hFrv : RegularlyVaryingAtTop F (2 * α)) :
    Tendsto (fun r => r ^ 2 * G r / F r) atTop (𝓝 0) := by
  exact tendsto_zero_of_regularlyVarying_neg (by linarith)
    (((measurable_id.pow_const 2).mul hGmeas).div hFmeas)
    (gaussian_scale_regularlyVarying hGrv hFrv)

/-- At the logarithmic critical scale, a nonzero normalized second-moment
limit gives the same zero ratio. This is the `α = 2` I.5.2 input; index-zero
regular variation alone would not imply the conclusion. -/
theorem gaussian_scale_zero_of_log_normalized {F G : ℝ → ℝ} {L : ℝ}
    (hL : L ≠ 0)
    (hlog : Tendsto (fun r : ℝ => F r / (r ^ 2 * Real.log r * G r))
      atTop (𝓝 L)) :
    Tendsto (fun r : ℝ => r ^ 2 * G r / F r) atTop (𝓝 0) := by
  have hloginv : Tendsto (fun r : ℝ => (Real.log r)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
  have hlim := hloginv.mul (hlog.inv₀ hL)
  rw [zero_mul] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with r hr
  have hlne : Real.log r ≠ 0 := (Real.log_pos hr).ne'
  change (Real.log r)⁻¹ * (F r / (r ^ 2 * Real.log r * G r))⁻¹ = _
  rw [inv_div]
  field_simp [hlne]

end PercLib.CriticalLRP.I514

#print axioms PercLib.CriticalLRP.I514.tendsto_zero_of_regularlyVarying_neg
#print axioms PercLib.CriticalLRP.I514.gaussian_scale_regularlyVarying
#print axioms PercLib.CriticalLRP.I514.gaussian_scale_zero_of_gt
#print axioms PercLib.CriticalLRP.I514.gaussian_scale_zero_of_log_normalized
