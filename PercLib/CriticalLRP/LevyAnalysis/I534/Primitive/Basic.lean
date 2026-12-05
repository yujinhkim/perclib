module

public import Mathlib
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import PercLib.CriticalLRP.LevyAnalysis.I534.Primitive.Defs

/-!
# Lemma I.5.34: diagrammatic moment estimates

Formalization support for T. Hutchcroft, *Critical long-range percolation I: High
effective dimension*, arXiv:2508.18807v1, Lemma I.5.34 (supplied PDF p. 93).

The source states: for each compactly supported continuous `φ : ℝ^d → ℝ` there is a
finite `C(φ)` with `N[|μ[φ]|^p] ≤ C(φ)^p p!` for every integer `p ≥ 1`, where `N` is the
canonical excursion measure of the integrated superprocess.  The author records that
only `d > 2 (α ∧ 2)` is needed, and the proof reduces to
`N[μ(Λ)^p] ≤ C(Λ)^p p!` for compact `Λ`, using the diagrammatic formula (I.1.11) and
the two facts that (i) the number of diagrams is factorial and (ii) every diagram is at
most exponentially large in its number of edges.

This file proves elementary identities for the decay weights and the Riesz-ball
integral: measurability, multiplication, integrability and exact scaling. It does
not prove the full convolution-decay operator estimate needed by the tree argument;
that remains the explicit `hconv` hypothesis in `Final.lean`. The shape count is
complementary infrastructure. Neither the source Green-kernel estimate nor its
canonical diagram formula is supplied.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

@[expose] public section

noncomputable section

open MeasureTheory Metric
open scoped ENNReal BigOperators Pointwise

namespace PercLib.CriticalLRP.Orchestration.I534

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ## The decay weights `(1 + ‖x‖)^{-δ}` -/

theorem measurable_decayWeight (δ : ℝ) : Measurable (decayWeight (E := E) δ) := by
  unfold decayWeight
  fun_prop

theorem decayWeight_le_one {δ : ℝ} (hδ : 0 ≤ δ) (x : E) : decayWeight (E := E) δ x ≤ 1 := by
  rw [decayWeight, ENNReal.ofReal_le_one]
  exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg (a := x)]) (by linarith)

theorem decayWeight_mul (δ : ℝ) (x : E) :
    decayWeight δ x * decayWeight δ x = decayWeight (2 * δ) x := by
  rw [decayWeight, decayWeight, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hpos : (0 : ℝ) < 1 + ‖x‖ := by linarith [norm_nonneg (a := x)]
  rw [← Real.rpow_add hpos]
  congr 1
  ring_nf

theorem decayWeight_mono {δ δ' : ℝ} (h : δ ≤ δ') (x : E) :
    decayWeight δ' x ≤ decayWeight δ x := by
  rw [decayWeight, decayWeight]
  apply ENNReal.ofReal_le_ofReal
  exact Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg (a := x)]) (by linarith)

theorem lintegral_decayWeight_lt_top {δ : ℝ} (hδ : (Module.finrank ℝ E : ℝ) < δ) :
    ∫⁻ x, decayWeight (E := E) δ x < ∞ := by
  have hint : Integrable (fun x : E => (1 + ‖x‖) ^ (-δ)) volume := integrable_one_add_norm hδ
  have hnn : 0 ≤ᵐ[volume] fun x : E => (1 + ‖x‖) ^ (-δ) :=
    Filter.Eventually.of_forall fun x => Real.rpow_nonneg (by linarith [norm_nonneg (a := x)]) _
  rw [show decayWeight (E := E) δ = fun x => ENNReal.ofReal ((1 + ‖x‖) ^ (-δ)) from rfl,
    ← ofReal_integral_eq_lintegral_ofReal hint hnn]
  exact ENNReal.ofReal_lt_top

/-! ## The Riesz kernel and its local integrability -/

/-- The Riesz kernel as a real function. -/
noncomputable def rieszReal (β : ℝ) (x : E) : ℝ := ‖x‖ ^ (-((Module.finrank ℝ E : ℝ) - β))

theorem rieszKernel_apply (β : ℝ) (x y : E) :
    rieszKernel β x y = ENNReal.ofReal (rieszReal β (x - y)) := by
  simp only [rieszKernel, rieszReal]
  congr 1
  ring

theorem measurable_rieszReal (β : ℝ) : Measurable (rieszReal (E := E) β) := by
  unfold rieszReal
  fun_prop

theorem rieszReal_nonneg (β : ℝ) (x : E) : 0 ≤ rieszReal (E := E) β x := by
  unfold rieszReal
  positivity

theorem norm_rieszReal (β : ℝ) (x : E) :
    ‖rieszReal (E := E) β x‖ = ‖x‖ ^ (-((Module.finrank ℝ E : ℝ) - β)) := by
  rw [rieszReal, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg (a := x)) _)]

/-- Local integrability of the Riesz kernel on balls. -/
theorem integrableOn_rieszReal_ball {β : ℝ} (hβ0 : 0 < β)
    (hβ : β < (Module.finrank ℝ E : ℝ)) (r : ℝ) :
    IntegrableOn (rieszReal (E := E) β) (ball (0 : E) r) volume := by
  rcases le_or_gt 0 r with hr | hr
  · have hn : 1 ≤ Module.finrank ℝ E := by
      have hpos : (0 : ℝ) < (Module.finrank ℝ E : ℝ) := lt_trans hβ0 hβ
      have : 0 < Module.finrank ℝ E := by exact_mod_cast hpos
      omega
    have hα : ((Module.finrank ℝ E : ℝ) - β) < (Module.finrank ℝ E : ℝ) := by linarith
    have hdec : ∀ᵐ x ∂(volume.restrict (ball (0 : E) r)),
        ‖rieszReal (E := E) β x‖ ≤ 1 * ‖x‖ ^ (-((Module.finrank ℝ E : ℝ) - β)) := by
      filter_upwards with x
      rw [norm_rieszReal, one_mul]
    exact integrableOn_ball_of_norm_le_rpow (F := ℝ) hn (f := rieszReal (E := E) β) hα hdec
      (measurable_rieszReal β).aestronglyMeasurable
  · rw [Metric.ball_eq_empty.mpr hr.le]
    exact integrableOn_empty

/-- Exact scaling of the Riesz integral over a ball. -/
theorem integral_rieszReal_ball {β : ℝ} {s : ℝ} (hs : 0 < s) :
    ∫ z in ball (0 : E) s, rieszReal (E := E) β z =
      s ^ β * ∫ z in ball (0 : E) 1, rieszReal (E := E) β z := by
  set c : ℝ := (Module.finrank ℝ E : ℝ) - β with hc
  have hpoint : ∀ z : E, rieszReal (E := E) β (s⁻¹ • z) = s ^ c * rieszReal (E := E) β z := by
    intro z
    have h1 : ‖s⁻¹ • z‖ = s⁻¹ * ‖z‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs)]
    rw [rieszReal, h1, rieszReal, hc]
    rw [Real.mul_rpow (inv_nonneg.mpr hs.le) (norm_nonneg (a := z))]
    rw [Real.inv_rpow hs.le, ← Real.rpow_neg hs.le, neg_neg]
  have hscale := Measure.setIntegral_comp_smul_of_pos (μ := volume)
    (f := rieszReal (E := E) β) (s := ball (0 : E) s) (R := s⁻¹) (inv_pos.mpr hs)
  simp only [hpoint, integral_const_mul] at hscale
  have hsmul : s⁻¹ • ball (0 : E) s = ball (0 : E) 1 := by
    rw [smul_ball (inv_ne_zero hs.ne') (0 : E) s, smul_zero,
      Real.norm_of_nonneg (inv_nonneg.mpr hs.le), inv_mul_cancel₀ hs.ne']
  rw [hsmul] at hscale
  simp only [smul_eq_mul] at hscale
  have hcoef : ((s⁻¹) ^ Module.finrank ℝ E)⁻¹ = s ^ (Module.finrank ℝ E : ℝ) := by
    rw [← Real.rpow_natCast (s⁻¹) (Module.finrank ℝ E),
      ← Real.inv_rpow (le_of_lt (inv_pos.mpr hs)), inv_inv]
  rw [hcoef] at hscale
  -- `hscale : s ^ c * ∫ z in ball 0 s, rieszReal β z = s ^ dim * ∫ z in ball 0 1, rieszReal β z`
  have hsc : s ^ c ≠ 0 := by positivity
  have key : s ^ ((Module.finrank ℝ E : ℝ)) = s ^ c * s ^ β := by
    rw [← Real.rpow_add hs]
    congr 1
    simp only [hc]
    ring
  rw [key, mul_assoc] at hscale
  exact mul_left_cancel₀ hsc hscale

/-- The `ℝ≥0∞` Riesz integral over a ball is the `ofReal` of the real one. -/
theorem lintegral_rieszKernel_eq_ofReal {β : ℝ} (hβ0 : 0 < β)
    (hβ : β < (Module.finrank ℝ E : ℝ)) (r : ℝ) :
    ∫⁻ z in ball (0 : E) r, rieszKernel β z 0 =
      ENNReal.ofReal (∫ z in ball (0 : E) r, rieszReal (E := E) β z) := by
  rw [show ∫⁻ z in ball (0 : E) r, rieszKernel β z 0 =
      ∫⁻ z, ENNReal.ofReal (rieszReal (E := E) β z) ∂(volume.restrict (ball (0 : E) r)) by
    apply lintegral_congr
    intro z
    rw [rieszKernel_apply]
    simp]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_rieszReal_ball (E := E) hβ0 hβ r)
    (Filter.Eventually.of_forall (rieszReal_nonneg β))]

/-- The Riesz integral over a ball in `ℝ≥0∞` form. -/
theorem lintegral_rieszKernel_ball {β : ℝ} (hβ0 : 0 < β)
    (hβ : β < (Module.finrank ℝ E : ℝ)) {s : ℝ} (hs : 0 < s) :
    ∫⁻ z in ball (0 : E) s, rieszKernel β z 0 =
      ENNReal.ofReal (s ^ β) * ∫⁻ z in ball (0 : E) 1, rieszKernel β z 0 := by
  rw [lintegral_rieszKernel_eq_ofReal hβ0 hβ s, lintegral_rieszKernel_eq_ofReal hβ0 hβ 1,
    integral_rieszReal_ball hs, ENNReal.ofReal_mul (Real.rpow_nonneg hs.le β)]

end PercLib.CriticalLRP.Orchestration.I534
