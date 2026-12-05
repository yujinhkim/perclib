/-
Integrated from `.ultramath/smx9k2mqq/m5` after coordinator source review
and strict compilation. The genuine X^n weighted laws are PARTIAL input,
not FULL I.5.37 formalization.
-/
module

public import PercLib.CriticalLRP.LevyAnalysis.I537.Assembly

/-!
# Raw weighted-measure transfer for Lemma I.5.37

This module constructs the finite `X^n`-weighted scalar law occurring in
Hutchcroft's proof of Lemma I.5.37 and proves its exact unnormalized integral
formula.  Nonzero normalization is kept explicit: the fallback Dirac measure in
`FiniteMeasure.normalize` is never used to conceal a zero denominator.

This is measure-theoretic support, not the percolation or canonical-measure
input of the numbered lemma.
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology BoundedContinuousFunction ENNReal

set_option autoImplicit false
set_option linter.style.longLine false

namespace PercLib.CriticalLRP.LevyAnalysis.I537

/-- The unnormalised integral is the mass times the normalised integral. -/
theorem integral_eq_mass_toReal_mul_integral_normalize (ξ : FiniteMeasure ℝ) (f : ℝ → ℝ) :
    ∫ x, f x ∂(ξ : Measure ℝ) =
      ξ.mass.toReal * ∫ x, f x ∂(ξ.normalize : Measure ℝ) := by
  conv_lhs => rw [ξ.self_eq_mass_smul_normalize]
  rw [FiniteMeasure.toMeasure_smul, integral_smul_nnreal_measure]
  rfl

/-- Positive mass of a nonzero finite measure in real normalisation. -/
theorem mass_toReal_pos_of_nonzero {ξ : FiniteMeasure ℝ} (hξ : ξ ≠ 0) :
    0 < ξ.mass.toReal := by
  have hm : 0 < ξ.mass := bot_lt_iff_ne_bot.mpr ((FiniteMeasure.mass_nonzero_iff ξ).mpr hξ)
  exact_mod_cast hm

/-- Moments of the normalized law are exactly the source's unnormalized moment ratios. -/
theorem integral_pow_normalize_eq_div {ξ : FiniteMeasure ℝ} (hξ : ξ ≠ 0) (k : ℕ) :
    ∫ x : ℝ, x ^ k ∂(ξ.normalize : Measure ℝ) =
      (∫ x : ℝ, x ^ k ∂(ξ : Measure ℝ)) / ξ.mass.toReal := by
  rw [eq_div_iff (mass_toReal_pos_of_nonzero hξ).ne']
  rw [mul_comm]
  exact (integral_eq_mass_toReal_mul_integral_normalize ξ (fun x => x ^ k)).symm

/-- A nonnegative finite measure stays nonnegative after normalization. -/
theorem ae_nonneg_normalize {ξ : FiniteMeasure ℝ} (hξ : ξ ≠ 0)
    (h : ∀ᵐ x ∂(ξ : Measure ℝ), 0 ≤ x) :
    ∀ᵐ x ∂(ξ.normalize : Measure ℝ), 0 ≤ x := by
  rw [ξ.toMeasure_normalize_eq_of_nonzero hξ]
  exact Measure.ae_smul_measure h ξ.mass⁻¹

/-- Integrability passes from an unnormalized finite measure to its normalized law. -/
theorem integrable_normalize {ξ : FiniteMeasure ℝ} (hξ : ξ ≠ 0) {f : ℝ → ℝ}
    (h : Integrable f (ξ : Measure ℝ)) : Integrable f (ξ.normalize : Measure ℝ) := by
  rw [ξ.toMeasure_normalize_eq_of_nonzero hξ]
  exact h.smul_measure_nnreal

/-- Real mass is the zeroth raw moment. -/
theorem mass_toReal_eq_integral_pow_zero (ξ : FiniteMeasure ℝ) :
    ξ.mass.toReal = ∫ x : ℝ, x ^ 0 ∂(ξ : Measure ℝ) := by
  simp [measureReal_def, ← FiniteMeasure.ennreal_mass]

/-- The finite `X^n`-weighted measure before pushing forward to the scalar observable. -/
noncomputable def weightedDensityMeasure {Ω : Type*} [MeasurableSpace Ω]
    (ρ : Measure Ω) (X : Ω → NNReal) (n : ℕ)
    (hfin : ∫⁻ ω, (X ω : ℝ≥0∞) ^ n ∂ρ ≠ ∞) : FiniteMeasure Ω :=
  ⟨ρ.withDensity (fun ω => (X ω : ℝ≥0∞) ^ n), isFiniteMeasure_withDensity hfin⟩

/-- The unnormalized weighted scalar law used in the proof of I.5.37. -/
noncomputable def weightedPushforward {Ω : Type*} [MeasurableSpace Ω]
    (ρ : Measure Ω) (X Y : Ω → NNReal) (n : ℕ)
    (hfin : ∫⁻ ω, (X ω : ℝ≥0∞) ^ n ∂ρ ≠ ∞) : FiniteMeasure ℝ :=
  (weightedDensityMeasure ρ X n hfin).map (fun ω => (Y ω : ℝ))

/-- The weighted pushforward has exactly the source's raw `f(Y) X^n` integrals. -/
theorem integral_weightedPushforward {Ω : Type*} [MeasurableSpace Ω]
    (ρ : Measure Ω) (X Y : Ω → NNReal) (n : ℕ)
    (hfin : ∫⁻ ω, (X ω : ℝ≥0∞) ^ n ∂ρ ≠ ∞)
    (hX : Measurable X) (hY : Measurable Y) (f : ℝ → ℝ) (hf : Measurable f) :
    ∫ x, f x ∂(weightedPushforward ρ X Y n hfin : Measure ℝ) =
      ∫ ω, f (Y ω : ℝ) * (X ω : ℝ) ^ n ∂ρ := by
  have hY' : Measurable (fun ω => (Y ω : ℝ)) := hY.coe_nnreal_real
  have hd : Measurable (fun ω => (X ω : ℝ≥0∞) ^ n) := hX.coe_nnreal_ennreal.pow_const n
  change ∫ x, f x ∂Measure.map (fun ω => (Y ω : ℝ))
    (ρ.withDensity (fun ω => (X ω : ℝ≥0∞) ^ n)) = _
  rw [integral_map hY'.aemeasurable hf.aestronglyMeasurable]
  rw [integral_withDensity_eq_integral_toReal_smul hd (by filter_upwards; finiteness)]
  simp only [ENNReal.toReal_pow, ENNReal.coe_toReal, smul_eq_mul, mul_comm]

/-- The scalar observable is nonnegative almost everywhere under its weighted law. -/
theorem ae_nonneg_weightedPushforward {Ω : Type*} [MeasurableSpace Ω]
    (ρ : Measure Ω) (X Y : Ω → NNReal) (n : ℕ)
    (hfin : ∫⁻ ω, (X ω : ℝ≥0∞) ^ n ∂ρ ≠ ∞) (hY : Measurable Y) :
    ∀ᵐ x ∂(weightedPushforward ρ X Y n hfin : Measure ℝ), 0 ≤ x := by
  have hY' : Measurable (fun ω => (Y ω : ℝ)) := hY.coe_nnreal_real
  change ∀ᵐ x ∂Measure.map (fun ω => (Y ω : ℝ))
    ((weightedDensityMeasure ρ X n hfin : Measure Ω)), 0 ≤ x
  rw [ae_map_iff hY'.aemeasurable measurableSet_Ici]
  exact Filter.Eventually.of_forall (fun ω => (Y ω).coe_nonneg)

end PercLib.CriticalLRP.LevyAnalysis.I537

end
