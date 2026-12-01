module

public import PercLib.CriticalLRP.LevyAnalysis.ExcursionMass.Basic
public import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Laplace observables of the stable excursion-mass projection

Supporting material for the paragraph preceding Theorem I.1.9 of Hutchcroft,
*Critical long-range percolation I: High effective dimension*, arXiv:2508.18807v1.
The exact Laplace exponent is computed for the already-defined scalar stable-`1/2`
mass law.  This is a property of that mass projection only, not a construction of
an integrated superprocess excursion.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace PercLib.CriticalLRP.ExcursionMass

private theorem one_sub_exp_neg_eq_integral (t x : ℝ) :
    1 - Real.exp (-(t * x)) = ∫ y in 0..t * x, Real.exp (-y) := by
  rw [intervalIntegral.integral_comp_neg (fun y : ℝ => Real.exp y), integral_exp]
  simp

private theorem integral_rpow_neg_half_exp :
    ∫ y in Ioi (0 : ℝ), y ^ (-(1 : ℝ) / 2) * Real.exp (-y) = √Real.pi := by
  convert Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (1 : ℝ) / 2) (r := 1)
    one_half_pos zero_lt_one using 1 <;> norm_num [Real.Gamma_one_half_eq]

/-- The scalar stable-`1/2` mass law has Laplace exponent `2c √(πt)` for `t > 0`.
The proof uses only layer cake, the already-proved exact tail, and the Gamma
integral at `1/2`. -/
theorem stableHalfMassLaw_laplace_exponent {c t : ℝ} (hc : 0 ≤ c) (ht : 0 < t) :
    ∫⁻ x, ENNReal.ofReal (1 - Real.exp (-(t * x))) ∂stableHalfMassLaw c =
      ENNReal.ofReal (2 * c * √(Real.pi * t)) := by
  have hlayer := lintegral_comp_eq_lintegral_meas_le_mul (stableHalfMassLaw c)
    (f := fun x : ℝ => t * x) (g := fun y : ℝ => Real.exp (-y))
    ((ae_stableHalfMassLaw_pos c).mono fun x hx => mul_nonneg ht.le hx.le)
    (measurable_const.mul measurable_id).aemeasurable
    (fun y _ => (by fun_prop : Continuous fun y : ℝ => Real.exp (-y)).intervalIntegrable 0 y)
    (Filter.Eventually.of_forall fun y => (Real.exp_pos (-y)).le)
  have htail : ∀ y ∈ Ioi (0 : ℝ),
      stableHalfMassLaw c {x : ℝ | y ≤ t * x} =
        ENNReal.ofReal (2 * c * (y / t) ^ (-(1 : ℝ) / 2)) := by
    intro y hy
    have hset : {x : ℝ | y ≤ t * x} = Ici (y / t) := by
      ext x
      simp only [mem_ofPred_eq, mem_Ici, div_le_iff₀ ht]
      exact iff_of_eq (congrArg (fun z => y ≤ z) (mul_comm t x))
    rw [hset, stableHalfMassLaw_apply_Ici hc (div_pos hy ht)]
  have hlhs : (∫⁻ x, ENNReal.ofReal (∫ y in 0..t * x, Real.exp (-y))
      ∂stableHalfMassLaw c) =
      ∫⁻ x, ENNReal.ofReal (1 - Real.exp (-(t * x))) ∂stableHalfMassLaw c := by
    apply lintegral_congr
    intro x
    rw [one_sub_exp_neg_eq_integral]
  rw [← hlhs, hlayer]
  have hrw : ∀ y ∈ Ioi (0 : ℝ),
      stableHalfMassLaw c {x : ℝ | y ≤ t * x} * ENNReal.ofReal (Real.exp (-y)) =
        ENNReal.ofReal (2 * c * √t * (y ^ (-(1 : ℝ) / 2) * Real.exp (-y))) := by
    intro y hy
    rw [htail y hy, ← ENNReal.ofReal_mul
      (mul_nonneg (mul_nonneg zero_le_two hc)
        (Real.rpow_nonneg (div_nonneg hy.le ht.le) _))]
    congr 1
    have hscale : (y / t) ^ (-(1 : ℝ) / 2) = √t * y ^ (-(1 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, show y / t = t⁻¹ * y by field_simp,
        Real.mul_rpow (inv_nonneg.mpr ht.le) hy.le, ← Real.rpow_neg_one t]
      rw [← Real.rpow_mul ht.le]
      congr 1
      norm_num
    rw [hscale]
    ring
  rw [lintegral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono hrw)]
  have hint : IntegrableOn
      (fun y : ℝ => 2 * c * √t * (y ^ (-(1 : ℝ) / 2) * Real.exp (-y))) (Ioi 0) := by
    have hbase : IntegrableOn
        (fun y : ℝ => y ^ (-(1 : ℝ) / 2) * Real.exp (-(1 : ℝ) * y ^ (1 : ℝ))) (Ioi 0) :=
      integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num) zero_lt_one zero_lt_one
    change Integrable (fun y : ℝ => 2 * c * √t *
      (y ^ (-(1 : ℝ) / 2) * Real.exp (-y))) (volume.restrict (Ioi 0))
    convert hbase.const_mul (2 * c * √t) using 1
    norm_num
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun y : ℝ => 2 * c * √t * (y ^ (-(1 : ℝ) / 2) * Real.exp (-y)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact mul_nonneg
      (mul_nonneg (mul_nonneg zero_le_two hc) (Real.sqrt_nonneg _))
      (mul_nonneg (Real.rpow_nonneg hy.le _) (Real.exp_nonneg _))
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_const_mul,
    integral_rpow_neg_half_exp]
  congr 1
  rw [Real.sqrt_mul Real.pi_nonneg]
  ring

/-- Nonnegative-parameter form of the stable-`1/2` Laplace exponent. -/
theorem stableHalfMassLaw_laplace_exponent_of_nonneg {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t) :
    ∫⁻ x, ENNReal.ofReal (1 - Real.exp (-(t * x))) ∂stableHalfMassLaw c =
      ENNReal.ofReal (2 * c * √(Real.pi * t)) := by
  rcases ht.eq_or_lt with rfl | ht
  · simp
  · exact stableHalfMassLaw_laplace_exponent hc ht

/-- Evaluation of an extended nonnegative observable at a lifted Dirac mass. -/
theorem lintegral_diracMassLift {E : Type*} [MeasurableSpace E] (a : E)
    (f : E → ℝ≥0∞) (hf : Measurable f) (x : ℝ) :
    ∫⁻ z, f z ∂diracMassLift a x = ENNReal.ofReal x * f a := by
  simp [diracMassLift, lintegral_smul_measure, lintegral_dirac' a hf, smul_eq_mul]

/-- The Laplace observable is measurable on the Giry measurable space.  Using
`EReal.exp` makes an infinite spatial integral have exponential weight zero;
there is no `toReal ∞ = 0` convention hidden in the statement. -/
theorem measurable_one_sub_exp_neg_mul_lintegral {E : Type*} [MeasurableSpace E]
    (f : E → ℝ≥0∞) (hf : Measurable f) (t : ℝ) :
    Measurable (fun μ : Measure E =>
      1 - EReal.exp (-((t : EReal) * ((∫⁻ z, f z ∂μ : ℝ≥0∞) : EReal)))) := by
  have hm : Measurable (fun μ : Measure E => ((∫⁻ z, f z ∂μ : ℝ≥0∞) : EReal)) :=
    (Measure.measurable_lintegral hf).coe_ereal_ennreal
  exact measurable_const.sub (EReal.measurable_exp.comp (measurable_const.mul hm).neg)

/-- Exact Laplace functional on the Dirac-lifted measure-valued carrier.
For a finite nonnegative measurable spatial test `f`, the answer is the scalar
exponent at parameter `t * f a`.  This remains only the explicitly spatially
degenerate carrier from `ExcursionMass.Basic`; it is not the full integrated
superprocess Laplace functional. -/
theorem diracMassCarrierLaw_laplace_exponent {E : Type*} [MeasurableSpace E]
    {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t) (a : E) (f : E → ℝ≥0)
    (hf : Measurable f) :
    ∫⁻ μ, 1 - EReal.exp (-((t : EReal) *
        ((∫⁻ z, (f z : ℝ≥0∞) ∂μ : ℝ≥0∞) : EReal))) ∂diracMassCarrierLaw c a =
      ENNReal.ofReal (2 * c * √(Real.pi * (t * (f a : ℝ)))) := by
  rw [diracMassCarrierLaw, lintegral_map
    (measurable_one_sub_exp_neg_mul_lintegral (fun z => (f z : ℝ≥0∞))
      hf.coe_nnreal_ennreal t) (measurable_diracMassLift a)]
  calc
    (∫⁻ x, 1 - EReal.exp (-((t : EReal) *
        ((∫⁻ z, (f z : ℝ≥0∞) ∂diracMassLift a x : ℝ≥0∞) : EReal)))
        ∂stableHalfMassLaw c) =
        ∫⁻ x, ENNReal.ofReal (1 - Real.exp (-((t * (f a : ℝ)) * x)))
          ∂stableHalfMassLaw c := by
      apply lintegral_congr_ae
      filter_upwards [ae_stableHalfMassLaw_pos c] with x hx
      rw [lintegral_diracMassLift a (fun z => (f z : ℝ≥0∞)) hf.coe_nnreal_ennreal]
      rw [EReal.coe_ennreal_mul, EReal.coe_ennreal_ofReal, max_eq_left hx.le,
        EReal.coe_nnreal_eq_coe_real]
      have he : -((t : EReal) * ((x : EReal) * ((f a : ℝ) : EReal))) =
          ((-((t * (f a : ℝ)) * x) : ℝ) : EReal) := by
        rw [EReal.coe_neg, EReal.coe_mul, EReal.coe_mul]
        ac_rfl
      rw [he, EReal.exp_coe, ENNReal.ofReal_sub _ (Real.exp_nonneg _), ENNReal.ofReal_one]
    _ = ENNReal.ofReal (2 * c * √(Real.pi * (t * (f a : ℝ)))) :=
      stableHalfMassLaw_laplace_exponent_of_nonneg hc (mul_nonneg ht (f a).coe_nonneg)

/-- Compiled non-vacuity check at the fully positive normalization and a
nonzero constant spatial test. -/
example : ∫⁻ μ, 1 - EReal.exp (-((1 : ℝ) : EReal) *
      ((∫⁻ _z : ℝ, (1 : ℝ≥0∞) ∂μ : ℝ≥0∞) : EReal))
      ∂diracMassCarrierLaw (E := ℝ) 1 0 = ENNReal.ofReal (2 * √Real.pi) := by
  simpa using diracMassCarrierLaw_laplace_exponent (E := ℝ) (c := 1) (t := 1)
    zero_le_one zero_le_one (0 : ℝ) (fun _ => (1 : ℝ≥0)) measurable_const

set_option linter.hashCommand false

#print axioms stableHalfMassLaw_laplace_exponent
#print axioms stableHalfMassLaw_laplace_exponent_of_nonneg
#print axioms lintegral_diracMassLift
#print axioms measurable_one_sub_exp_neg_mul_lintegral
#print axioms diracMassCarrierLaw_laplace_exponent

end PercLib.CriticalLRP.ExcursionMass
