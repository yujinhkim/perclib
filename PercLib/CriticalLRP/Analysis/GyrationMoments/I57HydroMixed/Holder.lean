module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I57HydroMixed.Base
public import PercLib.CriticalLRP.Analysis.ENNRealCauchy

/-! # Hölder estimates for the corrected I.5.7 marginal diagrams -/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Topology BigOperators Asymptotics

namespace PercLib.CriticalLRP.I57CaseFour

open PercLib.CriticalLRP Orchestration

/-- Triple Hölder with exponents `1/2, 1/4, 1/4` on a finite index set.
Only two applications of the completed extended-real Cauchy--Schwarz inequality
are needed; in particular no finiteness of the sums is assumed. -/
theorem sum_rpow_half_mul_quarter_le {ι : Type*} (s : Finset ι)
    (T A : ι → ℝ≥0∞) :
    ∑ i ∈ s, T i ^ (1 / 2 : ℝ) * A i ^ (1 / 4 : ℝ) ≤
      (∑ i ∈ s, T i) ^ (1 / 2 : ℝ) *
        ((∑ i ∈ s, A i) ^ (1 / 4 : ℝ) * (s.card : ℝ≥0∞) ^ (1 / 4 : ℝ)) := by
  have hpoint (i : ι) : T i ^ (1 / 2 : ℝ) * A i ^ (1 / 4 : ℝ) =
      (T i * A i ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ← ENNReal.rpow_mul]
    norm_num
  calc
    ∑ i ∈ s, T i ^ (1 / 2 : ℝ) * A i ^ (1 / 4 : ℝ) =
        ∑ i ∈ s, (T i * A i ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact hpoint i
    _ ≤ (∑ i ∈ s, T i) ^ (1 / 2 : ℝ) *
        (∑ i ∈ s, A i ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) :=
      Analysis.sum_rpow_half_mul_le s T (fun i => A i ^ (1 / 2 : ℝ))
    _ ≤ (∑ i ∈ s, T i) ^ (1 / 2 : ℝ) *
        (((∑ i ∈ s, A i) ^ (1 / 2 : ℝ) *
          (∑ i ∈ s, (1 : ℝ≥0∞)) ^ (1 / 2 : ℝ))) ^ (1 / 2 : ℝ) := by
      gcongr
      simpa only [mul_one] using
        (Analysis.sum_rpow_half_mul_le s A (fun _ => (1 : ℝ≥0∞)))
    _ = (∑ i ∈ s, T i) ^ (1 / 2 : ℝ) *
        ((∑ i ∈ s, A i) ^ (1 / 4 : ℝ) * (s.card : ℝ≥0∞) ^ (1 / 4 : ℝ)) := by
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
        ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
      norm_num

/-- Triple Hölder with a common nonnegative weight on an arbitrary countable
sum. The form matches every arm of the corrected four-point diagrams. -/
theorem tsum_weighted_rpow_half_quarter_quarter_le {ι : Type*}
    (w a b c : ι → ℝ≥0∞) :
    ∑' i, w i * a i ^ (1 / 2 : ℝ) * b i ^ (1 / 4 : ℝ) * c i ^ (1 / 4 : ℝ) ≤
      (∑' i, w i * a i) ^ (1 / 2 : ℝ) *
        ((∑' i, w i * b i) ^ (1 / 4 : ℝ) * (∑' i, w i * c i) ^ (1 / 4 : ℝ)) := by
  have hpoint (i : ι) :
      w i * a i ^ (1 / 2 : ℝ) * b i ^ (1 / 4 : ℝ) * c i ^ (1 / 4 : ℝ) =
        ((w i * a i) * ((w i * b i) ^ (1 / 2 : ℝ) *
          (w i * c i) ^ (1 / 2 : ℝ))) ^ (1 / 2 : ℝ) := by
    simp only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ← ENNReal.rpow_mul]
    norm_num
    have hw : w i = w i ^ (1 / 2 : ℝ) *
        (w i ^ (1 / 4 : ℝ) * w i ^ (1 / 4 : ℝ)) := by
      calc
        w i = w i ^ (1 : ℝ) := (ENNReal.rpow_one _).symm
        _ = w i ^ (1 / 2 + (1 / 4 + 1 / 4) : ℝ) := by norm_num
        _ = w i ^ (1 / 2 : ℝ) * w i ^ (1 / 4 + 1 / 4 : ℝ) :=
          ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)
        _ = w i ^ (1 / 2 : ℝ) * (w i ^ (1 / 4 : ℝ) * w i ^ (1 / 4 : ℝ)) := by
          rw [ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
    nth_rewrite 1 [hw]
    ring
  calc
    ∑' i, w i * a i ^ (1 / 2 : ℝ) * b i ^ (1 / 4 : ℝ) * c i ^ (1 / 4 : ℝ) =
        ∑' i, ((w i * a i) * ((w i * b i) ^ (1 / 2 : ℝ) *
          (w i * c i) ^ (1 / 2 : ℝ))) ^ (1 / 2 : ℝ) := tsum_congr hpoint
    _ ≤ (∑' i, w i * a i) ^ (1 / 2 : ℝ) *
        (∑' i, (w i * b i) ^ (1 / 2 : ℝ) * (w i * c i) ^ (1 / 2 : ℝ)) ^
          (1 / 2 : ℝ) :=
      Analysis.tsum_rpow_half_mul_le (fun i => w i * a i)
        (fun i => (w i * b i) ^ (1 / 2 : ℝ) * (w i * c i) ^ (1 / 2 : ℝ))
    _ ≤ (∑' i, w i * a i) ^ (1 / 2 : ℝ) *
        (((∑' i, w i * b i) ^ (1 / 2 : ℝ) *
          (∑' i, w i * c i) ^ (1 / 2 : ℝ))) ^ (1 / 2 : ℝ) := by
      gcongr
      simpa only [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)] using
        (Analysis.tsum_rpow_half_mul_le (fun i => w i * b i) (fun i => w i * c i))
    _ = (∑' i, w i * a i) ^ (1 / 2 : ℝ) *
        ((∑' i, w i * b i) ^ (1 / 4 : ℝ) * (∑' i, w i * c i) ^ (1 / 4 : ℝ)) := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
        ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
      norm_num

end PercLib.CriticalLRP.I57CaseFour
