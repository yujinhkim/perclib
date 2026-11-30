module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.Defs

/-! # The near/far mass step in Lemma I.5.11

Source: T. Hutchcroft, *Critical long-range percolation I: High effective
dimension*, arXiv:2508.18807v1, PDF p. 64, proof of Lemma I.5.11.

For `χ = E_{β_c,r}|K|`, let `N_R` be the cutoff two-point mass in the squared
Euclidean ball and let `F_R` be its complement.  This module proves
`χ = N_R + F_R`.  If `N_R` is finite and `2 N_R ≤ χ`, it proves
`χ / 2 ≤ F_R`, and hence

`R^(2p) χ / 2 ≤ E_{β_c,r} Σ_{x∈K} (Σ_i x_i^2)^p`.

The last statement is given both as a weighted two-point sum and as the actual
cluster expectation.  The two-point upper bound and first-moment lower bound
needed to produce the premise `2 N_R ≤ χ`, and the Case-2/Case-3 choices of
`R`, are not supplied here. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.hashCommand false

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace PercLib.CriticalLRP.Orchestration.M8

open PercLib.CriticalLRP.Orchestration.M2

/-- The squared-Euclidean near/far partition of the cutoff first moment. -/
theorem cutMoment_one_eq_radialNear_add_far (M : SourceModelData) (r R : ℝ) :
    M.cutMoment 1 r =
      (∑' y : M.V, if dot (toVec y) (toVec y) ≤ R ^ 2 then
        cutTwoPointE M r y else 0) +
      ∑' y : M.V, if R ^ 2 < dot (toVec y) (toVec y) then
        cutTwoPointE M r y else 0 := by
  rw [cutMoment_one_eq_tsum M r, ← ENNReal.tsum_add]
  refine tsum_congr fun y => ?_
  by_cases hy : dot (toVec y) (toVec y) ≤ R ^ 2
  · have hy' : ¬ R ^ 2 < dot (toVec y) (toVec y) := not_lt_of_ge hy
    simp [hy, hy']
  · have hy' : R ^ 2 < dot (toVec y) (toVec y) := lt_of_not_ge hy
    simp [hy, hy']

/-- The source proof's far-mass conclusion, with the explicit constant `1 / 2`.
Finiteness of the near mass is necessary for cancellation in `ℝ≥0∞`. -/
theorem half_cutMoment_le_radialFar (M : SourceModelData) (r R : ℝ)
    (hnear : (∑' y : M.V, if dot (toVec y) (toVec y) ≤ R ^ 2 then
      cutTwoPointE M r y else 0) ≠ ⊤)
    (hsmall : (∑' y : M.V, if dot (toVec y) (toVec y) ≤ R ^ 2 then
        cutTwoPointE M r y else 0) +
      (∑' y : M.V, if dot (toVec y) (toVec y) ≤ R ^ 2 then
        cutTwoPointE M r y else 0) ≤ M.cutMoment 1 r) :
    M.cutMoment 1 r / 2 ≤
      ∑' y : M.V, if R ^ 2 < dot (toVec y) (toVec y) then
        cutTwoPointE M r y else 0 := by
  rw [cutMoment_one_eq_radialNear_add_far M r R] at hsmall ⊢
  have hnf :
      (∑' y : M.V, if dot (toVec y) (toVec y) ≤ R ^ 2 then
        cutTwoPointE M r y else 0) ≤
      ∑' y : M.V, if R ^ 2 < dot (toVec y) (toVec y) then
        cutTwoPointE M r y else 0 :=
    (add_le_add_iff_right_of_ne_top hnear).mp hsmall
  rw [ENNReal.div_le_iff (by norm_num) (by norm_num)]
  calc
    (∑' y : M.V, if dot (toVec y) (toVec y) ≤ R ^ 2 then
        cutTwoPointE M r y else 0) +
      (∑' y : M.V, if R ^ 2 < dot (toVec y) (toVec y) then
        cutTwoPointE M r y else 0)
        ≤ (∑' y : M.V, if R ^ 2 < dot (toVec y) (toVec y) then
            cutTwoPointE M r y else 0) +
          ∑' y : M.V, if R ^ 2 < dot (toVec y) (toVec y) then
            cutTwoPointE M r y else 0 := add_le_add hnf le_rfl
    _ = (∑' y : M.V, if R ^ 2 < dot (toVec y) (toVec y) then
          cutTwoPointE M r y else 0) * 2 := by rw [mul_two]

/-- The `2p`-th radial spatial moment dominates the far two-point mass times
`R^(2p)`.  The radial weight `(Σ_i x_i^2)^p` is exactly `‖x‖₂^(2p)`. -/
theorem ofReal_pow_mul_radialFar_le (M : SourceModelData) (p : ℕ) (r R : ℝ) :
    ENNReal.ofReal (R ^ (2 * p)) *
        (∑' y : M.V, if R ^ 2 < dot (toVec y) (toVec y) then
          cutTwoPointE M r y else 0) ≤
      ∑' y : M.V, ENNReal.ofReal ((dot (toVec y) (toVec y)) ^ p) *
        cutTwoPointE M r y := by
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun y => ?_
  by_cases hy : R ^ 2 < dot (toVec y) (toVec y)
  · simp only [hy, ite_true]
    rw [pow_mul]
    gcongr
  · simp [hy]

/-- **Lemma I.5.11, the near/far lower-bound step in two-point form.**
If twice the near mass is at most the total first moment, then the radial
`2p`-moment is at least `R^(2p)` times half the first moment. -/
theorem radial_moment_twoPoint_lower (M : SourceModelData) (p : ℕ) (r R : ℝ)
    (hnear : (∑' y : M.V, if dot (toVec y) (toVec y) ≤ R ^ 2 then
      cutTwoPointE M r y else 0) ≠ ⊤)
    (hsmall : (∑' y : M.V, if dot (toVec y) (toVec y) ≤ R ^ 2 then
        cutTwoPointE M r y else 0) +
      (∑' y : M.V, if dot (toVec y) (toVec y) ≤ R ^ 2 then
        cutTwoPointE M r y else 0) ≤ M.cutMoment 1 r) :
    ENNReal.ofReal (R ^ (2 * p)) * (M.cutMoment 1 r / 2) ≤
      ∑' y : M.V, ENNReal.ofReal ((dot (toVec y) (toVec y)) ^ p) *
        cutTwoPointE M r y := by
  calc
    ENNReal.ofReal (R ^ (2 * p)) * (M.cutMoment 1 r / 2)
        ≤ ENNReal.ofReal (R ^ (2 * p)) *
          (∑' y : M.V, if R ^ 2 < dot (toVec y) (toVec y) then
            cutTwoPointE M r y else 0) := by
          gcongr
          exact half_cutMoment_le_radialFar M r R hnear hsmall
    _ ≤ ∑' y : M.V, ENNReal.ofReal ((dot (toVec y) (toVec y)) ^ p) *
          cutTwoPointE M r y := ofReal_pow_mul_radialFar_le M p r R

/-- **The same bound for the actual cluster expectation.**  The right-hand
side is `E_{β_c,r} Σ_{x∈K} ‖x‖₂^(2p)`, with the Euclidean norm written as the
sum of squared coordinates. -/
theorem radial_moment_expectation_lower (M : SourceModelData) (p : ℕ) (r R : ℝ)
    (hnear : (∑' y : M.V, if dot (toVec y) (toVec y) ≤ R ^ 2 then
      cutTwoPointE M r y else 0) ≠ ⊤)
    (hsmall : (∑' y : M.V, if dot (toVec y) (toVec y) ≤ R ^ 2 then
        cutTwoPointE M r y else 0) +
      (∑' y : M.V, if dot (toVec y) (toVec y) ≤ R ^ 2 then
        cutTwoPointE M r y else 0) ≤ M.cutMoment 1 r) :
    ENNReal.ofReal (R ^ (2 * p)) * (M.cutMoment 1 r / 2) ≤
      ∫⁻ ω, ∑' y : M.V,
        (PercLib.Percolation.Bond.cluster ω (0 : M.V)).indicator
          (fun z => ENNReal.ofReal ((dot (toVec z) (toVec z)) ^ p)) y
        ∂(M.cutLaw r) := by
  have hid :
      (∫⁻ ω, ∑' y : M.V,
        (PercLib.Percolation.Bond.cluster ω (0 : M.V)).indicator
          (fun z => ENNReal.ofReal ((dot (toVec z) (toVec z)) ^ p)) y
        ∂(M.cutLaw r)) =
      ∑' y : M.V, ENNReal.ofReal ((dot (toVec y) (toVec y)) ^ p) *
        cutTwoPointE M r y := by
    rw [cutLaw_eq_edgeMeasure M r]
    exact lintegral_tsum_indicator_cluster
      (bernoulliEdgeProb (M.cutKernel r) (M.cutKernel_nonneg r) M.betaCrit)
      (0 : M.V) (fun z => ENNReal.ofReal ((dot (toVec z) (toVec z)) ^ p))
  rw [hid]
  exact radial_moment_twoPoint_lower M p r R hnear hsmall

end PercLib.CriticalLRP.Orchestration.M8

#print axioms PercLib.CriticalLRP.Orchestration.M8.cutMoment_one_eq_radialNear_add_far
#print axioms PercLib.CriticalLRP.Orchestration.M8.half_cutMoment_le_radialFar
#print axioms PercLib.CriticalLRP.Orchestration.M8.ofReal_pow_mul_radialFar_le
#print axioms PercLib.CriticalLRP.Orchestration.M8.radial_moment_twoPoint_lower
#print axioms PercLib.CriticalLRP.Orchestration.M8.radial_moment_expectation_lower
