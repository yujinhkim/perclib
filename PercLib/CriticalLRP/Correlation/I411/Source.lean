/-
Private source audit for Lemma I.4.11, arXiv:2508.18807v1, pages 39--40.

The only probabilistic input left in the real-valued conclusion is the named
sharpness statement `SourceModelData.SubcriticalFiniteMean`.  It is kept as an
explicit hypothesis, not replaced by an arbitrary finite-cutoff-moment premise.
-/

module

public import PercLib.CriticalLRP.Analysis.Cutoff.CutoffDefect.Limit
public import PercLib.CriticalLRP.MomentMonotonicity.ReducedCoefficients.Main
public import PercLib.CriticalLRP.MomentMonotonicity.ReducedMomentTransfer

/-!
# Lemma I.4.11 at the source cutoff model

This module exposes the exact apart-set numerator, five-factor diagram and
remainder comparison at critical cutoff intensity. Subcritical sharpness is a
named input, and all extended-real comparisons handle an infinite triangle.
-/

set_option autoImplicit false
set_option linter.hashCommand false

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

namespace PercLib.CriticalLRP.I411Source

open Orchestration
open E1Sign BallAverage CutoffDefect

variable (M : SourceModelData)

/-- Sharpness gives finite first cutoff moments at every positive radius.  The
zero-critical-intensity case is proved directly from the empty product law. -/
theorem cutMoment_one_ne_top_of_subcritical
    (hsub : M.SubcriticalFiniteMean) {r : ℝ} (hr : 0 < r) :
    M.cutMoment 1 r ≠ ⊤ := by
  by_cases hβ : M.betaCrit = 0
  · have hvol : clusterVol (∅ : Config M.V) (0 : M.V) = 1 := by
      rw [clusterVol_eq_encard, cluster_empty, Set.encard_singleton]
      norm_num
    rw [SourceModelData.cutMoment, SourceModelData.cutLaw, hβ,
      longRangeMeasure_zero,
      lintegral_dirac' _ ((measurable_clusterVol (0 : M.V)).pow_const 1),
      hvol, one_pow]
    exact ENNReal.one_ne_top
  · have hβpos : 0 < M.betaCrit := pos_iff_ne_zero.mpr hβ
    apply M.cutMoment_ne_top_of_subcritical 1 hβpos ?_ hr
    intro β hβlt
    simpa only [pow_one, SourceModelData.uncutMean] using hsub β hβlt

/-- The source excluded expectation is exactly the sum of probabilities of
`apartSet`, not of the larger disjoint-occurrence event. -/
theorem source_exclMass_eq_apartSum (r : ℝ) :
    exclMass M r = ∑ y ∈ ballF M r, ∑' x : M.V, ∑' z : M.V,
      M.cutLaw r (apartSet 0 x y z) := by
  rw [exclMass_eq_exclMoment]
  exact I411.exclMoment_eq_tsum_apartSet (M.cutProb r) 0 (ballF M r)

/-- The five-factor diagram at the actual source cutoff, in the model's own
normalization.  No moment-finiteness hypothesis is needed in `ℝ≥0∞`. -/
theorem source_diagram_eq (r : ℝ) :
    (∑ y ∈ ballF M r, ∑' x : M.V, ∑' z : M.V, ∑' a : M.V, ∑' b : M.V,
        M.cutTwoPointE r 0 a * M.cutTwoPointE r a x *
          M.cutTwoPointE r a b * M.cutTwoPointE r y b *
          M.cutTwoPointE r b z) =
      M.cutMassAt r 0 * M.cutMassAt r 0 * windowTriangle M r (ballF M r) := by
  have h := sum_fiveFactor_eq (KernelPower.cutKernel_shift M r)
    (M.cutKernel_nonneg r) M.betaCrit (ballF M r)
  have hA : (∑' w : M.V, twoPointFunction (M.cutKernel r)
      (M.cutKernel_nonneg r) M.betaCrit 0 w) = M.cutMassAt r 0 := by
    rw [← lintegral_clusterVol_eq_tsum_twoPoint
      (M.cutKernel_nonneg r) M.betaCrit 0]
    rfl
  simpa only [SourceModelData.cutMassAt, SourceModelData.cutLaw,
    SourceModelData.cutTwoPointE, twoPointFunction, connSet,
    longRangeMeasure, hA, windowTriangle_eq] using h

/-- The exact source numerator remainder, followed by domination of the cutoff
triangle by the uncut critical triangle.  Subtraction is explicitly the
`ℝ≥0∞` truncated operation; no real infinite difference is asserted. -/
theorem source_remainder_le (r : ℝ) :
    ((M.ball r).ncard : ℝ≥0∞) * (M.cutMassAt r 0 * M.cutMassAt r 0) -
        exclMass M r ≤
      (M.cutMassAt r 0 * M.cutMassAt r 0) *
        ballSum M (openTriangleNabla M) r := by
  have h := I411.I411_subtracted_display (KernelPower.cutKernel_shift M r)
    (M.cutKernel_nonneg r) M.betaCrit (ballF M r)
  have hA : (∑' w : M.V, twoPointFunction (M.cutKernel r)
      (M.cutKernel_nonneg r) M.betaCrit 0 w) = M.cutMassAt r 0 := by
    rw [← lintegral_clusterVol_eq_tsum_twoPoint
      (M.cutKernel_nonneg r) M.betaCrit 0]
    rfl
  have hN : windowTriangle M r (ballF M r) ≤
      ballSum M (openTriangleNabla M) r := by
    rw [← sum_ballF_openTriangleNabla, windowTriangle_eq]
    exact Finset.sum_le_sum fun y _ => cutTriangleNabla_le_openTriangleNabla M r y
  rw [hA, ← exclMass_eq_exclMoment, ← windowTriangle_eq, card_ballF] at h
  exact h.trans (by gcongr)

/-- The real source sandwich under the named sharpness input and a finite
uncut triangle constant. -/
theorem cutE1_mem_Icc_of_sharpness
    (hsub : M.SubcriticalFiniteMean)
    (hT : nablaSup M (openTriangleNabla M) 0 ≠ ⊤)
    (r : ℝ) (hr : 0 < r) :
    0 ≤ cutE1 M r ∧ cutE1 M r ≤
      ((M.ball r).ncard : ℝ)⁻¹ * (ballSum M (openTriangleNabla M) r).toReal :=
  cutE1_mem_Icc_ballSum M r hr.le
    (cutMoment_one_ne_top_of_subcritical M hsub hr) hT

/-- The source upper bound with the triangle sum kept in `ℝ≥0∞`.  An infinite
uncut triangle is handled as a trivial upper bound, never by `toReal ⊤ = 0`.
Only the explicitly named sharpness input is required. -/
theorem ofReal_cutE1_le_of_sharpness
    (hsub : M.SubcriticalFiniteMean) (r : ℝ) (hr : 0 < r) :
    ENNReal.ofReal (cutE1 M r) ≤
      ((M.ball r).ncard : ℝ≥0∞)⁻¹ * ballSum M (openTriangleNabla M) r := by
  have h1 := cutMoment_one_ne_top_of_subcritical M hsub hr
  by_cases hN : ballSum M (openTriangleNabla M) r = ⊤
  · rw [hN, ENNReal.mul_top (by simp)]
    exact le_top
  · have hreal := cE1_le_ballSum_openTriangle M r hr.le h1 hN
    have hb : 0 < ((M.ball r).ncard : ℝ) := by
      have hcard : 0 < (ballF M r).card :=
        Finset.card_pos.mpr (ballF_nonempty_of_nonneg M hr.le)
      rw [card_ballF] at hcard
      exact_mod_cast hcard
    have hconv :
        ENNReal.ofReal (((M.ball r).ncard : ℝ)⁻¹ *
            (ballSum M (openTriangleNabla M) r).toReal) =
          ((M.ball r).ncard : ℝ≥0∞)⁻¹ * ballSum M (openTriangleNabla M) r := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos hb,
        ENNReal.ofReal_natCast, ENNReal.ofReal_toReal hN]
    rw [← hconv]
    exact ENNReal.ofReal_le_ofReal hreal

/-- Nonnegativity and the complete extended-real source comparison, with no
additional finiteness premise beside the explicitly named sharpness input. -/
theorem cutE1_nonneg_and_ofReal_le_of_sharpness
    (hsub : M.SubcriticalFiniteMean) (r : ℝ) (hr : 0 < r) :
    0 ≤ cutE1 M r ∧
      ENNReal.ofReal (cutE1 M r) ≤
        ((M.ball r).ncard : ℝ≥0∞)⁻¹ * ballSum M (openTriangleNabla M) r := by
  have h1 := cutMoment_one_ne_top_of_subcritical M hsub hr
  exact ⟨cE1_nonneg M r (cutMoment_two_ne_top_of_one M r h1),
    ofReal_cutE1_le_of_sharpness M hsub r hr⟩

#print axioms PercLib.CriticalLRP.I411Source.cutMoment_one_ne_top_of_subcritical
#print axioms PercLib.CriticalLRP.I411Source.source_exclMass_eq_apartSum
#print axioms PercLib.CriticalLRP.I411Source.source_diagram_eq
#print axioms PercLib.CriticalLRP.I411Source.source_remainder_le
#print axioms PercLib.CriticalLRP.I411Source.cutE1_mem_Icc_of_sharpness
#print axioms PercLib.CriticalLRP.I411Source.ofReal_cutE1_le_of_sharpness
#print axioms PercLib.CriticalLRP.I411Source.cutE1_nonneg_and_ofReal_le_of_sharpness

end PercLib.CriticalLRP.I411Source
