/-
I.5.29 signed leading bound at an arbitrary common scale G.
The only percolation input is the bound at that same scale on the actual
oldSplitMoment/newSplitMoment product; the entire source-ball factor is proved.
-/

module

public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I529.Leading.SourceBound.SourceBall

/-! # From the absolute two-cluster bound to the actual signed leading bound -/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Set
open scoped BigOperators Topology

namespace PercLib.CriticalLRP.I529

open PercLib.CriticalLRP
open PercLib.CriticalLRP.I527
open PercLib.CriticalLRP.I528
open PercLib.CriticalLRP.Orchestration
open LongRangePercolation.LatticeBallRiemann

attribute [local instance] Classical.propDecidable

/-- The explicit source-side constant is nonnegative whenever `c` is a genuine
positive lower norm-equivalence constant. -/
theorem splittingSourceBound_nonneg {d n : ℕ} {I : Finset (Fin n)}
    (S : (i : I) → Fin 3 → Multiset (Fin d → ℝ))
    {c : ℝ} (hc : 0 < c) : 0 ≤ splittingSourceBound S c := by
  unfold splittingSourceBound
  exact pow_nonneg
    (mul_nonneg (directionEnvelope_nonneg _) (by positivity)) _

/-- Per-splitting hA at an arbitrary nonnegative common scale `G`. No sign or positivity
assumption is made on the two-cluster moments or on `C`; `C` is replaced by
`|C|` using nonnegativity of the common scale. The third factor remains signed.
-/
theorem abs_splittingLeading_le_of_twoClusterFactor_scale
    (M : SourceModelData) {n : ℕ} (P : Fin n → SourceMonomial M.d)
    {I : Finset (Fin n)}
    (S : (i : I) → Fin 3 → Multiset (Fin M.d → ℝ))
    {r G C D : ℝ} (hG : 0 ≤ G)
    (hL : |r ^ (thirdDegree S : ℝ) * twoClusterFactor M r P I S| ≤ C * G)
    (hJ : |splittingUnitBallIntegral M I S| ≤ D) :
    |r ^ (thirdDegree S : ℝ) * leadingSplitProduct M r P I S| ≤
      |C| * D * G := by
  have hC : C * G ≤ |C| * G :=
    mul_le_mul_of_nonneg_right (le_abs_self C) hG
  have hLabs : |r ^ (thirdDegree S : ℝ) * twoClusterFactor M r P I S| ≤
      |C| * G := hL.trans hC
  calc
    |r ^ (thirdDegree S : ℝ) * leadingSplitProduct M r P I S| =
        |r ^ (thirdDegree S : ℝ) * twoClusterFactor M r P I S| *
          |splittingUnitBallIntegral M I S| := by
      rw [leadingSplitProduct_eq_factor_mul_integral]
      simp only [abs_mul, mul_assoc]
    _ ≤ (|C| * G) * D := by
      exact mul_le_mul hLabs hJ (abs_nonneg _) (by positivity)
    _ = |C| * D * G := by ring

/-- **Finite universal signed-leading envelope on `splittingFinset P`.**
The source constant is explicit in the original monomial directions and in one
proved lower source-norm equivalence constant. It is independent of `r` and
uses one common `G`, with `splittingThirdDegree` throughout. The hL input remains the actual two-cluster moment-product assertion, not an arbitrary
envelope assumption on `splittingLeading`. -/
theorem abs_splittingLeading_le_common (M : SourceModelData)
    {n : ℕ} (P : Fin n → SourceMonomial M.d)
    {r G C c : ℝ} (hG : 0 ≤ G) (hc : 0 < c)
    (hlow : ∀ z, c * ‖z‖ ≤ M.S.toLatticeBallRiemann.rho z)
    (hL : ∀ i ∈ splittingFinset P,
      |r ^ (splittingThirdDegree i : ℝ) * twoClusterFactor M r P i.1 i.2| ≤
        C * G)
    (i : SplittingIndex M.d n) (hi : i ∈ splittingFinset P) :
    |r ^ (splittingThirdDegree i : ℝ) * splittingLeading M r P i| ≤
      (|C| * ∑ j ∈ splittingFinset P, splittingSourceBound j.2 c) * G := by
  have hJi : |splittingUnitBallIntegral M i.1 i.2| ≤
      ∑ j ∈ splittingFinset P, splittingSourceBound j.2 c := by
    have hsource : |splittingUnitBallIntegral M i.1 i.2| ≤
        splittingSourceBound i.2 c :=
      abs_splittingUnitBallIntegral_le_sourceBound M i.2 hc hlow
    have hle : splittingSourceBound i.2 c ≤
        ∑ j ∈ splittingFinset P, splittingSourceBound j.2 c := by
      exact Finset.single_le_sum
        (f := fun j : SplittingIndex M.d n => splittingSourceBound j.2 c)
        (fun j _ => splittingSourceBound_nonneg j.2 hc) hi
    exact hsource.trans hle
  exact abs_splittingLeading_le_of_twoClusterFactor_scale
    M P i.2 hG (hL i hi) hJi

/-- Nonnegativity of the uniform coefficient supplied to the shared-error
assembly. Unlike the old literal hA, no positivity assumption on `C` is used. -/
theorem scaled_splittingLeading_commonConstant_nonneg {d n : ℕ}
    (P : Fin n → SourceMonomial d) (C c : ℝ) (hc : 0 < c) :
    0 ≤ |C| * ∑ j ∈ splittingFinset P, splittingSourceBound j.2 c := by
  exact mul_nonneg (abs_nonneg _)
    (Finset.sum_nonneg fun j _ => splittingSourceBound_nonneg j.2 hc)

/-- At odd total third-factor degree the actual leading product is zero after
multiplication by any `r^c`; this is the zero-integral case of hA, not an
additional evenness or nonvanishing hypothesis. -/
theorem scaled_splittingLeading_eq_zero_of_odd (M : SourceModelData)
    {n : ℕ} (P : Fin n → SourceMonomial M.d)
    {I : Finset (Fin n)}
    (S : (i : I) → Fin 3 → Multiset (Fin M.d → ℝ))
    {c : ℝ} (hc : 0 < c)
    (hlow : ∀ z, c * ‖z‖ ≤ M.S.toLatticeBallRiemann.rho z)
    (hodd : Odd (thirdDegree S)) (r : ℝ) :
    r ^ (thirdDegree S : ℝ) * leadingSplitProduct M r P I S = 0 := by
  rw [leadingSplitProduct_eq_factor_mul_integral,
    splittingUnitBallIntegral_eq_zero_of_odd M S hc hlow hodd, mul_zero, mul_zero]

end PercLib.CriticalLRP.I529

#print axioms PercLib.CriticalLRP.I529.abs_splittingLeading_le_of_twoClusterFactor_scale
#print axioms PercLib.CriticalLRP.I529.abs_splittingLeading_le_common
#print axioms PercLib.CriticalLRP.I529.scaled_splittingLeading_eq_zero_of_odd
