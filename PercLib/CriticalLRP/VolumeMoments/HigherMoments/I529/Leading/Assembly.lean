/-
Reviewed conditional normalized leading assembly from smx9ymoo4/m2.
Restored/mixed-cluster and common moment inputs remain explicit.
-/

/-
Finite restored-splitting assembly at the corrected SharedError scale.
-/

module

public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I529.Leading.Leading

/-! # Conditional actual-source leading identity, with only named predecessors -/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology Asymptotics

namespace PercLib.CriticalLRP.I529

open PercLib.CriticalLRP
open PercLib.CriticalLRP.I527
open PercLib.CriticalLRP.I528
open PercLib.CriticalLRP.Orchestration
open LongRangePercolation.LatticeBallRiemann

attribute [local instance] Classical.propDecidable

/-- A single common `hR` bound for all actual restored splittings.  The common
error consists only of the genuine restored/decoupling predecessor and the
finite sum of the proved source-ball discrepancies. -/
theorem abs_splittingContribution_sub_scaledLeading_le_common
    (M : SourceModelData) {n : ℕ} (P : Fin n → SourceMonomial M.d)
    {r H η C : ℝ} (hr : 0 < r) (hH : 0 < H) (hC : 0 ≤ C)
    (hE : ∀ i ∈ splittingFinset P,
      |restoredSplitResidual M r P i.1 i.2| ≤ η * r ^ ((M.d : ℝ) + M.α) * H)
    (hL : ∀ i ∈ splittingFinset P,
      |r ^ (splittingThirdDegree i : ℝ) * twoClusterFactor M r P i.1 i.2| ≤ C * H)
    (i : SplittingIndex M.d n) (hi : i ∈ splittingFinset P) :
    |splittingContribution M r P i - r ^ (((M.d + splittingThirdDegree i : ℕ) : ℝ)) *
        splittingLeading M r P i| ≤
      (η + C * r ^ (-M.α) * ∑ j ∈ splittingFinset P,
        |sourceBridgeBallSum M r j.1 j.2 /
          r ^ (((M.d + splittingThirdDegree j : ℕ) : ℝ)) -
            splittingUnitBallIntegral M j.1 j.2|) *
        r ^ ((M.d : ℝ) + M.α) * H := by
  have hz : |sourceBridgeBallSum M r i.1 i.2 /
      r ^ (((M.d + splittingThirdDegree i : ℕ) : ℝ)) -
        splittingUnitBallIntegral M i.1 i.2| ≤
      ∑ j ∈ splittingFinset P, |sourceBridgeBallSum M r j.1 j.2 /
        r ^ (((M.d + splittingThirdDegree j : ℕ) : ℝ)) -
          splittingUnitBallIntegral M j.1 j.2| := by
    apply Finset.single_le_sum
      (f := fun j : SplittingIndex M.d n =>
        |sourceBridgeBallSum M r j.1 j.2 /
          r ^ (((M.d + splittingThirdDegree j : ℕ) : ℝ)) -
            splittingUnitBallIntegral M j.1 j.2|)
      (fun j _ => abs_nonneg _) hi
  have hcoef : η + C * |sourceBridgeBallSum M r i.1 i.2 /
        r ^ (((M.d + splittingThirdDegree i : ℕ) : ℝ)) -
          splittingUnitBallIntegral M i.1 i.2| * r ^ (-M.α) ≤
      η + C * r ^ (-M.α) * ∑ j ∈ splittingFinset P,
        |sourceBridgeBallSum M r j.1 j.2 /
          r ^ (((M.d + splittingThirdDegree j : ℕ) : ℝ)) -
            splittingUnitBallIntegral M j.1 j.2| := by
    calc
      _ = η + C * r ^ (-M.α) * |sourceBridgeBallSum M r i.1 i.2 /
          r ^ (((M.d + splittingThirdDegree i : ℕ) : ℝ)) -
            splittingUnitBallIntegral M i.1 i.2| := by ring
      _ ≤ _ := add_le_add (le_refl η)
        (mul_le_mul_of_nonneg_left hz
          (mul_nonneg hC (Real.rpow_nonneg hr.le _)))
  calc
    _ ≤ (η + C * |sourceBridgeBallSum M r i.1 i.2 /
          r ^ (((M.d + splittingThirdDegree i : ℕ) : ℝ)) -
            splittingUnitBallIntegral M i.1 i.2| * r ^ (-M.α)) *
        r ^ ((M.d : ℝ) + M.α) * H :=
      abs_splittingContribution_sub_scaledLeading_le M P i hr (hE i hi) (hL i hi)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hH.le
      exact mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg hr.le _)

/-- **Conditional actual-monomial I.5.29 leading-error identity.**  `R` and `A`
are not free variables: they are the complete oriented restored contributions
and their actual two-cluster/source-ball products.  The remaining hypotheses
are precisely (i) the restored old/new/mixed/exclusion/mass-transport residual,
(ii) the absolute two-cluster moment envelope, and (iii) the signed leading
moment envelope.  The Riemann discrepancies and all rate powers are proved. -/
theorem tendsto_normalized_actualSplittingRate
    (M : SourceModelData) {n : ℕ} (P : Fin n → SourceMonomial M.d)
    {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (δ η H : ℝ → ℝ) (hδ : Tendsto δ atTop (𝓝 0))
    (hη : Tendsto η atTop (𝓝 0)) (hη0 : ∀ r, 0 ≤ η r)
    (hH : ∀ r, 0 < r → 0 < H r)
    (hE : ∀ r, 0 < r → ∀ i ∈ splittingFinset P,
      |restoredSplitResidual M r P i.1 i.2| ≤
        η r * r ^ ((M.d : ℝ) + M.α) * H r)
    (hL : ∀ r, 0 < r → ∀ i ∈ splittingFinset P,
      |r ^ (splittingThirdDegree i : ℝ) * twoClusterFactor M r P i.1 i.2| ≤ C * H r)
    (hA : ∀ r, 0 < r → ∀ i ∈ splittingFinset P,
      |r ^ (splittingThirdDegree i : ℝ) * splittingLeading M r P i| ≤ B * H r) :
    Tendsto (fun r : ℝ =>
      ((M.betaCrit : ℝ) * ((1 + δ r) * r ^ (-(M.d : ℝ) - M.α - 1)) *
          (∑ i ∈ splittingFinset P, splittingContribution M r P i) -
        (M.betaCrit : ℝ) * r ^ (-M.α - 1) *
          (∑ i ∈ splittingFinset P,
            r ^ (splittingThirdDegree i : ℝ) * splittingLeading M r P i)) /
        (r ^ (-1 : ℝ) * H r)) atTop (𝓝 0) := by
  let z : SplittingIndex M.d n → ℝ → ℝ := fun i r =>
    sourceBridgeBallSum M r i.1 i.2 /
      r ^ (((M.d + splittingThirdDegree i : ℕ) : ℝ)) -
        splittingUnitBallIntegral M i.1 i.2
  let η' : ℝ → ℝ := fun r => η r + C * |r ^ (-M.α)| *
    ∑ i ∈ splittingFinset P, |z i r|
  have hz : ∀ i ∈ splittingFinset P, Tendsto (z i) atTop (𝓝 0) := by
    intro i hi
    exact tendsto_sourceBridgeBallSum_div_rpow_sub_integral M i.1 i.2
  have hzsum : Tendsto (fun r => ∑ i ∈ splittingFinset P, |z i r|) atTop (𝓝 0) := by
    have h := tendsto_finsetSum (splittingFinset P)
      (fun i hi => (hz i hi).abs)
    simpa using h
  have hη' : Tendsto η' atTop (𝓝 0) := by
    have hsecond : Tendsto (fun r => C * |r ^ (-M.α)| *
        ∑ i ∈ splittingFinset P, |z i r|) atTop (𝓝 0) := by
      have hpow : Tendsto (fun r : ℝ => r ^ (-M.α)) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop M.hα
      simpa using ((tendsto_const_nhds.mul hpow.abs).mul hzsum)
    simpa [η'] using hη.add hsecond
  have hη'0 : ∀ r, 0 ≤ η' r := by
    intro r
    dsimp [η']
    exact add_nonneg (hη0 r)
      (mul_nonneg (mul_nonneg hC (abs_nonneg _))
        (Finset.sum_nonneg fun i _ => abs_nonneg (z i r)))
  have hR : ∀ r, 0 < r → ∀ i ∈ splittingFinset P,
      |splittingContribution M r P i - r ^ (((M.d + splittingThirdDegree i : ℕ) : ℝ)) *
          splittingLeading M r P i| ≤
        η' r * r ^ ((M.d : ℝ) + M.α) * H r := by
    intro r hr i hi
    dsimp [η', z]
    rw [abs_of_nonneg (Real.rpow_nonneg hr.le _)]
    exact abs_splittingContribution_sub_scaledLeading_le_common M P hr
      (hH r hr) hC (hE r hr) (hL r hr) i hi
  exact I528.tendsto_normalized_rate_sum_sub (splittingFinset P) M.hα hB
    δ η' H (fun i => splittingThirdDegree i)
    (fun i r => splittingContribution M r P i)
    (fun i r => splittingLeading M r P i) M.d hδ hη' hη'0 hH hR hA

end PercLib.CriticalLRP.I529

#print axioms PercLib.CriticalLRP.I529.abs_splittingContribution_sub_scaledLeading_le_common
#print axioms PercLib.CriticalLRP.I529.tendsto_normalized_actualSplittingRate
