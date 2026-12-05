/-
Independently reviewed I.5.29 Cases-2/3 partial component.
See docs/CRITICAL_LRP_CASES23_HIGH_LOOP.md for exact residual obligations.
-/

/-
Expectation form of the weighted spatial moment used in the I.5.29 diagram bound.
-/

module

public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I529.Cases23.Main
public import PercLib.CriticalLRP.Analysis.GyrationMoments.I58Untruncated.Convergence

/-!
Identification of the cutoff weighted spatial moment written as a connectivity sum
with its genuine nonnegative cluster expectation.
-/

set_option autoImplicit false
set_option linter.hashCommand false

@[expose] public section

open scoped BigOperators ENNReal

namespace PercLib.CriticalLRP.I529Cases23

open MeasureTheory
open PercLib.CriticalLRP
open PercLib.CriticalLRP.Orchestration

attribute [local instance] Classical.propDecidable

/-- `cutSpatialMoment` is exactly the real normal form of the nonnegative
cluster expectation `E_r ∑_{x∈K} ‖x‖₂^p`.  Real summability is used to commute
`ENNReal.ofReal` with the infinite sum; no infinite-real subtraction occurs. -/
theorem ofReal_cutSpatialMoment (M : SourceModelData) (r : ℝ) (p : ℕ)
    (hW : Summable (fun x : M.V => euclideanWeight p x * M.cutTwoPoint r 0 x)) :
    ENNReal.ofReal (cutSpatialMoment M r p) =
      ∫⁻ ω, spatialMomentENN (euclideanWeight p) (0 : M.V) ω ∂(M.cutLaw r) := by
  have hconn (x : M.V) : {ω : Config M.V | Connects ω 0 x} =
      PercLib.Percolation.Bond.conn 0 x := by
    ext ω
    change Connects ω 0 x ↔ x ∈ Percolation.Bond.cluster ω 0
    exact mem_cluster_iff.symm
  have hnonneg : ∀ x : M.V, 0 ≤ euclideanWeight p x * M.cutTwoPoint r 0 x := fun x =>
    mul_nonneg (pow_nonneg (norm_nonneg _) p) (M.cutTwoPoint_nonneg r 0 x)
  calc
    ENNReal.ofReal (cutSpatialMoment M r p) =
        ∑' x : M.V, ENNReal.ofReal (euclideanWeight p x * M.cutTwoPoint r 0 x) := by
      rw [cutSpatialMoment, ENNReal.ofReal_tsum_of_nonneg hnonneg hW]
    _ = ∑' x : M.V, ENNReal.ofReal (euclideanWeight p x) *
        edgeMeasure (M.cutProb r) (PercLib.Percolation.Bond.conn 0 x) := by
      apply tsum_congr
      intro x
      have hw : 0 ≤ euclideanWeight p x := pow_nonneg (norm_nonneg (latticeEuclidean x)) p
      rw [ENNReal.ofReal_mul hw, ← M.cutTwoPointE_eq_ofReal r 0 x]
      unfold SourceModelData.cutTwoPointE
      rw [M.cutLaw_eq_edgeMeasure, hconn]
    _ = _ := by
      rw [← M.cutLaw_eq_edgeMeasure]
      exact (lintegral_spatialMomentENN_eq_tsum (M.cutProb r)
        (euclideanWeight p) (0 : M.V)).symm

end PercLib.CriticalLRP.I529Cases23

#print axioms PercLib.CriticalLRP.I529Cases23.ofReal_cutSpatialMoment
