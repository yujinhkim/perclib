/-
Integrated from `.ultramath/smx9u3mr3/m4/src/I528M4/Rate.lean`.
Production base: 02feb43807cc159ad3ae2fb37bae8b8dfab7a480; Lean 4.35.0.
Imported from the reviewed smx9u3mr3 packet; remaining source inputs stay explicit.
-/

module

public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I528.SourceAssembly.Pivot
public import PercLib.CriticalLRP.Analysis.Cutoff.ExcludedFlux

/-! # The literal `β_c |J'|` coefficient for ordered restored fluxes -/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace PercLib.CriticalLRP.I528

open PercLib.CriticalLRP
open PercLib.CriticalLRP.Orchestration
open PercLib.CriticalLRP.I527

attribute [local instance] Classical.propDecidable

variable {V : Type*} [Countable V] {n : ℕ}

/-- On a closed non-loop edge, the increment is the sum of the two oriented
restored contributions at that same closed configuration. -/
theorem clusterWeightTrunc_union_pair_sub_eq_oriented_of_closed
    {d : ℕ} [AddCommGroup V]
    (ell : (Fin d → ℝ) → V → ℝ)
    (hadd : ∀ u a b, ell u (a + b) = ell u a + ell u b)
    (P : Fin n → SourceMonomial d) (o : V) (A : Finset V) (x y : V)
    {ω : Config V} (hxy : x ≠ y) (he : s(x, y) ∉ ω) :
    clusterWeightTrunc (fun i => orderedEval ell (P i)) o A (ω ∪ {s(x, y)}) -
        clusterWeightTrunc (fun i => orderedEval ell (P i)) o A ω =
      orientedRestoredIncrement ell P o A x y ω +
        orientedRestoredIncrement ell P o A y x ω := by
  have h := flipDiff_clusterWeightTrunc_eq_orientedRestoredIncrement
    ell hadd P o A x y (ω := ω) hxy
  unfold flipDiff at h
  simp only [forceOn_singleton_self_eq_union he,
    forceOn_singleton_empty_eq_of_notMem he] at h
  exact h

namespace SourceModelData

variable (M : SourceModelData)

/-- **The literal per-edge rate conversion for every ordered signed cluster
weight.**  The exponential in `M.cutEdgeDeriv` is absorbed into the
closed-coordinate event; what remains is exactly the bare source coefficient
`β_c * (-deriv M.K r)`, with no damping factor attached to the random restored
increment. -/
theorem cutEdgeDeriv_mul_pivotalFlux_clusterWeightTrunc
    (q : Fin n → M.V → ℝ) (A : Finset M.V) {r : ℝ} {x y : M.V}
    (hxy : x ≠ y) (hdist : M.S.dist x y ≤ r) :
    M.cutEdgeDeriv r s(x, y) *
        pivotalFlux (M.cutLaw r) (clusterWeightTrunc q (0 : M.V) A) s(x, y) =
      (M.betaCrit : ℝ) * (-(deriv M.K r)) *
        ∫ ω, (if s(x, y) ∈ ω then 0 else
          (clusterWeightTrunc q (0 : M.V) A (ω ∪ {s(x, y)}) -
            clusterWeightTrunc q (0 : M.V) A ω)) ∂(M.cutLaw r) := by
  have hG : Measurable (clusterWeightTrunc q (0 : M.V) A) :=
    measurable_clusterWeightTrunc q (0 : M.V) A
  have hC : ∀ ω : Config M.V, |clusterWeightTrunc q (0 : M.V) A ω| ≤
      clusterWeightBound q A := abs_clusterWeightTrunc_le q (0 : M.V) A
  have hcoef : M.cutEdgeDeriv r s(x, y) =
      (M.betaCrit : ℝ) * (-(deriv M.K r)) *
        (1 - ((M.cutProb r s(x, y) : unitInterval) : ℝ)) := by
    rw [M.cutEdgeDeriv_mk, ite_eq_right hxy, ite_eq_left hdist,
      ← M.one_sub_cutProb_eq_exp r hxy hdist]
  have hflip := one_sub_mul_pivotalFlux_eq (M.cutProb r) s(x, y) hG
    (C := clusterWeightBound q A) hC
  have hlaw : M.cutLaw r = PercLib.Percolation.Bond.law (M.cutProb r) :=
    M.cutLaw_eq_edgeMeasure r
  rw [hlaw, hcoef]
  calc (M.betaCrit : ℝ) * (-(deriv M.K r)) *
        (1 - ((M.cutProb r s(x, y) : unitInterval) : ℝ)) *
        pivotalFlux (PercLib.Percolation.Bond.law (M.cutProb r))
          (clusterWeightTrunc q (0 : M.V) A) s(x, y) =
      (M.betaCrit : ℝ) * (-(deriv M.K r)) *
        ((1 - ((M.cutProb r s(x, y) : unitInterval) : ℝ)) *
          pivotalFlux (PercLib.Percolation.Bond.law (M.cutProb r))
            (clusterWeightTrunc q (0 : M.V) A) s(x, y)) := by ring
    _ = _ := by rw [hflip]

/-- **Per-edge standardized restored flux with all splitting multiplicities.**
The closed-event increment is evaluated as two oriented restored sums.  Thus
orientation, the true exclusion indicators and `β_c |J'|` are present in one
identity, while the infinite edge sum and its derivative exchange remain
separate obligations. -/
theorem cutEdgeDeriv_mul_pivotalFlux_clusterWeightTrunc_oriented
    {d : ℕ} (ell : (Fin d → ℝ) → M.V → ℝ)
    (hadd : ∀ u a b, ell u (a + b) = ell u a + ell u b)
    (P : Fin n → SourceMonomial d) (A : Finset M.V) {r : ℝ} {x y : M.V}
    (hxy : x ≠ y) (hdist : M.S.dist x y ≤ r) :
    M.cutEdgeDeriv r s(x, y) *
        pivotalFlux (M.cutLaw r)
          (clusterWeightTrunc (fun i => orderedEval ell (P i)) (0 : M.V) A) s(x, y) =
      (M.betaCrit : ℝ) * (-(deriv M.K r)) *
        ∫ ω, (if s(x, y) ∈ ω then 0 else
          (orientedRestoredIncrement ell P (0 : M.V) A x y ω +
            orientedRestoredIncrement ell P (0 : M.V) A y x ω)) ∂(M.cutLaw r) := by
  rw [cutEdgeDeriv_mul_pivotalFlux_clusterWeightTrunc M _ A hxy hdist]
  congr 2
  funext ω
  by_cases he : s(x, y) ∈ ω
  · simp [he]
  · simp only [he, ite_false]
    exact clusterWeightTrunc_union_pair_sub_eq_oriented_of_closed
      ell hadd P (0 : M.V) A x y hxy he

end SourceModelData

end PercLib.CriticalLRP.I528

#print axioms PercLib.CriticalLRP.I528.clusterWeightTrunc_union_pair_sub_eq_oriented_of_closed
#print axioms PercLib.CriticalLRP.I528.SourceModelData.cutEdgeDeriv_mul_pivotalFlux_clusterWeightTrunc
#print axioms PercLib.CriticalLRP.I528.SourceModelData.cutEdgeDeriv_mul_pivotalFlux_clusterWeightTrunc_oriented
