/-
Integration source: `.ultramath/smx9xhkmx/m5/src/I529M5/Source.lean`.
Production base: 02feb43807cc159ad3ae2fb37bae8b8dfab7a480; Lean 4.35.0.
Remaining source/maths inputs stay explicit at their conditional scope.
-/

module

public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I529.Riemann.Riemann
public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I528.SourceAssembly.SharedError

/-! # Actual arbitrary-source third-factor Riemann interface for I.5.29 -/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

@[expose] public section

open MeasureTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology Pointwise Asymptotics

namespace PercLib.CriticalLRP.I529

open PercLib.CriticalLRP.I528
open PercLib.CriticalLRP.Orchestration
open LongRangePercolation.LatticeBallRiemann
open LongRangePercolation.LatticeBallRiemann.SourceNormData

/-- Direct power-error interface for the complete third-factor product. This
is the Riemann part of the per-splitting predecessor to SharedError; it does
not itself assert the restored/mixed-cluster estimate. -/
theorem latticeBall_bridgeProduct_sub_scaledIntegral_isBigO_atTop {d n : ℕ}
    (N : LongRangePercolation.LatticeBallRiemann.SourceNormData d) (hd : 0 < d)
    {I : Finset (Fin n)} (S : (i : I) → Fin 3 → Multiset (Fin d → ℝ)) :
    (fun R : ℝ =>
      (∑ x ∈ N.ballFinset hd R, ∏ i : I,
          multisetEval (fun (u : Fin d → ℝ) (z : Fin d → ℤ) => I59.latticeDot z u)
            (S i 2) x) -
        R ^ (d + thirdDegree S) *
          (∫ z in normBall N 1, ∏ i : I, realMonomialEval (S i 2) z))
      =O[atTop] (fun R : ℝ => R ^ (d + thirdDegree S - 1)) := by
  have h := latticeBall_realMonomialEval_sub_scaledIntegral_isBigO_atTop N hd
    (bridgeMultiset S)
  simpa only [card_bridgeMultiset, realMonomialEval_toReal, multisetEval_bridgeMultiset,
    realMonomialEval_bridgeMultiset] using h

/-- The complete third-factor product in one family splitting has the required
scaled lattice-ball limit. Its denominator uses `d + thirdDegree S`; hence the
accepted SharedError correction leaves exactly `r ^ thirdDegree S` after the
source rate is extracted. No sign, multiplicity, or odd-degree factor is lost. -/
theorem tendsto_latticeBall_bridgeProduct_div_pow {d n : ℕ}
    (N : LongRangePercolation.LatticeBallRiemann.SourceNormData d) (hd : 0 < d)
    {I : Finset (Fin n)}
    (S : (i : I) → Fin 3 → Multiset (Fin d → ℝ)) :
    Tendsto (fun R : ℝ =>
      (∑ x ∈ N.ballFinset hd R, ∏ i : I,
          multisetEval (fun (u : Fin d → ℝ) (z : Fin d → ℤ) => I59.latticeDot z u)
            (S i 2) x) / R ^ (d + thirdDegree S)) atTop
      (𝓝 (∫ z in normBall N 1, ∏ i : I, realMonomialEval (S i 2) z)) := by
  have h := tendsto_latticeBall_realMonomialEval_div_pow N hd (bridgeMultiset S)
  simpa only [card_bridgeMultiset, realMonomialEval_toReal, multisetEval_bridgeMultiset,
    realMonomialEval_bridgeMultiset] using h

/-- The same limit on an actual arbitrary normalized source model. The carrier
is `M.S.toLatticeBallRiemann`, so the source norm and unit-volume-ball convention
are not replaced by Euclidean or Gaussian special cases. -/
theorem tendsto_sourceBridgeBallProduct_div_pow (M : SourceModelData) {n : ℕ}
    {I : Finset (Fin n)} (S : (i : I) → Fin 3 → Multiset (Fin M.d → ℝ)) :
    Tendsto (fun R : ℝ =>
      (∑ x ∈ M.S.toLatticeBallRiemann.ballFinset (by have hd := M.hd; omega) R,
          ∏ i : I, multisetEval
            (fun (u : Fin M.d → ℝ) (z : Fin M.d → ℤ) => I59.latticeDot z u)
            (S i 2) x) / R ^ (M.d + thirdDegree S)) atTop
      (𝓝 (∫ z in M.S.toLatticeBallRiemann.normBall 1,
        ∏ i : I, realMonomialEval (S i 2) z)) := by
  have hd : 0 < M.d := by have hd1 := M.hd; omega
  exact tendsto_latticeBall_bridgeProduct_div_pow M.S.toLatticeBallRiemann hd S

end PercLib.CriticalLRP.I529

#print axioms PercLib.CriticalLRP.I529.latticeBall_bridgeProduct_sub_scaledIntegral_isBigO_atTop
#print axioms PercLib.CriticalLRP.I529.tendsto_latticeBall_bridgeProduct_div_pow
#print axioms PercLib.CriticalLRP.I529.tendsto_sourceBridgeBallProduct_div_pow
