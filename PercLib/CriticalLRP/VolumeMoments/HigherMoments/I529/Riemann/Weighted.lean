/-
Reviewed completed partial package from smx9ymoo4; named inputs remain explicit.
No FULL-row promotion is claimed by this migration comment.
-/

/-
Source anchor: Hutchcroft, Critical long-range percolation I, Lemma I.5.29 (p. 85).
Integrated production base: 02feb43807cc159ad3ae2fb37bae8b8dfab7a480.
This private packet proves only translated/weighted Riemann predecessors.
-/
module

public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I529.Riemann.Source

/-! # Translated and signed weighted source-ball Riemann errors -/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Set Filter
open scoped BigOperators Topology

namespace PercLib.CriticalLRP.I529

open PercLib.CriticalLRP.I528
open LongRangePercolation.LatticeBallRiemann
open LongRangePercolation.LatticeBallRiemann.SourceNormData

/-- Translation of the lattice attachment centre does not change a source-ball
third-factor sum.  The sum on the left is over the literal translated ball and
uses the displacement from its centre. -/
private theorem weighted_sum_translatedBall_aux {d : ℕ}
    (N : SourceNormData d) (hd : 0 < d) (m : Multiset (Fin d → ℝ))
    (x : Fin d → ℤ) (R : ℝ) :
    (∑ y ∈ (N.ballFinset hd R).image (fun z => x + z),
        realMonomialEval m (toReal (y - x))) =
      ∑ z ∈ N.ballFinset hd R, realMonomialEval m (toReal z) := by
  classical
  rw [Finset.sum_image (fun _a _ha _b _hb h => add_left_cancel h)]
  apply Finset.sum_congr rfl
  intro z _hz
  congr 2
  funext i
  simp

end PercLib.CriticalLRP.I529

namespace PercLib.CriticalLRP.I529

open PercLib.CriticalLRP.I528
open LongRangePercolation.LatticeBallRiemann
open LongRangePercolation.LatticeBallRiemann.SourceNormData

universe u

/-- **Uniform translated weighted Riemann error.**  A single `K,T` from the
unit-cell estimate controls every choice of centres and every summable signed
weight family.  The same statement can therefore be instantiated with weights
depending on the external cutoff radius; no uniform-weight or positivity
assumption is hidden in the theorem. -/
theorem exists_translatedBall_weighted_realMonomialEval_error_bound {d : ℕ}
    (N : SourceNormData d) (hd : 0 < d) (m : Multiset (Fin d → ℝ)) :
    ∃ K T : ℝ, 0 ≤ K ∧ 1 ≤ T ∧
      ∀ {ι : Type u} (w : ι → ℝ) (x : ι → Fin d → ℤ), Summable w →
        ∀ R : ℝ, T ≤ R →
          |(∑' a, w a *
              (∑ y ∈ (N.ballFinset hd R).image (fun z => x a + z),
                realMonomialEval m (toReal (y - x a)))) -
            (∑' a, w a) * (R ^ (d + m.card) *
              (∫ z in normBall N 1, realMonomialEval m z))| ≤
            (K * R ^ (d + m.card - 1)) * (∑' a, |w a|) := by
  classical
  obtain ⟨K, T, hK, hbound⟩ :=
    latticeBall_realMonomialEval_sub_scaledIntegral_isBigO N hd m
  refine ⟨K, max T 1, hK, le_max_right _ _, ?_⟩
  intro ι w x hw R hR
  have hboundR := hbound R ((le_max_left T 1).trans hR)
  let D : ℝ := ∑ z ∈ N.ballFinset hd R, realMonomialEval m (toReal z)
  let J : ℝ := ∫ z in normBall N 1, realMonomialEval m z
  let L : ℝ := R ^ (d + m.card) * J
  let C : ℝ := K * R ^ (d + m.card - 1)
  have htrans (a : ι) :
      (∑ y ∈ (N.ballFinset hd R).image (fun z => x a + z),
        realMonomialEval m (toReal (y - x a))) = D :=
    weighted_sum_translatedBall_aux N hd m (x a) R
  simp_rw [htrans]
  change |(∑' a, w a * D) - (∑' a, w a) * L| ≤ C * (∑' a, |w a|)
  have hwD : Summable (fun a => w a * D) := hw.mul_right D
  have hwL : Summable (fun a => w a * L) := hw.mul_right L
  have herr : Summable (fun a => w a * (D - L)) := by
    simpa only [mul_sub] using hwD.sub hwL
  have htsum : (∑' a, w a * D) - (∑' a, w a) * L =
      ∑' a, w a * (D - L) := by
    have hsum := (hwD.hasSum.sub hwL.hasSum).tsum_eq
    rw [hw.tsum_mul_right D, hw.tsum_mul_right L] at hsum
    calc
      (∑' a, w a * D) - (∑' a, w a) * L =
          (∑' a, w a) * D - (∑' a, w a) * L := by rw [hw.tsum_mul_right D]
      _ = ∑' a, (w a * D - w a * L) := hsum.symm
      _ = ∑' a, w a * (D - L) := by apply tsum_congr; intro a; rw [mul_sub]
  rw [htsum]
  have hE : |D - L| ≤ C := by
    exact hboundR
  have hpoint (a : ι) : ‖w a * (D - L)‖ ≤ C * ‖w a‖ := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    calc
      |w a| * |D - L| ≤ |w a| * C := mul_le_mul_of_nonneg_left hE (abs_nonneg _)
      _ = C * |w a| := by ring
  calc
    |∑' a, w a * (D - L)| = ‖∑' a, w a * (D - L)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' a, ‖w a * (D - L)‖ := norm_tsum_le_tsum_norm herr.norm
    _ ≤ ∑' a, C * ‖w a‖ :=
      herr.norm.tsum_le_tsum hpoint (hw.norm.mul_left C)
    _ = C * ∑' a, ‖w a‖ := tsum_mul_left
    _ = C * ∑' a, |w a| := by simp only [Real.norm_eq_abs]

end PercLib.CriticalLRP.I529

#print axioms PercLib.CriticalLRP.I529.exists_translatedBall_weighted_realMonomialEval_error_bound

namespace PercLib.CriticalLRP.I529

open PercLib.CriticalLRP.I528
open LongRangePercolation.LatticeBallRiemann
open LongRangePercolation.LatticeBallRiemann.SourceNormData

universe u

/-- The complete-splitting form of the translated weighted estimate.  Every
third factor is retained, and the error exponent is exactly
`d + thirdDegree S - 1`. -/
theorem exists_translatedBall_weighted_bridgeProduct_error_bound {d n : ℕ}
    (N : SourceNormData d) (hd : 0 < d) {I : Finset (Fin n)}
    (S : (i : I) → Fin 3 → Multiset (Fin d → ℝ)) :
    ∃ K T : ℝ, 0 ≤ K ∧ 1 ≤ T ∧
      ∀ {ι : Type u} (w : ι → ℝ) (x : ι → Fin d → ℤ), Summable w →
        ∀ R : ℝ, T ≤ R →
          |(∑' a, w a *
              (∑ y ∈ (N.ballFinset hd R).image (fun z => x a + z),
                ∏ i : I, multisetEval
                  (fun (u : Fin d → ℝ) (z : Fin d → ℤ) => I59.latticeDot z u)
                  (S i 2) (y - x a))) -
            (∑' a, w a) * (R ^ (d + thirdDegree S) *
              (∫ z in normBall N 1, ∏ i : I, realMonomialEval (S i 2) z))| ≤
            (K * R ^ (d + thirdDegree S - 1)) * (∑' a, |w a|) := by
  simpa only [card_bridgeMultiset, realMonomialEval_toReal, multisetEval_bridgeMultiset,
    realMonomialEval_bridgeMultiset] using
    (exists_translatedBall_weighted_realMonomialEval_error_bound N hd (bridgeMultiset S))

end PercLib.CriticalLRP.I529

#print axioms PercLib.CriticalLRP.I529.exists_translatedBall_weighted_bridgeProduct_error_bound

namespace PercLib.CriticalLRP.I529

open PercLib.CriticalLRP.I528
open LongRangePercolation.LatticeBallRiemann
open LongRangePercolation.LatticeBallRiemann.SourceNormData

universe u

/-- The translated signed weighted third-factor sum has the same normalized
limit as one centred source-ball sum, multiplied by the total signed weight.
This is an exact translation/`tsum` argument, not an interchange assumption. -/
theorem tendsto_tsum_weighted_translatedBall_realMonomialEval_div_pow {d : ℕ}
    (N : SourceNormData d) (hd : 0 < d) (m : Multiset (Fin d → ℝ))
    {ι : Type u} (w : ι → ℝ) (x : ι → Fin d → ℤ) (hw : Summable w) :
    Tendsto (fun R : ℝ =>
      (∑' a, w a *
        (∑ y ∈ (N.ballFinset hd R).image (fun z => x a + z),
          realMonomialEval m (toReal (y - x a)))) / R ^ (d + m.card)) atTop
      (𝓝 ((∑' a, w a) * (∫ z in normBall N 1, realMonomialEval m z))) := by
  classical
  have hlim := (tendsto_latticeBall_realMonomialEval_div_pow N hd m).const_mul
    (∑' a, w a)
  apply hlim.congr'
  filter_upwards with R
  simp_rw [weighted_sum_translatedBall_aux N hd m (x _) R]
  rw [hw.tsum_mul_right, mul_div_assoc]

/-- Family-product normalized limit for arbitrary signed summable attachment
weights and arbitrary translated attachment centres. -/
theorem tendsto_tsum_weighted_translatedBall_bridgeProduct_div_pow {d n : ℕ}
    (N : SourceNormData d) (hd : 0 < d) {I : Finset (Fin n)}
    (S : (i : I) → Fin 3 → Multiset (Fin d → ℝ))
    {ι : Type u} (w : ι → ℝ) (x : ι → Fin d → ℤ) (hw : Summable w) :
    Tendsto (fun R : ℝ =>
      (∑' a, w a *
        (∑ y ∈ (N.ballFinset hd R).image (fun z => x a + z),
          ∏ i : I, multisetEval
            (fun (u : Fin d → ℝ) (z : Fin d → ℤ) => I59.latticeDot z u)
            (S i 2) (y - x a))) / R ^ (d + thirdDegree S)) atTop
      (𝓝 ((∑' a, w a) *
        (∫ z in normBall N 1, ∏ i : I, realMonomialEval (S i 2) z))) := by
  simpa only [card_bridgeMultiset, realMonomialEval_toReal, multisetEval_bridgeMultiset,
    realMonomialEval_bridgeMultiset] using
    (tendsto_tsum_weighted_translatedBall_realMonomialEval_div_pow
      N hd (bridgeMultiset S) w x hw)

end PercLib.CriticalLRP.I529

#print axioms PercLib.CriticalLRP.I529.tendsto_tsum_weighted_translatedBall_realMonomialEval_div_pow
#print axioms PercLib.CriticalLRP.I529.tendsto_tsum_weighted_translatedBall_bridgeProduct_div_pow
