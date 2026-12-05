/-
Actual arbitrary-source unit-ball bounds for the I.5.29 signed third factor.
Source: paper-tex.txt, Lemma I.5.29; the norm axioms and unit-volume convention
are those of Definition I.1.3. No Euclidean replacement of the source norm.
-/

module

public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I529.Leading.SourceBound.Defs

/-! # Signed source-ball envelope and odd-degree cancellation -/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Set
open scoped BigOperators Topology

namespace PercLib.CriticalLRP.I529

open PercLib.CriticalLRP
open PercLib.CriticalLRP.I528
open PercLib.CriticalLRP.Orchestration
open LongRangePercolation.LatticeBallRiemann
open LongRangePercolation.LatticeBallRiemann.SourceNormData

/-- On the source-norm unit ball, the Euclidean supremum norm is bounded using
only a proved lower norm-equivalence constant. The extra `1` also makes the
radius at least one, as required by `abs_realMonomialEval_le`. -/
theorem norm_le_one_add_inv_of_sourceNorm_le_one {d : ℕ}
    (N : LongRangePercolation.LatticeBallRiemann.SourceNormData d)
    {c : ℝ} (hc : 0 < c) (hlow : ∀ z, c * ‖z‖ ≤ N.rho z)
    {z : Fin d → ℝ} (hz : z ∈ normBall N 1) : ‖z‖ ≤ 1 + 1 / c := by
  have hrho : N.rho z ≤ 1 := mem_normBall_iff.mp hz
  have hle : ‖z‖ ≤ 1 / c := (le_div_iff₀ hc).2 (by nlinarith [hlow z])
  have hinv : 0 ≤ 1 / c := by positivity
  linarith

/-- **Explicit signed envelope on the actual source-norm unit ball.** The
constant is finite for every ordered list of arbitrary directions and every
lower source-norm equivalence constant. Unit volume turns the measure factor
into exactly one. -/
theorem abs_integral_realMonomialEval_normBall_one_le {d : ℕ}
    (N : LongRangePercolation.LatticeBallRiemann.SourceNormData d)
    {c : ℝ} (hc : 0 < c) (hlow : ∀ z, c * ‖z‖ ≤ N.rho z)
    (m : Multiset (Fin d → ℝ)) :
    |∫ z in normBall N 1, realMonomialEval m z| ≤
      (directionEnvelope m * (1 + 1 / c)) ^ m.card := by
  have hB : (1 : ℝ) ≤ 1 + 1 / c := by
    have : 0 ≤ 1 / c := by positivity
    linarith
  have hbd : ∀ z ∈ normBall N 1,
      ‖realMonomialEval m z‖ ≤
        (directionEnvelope m * (1 + 1 / c)) ^ m.card := by
    intro z hz
    rw [Real.norm_eq_abs]
    exact abs_realMonomialEval_le m (directionEnvelope m) (1 + 1 / c)
      (directionEnvelope_nonneg m) hB
      (fun u hu => dirWeight_le_directionEnvelope hu) z
      (norm_le_one_add_inv_of_sourceNorm_le_one N hc hlow hz)
  have hvol : volume (normBall N 1) = 1 := by
    simpa using N.volume_normBall (R := (1 : ℝ)) zero_le_one
  have hmain := norm_setIntegral_le_of_norm_le_const
    (μ := (volume : Measure (Fin d → ℝ))) (s := normBall N 1)
    (f := realMonomialEval m) (C := (directionEnvelope m * (1 + 1 / c)) ^ m.card)
    (by rw [hvol]; exact ENNReal.one_lt_top) hbd
  simpa only [Real.norm_eq_abs, Measure.real, hvol, ENNReal.toReal_one, mul_one] using hmain

/-- The bound for the complete third-factor product, with exponent exactly
`thirdDegree S`, not a fresh polynomial-degree hypothesis. -/
theorem abs_splittingUnitBallIntegral_le_sourceBound (M : SourceModelData)
    {n : ℕ} {I : Finset (Fin n)}
    (S : (i : I) → Fin 3 → Multiset (Fin M.d → ℝ))
    {c : ℝ} (hc : 0 < c)
    (hlow : ∀ z, c * ‖z‖ ≤ M.S.toLatticeBallRiemann.rho z) :
    |splittingUnitBallIntegral M I S| ≤ splittingSourceBound S c := by
  simpa only [splittingUnitBallIntegral, splittingSourceBound,
    ← realMonomialEval_bridgeMultiset, card_bridgeMultiset] using
    (abs_integral_realMonomialEval_normBall_one_le M.S.toLatticeBallRiemann
      hc hlow (bridgeMultiset S))

/-- **Odd total degree gives zero on every normalized source-norm ball.**
Reflection invariance is derived from `rho ((-1) • z) = rho z`; the source norm
need not be Euclidean. -/
theorem integral_realMonomialEval_normBall_one_eq_zero_of_odd {d : ℕ}
    (N : LongRangePercolation.LatticeBallRiemann.SourceNormData d)
    {c : ℝ} (hc : 0 < c) (hlow : ∀ z, c * ‖z‖ ≤ N.rho z)
    (m : Multiset (Fin d → ℝ)) (hm : Odd m.card) :
    (∫ z in normBall N 1, realMonomialEval m z) = 0 := by
  let B : Set (Fin d → ℝ) := normBall N 1
  have hB : (1 : ℝ) ≤ 1 + 1 / c := by
    have : 0 ≤ 1 / c := by positivity
    linarith
  have hbd : ∀ z ∈ B, ‖realMonomialEval m z‖ ≤
      (directionEnvelope m * (1 + 1 / c)) ^ m.card := by
    intro z hz
    rw [Real.norm_eq_abs]
    exact abs_realMonomialEval_le m (directionEnvelope m) (1 + 1 / c)
      (directionEnvelope_nonneg m) hB
      (fun u hu => dirWeight_le_directionEnvelope hu) z
      (norm_le_one_add_inv_of_sourceNorm_le_one N hc hlow hz)
  have hvol : volume B = 1 := by
    dsimp [B]
    simpa using N.volume_normBall (R := (1 : ℝ)) zero_le_one
  have hint : IntegrableOn (realMonomialEval m) B := by
    refine IntegrableOn.of_bound (f := realMonomialEval m) (s := B) ?_
      (continuous_realMonomialEval m).aestronglyMeasurable
      ((directionEnvelope m * (1 + 1 / c)) ^ m.card) ?_
    · rw [hvol]
      exact ENNReal.one_lt_top
    · filter_upwards [ae_restrict_mem (measurableSet_normBall N 1)] with z hz
      exact hbd z hz
  have hrho (z : Fin d → ℝ) : N.rho (-z) = N.rho z := by
    have h := N.smul (-1) z
    simpa using h
  have hpre : (fun z : Fin d → ℝ => -z) ⁻¹' B = B := by
    ext z
    simp only [mem_preimage, B, mem_normBall_iff]
    rw [hrho]
  have hμ : Measure.map (fun z : Fin d → ℝ => -z) (volume.restrict B) =
      volume.restrict B := by
    conv_rhs =>
      rw [← Measure.map_neg_eq_self (volume : Measure (Fin d → ℝ)),
        measurableEmbedding_neg.restrict_map]
    simp only [hpre]
  have hmap : (∫ z, realMonomialEval m z ∂(Measure.map
      (fun z : Fin d → ℝ => -z) (volume.restrict B))) =
      ∫ z, realMonomialEval m (-z) ∂(volume.restrict B) := by
    refine integral_map measurable_neg.aemeasurable ?_
    rw [hμ]
    exact hint.aestronglyMeasurable
  rw [hμ] at hmap
  have hodd : ∀ z, realMonomialEval m (-z) = -realMonomialEval m z := by
    intro z
    have h := realMonomialEval_smul m (-1) z
    simpa [hm.neg_one_pow] using h
  have hneg : (∫ z, realMonomialEval m (-z) ∂(volume.restrict B)) =
      -(∫ z, realMonomialEval m z ∂(volume.restrict B)) := by
    calc
      _ = ∫ z, -realMonomialEval m z ∂(volume.restrict B) :=
        integral_congr_ae (Filter.Eventually.of_forall hodd)
      _ = _ := integral_neg _
  have hself : (∫ z, realMonomialEval m z ∂(volume.restrict B)) =
      -(∫ z, realMonomialEval m z ∂(volume.restrict B)) := hmap.trans hneg
  dsimp [B] at hself ⊢
  linarith

/-- With an empty third factor at every index, the actual normalized unit-ball
integral is exactly one. In particular the degree-zero witness does not vanish
by symmetry. -/
theorem splittingUnitBallIntegral_eq_one_of_empty (M : SourceModelData)
    {n : ℕ} {I : Finset (Fin n)}
    (S : (i : I) → Fin 3 → Multiset (Fin M.d → ℝ))
    (hS : ∀ i : I, S i 2 = 0) : splittingUnitBallIntegral M I S = 1 := by
  have hvol : volume (M.S.toLatticeBallRiemann.normBall 1) = 1 := by
    simpa using M.S.toLatticeBallRiemann.volume_normBall (R := (1 : ℝ)) zero_le_one
  simp_rw [splittingUnitBallIntegral, hS, realMonomialEval_empty]
  simp [Measure.real, hvol]

/-- Zero source-ball integral for the actual third-factor product whenever its
total degree is odd. This is a source-symmetry theorem, not a hypothesis that
the leading coefficient vanishes. -/
theorem splittingUnitBallIntegral_eq_zero_of_odd (M : SourceModelData)
    {n : ℕ} {I : Finset (Fin n)}
    (S : (i : I) → Fin 3 → Multiset (Fin M.d → ℝ))
    {c : ℝ} (hc : 0 < c)
    (hlow : ∀ z, c * ‖z‖ ≤ M.S.toLatticeBallRiemann.rho z)
    (hodd : Odd (thirdDegree S)) : splittingUnitBallIntegral M I S = 0 := by
  have hm : Odd (bridgeMultiset S).card := by simpa only [card_bridgeMultiset] using hodd
  simpa only [splittingUnitBallIntegral, ← realMonomialEval_bridgeMultiset] using
    (integral_realMonomialEval_normBall_one_eq_zero_of_odd
      M.S.toLatticeBallRiemann hc hlow (bridgeMultiset S) hm)

end PercLib.CriticalLRP.I529

#print axioms PercLib.CriticalLRP.I529.abs_integral_realMonomialEval_normBall_one_le
#print axioms PercLib.CriticalLRP.I529.abs_splittingUnitBallIntegral_le_sourceBound
#print axioms PercLib.CriticalLRP.I529.integral_realMonomialEval_normBall_one_eq_zero_of_odd
#print axioms PercLib.CriticalLRP.I529.splittingUnitBallIntegral_eq_one_of_empty
#print axioms PercLib.CriticalLRP.I529.splittingUnitBallIntegral_eq_zero_of_odd
