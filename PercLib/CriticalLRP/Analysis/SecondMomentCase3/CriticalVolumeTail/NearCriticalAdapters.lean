/-
Copyright (c) 2026 PercLib contributors. Released under Apache 2.0.

# Source comparison to near-critical susceptibility adapter

Source: Hutchcroft, *Critical long-range percolation I*, arXiv:2508.18807v1,
proof of Proposition I.4.15, Case 3 (p. 47), and its citation of Hutchcroft,
*On the derivation of mean-field percolation critical exponents from the triangle condition*,
its results labelled `thm:DM_Chi` and `thm:main_chi`.

`LRP.ClusterTailNorm.theorem13_tail_comparison_at_source` proves the fixed-parameter
unnormalised two-intensity tail comparison.  This module derives its real susceptibility form
from the already-proved infinite-volume layer cake and Markov inequalities, then passes to the
uncut critical-volume tail.  The only remaining probabilistic input of the last theorem is the
near-critical mean-field susceptibility bound; no finite critical susceptibility is assumed.
-/
module

public import PercLib.CriticalLRP.Analysis.SecondMomentCase3.CriticalVolumeTail.ClusterTailNorm
public import PercLib.CriticalLRP.Analysis.SecondMomentCase3.CriticalVolumeTail.TwoIntensityWindow

/-!
# Source comparison to near-critical susceptibility adapters

This module turns the fixed-parameter source comparison into its finite-susceptibility form using
infinite-volume layer cake and Markov inequalities, and then into the cited critical-tail bound.
The near-critical mean-field susceptibility bound remains the central probabilistic input.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace PercLib.CriticalLRP.Orchestration.SourceModelData

variable (M : SourceModelData)

/-- The fixed-parameter comparison at the actual source model implies the source-faithful real
susceptibility comparison whenever the lower-intensity susceptibility is finite.  The coefficient
is the explicit unnormalised kernel row sum at the origin. -/
theorem twoIntensityTailComparisonFinite_at_source (M : SourceModelData) :
    M.TwoIntensityTailComparisonFinite (∑' x : M.V, M.kernel s(0, x)) := by
  intro β₁ β₂ n hβ₁ hβ hn hχ
  let A : ℝ := ∑' x : M.V, M.kernel s(0, x)
  have hβ₁R : (0 : ℝ) < (β₁ : ℝ) := by exact_mod_cast hβ₁
  have hβR : (β₁ : ℝ) ≤ (β₂ : ℝ) := by exact_mod_cast hβ
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hA : 0 ≤ A := tsum_nonneg fun x => M.kernel_nonneg s(0, x)
  have hmain : M.lawTail β₂ n ≤ 2 * M.lawTail β₁ n +
      4 * A / (β₁ : ℝ) * ((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 * clusterTailSum M β₁ n := by
    simpa only [A] using
      LRP.ClusterTailNorm.theorem13_tail_comparison_at_source M hβ₁R hβR hn
  have hlayer : clusterTailSum M β₁ n ≤ (M.lawSusceptibility β₁).toReal := by
    simpa only [clusterTailSum, M.lawTail_eq_toReal_lawTailAt] using
      M.sum_lawTail_le_toReal β₁ n hχ
  have hmarkov : M.lawTail β₁ n ≤ (M.lawSusceptibility β₁).toReal / (n : ℝ) := by
    apply (le_div_iff₀ hnR).2
    simpa only [mul_comm] using M.lawTail_mul_le_toReal β₁ n hχ
  have hc0 : 0 ≤ 4 * A / (β₁ : ℝ) * ((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 := by positivity
  have hstep : 4 * A / (β₁ : ℝ) * ((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 * clusterTailSum M β₁ n ≤
      4 * A / (β₁ : ℝ) * ((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 *
        (M.lawSusceptibility β₁).toReal :=
    mul_le_mul_of_nonneg_left hlayer hc0
  have hmarkov' : 2 * M.lawTail β₁ n ≤
      2 / (n : ℝ) * (M.lawSusceptibility β₁).toReal := by
    calc
      2 * M.lawTail β₁ n ≤ 2 * ((M.lawSusceptibility β₁).toReal / (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hmarkov (by norm_num)
      _ = 2 / (n : ℝ) * (M.lawSusceptibility β₁).toReal := by ring
  have hfinal : 2 / (n : ℝ) * (M.lawSusceptibility β₁).toReal =
      (2 / (n : ℝ) + 4 * A / (β₁ : ℝ) * ((β₂ : ℝ) - (β₁ : ℝ)) ^ 2) *
          (M.lawSusceptibility β₁).toReal -
        4 * A / (β₁ : ℝ) * ((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 *
          (M.lawSusceptibility β₁).toReal := by ring
  change M.lawTail β₂ n ≤
    (2 / (n : ℝ) + 4 * A / (β₁ : ℝ) * ((β₂ : ℝ) - (β₁ : ℝ)) ^ 2) *
      (M.lawSusceptibility β₁).toReal
  linarith

/-- The unrestricted real comparison follows only if the lower-intensity susceptibility is
finite at *every* positive intensity.  This stronger premise is kept separate: the critical-tail
argument below needs finiteness only below `β_c`. -/
theorem twoIntensityTailComparison_at_source_of_finite (M : SourceModelData)
    (hfin : ∀ β : ℝ≥0, 0 < β → M.lawSusceptibility β ≠ ⊤) :
    M.TwoIntensityTailComparison (∑' x : M.V, M.kernel s(0, x)) := by
  intro β₁ β₂ n hβ₁ hβ hn
  exact M.twoIntensityTailComparisonFinite_at_source β₁ β₂ n hβ₁ hβ hn (hfin β₁ hβ₁)

/-- A near-critical susceptibility upper bound itself proves finiteness at every lower intensity.
No sign condition on `K` and no critical first-moment hypothesis are needed for this separation. -/
theorem lawSusceptibility_ne_top_of_bound {K : ℝ} {β : ℝ≥0} (hβ : β < M.betaCrit)
    (hSus : M.SusceptibilityBound K) : M.lawSusceptibility β ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hSus β hβ)

/-- The cited critical volume tail from the finite-susceptibility comparison and the near-critical
mean-field susceptibility bound.  Unlike the unrestricted adapter, this assumes no comparison at
an infinite-susceptibility lower intensity: every application in the proof has `β₁ < β_c`, where
`hSus` supplies finiteness. -/
theorem exists_criticalVolumeTail_of_finiteTwoIntensityComparison {A K : ℝ} (hA : 0 ≤ A)
    (hK : 0 ≤ K) (hbc : 0 < (M.betaCrit : ℝ))
    (hDM : M.TwoIntensityTailComparisonFinite A) (hSus : M.SusceptibilityBound K) :
    ∃ C : ℝ, 0 ≤ C ∧ M.CriticalVolumeTail C := by
  set bc : ℝ := (M.betaCrit : ℝ) with hbcdef
  set C : ℝ := max 1 (max (2 / bc) (2 * K + 8 * A * K / bc)) with hCdef
  have hbcpos : 0 < bc := hbc
  have hC1 : (1 : ℝ) ≤ C := le_max_left _ _
  have hC2 : 2 / bc ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  have hC3 : 2 * K + 8 * A * K / bc ≤ C :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have hC0 : 0 ≤ C := le_trans zero_le_one hC1
  refine ⟨C, hC0, M.criticalVolumeTail_of_pointwise (C := C) ?_⟩
  intro n hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  set b : ℝ := Real.sqrt (n : ℝ) with hbdef
  have hbpos : 0 < b := Real.sqrt_pos.2 hnpos
  have hbsq : b * b = (n : ℝ) := by
    rw [hbdef, Real.mul_self_sqrt hnpos.le]
  rcases le_or_gt (2 : ℝ) (bc * b) with hbig | hsmall
  · have hle : 1 / b ≤ bc / 2 := by
      rw [div_le_div_iff₀ hbpos two_pos]
      linarith
    have hnonneg : (0 : ℝ) ≤ bc - 1 / b := by
      have : (0 : ℝ) < bc / 2 := by positivity
      linarith
    have hpos : 0 < bc - 1 / b := by
      have : (0 : ℝ) < bc / 2 := by positivity
      linarith
    set β₁ : ℝ≥0 := ⟨bc - 1 / b, hnonneg⟩ with hβ1def
    have hβ1coe : (β₁ : ℝ) = bc - 1 / b := rfl
    have hβ1posR : (0 : ℝ) < (β₁ : ℝ) := by rw [hβ1coe]; exact hpos
    have hβ1pos : 0 < β₁ := NNReal.coe_pos.1 hβ1posR
    have hβ1lt : β₁ < M.betaCrit := by
      refine NNReal.coe_lt_coe.1 ?_
      rw [hβ1coe, hbcdef]
      linarith [one_div_pos.2 hbpos]
    have hβdiff : (M.betaCrit : ℝ) - (β₁ : ℝ) = 1 / b := by
      rw [hβ1coe, hbcdef]
      ring
    have hχ : M.lawSusceptibility β₁ ≠ ⊤ :=
      M.lawSusceptibility_ne_top_of_bound hβ1lt hSus
    have hDMapp := hDM β₁ M.betaCrit n hβ1pos (le_of_lt hβ1lt) hn hχ
    have htoReal : (M.lawSusceptibility β₁).toReal ≤ K * b := by
      have h1 : (M.lawSusceptibility β₁).toReal
          ≤ (ENNReal.ofReal (K / ((M.betaCrit : ℝ) - (β₁ : ℝ)))).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top (hSus β₁ hβ1lt)
      have h2 : (ENNReal.ofReal (K / ((M.betaCrit : ℝ) - (β₁ : ℝ)))).toReal
          = K / ((M.betaCrit : ℝ) - (β₁ : ℝ)) :=
        ENNReal.toReal_ofReal (by rw [hβdiff]; positivity)
      have h3 : K / ((M.betaCrit : ℝ) - (β₁ : ℝ)) = K * b := by
        rw [hβdiff]
        field_simp
      rw [h2, h3] at h1
      exact h1
    have hnonneg' : 0 ≤ 2 / (n : ℝ) + 4 * A / (β₁ : ℝ) *
        ((M.betaCrit : ℝ) - (β₁ : ℝ)) ^ 2 := by
      have h4 : (0 : ℝ) ≤ 4 * A / (β₁ : ℝ) := div_nonneg (by positivity) hβ1posR.le
      have hsq : (0 : ℝ) ≤ ((M.betaCrit : ℝ) - (β₁ : ℝ)) ^ 2 := sq_nonneg _
      positivity
    have hbound := twoIntensity_arith (n := n) (bc := bc) (β₁ := (β₁ : ℝ)) (K := K) (A := A)
      (b := b) hbcpos hβ1posR hbpos hbsq (by rw [hβ1coe, hbcdef]; linarith) hK hA
      (by rw [hβ1coe]; ring)
    calc M.tailProb n
        ≤ (2 / (n : ℝ) + 4 * A / (β₁ : ℝ) * ((M.betaCrit : ℝ) - (β₁ : ℝ)) ^ 2) *
            (M.lawSusceptibility β₁).toReal := hDMapp
      _ ≤ (2 / (n : ℝ) + 4 * A / (β₁ : ℝ) * ((M.betaCrit : ℝ) - (β₁ : ℝ)) ^ 2) *
            (K * b) := mul_le_mul_of_nonneg_left htoReal hnonneg'
      _ ≤ (2 * K + 8 * A * K / bc) / b := hbound
      _ ≤ C / b := div_le_div_of_nonneg_right hC3 hbpos.le
      _ = C / Real.sqrt n := by rw [hbdef]
  · have hble : b ≤ 2 / bc := by
      rw [le_div_iff₀ hbcpos]
      linarith
    have hCle : b ≤ C := le_trans hble hC2
    have h1 : 1 ≤ C / b := by
      rw [le_div_iff₀ hbpos]
      simpa using hCle
    calc M.tailProb n ≤ 1 := M.tailProb_le_one n
      _ ≤ C / b := h1
      _ = C / Real.sqrt n := by rw [hbdef]

/-- At the actual source model, the uncut critical-volume tail now follows from the single
remaining near-critical mean-field susceptibility input.  Its comparison constant is the exact
origin row sum, and no separate lower-intensity finiteness assumption remains. -/
theorem exists_criticalVolumeTail_at_source {K : ℝ} (hK : 0 ≤ K)
    (hbc : 0 < (M.betaCrit : ℝ)) (hSus : M.SusceptibilityBound K) :
    ∃ C : ℝ, 0 ≤ C ∧ M.CriticalVolumeTail C := by
  have hA : 0 ≤ (∑' x : M.V, M.kernel s(0, x)) :=
    tsum_nonneg fun x => M.kernel_nonneg s(0, x)
  exact M.exists_criticalVolumeTail_of_finiteTwoIntensityComparison hA hK hbc
    M.twoIntensityTailComparisonFinite_at_source hSus

/-- The Case-3 lower second-moment comparison used in Proposition I.4.15, now from the
near-critical susceptibility bound alone on the probabilistic side.  Finiteness of the cutoff
second moments remains the separate analytic hypothesis `h2`, exactly as in `case3_hgm_of_tail`. -/
theorem exists_case3_hgm_at_source {K : ℝ} (hK : 0 ≤ K)
    (hbc : 0 < (M.betaCrit : ℝ)) (hSus : M.SusceptibilityBound K)
    (h2 : ∀ r : ℝ, 1 ≤ r → M.cutMoment 2 r ≠ ⊤) :
    ∃ c3 : ℝ, 0 < c3 ∧ ∀ᶠ r in atTop,
      c3 * I420Case3.momOf (fun r => M.cutProb r) (0 : M.V) 1 r ^ 3
        ≤ I420Case3.momOf (fun r => M.cutProb r) (0 : M.V) 2 r := by
  obtain ⟨C, hC, hTail⟩ := M.exists_criticalVolumeTail_at_source hK hbc hSus
  exact I420Case3.case3_hgm_of_tail M hC hTail h2

end PercLib.CriticalLRP.Orchestration.SourceModelData

namespace PercLib.CriticalLRP.Orchestration

set_option linter.hashCommand false in
#print axioms SourceModelData.twoIntensityTailComparisonFinite_at_source
set_option linter.hashCommand false in
#print axioms SourceModelData.twoIntensityTailComparison_at_source_of_finite
set_option linter.hashCommand false in
#print axioms SourceModelData.lawSusceptibility_ne_top_of_bound
set_option linter.hashCommand false in
#print axioms SourceModelData.exists_criticalVolumeTail_of_finiteTwoIntensityComparison
set_option linter.hashCommand false in
#print axioms SourceModelData.exists_criticalVolumeTail_at_source
set_option linter.hashCommand false in
#print axioms SourceModelData.exists_case3_hgm_at_source

end PercLib.CriticalLRP.Orchestration
