module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I58GlobalAC.Basic
public import PercLib.CriticalLRP.Analysis.GyrationMoments.I58SourceFidelity.Basic
public import PercLib.CriticalLRP.Analysis.Cutoff.OffCorner.I41Counterexample

/-!
# Final source-normalized capstone for the corrected I.5.8 statement

This file adds no model or analytic hypotheses.  It takes the maximum of the
GlobalAC threshold and the independent eventual-negativity threshold for `J'`,
then performs scalar cancellation at the almost-everywhere differentiability
points supplied by GlobalAC.  The every-radius raw-bracket `IsBigO` remains a
separate theorem; it is not confused with pointwise differentiation at corners.
-/

set_option autoImplicit false
set_option linter.style.longLine false

open MeasureTheory Measure Finset Filter Topology Set
open scoped ENNReal NNReal Topology BigOperators

@[expose] public section

namespace PercLib.CriticalLRP.I58FinalReview

open PercLib.CriticalLRP Orchestration I58FluxTransport I58Canonical
open I58Covariance I58Aggregation I58Factoring

namespace Orchestration.SourceModelData

variable (M : SourceModelData)

/-- Corrected global normalized I.5.8: compact AC, canonical interval FTC, and
almost-everywhere normalized derivative/bracket bounds on every compact window
of one constructive positive tail.  The right bound `c` is arbitrary, and there
is no off-corner premise.  Eventual strict negativity of `J'` makes the literal
source denominator positive on this same tail. -/
theorem exists_ac_and_ae_normalized_secondDisplacementMoment_i58_of_subcritical_first
    (hβ : 0 < M.betaCrit)
    (hsub : ∀ β : ℝ≥0, β < M.betaCrit →
      (∫⁻ ω, clusterVol ω (0 : M.V) ∂(M.law β)) ≠ ⊤) :
    ∃ R : ℝ, 1 ≤ R ∧ (∀ r : ℝ, R ≤ r → deriv M.K r < 0) ∧
      ∀ {I : Set ℝ} {a b c : ℝ}, (∀ r ∈ I, R ≤ r) →
      (∀ r ∈ I, r ≤ c) → Set.uIcc a b ⊆ I →
      ∀ (A : ℕ → Finset M.V), Monotone A → (∀ x : M.V, ∃ n, x ∈ A n) →
      ∀ (S : ℕ → Finset (Sym2 M.V)), Monotone S → (∀ e : Sym2 M.V, ∃ n, e ∈ S n) →
      ∀ (u : Fin M.d → ℝ), a ≤ b → b < c →
      AbsolutelyContinuousOnInterval (fun r => (M2.displacementMoment M 1 r u).toReal) a b ∧
      IntervalIntegrable (fun r => (spatialFluxLimitENN A
        (fun z : M.V => M2.dot (toVec z) u ^ 2) 0 M.cutProb M.cutEdgeDeriv r).toReal)
        volume a b ∧
      ((∫ r in a..b, (spatialFluxLimitENN A (fun z : M.V => M2.dot (toVec z) u ^ 2)
          0 M.cutProb M.cutEdgeDeriv r).toReal)
        = (M2.displacementMoment M 1 b u).toReal
          - (M2.displacementMoment M 1 a u).toReal) ∧
      ∃ C : ℝ, 0 ≤ C ∧ (∀ v : Fin M.d → ℝ, M2.dot v u ^ 2 ≤ C * M.S.ρ v ^ 2) ∧
      ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Set.Ioo a b →
        0 < (M.betaCrit : ℝ) * |deriv M.K x| ∧
        HasDerivAt (fun r => (M2.displacementMoment M 1 r u).toReal)
          ((M.betaCrit : ℝ) * |deriv M.K x| *
            ((∑ y ∈ (M.finite_ball x).toFinset,
              ∫ ω, sixTermA (fun _ => 1) u y ω ∂(M.cutLaw x)) +
            2 * (∑ y ∈ (M.finite_ball x).toFinset,
              ∫ ω, sixTermC (fun _ => 1) u y ω ∂(M.cutLaw x)) -
            2 * (∑ y ∈ (M.finite_ball x).toFinset,
              I58Covariance.SourceModelData.crossT3 M x u y) -
            4 * (∑ y ∈ (M.finite_ball x).toFinset,
              I58Covariance.SourceModelData.crossT4 M x u y))) x ∧
        deriv (fun r => (M2.displacementMoment M 1 r u).toReal) x /
          ((M.betaCrit : ℝ) * |deriv M.K x|) =
            ((∑ y ∈ (M.finite_ball x).toFinset,
              ∫ ω, sixTermA (fun _ => 1) u y ω ∂(M.cutLaw x)) +
            2 * (∑ y ∈ (M.finite_ball x).toFinset,
              ∫ ω, sixTermC (fun _ => 1) u y ω ∂(M.cutLaw x)) -
            2 * (∑ y ∈ (M.finite_ball x).toFinset,
              I58Covariance.SourceModelData.crossT3 M x u y) -
            4 * (∑ y ∈ (M.finite_ball x).toFinset,
              I58Covariance.SourceModelData.crossT4 M x u y)) ∧
        (|deriv (fun r => (M2.displacementMoment M 1 r u).toReal) x /
          ((M.betaCrit : ℝ) * |deriv M.K x|) -
          (2 * ((M.ball x).ncard : ℝ) * (M.cutMoment 1 x).toReal *
              (M2.displacementMoment M 1 x u).toReal +
            (M.cutMoment 1 x).toReal ^ 2 *
              ∑ y ∈ (M.finite_ball x).toFinset, dotR u y ^ 2)| ≤
          3 * (∫⁻ ω, clusterVol ω 0 ^ 2 *
            I58Covariance.spatialMomentInENN (fun y => dotR u y ^ 2) 0 (M.ball x) ω
            ∂(M.cutLaw x)).toReal +
          6 * (∫⁻ ω, clusterVol ω 0 * clusterVolIn ω 0 (M.ball x) *
            spatialMomentENN (fun y => dotR u y ^ 2) 0 ω ∂(M.cutLaw x)).toReal) ∧
        |deriv (fun r => (M2.displacementMoment M 1 r u).toReal) x /
          ((M.betaCrit : ℝ) * |deriv M.K x|) -
          (2 * ((M.ball x).ncard : ℝ) * (M.cutMoment 1 x).toReal *
              (M2.displacementMoment M 1 x u).toReal +
            (M.cutMoment 1 x).toReal ^ 2 *
              ∑ y ∈ (M.finite_ball x).toFinset, dotR u y ^ 2)| ≤
          3 * (C * x ^ 2) * (∫⁻ ω, clusterVol ω 0 ^ 2 * clusterVolIn ω 0 (M.ball x)
            ∂(M.cutLaw x)).toReal +
          6 * (∫⁻ ω, clusterVol ω 0 * clusterVolIn ω 0 (M.ball x) *
            spatialMomentENN (fun y => dotR u y ^ 2) 0 ω ∂(M.cutLaw x)).toReal := by
  obtain ⟨R₀, hR₀1, hR₀⟩ :=
    I58GlobalAC.Orchestration.SourceModelData.exists_ac_and_ae_hasDerivAt_secondDisplacementMoment_i58_of_subcritical_first
      M hβ hsub
  obtain ⟨N, hN1, hN⟩ := I58NormalizationAudit.exists_one_le_forall_deriv_K_neg M
  refine ⟨max R₀ N, le_trans hR₀1 (le_max_left _ _), ?_, ?_⟩
  · intro r hr
    exact hN r (le_trans (le_max_right _ _) hr)
  · intro I a b c hRI hIc hsubI A hAmono hA S hSmono hS u hab hbc
    have hRI₀ : ∀ r ∈ I, R₀ ≤ r :=
      fun r hr => le_trans (le_max_left _ _) (hRI r hr)
    rcases hR₀ hRI₀ hIc hsubI A hAmono hA S hSmono hS u hab hbc with
      ⟨hAC, hInt, hIntegrated, C, hC, hCle, hDer⟩
    refine ⟨hAC, hInt, hIntegrated, C, hC, hCle, ?_⟩
    filter_upwards [hDer] with x hx
    intro hxab
    have hxI : x ∈ I := hsubI (Set.Icc_subset_uIcc (Set.Ioo_subset_Icc_self hxab))
    have hx1 : 1 ≤ x :=
      le_trans (le_trans hR₀1 (le_max_left _ _)) (hRI x hxI)
    have hxpos : 0 < x := lt_of_lt_of_le one_pos hx1
    have hKneg : deriv M.K x < 0 :=
      hN x (le_trans (le_max_right _ _) (hRI x hxI))
    have hβR : (0 : ℝ) < (M.betaCrit : ℝ) := by exact_mod_cast hβ
    have hκ : 0 < (M.betaCrit : ℝ) * |deriv M.K x| :=
      mul_pos hβR (abs_pos.mpr hKneg.ne)
    have h1x : M.cutMoment 1 x ≠ ⊤ :=
      cutMoment_ne_top_of_subcritical_first M hβ hsub hxpos 1
    have hraw := (hx hxab).1
    have hnorm : deriv (fun r => (M2.displacementMoment M 1 r u).toReal) x /
        ((M.betaCrit : ℝ) * |deriv M.K x|) =
          ((∑ y ∈ (M.finite_ball x).toFinset,
            ∫ ω, sixTermA (fun _ => 1) u y ω ∂(M.cutLaw x)) +
          2 * (∑ y ∈ (M.finite_ball x).toFinset,
            ∫ ω, sixTermC (fun _ => 1) u y ω ∂(M.cutLaw x)) -
          2 * (∑ y ∈ (M.finite_ball x).toFinset,
            I58Covariance.SourceModelData.crossT3 M x u y) -
          4 * (∑ y ∈ (M.finite_ball x).toFinset,
            I58Covariance.SourceModelData.crossT4 M x u y)) :=
      I58SourceFidelity.deriv_div_eq_of_hasDerivAt_mul hκ.ne' hraw
    refine ⟨hκ, hraw, hnorm, ?_, ?_⟩
    · exact I58SourceFidelity.Orchestration.SourceModelData.abs_normalized_deriv_secondDisplacementMoment_sub_i58_leading_le_sharp
        M u hxpos.le hC hCle h1x hκ hraw
    · exact I58Normalized.Orchestration.SourceModelData.abs_normalized_deriv_secondDisplacementMoment_sub_i58_leading_le
        M u hxpos.le hC hCle h1x hκ hraw

end Orchestration.SourceModelData
end PercLib.CriticalLRP.I58FinalReview

end
