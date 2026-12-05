module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I58Normalized.Main
public import PercLib.CriticalLRP.Analysis.GyrationMoments.I58NormalizationAudit.Basic

/-!
# Source-faithful normalized brackets for Lemma I.5.8

The printed source assertion at an attained cutoff radius is false for the closed
cutoff.  These lemmas keep the actual four-term Russo derivative on the accepted
corner-free windows and divide its derivative coefficient by the source scalar
`βc |J'|`.  The eventual strict negativity of `J'` is kept as a separate tail
threshold; no nonempty overlap with the capstone's unit window is fabricated.
-/

set_option autoImplicit false
set_option linter.style.longLine false

open MeasureTheory Measure Finset Filter
open scoped ENNReal NNReal Topology

@[expose] public section

namespace PercLib.CriticalLRP.I58SourceFidelity

/-- Pointwise scalar transfer to the source's normalized-derivative notation.
This is an algebraic consequence of a known derivative, not a differentiability
assumption at an attained radius. -/
theorem deriv_div_eq_of_hasDerivAt_mul {F : ℝ → ℝ} {x c Q : ℝ}
    (hc : c ≠ 0) (hF : HasDerivAt F (c * Q) x) :
    deriv F x / c = Q := by
  rw [hF.deriv, mul_div_cancel_left₀ _ hc]

/-- One-point source-bracket estimate, with no probabilistic or window content. -/
theorem abs_deriv_div_sub_le_of_hasDerivAt_mul {F : ℝ → ℝ} {x c Q L E : ℝ}
    (hc : c ≠ 0) (hF : HasDerivAt F (c * Q) x) (hQ : |Q - L| ≤ E) :
    |deriv F x / c - L| ≤ E := by
  rw [deriv_div_eq_of_hasDerivAt_mul hc hF]
  exact hQ

namespace Orchestration.SourceModelData

open PercLib.CriticalLRP Orchestration I58FluxTransport I58Canonical
open I58Covariance I58Aggregation I58Factoring
open I58Normalized I58NormalizationAudit

variable (M : SourceModelData)

/-- Fixed-radius normalized derivative estimate retaining the sharp `3*Gq + 6*G`
budget.  The denominator is the source's positive `βc |J'|`; the derivative input
is only at the specified radius. -/
theorem abs_normalized_deriv_secondDisplacementMoment_sub_i58_leading_le_sharp
    (M : SourceModelData) (u : Fin M.d → ℝ) {r C : ℝ} (hr : 0 ≤ r) (hC : 0 ≤ C)
    (hCle : ∀ v : Fin M.d → ℝ, M2.dot v u ^ 2 ≤ C * M.S.ρ v ^ 2)
    (h1 : M.cutMoment 1 r ≠ ⊤)
    (hκ : 0 < (M.betaCrit : ℝ) * |deriv M.K r|)
    (hder : HasDerivAt (fun s => (M2.displacementMoment M 1 s u).toReal)
      ((M.betaCrit : ℝ) * |deriv M.K r| *
        ((∑ y ∈ (M.finite_ball r).toFinset,
          ∫ ω, sixTermA (fun _ => 1) u y ω ∂(M.cutLaw r)) +
        2 * (∑ y ∈ (M.finite_ball r).toFinset,
          ∫ ω, sixTermC (fun _ => 1) u y ω ∂(M.cutLaw r)) -
        2 * (∑ y ∈ (M.finite_ball r).toFinset,
          I58Covariance.SourceModelData.crossT3 M r u y) -
        4 * (∑ y ∈ (M.finite_ball r).toFinset,
          I58Covariance.SourceModelData.crossT4 M r u y))) r) :
    |deriv (fun s => (M2.displacementMoment M 1 s u).toReal) r /
        ((M.betaCrit : ℝ) * |deriv M.K r|) -
      (2 * ((M.ball r).ncard : ℝ) * (M.cutMoment 1 r).toReal *
          (M2.displacementMoment M 1 r u).toReal +
        (M.cutMoment 1 r).toReal ^ 2 *
          ∑ y ∈ (M.finite_ball r).toFinset, dotR u y ^ 2)| ≤
      3 * (∫⁻ ω, clusterVol ω 0 ^ 2 *
        I58Covariance.spatialMomentInENN (fun y => dotR u y ^ 2) 0 (M.ball r) ω
        ∂(M.cutLaw r)).toReal +
      6 * (∫⁻ ω, clusterVol ω 0 * clusterVolIn ω 0 (M.ball r) *
        spatialMomentENN (fun x => dotR u x ^ 2) 0 ω ∂(M.cutLaw r)).toReal := by
  have heq := deriv_div_eq_of_hasDerivAt_mul hκ.ne' hder
  rw [heq]
  exact I58Normalized.Orchestration.SourceModelData.abs_sourceBall_four_sub_i58_leading_le_sharp
    M u hr hC hCle h1

/-- **Normalized source-bracket form of the I.5.8 capstone.**

`R` is the accepted corner-free unit-window threshold.  `N` is an independently
constructed tail threshold on which `deriv M.K < 0`; both `R ≤ r` on `I` and
`N ≤ r` on `I` are explicit.  Thus the result does not pretend that the particular
accepted unit window meets the normalization tail.

On almost every interior radius, the actual second displacement moment has the
four-term Russo derivative, its `deriv` divided by `βc |J'|` is exactly the bare
four-term bracket, and the latter bracket differs from the two literal source
leading terms by at most `3 * (C*r^2) * H + 6 * G`.  The interval-integrable flux
and endpoint FTC are retained.  There is no assertion at an attained radius and
no assertion on arbitrary compact windows. -/
theorem exists_ae_normalized_secondDisplacementMoment_i58_of_subcritical_first
    (M : SourceModelData) (hβ : 0 < M.betaCrit)
    (hsub : ∀ β : ℝ≥0, β < M.betaCrit →
      (∫⁻ ω, clusterVol ω (0 : M.V) ∂(M.law β)) ≠ ⊤) :
    ∃ R N : ℝ, 1 ≤ R ∧ 1 ≤ N ∧ (∀ r : ℝ, N ≤ r → deriv M.K r < 0) ∧
      ∀ {I : Set ℝ} {a b : ℝ}, (∀ r ∈ I, R ≤ r) → (∀ r ∈ I, r ≤ R + 1) →
      Set.uIcc a b ⊆ I → ∀ (A : ℕ → Finset M.V), Monotone A →
      (∀ x : M.V, ∃ n, x ∈ A n) →
      ∀ (S : ℕ → Finset (Sym2 M.V)), Monotone S → (∀ e : Sym2 M.V, ∃ n, e ∈ S n) →
      (∀ r ∈ I, r ∉ M.cornerRadii) → (∀ r ∈ I, N ≤ r) →
      ∀ (u : Fin M.d → ℝ), a ≤ b →
      IntervalIntegrable (fun r => (spatialFluxLimitENN A
        (fun z : M.V => M2.dot (toVec z) u ^ 2) 0 M.cutProb M.cutEdgeDeriv r).toReal)
        volume a b ∧
      ((∫ r in a..b, (spatialFluxLimitENN A
        (fun z : M.V => M2.dot (toVec z) u ^ 2) 0 M.cutProb M.cutEdgeDeriv r).toReal)
        = (M2.displacementMoment M 1 b u).toReal
          - (M2.displacementMoment M 1 a u).toReal) ∧
      ∃ C : ℝ, 0 ≤ C ∧ (∀ v : Fin M.d → ℝ, M2.dot v u ^ 2 ≤ C * M.S.ρ v ^ 2) ∧
      ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Set.Ioo a b →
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
  obtain ⟨R, hR1, hR⟩ :=
    I58Normalized.Orchestration.SourceModelData.exists_ae_hasDerivAt_secondDisplacementMoment_i58_of_subcritical_first
      M hβ hsub
  obtain ⟨N, hN1, hN⟩ := I58NormalizationAudit.exists_one_le_forall_deriv_K_neg M
  refine ⟨R, N, hR1, hN1, hN, ?_⟩
  intro I a b hRI hIR hsubI A hAmono hA S hSmono hS hcorner hNI u hab
  rcases hR hRI hIR hsubI A hAmono hA S hSmono hS hcorner u hab with
    ⟨hInt, hIntegrated, C, hC, hCle, hDer⟩
  refine ⟨hInt, hIntegrated, C, hC, hCle, ?_⟩
  filter_upwards [hDer] with x hx
  intro hxab
  have hxI : x ∈ I := hsubI (Set.Icc_subset_uIcc (Set.Ioo_subset_Icc_self hxab))
  have hxpos : 0 < x := by linarith [hRI x hxI]
  have hKneg : deriv M.K x < 0 := hN x (hNI x hxI)
  have hβR : (0 : ℝ) < (M.betaCrit : ℝ) := by exact_mod_cast hβ
  have hκ : 0 < (M.betaCrit : ℝ) * |deriv M.K x| :=
    mul_pos hβR (abs_pos.mpr hKneg.ne)
  have h1x : M.cutMoment 1 x ≠ ⊤ :=
    cutMoment_ne_top_of_subcritical_first M hβ hsub hxpos 1
  have hraw := (hx hxab).1
  have heq : deriv (fun r => (M2.displacementMoment M 1 r u).toReal) x /
      ((M.betaCrit : ℝ) * |deriv M.K x|) =
      ((∑ y ∈ (M.finite_ball x).toFinset,
        ∫ ω, sixTermA (fun _ => 1) u y ω ∂(M.cutLaw x)) +
      2 * (∑ y ∈ (M.finite_ball x).toFinset,
        ∫ ω, sixTermC (fun _ => 1) u y ω ∂(M.cutLaw x)) -
      2 * (∑ y ∈ (M.finite_ball x).toFinset,
        I58Covariance.SourceModelData.crossT3 M x u y) -
      4 * (∑ y ∈ (M.finite_ball x).toFinset,
        I58Covariance.SourceModelData.crossT4 M x u y)) :=
    deriv_div_eq_of_hasDerivAt_mul hκ.ne' hraw
  refine ⟨hraw, heq, ?_⟩
  exact I58Normalized.Orchestration.SourceModelData.abs_normalized_deriv_secondDisplacementMoment_sub_i58_leading_le
    M u hxpos.le hC hCle h1x hκ hraw

end Orchestration.SourceModelData
end PercLib.CriticalLRP.I58SourceFidelity

end
