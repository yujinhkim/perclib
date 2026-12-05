module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I58Aggregation.Basic
public import PercLib.CriticalLRP.I58Factoring.Main

/-!
# Lemma I.5.8: normalized assembly of the bare four-term derivative

The first two source terms are kept in their literal real forms.  No derivative at
an attained radius and no finite-window law is used.
-/

set_option autoImplicit false
set_option linter.style.longLine false

open MeasureTheory Measure Finset Filter
open scoped ENNReal NNReal Topology

@[expose] public section

namespace PercLib.CriticalLRP.I58Normalized

open PercLib.CriticalLRP Orchestration I58FluxTransport I58Canonical
open I58Covariance I58Aggregation I58Factoring

attribute [local instance] Classical.propDecidable

/-- Purely algebraic coefficient count for the four-term I.5.8 assembly. -/
theorem abs_fourTerm_sub_twoLeading_le {a c t3 t4 l1 l2 g gq : ℝ}
    (h1 : |l1 - a| ≤ gq) (h2 : |l2 - c| ≤ g)
    (h3 : |t3| ≤ g) (h4 : |t4| ≤ (g + gq) / 2) :
    |a + 2 * c - 2 * t3 - 4 * t4 - (2 * l2 + l1)| ≤ 3 * gq + 6 * g := by
  rw [abs_le] at h1 h2 h3 h4 ⊢
  constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

namespace Orchestration.SourceModelData

variable (M : SourceModelData)

/-- Real conversion of a finite ball-weighted extended-nonnegative sum. -/
theorem tsum_ballWeight_toReal_eq_sum_of_ne_top (r : ℝ) (A : M.V → ℝ≥0∞)
    (h : (∑' y, ballWeight M.S.ρ r y * A y) ≠ ⊤) :
    (∑' y, ballWeight M.S.ρ r y * A y).toReal =
      ∑ y ∈ (M.finite_ball r).toFinset, (A y).toReal := by
  let S := (M.finite_ball r).toFinset
  have hbw : ∀ y ∈ S, ballWeight M.S.ρ r y = 1 := by
    intro y hy
    have hb : y ∈ M.ball r := (M.finite_ball r).mem_toFinset.mp hy
    have hb' : M.S.ρ (toVec y) ≤ r := hb
    have hvec : (fun i => (y i : ℝ)) = toVec y := rfl
    rw [ballWeight, hvec, ite_eq_left hb']
  have hperTop : ∀ y ∈ S, A y ≠ ⊤ := by
    intro y hy
    have hle : A y ≤ ∑' y, ballWeight M.S.ρ r y * A y := by
      calc
        A y = ballWeight M.S.ρ r y * A y := by rw [hbw y hy, one_mul]
        _ ≤ _ := ENNReal.le_tsum (f := fun y : M.V => ballWeight M.S.ρ r y * A y) y
    exact ne_top_of_le_ne_top h hle
  have hout : ∀ y ∉ S, ballWeight M.S.ρ r y * A y = 0 := by
    intro y hy
    have hyb : y ∉ M.ball r := by
      intro hyb
      exact hy ((M.finite_ball r).mem_toFinset.mpr hyb)
    have hρ : ¬ M.S.ρ (toVec y) ≤ r := hyb
    have hvec : (fun i => (y i : ℝ)) = toVec y := rfl
    simp [ballWeight, hvec, hρ]
  have hfin : ∀ y ∈ S, ballWeight M.S.ρ r y * A y ≠ ⊤ := by
    intro y hy
    rw [hbw y hy, one_mul]
    exact hperTop y hy
  rw [tsum_eq_sum hout, ENNReal.toReal_sum hfin]
  exact Finset.sum_congr rfl fun y hy => by rw [hbw y hy, one_mul]

/-- The unit-weight `A` integral is exactly its weighted separated moment. -/
theorem integral_sixTermA_one_eq_weighted_separated_toReal
    (u : Fin M.d → ℝ) {r : ℝ} (h1 : M.cutMoment 1 r ≠ ⊤) (y : M.V) :
    (∫ ω, sixTermA (fun _ => 1) u y ω ∂(M.cutLaw r)) =
      (qWeight u y * I58Factoring.SourceModelData.separatedWeighted M r (fun _ => 1) y).toReal := by
  have hInt := I58Aggregation.Orchestration.SourceModelData.integrable_sixTermA_one_of_one M u h1 y
  have hnn : 0 ≤ᵐ[M.cutLaw r] (sixTermA (fun _ => 1) u y) :=
    Filter.Eventually.of_forall fun ω =>
      mul_nonneg zero_le_one (mul_nonneg (discR_nonneg ω)
        (mul_nonneg ENNReal.toReal_nonneg
          (mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))))
  have hmeas : Measurable fun ω : Config M.V =>
      indN y 0 ω * (clusterVol ω y * spatialMomentENN (fun _ => 1) 0 ω) :=
    (measurable_indN y 0).mul
      ((measurable_clusterVol y).mul (measurable_spatialMomentENN _ _))
  calc
    (∫ ω, sixTermA (fun _ => 1) u y ω ∂(M.cutLaw r)) =
        (∫⁻ ω, ENNReal.ofReal (sixTermA (fun _ => 1) u y ω) ∂(M.cutLaw r)).toReal :=
      integral_eq_lintegral_of_nonneg_ae hnn hInt.aestronglyMeasurable
    _ = (qWeight u y * ∫⁻ ω, indN y 0 ω *
        (clusterVol ω y * spatialMomentENN (fun _ => 1) 0 ω) ∂(M.cutLaw r)).toReal := by
      congr 1
      rw [← lintegral_const_mul _ hmeas]
      apply lintegral_congr_ae
      filter_upwards [PivotFlux.ae_forall_lt_top_clusterVol M r h1] with ω hω
      rw [I58Aggregation.Orchestration.SourceModelData.ofReal_sixTermA_one
        M u y ω (hω 0).ne (hω y).ne]
      simp only [I58Covariance.spatialMomentENN_const, ENNReal.ofReal_one, one_mul]
      ring
    _ = (qWeight u y * I58Factoring.SourceModelData.separatedWeighted M r
        (fun _ => 1) y).toReal := by
      rw [I58Factoring.SourceModelData.separatedWeighted]

/-- The unit-weight `C` integral is exactly its separated quadratic moment. -/
theorem integral_sixTermC_one_eq_separated_toReal
    (u : Fin M.d → ℝ) {r C : ℝ} (hr : 0 ≤ r) (hC : 0 ≤ C)
    (hCle : ∀ v : Fin M.d → ℝ, M2.dot v u ^ 2 ≤ C * M.S.ρ v ^ 2)
    (h1 : M.cutMoment 1 r ≠ ⊤) (y : M.V) :
    (∫ ω, sixTermC (fun _ => 1) u y ω ∂(M.cutLaw r)) =
      (I58Factoring.SourceModelData.separatedWeighted M r
        (fun x => dotR u x ^ 2) y).toReal := by
  have hInt := I58Aggregation.Orchestration.SourceModelData.integrable_sixTermC_one_of_one
    M u hr hC hCle h1 y
  have hnn : 0 ≤ᵐ[M.cutLaw r] (sixTermC (fun _ => 1) u y) :=
    Filter.Eventually.of_forall fun ω =>
      mul_nonneg zero_le_one (mul_nonneg (discR_nonneg ω)
        (mul_nonneg ENNReal.toReal_nonneg
          (I58Aggregation.Orchestration.SourceModelData.quadraticClusterMoment_nonneg M u 0 ω)))
  calc
    (∫ ω, sixTermC (fun _ => 1) u y ω ∂(M.cutLaw r)) =
        (∫⁻ ω, ENNReal.ofReal (sixTermC (fun _ => 1) u y ω) ∂(M.cutLaw r)).toReal :=
      integral_eq_lintegral_of_nonneg_ae hnn hInt.aestronglyMeasurable
    _ = (∫⁻ ω, indN y 0 ω * (clusterVol ω y *
        spatialMomentENN (fun z => dotR u z ^ 2) 0 ω) ∂(M.cutLaw r)).toReal := by
      congr 1
      apply lintegral_congr_ae
      filter_upwards [PivotFlux.ae_forall_lt_top_clusterVol M r h1] with ω hω
      exact I58Aggregation.Orchestration.SourceModelData.ofReal_sixTermC_one
        M u y ω (finite_cluster_of_ne_top (hω 0).ne) (hω y).ne
    _ = (I58Factoring.SourceModelData.separatedWeighted M r
        (fun x => dotR u x ^ 2) y).toReal := by
      rw [I58Factoring.SourceModelData.separatedWeighted]

/-- Source-ball sum of `A`: literal real integral equals `firstSeparated.toReal`. -/
theorem sum_sixTermA_one_eq_firstSeparated_toReal
    (u : Fin M.d → ℝ) {r : ℝ} (h1 : M.cutMoment 1 r ≠ ⊤) :
    (∑ y ∈ (M.finite_ball r).toFinset,
      ∫ ω, sixTermA (fun _ => 1) u y ω ∂(M.cutLaw r)) =
      (I58Factoring.SourceModelData.firstSeparated M r u).toReal := by
  have hfin : I58Factoring.SourceModelData.firstSeparated M r u ≠ ⊤ :=
    ne_top_of_le_ne_top (I58Factoring.SourceModelData.firstLeading_ne_top_of_one M r u h1)
      (I58Factoring.SourceModelData.firstSeparated_le_firstLeading M r u)
  calc
    (∑ y ∈ (M.finite_ball r).toFinset,
        ∫ ω, sixTermA (fun _ => 1) u y ω ∂(M.cutLaw r)) =
        ∑ y ∈ (M.finite_ball r).toFinset,
          (qWeight u y * I58Factoring.SourceModelData.separatedWeighted M r
            (fun _ => 1) y).toReal := by
      exact Finset.sum_congr rfl fun y _ => integral_sixTermA_one_eq_weighted_separated_toReal M u h1 y
    _ = (∑' y, ballWeight M.S.ρ r y * qWeight u y *
        I58Factoring.SourceModelData.separatedWeighted M r (fun _ => 1) y).toReal := by
      simpa only [mul_assoc] using (tsum_ballWeight_toReal_eq_sum_of_ne_top M r
        (fun y => qWeight u y * I58Factoring.SourceModelData.separatedWeighted M r (fun _ => 1) y)
        (by simpa only [I58Factoring.SourceModelData.firstSeparated, mul_assoc] using hfin)).symm
    _ = (I58Factoring.SourceModelData.firstSeparated M r u).toReal := rfl

/-- Source-ball sum of `C`: literal real integral equals `secondSeparated.toReal`. -/
theorem sum_sixTermC_one_eq_secondSeparated_toReal
    (u : Fin M.d → ℝ) {r C : ℝ} (hr : 0 ≤ r) (hC : 0 ≤ C)
    (hCle : ∀ v : Fin M.d → ℝ, M2.dot v u ^ 2 ≤ C * M.S.ρ v ^ 2)
    (h1 : M.cutMoment 1 r ≠ ⊤) :
    (∑ y ∈ (M.finite_ball r).toFinset,
      ∫ ω, sixTermC (fun _ => 1) u y ω ∂(M.cutLaw r)) =
      (I58Factoring.SourceModelData.secondSeparated M r u).toReal := by
  have hfin : I58Factoring.SourceModelData.secondSeparated M r u ≠ ⊤ :=
    ne_top_of_le_ne_top (I58Factoring.SourceModelData.secondLeading_ne_top_of_one M u hr h1)
      (I58Factoring.SourceModelData.secondSeparated_le_secondLeading M r u)
  calc
    (∑ y ∈ (M.finite_ball r).toFinset,
        ∫ ω, sixTermC (fun _ => 1) u y ω ∂(M.cutLaw r)) =
        ∑ y ∈ (M.finite_ball r).toFinset,
          (I58Factoring.SourceModelData.separatedWeighted M r
            (fun x => dotR u x ^ 2) y).toReal := by
      exact Finset.sum_congr rfl fun y _ =>
        integral_sixTermC_one_eq_separated_toReal M u hr hC hCle h1 y
    _ = (∑' y, ballWeight M.S.ρ r y *
        I58Factoring.SourceModelData.separatedWeighted M r
          (fun x => dotR u x ^ 2) y).toReal :=
      (tsum_ballWeight_toReal_eq_sum_of_ne_top M r _ hfin).symm
    _ = (I58Factoring.SourceModelData.secondSeparated M r u).toReal := rfl

end Orchestration.SourceModelData
end PercLib.CriticalLRP.I58Normalized

end

@[expose] public section
namespace PercLib.CriticalLRP.I58Normalized
namespace Orchestration.SourceModelData

open PercLib.CriticalLRP Orchestration I58FluxTransport I58Canonical
open I58Covariance I58Aggregation I58Factoring

variable (M : SourceModelData)

/-- Sharp fixed-radius I.5.8 assembly.  The two leading terms are literal:
`2 |B_r| χ EΣq(x) + χ² Σq(y)`.  The coefficient count is exactly
`Gq + 2G + 2G + 4(G+Gq)/2 = 3Gq + 6G`. -/
theorem abs_sourceBall_four_sub_i58_leading_le_sharp
    (u : Fin M.d → ℝ) {r C : ℝ} (hr : 0 ≤ r) (hC : 0 ≤ C)
    (hCle : ∀ v : Fin M.d → ℝ, M2.dot v u ^ 2 ≤ C * M.S.ρ v ^ 2)
    (h1 : M.cutMoment 1 r ≠ ⊤) :
    |(∑ y ∈ (M.finite_ball r).toFinset,
        ∫ ω, sixTermA (fun _ => 1) u y ω ∂(M.cutLaw r)) +
      2 * (∑ y ∈ (M.finite_ball r).toFinset,
        ∫ ω, sixTermC (fun _ => 1) u y ω ∂(M.cutLaw r)) -
      2 * (∑ y ∈ (M.finite_ball r).toFinset,
        I58Covariance.SourceModelData.crossT3 M r u y) -
      4 * (∑ y ∈ (M.finite_ball r).toFinset,
        I58Covariance.SourceModelData.crossT4 M r u y) -
      (2 * ((M.ball r).ncard : ℝ) * (M.cutMoment 1 r).toReal *
          (M2.displacementMoment M 1 r u).toReal +
        (M.cutMoment 1 r).toReal ^ 2 *
          ∑ y ∈ (M.finite_ball r).toFinset, dotR u y ^ 2)| ≤
      3 * (∫⁻ ω, clusterVol ω 0 ^ 2 *
        I58Covariance.spatialMomentInENN (fun y => dotR u y ^ 2) 0 (M.ball r) ω
        ∂(M.cutLaw r)).toReal +
      6 * (∫⁻ ω, clusterVol ω 0 * clusterVolIn ω 0 (M.ball r) *
        spatialMomentENN (fun x => dotR u x ^ 2) 0 ω ∂(M.cutLaw r)).toReal := by
  have hG : (∫⁻ ω, clusterVol ω 0 * clusterVolIn ω 0 (M.ball r) *
      spatialMomentENN (fun x => dotR u x ^ 2) 0 ω ∂(M.cutLaw r)) ≠ ⊤ := by
    have h := I58Factoring.SourceModelData.secondConnectedError_ne_top_of_one M u hr h1
    rwa [I58Factoring.SourceModelData.secondConnectedError_eq_lintegral] at h
  have hGq : (∫⁻ ω, clusterVol ω 0 ^ 2 *
      I58Covariance.spatialMomentInENN (fun y => dotR u y ^ 2) 0 (M.ball r) ω
      ∂(M.cutLaw r)) ≠ ⊤ := by
    have h := I58Factoring.SourceModelData.firstConnectedError_ne_top_of_one M r u h1
    rwa [I58Factoring.SourceModelData.firstConnectedError_eq_lintegral] at h
  have hA := sum_sixTermA_one_eq_firstSeparated_toReal M u h1
  have hCsum := sum_sixTermC_one_eq_secondSeparated_toReal M u hr hC hCle h1
  have hfac1 := I58Factoring.SourceModelData.abs_firstLeading_toReal_sub_firstSeparated_le M r u h1
  have hfac2 := I58Factoring.SourceModelData.abs_secondLeading_toReal_sub_secondSeparated_le M u hr h1
  rw [I58Factoring.SourceModelData.firstConnectedError_eq_lintegral] at hfac1
  rw [I58Factoring.SourceModelData.secondConnectedError_eq_lintegral] at hfac2
  rw [← hA, I58Factoring.SourceModelData.firstLeading_toReal] at hfac1
  rw [← hCsum] at hfac2
  have hdis : (∫⁻ ω, spatialMomentENN (fun x => dotR u x ^ 2) 0 ω ∂(M.cutLaw r)) =
      M2.displacementMoment M 1 r u := by
    rw [M2.displacementMoment_eq_spatialMomentENN]
    simp only [Nat.mul_one, pow_two, I58Covariance.SourceModelData.dotR_eq_M2_dot]
  have hL2 := I58Factoring.SourceModelData.secondLeading_toReal M r u
  rw [hdis] at hL2
  rw [hL2] at hfac2
  have hT3 := I58Covariance.SourceModelData.abs_sum_crossT3_le_toReal_mixed M r u hG
  have hT4 := I58Covariance.SourceModelData.abs_sum_crossT4_le_toReal_mixed M r u hG hGq
  have hT4' : |∑ y ∈ (M.finite_ball r).toFinset,
      I58Covariance.SourceModelData.crossT4 M r u y| ≤
      ((∫⁻ ω, clusterVol ω 0 * clusterVolIn ω 0 (M.ball r) *
          spatialMomentENN (fun x => dotR u x ^ 2) 0 ω ∂(M.cutLaw r)).toReal +
        (∫⁻ ω, clusterVol ω 0 ^ 2 *
          I58Covariance.spatialMomentInENN (fun y => dotR u y ^ 2) 0 (M.ball r) ω
          ∂(M.cutLaw r)).toReal) / 2 := by
    calc
      |∑ y ∈ (M.finite_ball r).toFinset, I58Covariance.SourceModelData.crossT4 M r u y| ≤
          ((1 / 2 : ℝ≥0∞) *
            ((∫⁻ ω, clusterVol ω 0 * clusterVolIn ω 0 (M.ball r) *
              spatialMomentENN (fun x => dotR u x ^ 2) 0 ω ∂(M.cutLaw r)) +
            (∫⁻ ω, clusterVol ω 0 ^ 2 *
              I58Covariance.spatialMomentInENN (fun y => dotR u y ^ 2) 0 (M.ball r) ω
              ∂(M.cutLaw r)))).toReal := hT4
      _ = _ := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_add hG hGq]
        norm_num
        ring
  simpa only [mul_assoc] using abs_fourTerm_sub_twoLeading_le hfac1 hfac2 hT3 hT4'

end Orchestration.SourceModelData
end PercLib.CriticalLRP.I58Normalized

end

@[expose] public section
namespace PercLib.CriticalLRP.I58Normalized
namespace Orchestration.SourceModelData

open PercLib.CriticalLRP Orchestration I58FluxTransport I58Canonical
open I58Covariance I58Aggregation I58Factoring

variable (M : SourceModelData)

/-- Source-shaped fixed-radius estimate.  `H` is the literal expectation of
`|K|² |K∩B_r|`, and `G` is the literal mixed window/spatial expectation. -/
theorem abs_sourceBall_four_sub_i58_leading_le_sourceErrors
    (u : Fin M.d → ℝ) {r C : ℝ} (hr : 0 ≤ r) (hC : 0 ≤ C)
    (hCle : ∀ v : Fin M.d → ℝ, M2.dot v u ^ 2 ≤ C * M.S.ρ v ^ 2)
    (h1 : M.cutMoment 1 r ≠ ⊤) :
    |(∑ y ∈ (M.finite_ball r).toFinset,
        ∫ ω, sixTermA (fun _ => 1) u y ω ∂(M.cutLaw r)) +
      2 * (∑ y ∈ (M.finite_ball r).toFinset,
        ∫ ω, sixTermC (fun _ => 1) u y ω ∂(M.cutLaw r)) -
      2 * (∑ y ∈ (M.finite_ball r).toFinset,
        I58Covariance.SourceModelData.crossT3 M r u y) -
      4 * (∑ y ∈ (M.finite_ball r).toFinset,
        I58Covariance.SourceModelData.crossT4 M r u y) -
      (2 * ((M.ball r).ncard : ℝ) * (M.cutMoment 1 r).toReal *
          (M2.displacementMoment M 1 r u).toReal +
        (M.cutMoment 1 r).toReal ^ 2 *
          ∑ y ∈ (M.finite_ball r).toFinset, dotR u y ^ 2)| ≤
      3 * (C * r ^ 2) * (∫⁻ ω, clusterVol ω 0 ^ 2 * clusterVolIn ω 0 (M.ball r)
        ∂(M.cutLaw r)).toReal +
      6 * (∫⁻ ω, clusterVol ω 0 * clusterVolIn ω 0 (M.ball r) *
        spatialMomentENN (fun x => dotR u x ^ 2) 0 ω ∂(M.cutLaw r)).toReal := by
  have hH : (∫⁻ ω, clusterVol ω 0 ^ 2 * clusterVolIn ω 0 (M.ball r)
      ∂(M.cutLaw r)) ≠ ⊤ := (M.i58_remainders_ne_top_of_one u hr h1).1
  have hE := I58Factoring.SourceModelData.firstConnectedError_le_ofReal_mul_cubeWindow
    M u hC hCle (r := r)
  rw [I58Factoring.SourceModelData.firstConnectedError_eq_lintegral] at hE
  have hETop : ENNReal.ofReal (C * r ^ 2) *
      (∫⁻ ω, clusterVol ω 0 ^ 2 * clusterVolIn ω 0 (M.ball r) ∂(M.cutLaw r)) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hH
  have hEReal := ENNReal.toReal_mono hETop hE
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg hC (sq_nonneg r))] at hEReal
  calc
    _ ≤ 3 * (∫⁻ ω, clusterVol ω 0 ^ 2 *
        I58Covariance.spatialMomentInENN (fun y => dotR u y ^ 2) 0 (M.ball r) ω
        ∂(M.cutLaw r)).toReal +
        6 * (∫⁻ ω, clusterVol ω 0 * clusterVolIn ω 0 (M.ball r) *
          spatialMomentENN (fun x => dotR u x ^ 2) 0 ω ∂(M.cutLaw r)).toReal :=
      abs_sourceBall_four_sub_i58_leading_le_sharp M u hr hC hCle h1
    _ ≤ _ := by nlinarith [hEReal]

end Orchestration.SourceModelData
end PercLib.CriticalLRP.I58Normalized
end

@[expose] public section
namespace PercLib.CriticalLRP.I58Normalized
namespace Orchestration.SourceModelData

open PercLib.CriticalLRP Orchestration I58FluxTransport I58Canonical
open I58Covariance I58Aggregation I58Factoring

variable (M : SourceModelData)

/-- Actual normalized derivative form of the fixed-radius source estimate.
The bare four-term derivative is an input at the single off-corner radius; the
positive cutoff-edge coefficient is exactly `β_c |J'|`. -/
theorem abs_normalized_deriv_secondDisplacementMoment_sub_i58_leading_le
    (u : Fin M.d → ℝ) {r C : ℝ} (hr : 0 ≤ r) (hC : 0 ≤ C)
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
      3 * (C * r ^ 2) * (∫⁻ ω, clusterVol ω 0 ^ 2 * clusterVolIn ω 0 (M.ball r)
        ∂(M.cutLaw r)).toReal +
      6 * (∫⁻ ω, clusterVol ω 0 * clusterVolIn ω 0 (M.ball r) *
        spatialMomentENN (fun x => dotR u x ^ 2) 0 ω ∂(M.cutLaw r)).toReal := by
  have hnorm : deriv (fun s => (M2.displacementMoment M 1 s u).toReal) r /
      ((M.betaCrit : ℝ) * |deriv M.K r|) =
      ((∑ y ∈ (M.finite_ball r).toFinset,
        ∫ ω, sixTermA (fun _ => 1) u y ω ∂(M.cutLaw r)) +
      2 * (∑ y ∈ (M.finite_ball r).toFinset,
        ∫ ω, sixTermC (fun _ => 1) u y ω ∂(M.cutLaw r)) -
      2 * (∑ y ∈ (M.finite_ball r).toFinset,
        I58Covariance.SourceModelData.crossT3 M r u y) -
      4 * (∑ y ∈ (M.finite_ball r).toFinset,
        I58Covariance.SourceModelData.crossT4 M r u y)) := by
    rw [hder.deriv, mul_div_cancel_left₀ _ hκ.ne']
  rw [hnorm]
  exact abs_sourceBall_four_sub_i58_leading_le_sourceErrors M u hr hC hCle h1

end Orchestration.SourceModelData
end PercLib.CriticalLRP.I58Normalized
end

@[expose] public section
namespace PercLib.CriticalLRP.I58Normalized
namespace Orchestration.SourceModelData

open PercLib.CriticalLRP Orchestration I58FluxTransport I58Canonical
open I58Covariance I58Aggregation I58Factoring

variable (M : SourceModelData)

/-- **Lemma I.5.8 capstone on compact corner-free windows.**
Both the bare four-term a.e. derivative and the normalized-bracket estimate are
retained, together with the accepted interval integrability/FTC package. -/
theorem exists_ae_hasDerivAt_secondDisplacementMoment_i58_of_subcritical_first
    (M : SourceModelData) (hβ : 0 < M.betaCrit)
    (hsub : ∀ β : ℝ≥0, β < M.betaCrit →
      (∫⁻ ω, clusterVol ω (0 : M.V) ∂(M.law β)) ≠ ⊤) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ {I : Set ℝ} {a b : ℝ}, (∀ r ∈ I, R ≤ r) → (∀ r ∈ I, r ≤ R + 1) →
      Set.uIcc a b ⊆ I → ∀ (A : ℕ → Finset M.V), Monotone A →
      (∀ x : M.V, ∃ n, x ∈ A n) →
      ∀ (S : ℕ → Finset (Sym2 M.V)), Monotone S → (∀ e : Sym2 M.V, ∃ n, e ∈ S n) →
      (∀ r ∈ I, r ∉ M.cornerRadii) →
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
        |((∑ y ∈ (M.finite_ball x).toFinset,
              ∫ ω, sixTermA (fun _ => 1) u y ω ∂(M.cutLaw x)) +
            2 * (∑ y ∈ (M.finite_ball x).toFinset,
              ∫ ω, sixTermC (fun _ => 1) u y ω ∂(M.cutLaw x)) -
            2 * (∑ y ∈ (M.finite_ball x).toFinset,
              I58Covariance.SourceModelData.crossT3 M x u y) -
            4 * (∑ y ∈ (M.finite_ball x).toFinset,
              I58Covariance.SourceModelData.crossT4 M x u y)) -
          (2 * ((M.ball x).ncard : ℝ) * (M.cutMoment 1 x).toReal *
              (M2.displacementMoment M 1 x u).toReal +
            (M.cutMoment 1 x).toReal ^ 2 *
              ∑ y ∈ (M.finite_ball x).toFinset, dotR u y ^ 2)| ≤
          3 * (C * x ^ 2) * (∫⁻ ω, clusterVol ω 0 ^ 2 * clusterVolIn ω 0 (M.ball x)
            ∂(M.cutLaw x)).toReal +
          6 * (∫⁻ ω, clusterVol ω 0 * clusterVolIn ω 0 (M.ball x) *
            spatialMomentENN (fun y => dotR u y ^ 2) 0 ω ∂(M.cutLaw x)).toReal := by
  obtain ⟨R, hR1, hR⟩ :=
    I58Aggregation.Orchestration.SourceModelData.exists_ae_hasDerivAt_secondDisplacementMoment_sourceBall_four_of_subcritical_first
      M hβ hsub
  refine ⟨R, hR1, ?_⟩
  intro I a b hRI hIR hsubI A hAmono hA S hSmono hS hcorner u hab
  obtain ⟨C, hC, hCle⟩ := M.exists_directional_sq_le_srcNorm u
  rcases hR hRI hIR hsubI A hAmono hA S hSmono hS hcorner u hab with
    ⟨hInt, hIntegrated, hDer⟩
  refine ⟨hInt, hIntegrated, C, hC, hCle, ?_⟩
  filter_upwards [hDer] with x hx
  intro hxab
  have hxI : x ∈ I := hsubI (Set.Icc_subset_uIcc (Set.Ioo_subset_Icc_self hxab))
  have hxpos : 0 < x := by linarith [hRI x hxI]
  have h1x : M.cutMoment 1 x ≠ ⊤ := cutMoment_ne_top_of_subcritical_first M hβ hsub hxpos 1
  have hraw := hx hxab
  rw [← abs_of_nonpos (M.deriv_K_nonpos hxpos)] at hraw
  exact ⟨hraw, abs_sourceBall_four_sub_i58_leading_le_sourceErrors
    M u hxpos.le hC hCle h1x⟩

end Orchestration.SourceModelData
end PercLib.CriticalLRP.I58Normalized
end

@[expose] public section
namespace PercLib.CriticalLRP.I58Normalized
namespace Orchestration.SourceModelData

open PercLib.CriticalLRP Orchestration I58FluxTransport I58Canonical
open I58Covariance I58Aggregation I58Factoring

variable (M : SourceModelData)

/-- Every-radius `r ≥ 1` form of the two source error terms.  Differentiation
is deliberately not asserted at attained radii. -/
theorem abs_sourceBall_four_sub_i58_leading_le_sourceErrors_of_subcritical_first
    (M : SourceModelData) (hβ : 0 < M.betaCrit)
    (hsub : ∀ β : ℝ≥0, β < M.betaCrit →
      (∫⁻ ω, clusterVol ω (0 : M.V) ∂(M.law β)) ≠ ⊤)
    (u : Fin M.d → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hCle : ∀ v : Fin M.d → ℝ, M2.dot v u ^ 2 ≤ C * M.S.ρ v ^ 2) :
    ∀ r : ℝ, 1 ≤ r →
    |(∑ y ∈ (M.finite_ball r).toFinset,
        ∫ ω, sixTermA (fun _ => 1) u y ω ∂(M.cutLaw r)) +
      2 * (∑ y ∈ (M.finite_ball r).toFinset,
        ∫ ω, sixTermC (fun _ => 1) u y ω ∂(M.cutLaw r)) -
      2 * (∑ y ∈ (M.finite_ball r).toFinset,
        I58Covariance.SourceModelData.crossT3 M r u y) -
      4 * (∑ y ∈ (M.finite_ball r).toFinset,
        I58Covariance.SourceModelData.crossT4 M r u y) -
      (2 * ((M.ball r).ncard : ℝ) * (M.cutMoment 1 r).toReal *
          (M2.displacementMoment M 1 r u).toReal +
        (M.cutMoment 1 r).toReal ^ 2 *
          ∑ y ∈ (M.finite_ball r).toFinset, dotR u y ^ 2)| ≤
      3 * (C * r ^ 2) * (∫⁻ ω, clusterVol ω 0 ^ 2 * clusterVolIn ω 0 (M.ball r)
        ∂(M.cutLaw r)).toReal +
      6 * (∫⁻ ω, clusterVol ω 0 * clusterVolIn ω 0 (M.ball r) *
        spatialMomentENN (fun x => dotR u x ^ 2) 0 ω ∂(M.cutLaw r)).toReal := by
  intro r hr
  have hrpos : 0 < r := by linarith
  have h1 : M.cutMoment 1 r ≠ ⊤ := cutMoment_ne_top_of_subcritical_first M hβ hsub hrpos 1
  exact abs_sourceBall_four_sub_i58_leading_le_sourceErrors M u hrpos.le hC hCle h1

/-- Genuine uniform big-O on the principal filter of `Set.Ici 1`, with the two
source majorants kept together.  The separate coefficients `3` and `6` are
available in the preceding theorem; this packaged form uses their maximum `6`. -/
theorem isBigO_sourceBall_four_sub_i58_leading_sourceErrors_of_subcritical_first
    (M : SourceModelData) (hβ : 0 < M.betaCrit)
    (hsub : ∀ β : ℝ≥0, β < M.betaCrit →
      (∫⁻ ω, clusterVol ω (0 : M.V) ∂(M.law β)) ≠ ⊤)
    (u : Fin M.d → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hCle : ∀ v : Fin M.d → ℝ, M2.dot v u ^ 2 ≤ C * M.S.ρ v ^ 2) :
    Asymptotics.IsBigO (𝓟 (Set.Ici (1 : ℝ)))
      (fun r =>
        (∑ y ∈ (M.finite_ball r).toFinset,
          ∫ ω, sixTermA (fun _ => 1) u y ω ∂(M.cutLaw r)) +
        2 * (∑ y ∈ (M.finite_ball r).toFinset,
          ∫ ω, sixTermC (fun _ => 1) u y ω ∂(M.cutLaw r)) -
        2 * (∑ y ∈ (M.finite_ball r).toFinset,
          I58Covariance.SourceModelData.crossT3 M r u y) -
        4 * (∑ y ∈ (M.finite_ball r).toFinset,
          I58Covariance.SourceModelData.crossT4 M r u y) -
        (2 * ((M.ball r).ncard : ℝ) * (M.cutMoment 1 r).toReal *
            (M2.displacementMoment M 1 r u).toReal +
          (M.cutMoment 1 r).toReal ^ 2 *
            ∑ y ∈ (M.finite_ball r).toFinset, dotR u y ^ 2))
      (fun r => (C * r ^ 2) * (∫⁻ ω, clusterVol ω 0 ^ 2 * clusterVolIn ω 0 (M.ball r)
          ∂(M.cutLaw r)).toReal +
        (∫⁻ ω, clusterVol ω 0 * clusterVolIn ω 0 (M.ball r) *
          spatialMomentENN (fun x => dotR u x ^ 2) 0 ω ∂(M.cutLaw r)).toReal) := by
  refine (Asymptotics.IsBigOWith.of_bound (c := 6) ?_).isBigO
  rw [Filter.eventually_principal]
  intro r hr
  have hr1 : 1 ≤ r := hr
  have hrpos : 0 < r := by linarith
  have h1 : M.cutMoment 1 r ≠ ⊤ := cutMoment_ne_top_of_subcritical_first M hβ hsub hrpos 1
  have hbound := abs_sourceBall_four_sub_i58_leading_le_sourceErrors M u hrpos.le hC hCle h1
  have hA0 : 0 ≤ (C * r ^ 2) * (∫⁻ ω, clusterVol ω 0 ^ 2 * clusterVolIn ω 0 (M.ball r)
      ∂(M.cutLaw r)).toReal :=
    mul_nonneg (mul_nonneg hC (sq_nonneg r)) ENNReal.toReal_nonneg
  have hG0 : 0 ≤ (∫⁻ ω, clusterVol ω 0 * clusterVolIn ω 0 (M.ball r) *
      spatialMomentENN (fun x => dotR u x ^ 2) 0 ω ∂(M.cutLaw r)).toReal :=
    ENNReal.toReal_nonneg
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (add_nonneg hA0 hG0)]
  calc
    _ ≤ 3 * (C * r ^ 2) * (∫⁻ ω, clusterVol ω 0 ^ 2 * clusterVolIn ω 0 (M.ball r)
          ∂(M.cutLaw r)).toReal +
        6 * (∫⁻ ω, clusterVol ω 0 * clusterVolIn ω 0 (M.ball r) *
          spatialMomentENN (fun x => dotR u x ^ 2) 0 ω ∂(M.cutLaw r)).toReal := hbound
    _ ≤ _ := by nlinarith

end Orchestration.SourceModelData
end PercLib.CriticalLRP.I58Normalized
end
