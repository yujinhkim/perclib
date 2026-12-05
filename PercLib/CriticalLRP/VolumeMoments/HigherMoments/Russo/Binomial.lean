/- The exact binomial and excluded-moment form of the general Russo mass. -/
module

public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.Russo.Basic
public import PercLib.CriticalLRP.Analysis.Cutoff.SecondMoment.Binomial

/-!
# Higher-moment integrated Russo analysis: Binomial.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Topology BigOperators

namespace PercLib.CriticalLRP.HigherMomentRusso

open Orchestration

variable (M : SourceModelData)

/- The excluded mixed-moment definitions live in `Defs`. -/

/-- Pointwise binomial expansion of the rooted Russo integrand at arbitrary order. -/
theorem rootedSumP_eq_binomial (p : ℕ) (r : ℝ) (ω : Config M.V)
    (hfin : ∀ v : M.V, clusterVol ω v ≠ ⊤) :
    PivotFlux.rootedSumP M p r ω =
      ∑ ℓ ∈ Finset.range p, (p.choose ℓ : ℝ≥0∞) * clusterVol ω (0 : M.V) ^ (ℓ + 1) *
        (∑ y ∈ E1Sign.ballF M r,
          ((cluster ω (0 : M.V))ᶜ).indicator (fun _ => (1 : ℝ≥0∞)) y *
            clusterVol ω y ^ (p - ℓ)) := by
  set V0 : ℝ := clusterVolR ω (0 : M.V) with hV0
  set A : M.V → ℝ≥0∞ := fun y =>
    (if M.S.ρ (toVec y) ≤ r then 1 else 0) *
      configIndicator {ω' : Config M.V | ¬ Connects ω' (0 : M.V) y} ω with hA
  have h0 : clusterVol ω (0 : M.V) = ENNReal.ofReal V0 :=
    BinomialI41.clusterVol_eq_ofReal_clusterVolR (hfin 0)
  have hy : ∀ y, clusterVol ω y = ENNReal.ofReal (clusterVolR ω y) := fun y =>
    BinomialI41.clusterVol_eq_ofReal_clusterVolR (hfin y)
  have step1 : PivotFlux.rootedSumP M p r ω =
      ENNReal.ofReal V0 * ∑' y, A y *
        ENNReal.ofReal ((V0 + clusterVolR ω y) ^ p - V0 ^ p) := by
    unfold PivotFlux.rootedSumP
    rw [h0]
  have step2 : ENNReal.ofReal V0 * ∑' y, A y *
        ENNReal.ofReal ((V0 + clusterVolR ω y) ^ p - V0 ^ p) =
      ∑' y, A y * (ENNReal.ofReal V0 *
        ENNReal.ofReal ((V0 + clusterVolR ω y) ^ p - V0 ^ p)) := by
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun y => by ac_rfl
  have step3 : ∀ y, A y * (ENNReal.ofReal V0 *
        ENNReal.ofReal ((V0 + clusterVolR ω y) ^ p - V0 ^ p)) =
      A y * ∑ ℓ ∈ Finset.range p, (p.choose ℓ : ℝ≥0∞) *
        ENNReal.ofReal V0 ^ (ℓ + 1) * ENNReal.ofReal (clusterVolR ω y) ^ (p - ℓ) := by
    intro y
    rw [BinomialI41.ofReal_mul_pow_sub_pow V0 (clusterVolR ω y)
      (clusterVolR_nonneg ω (0 : M.V)) (clusterVolR_nonneg ω y) p]
  have step4 : (∑' y, A y * ∑ ℓ ∈ Finset.range p, (p.choose ℓ : ℝ≥0∞) *
        ENNReal.ofReal V0 ^ (ℓ + 1) * ENNReal.ofReal (clusterVolR ω y) ^ (p - ℓ)) =
      ∑ ℓ ∈ Finset.range p, (p.choose ℓ : ℝ≥0∞) * ENNReal.ofReal V0 ^ (ℓ + 1) *
        ∑' y, A y * ENNReal.ofReal (clusterVolR ω y) ^ (p - ℓ) := by
    have hdist : ∀ y, A y * ∑ ℓ ∈ Finset.range p, (p.choose ℓ : ℝ≥0∞) *
          ENNReal.ofReal V0 ^ (ℓ + 1) * ENNReal.ofReal (clusterVolR ω y) ^ (p - ℓ) =
        ∑ ℓ ∈ Finset.range p, A y * ((p.choose ℓ : ℝ≥0∞) *
          ENNReal.ofReal V0 ^ (ℓ + 1) * ENNReal.ofReal (clusterVolR ω y) ^ (p - ℓ)) :=
      fun y => Finset.mul_sum ..
    rw [tsum_congr hdist, Summable.tsum_finsetSum (s := Finset.range p)]
    · refine Finset.sum_congr rfl fun ℓ _ => ?_
      rw [← ENNReal.tsum_mul_left]
      exact tsum_congr fun y => by ac_rfl
    · intro ℓ _
      exact ENNReal.summable
  calc PivotFlux.rootedSumP M p r ω
      = ENNReal.ofReal V0 * ∑' y, A y *
          ENNReal.ofReal ((V0 + clusterVolR ω y) ^ p - V0 ^ p) := step1
    _ = ∑' y, A y * (ENNReal.ofReal V0 *
          ENNReal.ofReal ((V0 + clusterVolR ω y) ^ p - V0 ^ p)) := step2
    _ = ∑' y, A y * ∑ ℓ ∈ Finset.range p, (p.choose ℓ : ℝ≥0∞) *
          ENNReal.ofReal V0 ^ (ℓ + 1) * ENNReal.ofReal (clusterVolR ω y) ^ (p - ℓ) :=
        tsum_congr step3
    _ = ∑ ℓ ∈ Finset.range p, (p.choose ℓ : ℝ≥0∞) * ENNReal.ofReal V0 ^ (ℓ + 1) *
          ∑' y, A y * ENNReal.ofReal (clusterVolR ω y) ^ (p - ℓ) := step4
    _ = ∑ ℓ ∈ Finset.range p, (p.choose ℓ : ℝ≥0∞) * clusterVol ω (0 : M.V) ^ (ℓ + 1) *
          (∑ y ∈ E1Sign.ballF M r,
            ((cluster ω (0 : M.V))ᶜ).indicator (fun _ => (1 : ℝ≥0∞)) y *
              clusterVol ω y ^ (p - ℓ)) := by
        refine Finset.sum_congr rfl fun ℓ _ => ?_
        rw [h0]
        congr 1
        rw [PivotFlux.tsum_ball_indicator_eq_finset M r ω
          (fun y => ENNReal.ofReal (clusterVolR ω y) ^ (p - ℓ))]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [← hy y]

/-- Measurability of one excluded mixed-moment integrand. -/
theorem measurable_excludedMoment_integrand (p : ℕ) (r : ℝ) (ℓ : ℕ) :
    Measurable fun ω : Config M.V => clusterVol ω (0 : M.V) ^ (ℓ + 1) *
      ∑ y ∈ E1Sign.ballF M r,
        ((cluster ω (0 : M.V))ᶜ).indicator (fun _ => (1 : ℝ≥0∞)) y *
          clusterVol ω y ^ (p - ℓ) := by
  apply Measurable.mul ((measurable_clusterVol (0 : M.V)).pow_const _)
  apply Finset.measurable_sum
  intro y _
  exact (measurable_const.indicator (measurableSet_cluster_mem (0 : M.V) y).compl).mul
    ((measurable_clusterVol y).pow_const _)

/-- The paper mass is exactly the source's displayed binomial sum of excluded moments. -/
theorem rhsMass_eq_excludedSum (p : ℕ) (r : ℝ) (h1 : M.cutMassAt r (0 : M.V) ≠ ⊤) :
    rhsMass M p r = excludedSum M p r := by
  have hfin : ∀ᵐ ω ∂(M.cutLaw r), ∀ v : M.V, clusterVol ω v ≠ ⊤ :=
    PivotFlux.ae_clusterVol_ne_top M r h1
  rw [rhsMass, PivotFlux.lintegral_paperSumP_eq_rooted]
  have hpt : (fun ω => PivotFlux.rootedSumP M p r ω) =ᵐ[M.cutLaw r]
      fun ω => ∑ ℓ ∈ Finset.range p, (p.choose ℓ : ℝ≥0∞) *
        clusterVol ω (0 : M.V) ^ (ℓ + 1) *
          (∑ y ∈ E1Sign.ballF M r,
            ((cluster ω (0 : M.V))ᶜ).indicator (fun _ => (1 : ℝ≥0∞)) y *
              clusterVol ω y ^ (p - ℓ)) :=
    hfin.mono fun ω hω => rootedSumP_eq_binomial M p r ω hω
  rw [lintegral_congr_ae hpt]
  have hassoc : (fun ω : Config M.V =>
      ∑ ℓ ∈ Finset.range p, (p.choose ℓ : ℝ≥0∞) *
        clusterVol ω (0 : M.V) ^ (ℓ + 1) *
          (∑ y ∈ E1Sign.ballF M r,
            ((cluster ω (0 : M.V))ᶜ).indicator (fun _ => (1 : ℝ≥0∞)) y *
              clusterVol ω y ^ (p - ℓ))) =
      (fun ω : Config M.V => ∑ ℓ ∈ Finset.range p, (p.choose ℓ : ℝ≥0∞) *
        (clusterVol ω (0 : M.V) ^ (ℓ + 1) *
          (∑ y ∈ E1Sign.ballF M r,
            ((cluster ω (0 : M.V))ᶜ).indicator (fun _ => (1 : ℝ≥0∞)) y *
              clusterVol ω y ^ (p - ℓ)))) := by
    funext ω
    apply Finset.sum_congr rfl
    intro ℓ _
    rw [mul_assoc]
  rw [hassoc]
  rw [lintegral_finsetSum _ (fun ℓ _ =>
    show Measurable (fun ω : Config M.V => (p.choose ℓ : ℝ≥0∞) *
      (clusterVol ω (0 : M.V) ^ (ℓ + 1) *
        (∑ y ∈ E1Sign.ballF M r,
          ((cluster ω (0 : M.V))ᶜ).indicator (fun _ => (1 : ℝ≥0∞)) y *
            clusterVol ω y ^ (p - ℓ)))) from
      measurable_const.mul (measurable_excludedMoment_integrand M p r ℓ))]
  unfold excludedSum excludedMoment I420Case1.mixedExcl
  apply Finset.sum_congr rfl
  intro ℓ _
  rw [lintegral_const_mul]
  · rw [M.cutLaw_eq_edgeMeasure]
  · exact measurable_excludedMoment_integrand M p r ℓ

/-- The real excluded sum is the real shadow of the extended binomial sum. -/
theorem excludedSumReal_eq_toReal (p : ℕ) (r : ℝ) (hfin : excludedSum M p r ≠ ⊤) :
    excludedSumReal M p r = (excludedSum M p r).toReal := by
  unfold excludedSumReal excludedSum excludedMoment I420Case1.mixedExclR
  have hterms : ∀ ℓ ∈ Finset.range p,
      (p.choose ℓ : ℝ≥0∞) * I420Case1.mixedExcl (M.cutProb r) (0 : M.V)
        (ℓ + 1) (p - ℓ) (E1Sign.ballF M r) ≠ ⊤ := by
    intro ℓ hℓ
    exact ne_top_of_le_ne_top hfin (by
      simpa only [excludedSum, excludedMoment] using
        (Finset.single_le_sum
          (f := fun ℓ => (p.choose ℓ : ℝ≥0∞) *
            I420Case1.mixedExcl (M.cutProb r) (0 : M.V) (ℓ + 1) (p - ℓ)
              (E1Sign.ballF M r))
          (fun _ _ => zero_le) hℓ))
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast] using
    (ENNReal.toReal_sum hterms).symm

end PercLib.CriticalLRP.HigherMomentRusso
