/- Finite-moment bounds for the general excluded-moment sum. -/
module

public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.Russo.Binomial

/-!
# Higher-moment integrated Russo analysis: Moments.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Topology BigOperators

namespace PercLib.CriticalLRP.HigherMomentRusso

open Orchestration

variable (M : SourceModelData)

/-- A mixed power is bounded by the two pure powers of the total exponent. -/
theorem pow_mul_le_add_pow (a b : ℝ≥0∞) (u v : ℕ) :
    a ^ u * b ^ v ≤ a ^ (u + v) + b ^ (u + v) := by
  rcases le_total a b with hab | hba
  · calc a ^ u * b ^ v ≤ b ^ u * b ^ v := by gcongr
      _ = b ^ (u + v) := (pow_add b u v).symm
      _ ≤ a ^ (u + v) + b ^ (u + v) := by simp
  · calc a ^ u * b ^ v ≤ a ^ u * a ^ v := by gcongr
      _ = a ^ (u + v) := (pow_add a u v).symm
      _ ≤ a ^ (u + v) + b ^ (u + v) := by simp

/-- Every excluded term has total moment order at most `p+1`. -/
theorem excludedMoment_le (p : ℕ) (r : ℝ) {ℓ : ℕ} (hℓ : ℓ ∈ Finset.range p) :
    excludedMoment M p r ℓ ≤
      ((M.ball r).ncard : ℝ≥0∞) * (2 * M.cutMoment (p + 1) r) := by
  have hsum : ℓ + 1 + (p - ℓ) = p + 1 := by
    have hp : ℓ < p := Finset.mem_range.mp hℓ
    omega
  unfold excludedMoment I420Case1.mixedExcl
  calc (∫⁻ ω, clusterVol ω (0 : M.V) ^ (ℓ + 1) *
        ∑ y ∈ E1Sign.ballF M r,
          ((cluster ω (0 : M.V))ᶜ).indicator (fun _ => (1 : ℝ≥0∞)) y *
            clusterVol ω y ^ (p - ℓ) ∂(M.cutLaw r))
      ≤ ∫⁻ ω, ∑ y ∈ E1Sign.ballF M r,
          (clusterVol ω (0 : M.V) ^ (p + 1) + clusterVol ω y ^ (p + 1))
        ∂(M.cutLaw r) := by
        apply lintegral_mono
        intro ω
        dsimp only
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro y _
        calc clusterVol ω (0 : M.V) ^ (ℓ + 1) *
            (((cluster ω (0 : M.V))ᶜ).indicator (fun _ => (1 : ℝ≥0∞)) y *
              clusterVol ω y ^ (p - ℓ))
            ≤ clusterVol ω (0 : M.V) ^ (ℓ + 1) * (1 * clusterVol ω y ^ (p - ℓ)) := by
              gcongr
              exact Orchestration.SourceModelData.exclWeight_le_one M ω y
          _ = clusterVol ω (0 : M.V) ^ (ℓ + 1) * clusterVol ω y ^ (p - ℓ) := by rw [one_mul]
          _ ≤ clusterVol ω (0 : M.V) ^ (ℓ + 1 + (p - ℓ)) +
              clusterVol ω y ^ (ℓ + 1 + (p - ℓ)) := pow_mul_le_add_pow _ _ _ _
          _ = clusterVol ω (0 : M.V) ^ (p + 1) + clusterVol ω y ^ (p + 1) := by rw [hsum]
    _ = ∑ y ∈ E1Sign.ballF M r,
          (∫⁻ ω, (clusterVol ω (0 : M.V) ^ (p + 1) + clusterVol ω y ^ (p + 1))
            ∂(M.cutLaw r)) := by
        rw [lintegral_finsetSum]
        intro y _
        exact ((measurable_clusterVol (0 : M.V)).pow_const _).add
          ((measurable_clusterVol y).pow_const _)
    _ = ∑ _y ∈ E1Sign.ballF M r, (2 * M.cutMoment (p + 1) r) := by
        apply Finset.sum_congr rfl
        intro y _
        rw [lintegral_add_left ((measurable_clusterVol (0 : M.V)).pow_const _),
          M.lintegral_clusterVol_pow_vertex r y (p + 1)]
        change M.cutMoment (p + 1) r + M.cutMoment (p + 1) r = 2 * M.cutMoment (p + 1) r
        ring
    _ = ((M.ball r).ncard : ℝ≥0∞) * (2 * M.cutMoment (p + 1) r) := by
        rw [Finset.sum_const, E1Sign.card_ballF, nsmul_eq_mul]

/-- Each excluded mixed moment is finite at the next ordinary order. -/
theorem excludedMoment_ne_top (p : ℕ) (r : ℝ) {ℓ : ℕ} (hℓ : ℓ ∈ Finset.range p)
    (hfin : M.cutMoment (p + 1) r ≠ ⊤) : excludedMoment M p r ℓ ≠ ⊤ := by
  exact ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top (by norm_num) hfin))
    (excludedMoment_le M p r hℓ)

/-- The complete excluded binomial sum is finite at the next ordinary order. -/
theorem excludedSum_ne_top (p : ℕ) (r : ℝ) (hfin : M.cutMoment (p + 1) r ≠ ⊤) :
    excludedSum M p r ≠ ⊤ := by
  unfold excludedSum
  exact ENNReal.sum_ne_top.mpr fun ℓ hℓ =>
    ENNReal.mul_ne_top (by simp) (excludedMoment_ne_top M p r hℓ hfin)

/-- Finiteness of the first cutoff moment follows from finiteness at order `p+1`. -/
theorem cutMassAt_ne_top_of_cutMoment_succ (p : ℕ) (r : ℝ)
    (hfin : M.cutMoment (p + 1) r ≠ ⊤) : M.cutMassAt r (0 : M.V) ≠ ⊤ := by
  apply ne_top_of_le_ne_top hfin
  rw [M.cutMassAt_zero_eq_cutMoment]
  change M.cutMoment 1 r ≤ M.cutMoment (p + 1) r
  apply lintegral_mono
  intro ω
  exact pow_le_pow_right₀ (E1Sign.one_le_clusterVol M ω (0 : M.V)) (by omega)

/-- The actual paper mass is finite at the next ordinary order. -/
theorem rhsMass_ne_top (p : ℕ) (r : ℝ) (hfin : M.cutMoment (p + 1) r ≠ ⊤) :
    rhsMass M p r ≠ ⊤ := by
  rw [rhsMass_eq_excludedSum M p r (cutMassAt_ne_top_of_cutMoment_succ M p r hfin)]
  exact excludedSum_ne_top M p r hfin

end PercLib.CriticalLRP.HigherMomentRusso
