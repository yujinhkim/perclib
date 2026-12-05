/-
Integrated from `.ultramath/smx9el7t1/m6/VariableMomentBridge.lean` after
independent strict coordinator compilation at base
02feb43807cc159ad3ae2fb37bae8b8dfab7a480; these are reviewed I.1.15 components.
-/
/-
Critical-dimension bridge: radius-dependent moment normalizers still give the
chi-squared size-biased limit.

This is the step in the proof of (I.1.7) and (I.1.17), Section I.3.2 of
Hutchcroft, Critical long-range percolation I. No inverse-scale or tail
asymptotic is assumed here.
-/
module

public import PercLib.CriticalLRP.Analysis.ClusterVolumeTail.I16Assembly.Main

/-!
# Variable-prefactor size-biased moments

Convergence to the chi-squared law from actual radius-dependent moment
asymptotics, without inverse or tail hypotheses.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Topology

open PercLib.CriticalLRP.Analysis.I32
open PercLib.CriticalLRP.MomentProblem (oddFact)

namespace PercLib.CriticalLRP.CriticalDimension

open PercLib.CriticalLRP Orchestration
open PercLib.CriticalLRP.I17

/-- The first-moment consequence of an all-order moment schema with a
radius-dependent slowly varying factor. -/
theorem tendsto_mean_of_variable_moments {mu : ℝ → Measure ℝ} {A : ℝ → ℝ} {c α : ℝ}
    (h : ∀ k : ℕ, Tendsto (fun r : ℝ => (∫ x, x ^ (k + 1) ∂(mu r)) /
      ((oddFact k : ℝ) * (A r) ^ k * c * r ^ (((2 * k + 1 : ℕ) : ℝ) * α)))
      atTop (𝓝 1)) :
    Tendsto (fun r : ℝ => mean (mu r) / (c * r ^ α)) atTop (𝓝 1) := by
  have h0 := h 0
  simpa [mean] using h0

/-- The second-moment consequence of the same schema. -/
theorem tendsto_secMoment_of_variable_moments {mu : ℝ → Measure ℝ} {A : ℝ → ℝ} {c α : ℝ}
    (h : ∀ k : ℕ, Tendsto (fun r : ℝ => (∫ x, x ^ (k + 1) ∂(mu r)) /
      ((oddFact k : ℝ) * (A r) ^ k * c * r ^ (((2 * k + 1 : ℕ) : ℝ) * α)))
      atTop (𝓝 1)) :
    Tendsto (fun r : ℝ => secMoment (mu r) / (A r * c * r ^ (3 * α))) atTop (𝓝 1) := by
  have h1 := h 1
  have ho1 : oddFact 1 = 1 := by simp [oddFact]
  simp only [ho1, Nat.cast_one, one_mul, pow_one] at h1
  exact h1

/-- The size-biased mean is asymptotic to `A r * r^(2α)`; unlike the existing
constant-prefactor theorem, `A` may vary with the radius. -/
theorem tendsto_sbMean_of_variable_moments {mu : ℝ → Measure ℝ} {A : ℝ → ℝ} {c α : ℝ}
    (h : ∀ k : ℕ, Tendsto (fun r : ℝ => (∫ x, x ^ (k + 1) ∂(mu r)) /
      ((oddFact k : ℝ) * (A r) ^ k * c * r ^ (((2 * k + 1 : ℕ) : ℝ) * α)))
      atTop (𝓝 1))
    (hA : ∀ r, 0 < A r) (hc : 0 < c) (hMpos : ∀ r, 0 < mean (mu r)) :
    Tendsto (fun r : ℝ => sbMean (mu r) / (A r * r ^ (2 * α))) atTop (𝓝 1) := by
  have hM := tendsto_mean_of_variable_moments h
  have hsec := tendsto_secMoment_of_variable_moments h
  have hratio : Tendsto
      (fun r : ℝ => (secMoment (mu r) / (A r * c * r ^ (3 * α))) /
        (mean (mu r) / (c * r ^ α))) atTop (𝓝 (1 / 1)) := hsec.div hM one_ne_zero
  rw [div_one] at hratio
  refine hratio.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hrα : r ^ α ≠ 0 := (Real.rpow_pos_of_pos hr α).ne'
  have hr3α : r ^ (3 * α) ≠ 0 := (Real.rpow_pos_of_pos hr (3 * α)).ne'
  have hr2α : r ^ (2 * α) ≠ 0 := (Real.rpow_pos_of_pos hr (2 * α)).ne'
  have hM0 : mean (mu r) ≠ 0 := (hMpos r).ne'
  have hA0 : A r ≠ 0 := (hA r).ne'
  have hc0 : c ≠ 0 := hc.ne'
  have hrpow : r ^ α * r ^ (α * 2) = r ^ (3 * α) := by
    rw [← Real.rpow_add hr, show α + α * 2 = 3 * α by ring]
  simp only [sbMean]
  field_simp
  calc secMoment (mu r) * r ^ α * r ^ (α * 2)
      = secMoment (mu r) * (r ^ α * r ^ (α * 2)) := by ring
    _ = secMoment (mu r) * r ^ (3 * α) := by rw [hrpow]

/-- The normalized size-biased moments converge to the chi-squared moments.
All radius-dependent factors cancel exactly; no regular variation is needed
for this algebraic step. -/
theorem tendsto_integral_pow_sizeBiasedLaw_of_variable_moments
    {mu : ℝ → Measure ℝ} {A : ℝ → ℝ} {c α : ℝ}
    (h : ∀ k : ℕ, Tendsto (fun r : ℝ => (∫ x, x ^ (k + 1) ∂(mu r)) /
      ((oddFact k : ℝ) * (A r) ^ k * c * r ^ (((2 * k + 1 : ℕ) : ℝ) * α)))
      atTop (𝓝 1))
    (hA : ∀ r, 0 < A r) (hc : 0 < c)
    (hmu : ∀ r, (mu r) (Iio 0) = 0) (hMpos : ∀ r, 0 < mean (mu r))
    (hSpos : ∀ r, 0 < sbMean (mu r)) (k : ℕ) :
    Tendsto (fun r : ℝ => ∫ y, y ^ k ∂(sizeBiasedLaw (mu r))) atTop
      (𝓝 ((oddFact k : ℝ))) := by
  have hu := h k
  have hv : Tendsto (fun r : ℝ => c * r ^ α / mean (mu r)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun r : ℝ => (mean (mu r) / (c * r ^ α))⁻¹)
        atTop (𝓝 (1 : ℝ)) := by
      have h' := (tendsto_mean_of_variable_moments h).inv₀ one_ne_zero
      simpa using h'
    refine Tendsto.congr' ?_ hinv
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hrα : r ^ α ≠ 0 := (Real.rpow_pos_of_pos hr α).ne'
    have hM0 : mean (mu r) ≠ 0 := (hMpos r).ne'
    have hc0 : c ≠ 0 := hc.ne'
    field_simp
  have hw : Tendsto (fun r : ℝ => A r * r ^ (2 * α) / sbMean (mu r)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun r : ℝ =>
        (sbMean (mu r) / (A r * r ^ (2 * α)))⁻¹) atTop (𝓝 (1 : ℝ)) := by
      have h' := (tendsto_sbMean_of_variable_moments h hA hc hMpos).inv₀ one_ne_zero
      simpa using h'
    refine Tendsto.congr' ?_ hinv
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hr2α : r ^ (2 * α) ≠ 0 := (Real.rpow_pos_of_pos hr (2 * α)).ne'
    have hA0 : A r ≠ 0 := (hA r).ne'
    have hS0 : sbMean (mu r) ≠ 0 := (hSpos r).ne'
    field_simp
  have hprod : Tendsto (fun r : ℝ =>
      ((∫ x, x ^ (k + 1) ∂(mu r)) /
          ((oddFact k : ℝ) * (A r) ^ k * c * r ^ (((2 * k + 1 : ℕ) : ℝ) * α)))
        * (c * r ^ α / mean (mu r)) * (A r * r ^ (2 * α) / sbMean (mu r)) ^ k *
          (oddFact k : ℝ)) atTop (𝓝 ((oddFact k : ℝ))) := by
    have h1 : Tendsto (fun r : ℝ =>
        ((∫ x, x ^ (k + 1) ∂(mu r)) /
            ((oddFact k : ℝ) * (A r) ^ k * c * r ^ (((2 * k + 1 : ℕ) : ℝ) * α)))
          * (c * r ^ α / mean (mu r)) * (A r * r ^ (2 * α) / sbMean (mu r)) ^ k *
            (oddFact k : ℝ)) atTop (𝓝 (1 * 1 * 1 ^ k * (oddFact k : ℝ))) :=
      ((hu.mul hv).mul (hw.pow k)).mul tendsto_const_nhds
    simpa using h1
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  rw [SwarmM1.integral_pow_sizeBiasedLaw k (hmu r) (hMpos r) (hSpos r)]
  exact (SwarmM1.sbMoment_eq k (hA r).ne' hc.ne' hr (hMpos r).ne' (hSpos r).ne').symm

/-- Moment-to-weak-convergence bridge with a variable prefactor. This is the
actual `Q_r ⇒ χ²₁` input required by Proposition I.3.2 at critical dimension. -/
theorem tendsto_sizeBiasedLaw_Qinf_of_variable_moments {mu : ℝ → Measure ℝ}
    [inst : ∀ r, IsProbabilityMeasure (mu r)] {A : ℝ → ℝ} {c α : ℝ}
    (h : ∀ k : ℕ, Tendsto (fun r : ℝ => (∫ x, x ^ (k + 1) ∂(mu r)) /
      ((oddFact k : ℝ) * (A r) ^ k * c * r ^ (((2 * k + 1 : ℕ) : ℝ) * α)))
      atTop (𝓝 1))
    (hA : ∀ r, 0 < A r) (hc : 0 < c)
    (hmu : ∀ r, (mu r) (Iio 0) = 0)
    (hint : ∀ (r : ℝ) (k : ℕ), Integrable (fun x : ℝ => x ^ k) (mu r))
    (hMpos : ∀ r, 0 < mean (mu r)) (hSpos : ∀ r, 0 < sbMean (mu r)) :
    Tendsto (fun r : ℝ => SwarmM1.sbProb (mu r) (hmu r)
      (by simpa only [pow_one] using hint r 1) (hMpos r)) atTop
      (𝓝 (Measure.toProbabilityMeasure PercLib.CriticalLRP.Anchor.Qinf)) := by
  exact @SwarmM4.tendsto_toProbabilityMeasure_Qinf (fun r : ℝ => sizeBiasedLaw (mu r))
    (fun r => (SwarmM1.sbProb (mu r) (hmu r)
      (by simpa only [pow_one] using hint r 1) (hMpos r)).2)
    (fun r => sizeBiasedLaw_Iio_zero (hmu r) (hSpos r))
    (fun r k => SwarmM1.integrable_pow_sizeBiasedLaw k (hmu r) (hMpos r) (hSpos r)
      (hint r (k + 1)))
    (fun k => tendsto_integral_pow_sizeBiasedLaw_of_variable_moments
      h hA hc hmu hMpos hSpos k)

/-- Canonical-source specialization. The hypothesis is the real all-order
critical-dimensional moment asymptotic (I.1.16) for the actual cutoff cluster
moments, not an assumed tail, inverse map, or scaling limit. -/
theorem model_tendsto_Qinf_of_variable_moments
    (M : SourceModelData) (A : ℝ → ℝ) (hA : ∀ r, 0 < A r)
    (hβ : 0 < (M.betaCrit : ℝ)) (hnePow : SwarmM1.MomentFinite M)
    (h : ∀ p : ℕ, 1 ≤ p → Tendsto (fun r : ℝ => (M.cutMoment p r).toReal /
      I116rhs M A p r) atTop (𝓝 1)) :
    Tendsto (SwarmM1.modelSB M hnePow) atTop
      (𝓝 (Measure.toProbabilityMeasure PercLib.CriticalLRP.Anchor.Qinf)) := by
  have hc : 0 < M.α / (M.betaCrit : ℝ) := div_pos M.hα hβ
  have hvar : ∀ k : ℕ, Tendsto (fun r : ℝ =>
      (∫ x, x ^ (k + 1) ∂(volumeLaw (I17.cutProb M r) (0 : M.V))) /
        ((oddFact k : ℝ) * (A r) ^ k * (M.α / (M.betaCrit : ℝ)) *
          r ^ (((2 * k + 1 : ℕ) : ℝ) * M.α))) atTop (𝓝 1) := by
    intro k
    have hk := h (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
    refine hk.congr' (Filter.Eventually.of_forall fun r => ?_)
    symm
    dsimp only
    rw [SmxM7.integral_pow_volumeLaw_eq (I17.cutProb M r) (0 : M.V) (k + 1)
      (hnePow r (k + 1))]
    have hmom : (∫⁻ ω, (clusterVol ω (0 : M.V)) ^ (k + 1)
        ∂(edgeMeasure (I17.cutProb M r))) = M.cutMoment (k + 1) r := by
      rw [SourceModelData.cutMoment, M.cutLaw_eq_edgeMeasure]
      rfl
    rw [hmom]
    have hexp : (2 * ((k + 1 : ℕ) : ℝ) - 1) * M.α =
        (((2 * k + 1 : ℕ)) : ℝ) * M.α := by
      have he : ((2 * k + 1 : ℕ) : ℝ) = 2 * ((k + 1 : ℕ) : ℝ) - 1 := by
        push_cast
        ring
      rw [he]
    have hMk : VolumeMoments.M (k + 1 - 1) = oddFact k := rfl
    have hMk2 : VolumeMoments.M k = oddFact k := rfl
    simp only [I116rhs, hMk2, hexp, Nat.add_sub_cancel]
  have hEpos : ∀ r : ℝ, 0 < mean (volumeLaw (I17.cutProb M r) (0 : M.V)) := fun r => by
    have h1 := SwarmM1.one_le_mean_volumeLaw (I17.cutProb M r) (0 : M.V) (by
      simpa only [pow_one] using hnePow r 1)
    linarith
  have hSpos : ∀ r : ℝ, 0 < sbMean (volumeLaw (I17.cutProb M r) (0 : M.V)) := fun r =>
    SwarmM1.sbMean_pos_volumeLaw (I17.cutProb M r) (0 : M.V)
      (by simpa only [pow_one] using
        SwarmM1.integrable_pow_volumeLaw (I17.cutProb M r) (0 : M.V) 1 (hnePow r 1))
      (SwarmM1.integrable_pow_volumeLaw (I17.cutProb M r) (0 : M.V) 2 (hnePow r 2))
      (SwarmM1.one_le_mean_volumeLaw (I17.cutProb M r) (0 : M.V) (by
        simpa only [pow_one] using hnePow r 1))
  have hint : ∀ (r : ℝ) (k : ℕ),
      Integrable (fun x : ℝ => x ^ k) (volumeLaw (I17.cutProb M r) (0 : M.V)) := fun r k =>
    SwarmM1.integrable_pow_volumeLaw (I17.cutProb M r) (0 : M.V) k (hnePow r k)
  exact tendsto_sizeBiasedLaw_Qinf_of_variable_moments
    (inst := fun r => isProbabilityMeasure_volumeLaw (I17.cutProb M r) (0 : M.V))
    hvar hA hc (fun r => volumeLaw_Iio_zero _ _) hint hEpos hSpos

end PercLib.CriticalLRP.CriticalDimension

set_option linter.hashCommand false
#print axioms PercLib.CriticalLRP.CriticalDimension.tendsto_mean_of_variable_moments
#print axioms PercLib.CriticalLRP.CriticalDimension.tendsto_secMoment_of_variable_moments
#print axioms PercLib.CriticalLRP.CriticalDimension.tendsto_sbMean_of_variable_moments
#print axioms
  PercLib.CriticalLRP.CriticalDimension.tendsto_integral_pow_sizeBiasedLaw_of_variable_moments
#print axioms PercLib.CriticalLRP.CriticalDimension.tendsto_sizeBiasedLaw_Qinf_of_variable_moments
#print axioms PercLib.CriticalLRP.CriticalDimension.model_tendsto_Qinf_of_variable_moments
