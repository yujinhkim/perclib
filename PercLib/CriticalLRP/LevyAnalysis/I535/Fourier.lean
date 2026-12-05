/-
Fourier carrier and exact law transport for the arbitrary source norm.
-/

module

public import PercLib.CriticalLRP.LevyAnalysis.I535.Measure
public import PercLib.CriticalLRP.LevyAnalysis.I535.Basic

/-!
# Fourier geometry and exact transport of the source process laws.
-/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.unusedSectionVars false

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter ProbabilityTheory
open Module Complex
open scoped ENNReal NNReal Topology Pointwise BigOperators RealInnerProductSpace FourierTransform

namespace PercLib.CriticalLRP.LevyAnalysis.I535

open PercLib.CriticalLRP.Orchestration
open PercLib.CriticalLRP.LevyAnalysis


/-- A Haar-density measure is even whenever its density is even.  This version requires only a
normed space, not an inner-product structure. -/
theorem map_neg_withDensity_even
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] [Nontrivial F]
    (μ : Measure F) [μ.IsAddHaarMeasure]
    (f : F → ℝ≥0∞) (hf : ∀ x, f (-x) = f x) (hfm : Measurable f) :
    Measure.map (fun x : F => -x) (μ.withDensity f) = μ.withDensity f := by
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply measurable_neg hs, withDensity_apply _ (measurable_neg hs),
    withDensity_apply _ hs]
  have hstep : ∫⁻ x in (fun x : F => -x) ⁻¹' s, f x ∂μ =
      ∫⁻ x, (s.indicator f) (-x) ∂μ := by
    rw [← lintegral_indicator (measurable_neg hs)]
    apply lintegral_congr
    intro x
    by_cases hx : x ∈ (fun x : F => -x) ⁻¹' s
    · have hx' : -x ∈ s := hx
      rw [indicator_of_mem hx, Set.indicator_of_mem hx', hf]
    · have hx' : -x ∉ s := hx
      rw [indicator_of_notMem hx, Set.indicator_of_notMem hx']
  rw [hstep, ← lintegral_map (f := s.indicator f) (g := fun x : F => -x)
    (hfm.indicator hs) measurable_neg, map_neg_eq_self_haar μ, lintegral_indicator hs]

namespace SourceSpace

variable {d : ℕ} (S : SourceNormData d)

/-- The source radius viewed on the Euclidean Fourier carrier. -/
noncomputable def euclideanRadius (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  S.ρ (EuclideanSpace.equiv (Fin d) ℝ x)

@[simp] theorem euclideanRadius_zero : euclideanRadius S 0 = 0 := by
  simpa [euclideanRadius] using S.ρ_zero

theorem euclideanRadius_nonneg (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ euclideanRadius S x :=
  rho_nonneg S _

theorem euclideanRadius_pos {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    0 < euclideanRadius S x := by
  apply S.ρ_pos
  simpa using (EuclideanSpace.equiv (Fin d) ℝ).injective.ne hx

theorem euclideanRadius_continuous : Continuous (euclideanRadius S) :=
  S.ρ_continuous.comp (EuclideanSpace.equiv (Fin d) ℝ).continuous

theorem euclideanRadius_neg (x : EuclideanSpace ℝ (Fin d)) :
    euclideanRadius S (-x) = euclideanRadius S x := by
  simpa [euclideanRadius] using S.ρ_neg (EuclideanSpace.equiv (Fin d) ℝ x)

theorem euclideanRadius_hom (c : ℝ) (hc : 0 < c) (x : EuclideanSpace ℝ (Fin d)) :
    euclideanRadius S (c • x) = c * euclideanRadius S x := by
  simp only [euclideanRadius, map_smul, S.ρ_smul, abs_of_pos hc]

/-- Dimensions in the source-norm and Euclidean Fourier models agree. -/
theorem finrank_sourceSpace : finrank ℝ (SourceSpace S) = d := by
  rw [(linearEquivEuclidean S).finrank_eq]
  simp

/-- Pushing the source Haar measure forward gives exactly Euclidean volume. -/
theorem map_haar : Measure.map (continuousLinearEquivEuclidean S) (haar S) = volume := by
  rw [haar, Measure.map_map (continuousLinearEquivEuclidean S).continuous.measurable
    (continuousLinearEquivEuclidean S).symm.continuous.measurable]
  simp [Function.comp_def]

/-- Pushforward of a density by a continuous linear equivalence between distinct carriers. -/
theorem map_withDensity_equiv
    {F E : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace F] [BorelSpace F] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure F) (A : F ≃L[ℝ] E) (f : F → ℝ≥0∞) :
    (μ.withDensity f).map A = (μ.map A).withDensity (fun x => f (A.symm x)) := by
  ext s hs
  rw [Measure.map_apply A.continuous.measurable hs,
    withDensity_apply _ (A.continuous.measurable hs), withDensity_apply _ hs]
  let g : E → ℝ≥0∞ := fun x => f (A.symm x)
  have hmp : MeasurePreserving (A : F → E) μ (μ.map A) :=
    ⟨A.continuous.measurable, rfl⟩
  have h := hmp.setLIntegral_comp_preimage_emb A.toHomeomorph.measurableEmbedding g s
  simpa [g] using h

/-- Stable density transported from source-norm space, written directly with the source radius. -/
noncomputable def stableDensity (α : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ENNReal.ofReal (α / ((d : ℝ) + α) *
    euclideanRadius S x ^ (-(d : ℝ) - α))

/-- Cutoff density transported from source-norm space. -/
noncomputable def cutoffDensity (α lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ENNReal.ofReal (α / ((d : ℝ) + α) *
    (euclideanRadius S x ^ (-(d : ℝ) - α) - lam ^ (-(d : ℝ) - α)))

/-- Gap density transported from source-norm space. -/
noncomputable def gapDensity (α lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  stableDensity S α x - cutoffDensity S α lam x

/-- The actual source stable Levy measure on the Fourier carrier. -/
noncomputable def piInfE (α : ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  Measure.map (continuousLinearEquivEuclidean S) (piInf S α)

/-- The actual source cutoff Levy measure on the Fourier carrier. -/
noncomputable def piLamE (α lam : ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  Measure.map (continuousLinearEquivEuclidean S) (piLam S α lam)

/-- The actual source unit-cutoff Levy measure on the Fourier carrier. -/
noncomputable def piOneE (α : ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  Measure.map (continuousLinearEquivEuclidean S) (piOne S α)

/-- The actual source extra-jump measure on the Fourier carrier. -/
noncomputable def piGapE (α lam : ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  Measure.map (continuousLinearEquivEuclidean S) (piGap S α lam)

/-- The transported stable measure has the explicit source-radius density against volume. -/
theorem piInfE_eq_withDensity [Nonempty (Fin d)] (α : ℝ) :
    piInfE S α = volume.withDensity (stableDensity S α) := by
  rw [piInfE, piInf, PiInf, map_withDensity_equiv, map_haar]
  apply congrArg (fun f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ => volume.withDensity f)
  funext x
  simp [stableDensity, levyDensInf, finrank_sourceSpace, euclideanRadius,
    continuousLinearEquivEuclidean, linearEquivEuclidean]

/-- The transported cutoff measure has the explicit source-radius cutoff density. -/
theorem piLamE_eq_withDensity [Nonempty (Fin d)] (α lam : ℝ) :
    piLamE S α lam = volume.withDensity (cutoffDensity S α lam) := by
  rw [piLamE, piLam, PiLam, map_withDensity_equiv, map_haar]
  apply congrArg (fun f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ => volume.withDensity f)
  funext x
  simp [cutoffDensity, levyDensLam, finrank_sourceSpace, euclideanRadius,
    continuousLinearEquivEuclidean, linearEquivEuclidean]

/-- The extra-jump measure has the explicit transported density gap. -/
theorem piGapE_eq_withDensity [Nonempty (Fin d)] (α lam : ℝ) :
    piGapE S α lam = volume.withDensity (gapDensity S α lam) := by
  rw [piGapE, piGap, map_withDensity_equiv, map_haar]
  apply congrArg (fun f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ => volume.withDensity f)
  funext x
  simp only [gapDensity, stableDensity, cutoffDensity, levyDensInf, levyDensLam,
    finrank_sourceSpace]
  rfl

/-- The transported source unit cutoff is literally the production layer-cake definition. -/
theorem piOneE_eq_sourceNorm [Nonempty (Fin d)] {α : ℝ} (hα : 0 < α) :
    piOneE S α = sourceNormPiOne (euclideanRadius S) α volume := by
  rw [piOneE, piOne_eq_sourceNorm S hα, sourceNormPiOne, map_withDensity_equiv, map_haar]
  apply congrArg (fun f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ => volume.withDensity f)
  funext x
  simp [sourceNormPiOneDensity, euclideanRadius, finrank_sourceSpace,
    continuousLinearEquivEuclidean, linearEquivEuclidean]

/-- The source model's already-defined cutoff is exactly the transported source unit cutoff. -/
theorem sourceModel_piOneE (M : SourceModelData) [Nonempty (Fin M.d)] :
    piOneE M.S M.α = sourceNormPiOne (sourceModelRadius M) M.α volume := by
  rw [piOneE_eq_sourceNorm M.S M.hα]
  rfl

/-- Cutoff domination transports to the Fourier carrier. -/
theorem piLamE_le_piInfE [Nonempty (Fin d)] {α lam : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) : piLamE S α lam ≤ piInfE S α := by
  exact Measure.map_mono_of_aemeasurable (piLam_le_piInf S hα hlam)
    (continuousLinearEquivEuclidean S).continuous.aemeasurable

/-- The extra-jump mass is unchanged by the coordinate equivalence. -/
theorem piGapE_univ [Nonempty (Fin d)] {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    piGapE S α lam Set.univ = ENNReal.ofReal (lam ^ (-α)) := by
  rw [piGapE, Measure.map_apply (continuousLinearEquivEuclidean S).continuous.measurable
    MeasurableSet.univ, Set.preimage_univ, piGap_univ S hα hlam]

/-- The exponential-clock and extra-jump rates coincide on the Fourier carrier. -/
theorem piGapE_real_univ [Nonempty (Fin d)] {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    (piGapE S α lam).real Set.univ = lam ^ (-α) := by
  rw [Measure.real_def, piGapE_univ S hα hlam,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hlam.le _)]

/-- The extra-jump measure on the Fourier carrier is finite. -/
theorem piGapE_isFiniteMeasure [Nonempty (Fin d)] {α lam : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) : IsFiniteMeasure (piGapE S α lam) where
  measure_univ_lt_top := by rw [piGapE_univ S hα hlam]; exact ENNReal.ofReal_lt_top

/-- Gap decomposition after transport to Euclidean coordinates. -/
theorem piGapE_add_piLamE [Nonempty (Fin d)] {α lam : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) : piGapE S α lam + piLamE S α lam = piInfE S α := by
  unfold piGapE piLamE piInfE
  rw [← Measure.map_add _ _ (continuousLinearEquivEuclidean S).continuous.measurable,
    piGap_add_piLam S hα hlam]

/-- Negation symmetry is preserved by the identity linear equivalence. -/
theorem map_neg_transport (ν : Measure (SourceSpace S))
    (hν : Measure.map (fun x : SourceSpace S => -x) ν = ν) :
    Measure.map (fun x : EuclideanSpace ℝ (Fin d) => -x)
      (Measure.map (continuousLinearEquivEuclidean S) ν) =
        Measure.map (continuousLinearEquivEuclidean S) ν := by
  have hcomm : (fun x : EuclideanSpace ℝ (Fin d) => -x) ∘
      (continuousLinearEquivEuclidean S) =
      (continuousLinearEquivEuclidean S) ∘ (fun x : SourceSpace S => -x) := by
    funext x
    simp
  rw [Measure.map_map measurable_neg (continuousLinearEquivEuclidean S).continuous.measurable,
    hcomm, ← Measure.map_map (continuousLinearEquivEuclidean S).continuous.measurable
    measurable_neg, hν]

/-- Source stable symmetry on the Fourier carrier. -/
theorem piInfE_symm [Nonempty (Fin d)] (α : ℝ) :
    Measure.map (fun x : EuclideanSpace ℝ (Fin d) => -x) (piInfE S α) = piInfE S α := by
  exact map_neg_transport S (piInf S α) (piInf_symm S α)

/-- Source cutoff symmetry on the Fourier carrier. -/
theorem piLamE_symm [Nonempty (Fin d)] (α lam : ℝ) :
    Measure.map (fun x : EuclideanSpace ℝ (Fin d) => -x) (piLamE S α lam) = piLamE S α lam := by
  exact map_neg_transport S (piLam S α lam) (piLam_symm S α lam)

/-- Source gap symmetry on the Fourier carrier. -/
theorem piGapE_symm [Nonempty (Fin d)] (α lam : ℝ) :
    Measure.map (fun x : EuclideanSpace ℝ (Fin d) => -x) (piGapE S α lam) = piGapE S α lam := by
  apply map_neg_transport
  unfold piGap
  exact (map_neg_withDensity_even (haar S) _ (fun x => by
    simp only [levyDensInf, levyDensLam, norm_neg])
    ((measurable_levyDensInf α).sub (measurable_levyDensLam α lam)))

end SourceSpace

#print axioms SourceSpace.map_haar
#print axioms SourceSpace.piInfE_eq_withDensity
#print axioms SourceSpace.piLamE_eq_withDensity
#print axioms SourceSpace.piOneE_eq_sourceNorm
#print axioms SourceSpace.sourceModel_piOneE
#print axioms SourceSpace.piGapE_real_univ
#print axioms SourceSpace.piGapE_add_piLamE
#print axioms SourceSpace.piInfE_symm

end PercLib.CriticalLRP.LevyAnalysis.I535
