module

public import PercLib.CriticalLRP.LevyAnalysis.LevyTransition.SourceNorm.Basic

open MeasureTheory Metric Set Filter ProbabilityTheory
open Module Complex
open scoped ENNReal NNReal Topology Pointwise BigOperators MeasureTheory

/-!
# Distinguished source objects for Definition I.5.16

The scale is valued in `ℝ≥0∞`; consequently an infinite gyration numerator is not
converted to the real number zero. The Gaussian regime includes the identification
of its covariance with the limit of the concrete normalized cutoff covariances.
-/

@[expose] public section

namespace PercLib.CriticalLRP.LevyAnalysis

open PercLib.CriticalLRP.Orchestration
open scoped Matrix MatrixOrder RealInnerProductSpace

variable (M : SourceModelData)

local instance : Nonempty (Fin M.d) := ⟨⟨0, M.hd⟩⟩

/-- **Definition I.5.16, the scale.**  The second branch is the extended-nonnegative
square root of `xi2sq`, written as an `rpow`; no finiteness or positivity is discarded. -/
noncomputable def sourceScaleE (M : SourceModelData) (r : ℝ) : ℝ≥0∞ :=
  if M.α < 2 then ENNReal.ofReal r
  else (Orchestration.M2.xi2sq M r) ^ (1 / 2 : ℝ)

/-- The source data needed in the Gaussian regime.  This is not an arbitrary covariance
input: `covariance` is proved to be the limit of the paper's concrete `Sigma_r` matrices.
The eventual finiteness premise also prevents the real matrix interface from turning an
infinite gyration moment into zero at large radii. -/
structure SourceGaussianRegime (M : SourceModelData) where
  alpha_ge_two : 2 ≤ M.α
  covariance : Matrix (Fin M.d) (Fin M.d) ℝ
  covariance_posDef : covariance.PosDef
  eventually_gyration_ne_top :
    ∀ᶠ r in atTop, Orchestration.M2.gyrationMoment M r ≠ ⊤
  tendsto_normalizedCovariance :
    Tendsto (Orchestration.M2.normalizedCutoffCovariance M) atTop (𝓝 covariance)

/-- The two alternatives in Definition I.5.16.  A stable regime carries no spurious
Gaussian covariance, while a Gaussian regime carries its complete source identification. -/
inductive SourceDisplacementRegime (M : SourceModelData) where
  | stable (alpha_lt_two : M.α < 2) : SourceDisplacementRegime M
  | gaussian (data : SourceGaussianRegime M) : SourceDisplacementRegime M

/-- The actual source-norm cutoff Lévy measure on the Euclidean Fourier carrier. -/
noncomputable abbrev sourceModelPiOne (M : SourceModelData) :
    Measure (EuclideanSpace ℝ (Fin M.d)) :=
  sourceNormPiOne (sourceModelRadius M) M.α volume

/-- The source cutoff measure satisfies the Lévy integrability condition in the stable
regime. -/
theorem sourceModelPiOne_levyMeasure (M : SourceModelData) (hα2 : M.α < 2) :
    ∫⁻ x, ENNReal.ofReal (min (‖x‖ ^ 2) 1) ∂(sourceModelPiOne M) ≠ ∞ := by
  exact sourceNormPiOne_levy_measure volume (sourceModelRadius_zero M)
    (sourceModelRadius_nonneg M) (sourceModelRadius_continuous M)
    (fun _ hx => sourceModelRadius_pos M hx) (sourceModelRadius_hom M) M.hα hα2

/-- The source cutoff measure is symmetric. -/
theorem sourceModelPiOne_symm (M : SourceModelData) :
    Measure.map (fun x : EuclideanSpace ℝ (Fin M.d) => -x) (sourceModelPiOne M) =
      sourceModelPiOne M := by
  exact sourceNormPiOne_symm volume (sourceModelRadius_continuous M)
    (sourceModelRadius_neg M) M.α

/-- **The distinguished stable displacement law.**  This is the explicit exponential-time
mixture of the fixed-time Lévy laws, not a witness selected from an existence theorem. -/
noncomputable def sourceStableDisplacementLaw (M : SourceModelData) (hα2 : M.α < 2) :
    ProbabilityMeasure (EuclideanSpace ℝ (Fin M.d)) := by
  let hPi := sourceModelPiOne_levyMeasure M hα2
  let hsymm := sourceModelPiOne_symm M
  have hκ : Measurable (fun t : ℝ =>
      (levyTransition (sourceModelPiOne M) hPi hsymm t.toNNReal :
        Measure (EuclideanSpace ℝ (Fin M.d)))) :=
    measurable_levyTransition_toNNReal _ hPi hsymm
  let mix : ProbabilityMeasure (EuclideanSpace ℝ (Fin M.d)) :=
    ⟨expOne.bind (fun t : ℝ =>
      (levyTransition (sourceModelPiOne M) hPi hsymm t.toNNReal :
        Measure (EuclideanSpace ℝ (Fin M.d)))),
      MeasureTheory.isProbabilityMeasure_bind hκ.aemeasurable
        (ae_of_all _ fun t => (levyTransition _ hPi hsymm t.toNNReal).2)⟩
  exact mix

/-- **The distinguished Gaussian/Laplace displacement law.**  It is the explicit
exponential-Gaussian mixture for the covariance identified by `SourceGaussianRegime`. -/
noncomputable def sourceGaussianDisplacementLaw {M : SourceModelData}
    (G : SourceGaussianRegime M) : ProbabilityMeasure (EuclideanSpace ℝ (Fin M.d)) :=
  ⟨expGaussianMixture (multivariateGaussian 0 G.covariance), inferInstance⟩

/-- **Definition I.5.16, the distinguished two-branch displacement law.** -/
noncomputable def sourceDisplacementLaw {M : SourceModelData} :
    SourceDisplacementRegime M → ProbabilityMeasure (EuclideanSpace ℝ (Fin M.d))
  | .stable h => sourceStableDisplacementLaw M h
  | .gaussian G => sourceGaussianDisplacementLaw G

/-- The canonical Radon--Nikodym density `κ` of the distinguished displacement law. -/
noncomputable def sourceDisplacementDensity {M : SourceModelData}
    (R : SourceDisplacementRegime M) : EuclideanSpace ℝ (Fin M.d) → ℝ≥0∞ :=
  (sourceDisplacementLaw R : Measure (EuclideanSpace ℝ (Fin M.d))).rnDeriv volume

end PercLib.CriticalLRP.LevyAnalysis
