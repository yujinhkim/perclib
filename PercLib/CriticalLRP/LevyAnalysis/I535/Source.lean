/-
Identification with production source displacement objects and two-regime local-L1 statement.
-/

module

public import PercLib.CriticalLRP.LevyAnalysis.I535.Local
public import PercLib.CriticalLRP.LevyAnalysis.LevyTransition.SourceNorm.Displacement.Basic

/-!
# The actual two-regime source displacement density and Lemma I.5.35.
-/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.unusedSectionVars false

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter ProbabilityTheory
open Module Complex Asymptotics
open scoped ENNReal NNReal Topology Pointwise BigOperators RealInnerProductSpace
open scoped FourierTransform Matrix MatrixOrder

namespace PercLib.CriticalLRP.LevyAnalysis.I535

open PercLib.CriticalLRP.Orchestration
open PercLib.CriticalLRP.LevyAnalysis

namespace SourceSpace

local instance (M : SourceModelData) : Nonempty (Fin M.d) := ⟨⟨0, M.hd⟩⟩

/-- The production stable source displacement law is the exponential mixture of the transported
source unit-cutoff transitions. -/
theorem sourceStableDisplacementLaw_eq_piOneE_mixture (M : SourceModelData) (hα2 : M.α < 2)
    [Nonempty (Fin M.d)] :
    ∃ ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin M.d)),
      ν = sourceStableDisplacementLaw M hα2 ∧
      (ν : Measure (EuclideanSpace ℝ (Fin M.d))) =
        expOne.bind (fun t : ℝ => (piOneETransition M.S M.hα hα2 t.toNNReal :
          Measure (EuclideanSpace ℝ (Fin M.d)))) := by
  let hPi := piOneE_levy_measure M.S M.hα hα2
  let hsymm := piOneE_symm M.S M.α
  have hκ : Measurable (fun t : ℝ => (piOneETransition M.S M.hα hα2 t.toNNReal :
      Measure (EuclideanSpace ℝ (Fin M.d)))) :=
    measurable_levyTransition_toNNReal (piOneE M.S M.α) hPi hsymm
  let ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin M.d)) :=
    ⟨expOne.bind (fun t : ℝ => (piOneETransition M.S M.hα hα2 t.toNNReal :
      Measure (EuclideanSpace ℝ (Fin M.d)))),
      MeasureTheory.isProbabilityMeasure_bind hκ.aemeasurable
        (ae_of_all _ fun t => (piOneETransition M.S M.hα hα2 t.toNNReal).2)⟩
  refine ⟨ν, ?_, rfl⟩
  apply eq_sourceStableDisplacementLaw_of_charFun M hα2 ν
  intro u
  change charFun (expOne.bind (fun t : ℝ => (piOneETransition M.S M.hα hα2 t.toNNReal :
    Measure (EuclideanSpace ℝ (Fin M.d))))) u = _
  unfold piOneETransition sourceModelPiOne
  rw [← sourceModel_piOneE M]
  exact charFun_expOne_bind_levyTransition (piOneE M.S M.α) hPi hsymm u

/-- The source joint stopped kernel is almost everywhere the production source displacement RN
density. -/
theorem stableKappaEJointDensity_eq_sourceDisplacementDensity
    (M : SourceModelData) (hα2 : M.α < 2) [Nonempty (Fin M.d)] :
    stableKappaEJointDensity M.S M.hα hα2 =ᵐ[volume]
      sourceDisplacementDensity (SourceDisplacementRegime.stable hα2) := by
  obtain ⟨ν, hν, hνmix⟩ := sourceStableDisplacementLaw_eq_piOneE_mixture M hα2
  have hk : volume.withDensity (stableKappaEJointDensity M.S M.hα hα2) =
      (sourceDisplacementLaw (SourceDisplacementRegime.stable hα2) :
        Measure (EuclideanSpace ℝ (Fin M.d))) := by
    rw [withDensity_stableKappaEJointDensity, ← hνmix, hν]
    rfl
  have hac : (sourceDisplacementLaw (SourceDisplacementRegime.stable hα2) :
      Measure (EuclideanSpace ℝ (Fin M.d))) ≪ volume := by
    rw [← hk]
    exact withDensity_absolutelyContinuous _ _
  have hKm : Measurable (stableKappaEJointDensity M.S M.hα hα2) :=
    measurable_stableKappaEJointDensity M.S M.hα hα2
  apply (withDensity_eq_iff_of_sigmaFinite hKm.aemeasurable
    (Measure.measurable_rnDeriv _ _).aemeasurable).mp
  change volume.withDensity (stableKappaEJointDensity M.S M.hα hα2) =
    volume.withDensity ((sourceDisplacementLaw (SourceDisplacementRegime.stable hα2) :
      Measure (EuclideanSpace ℝ (Fin M.d))).rnDeriv volume)
  rw [hk, Measure.withDensity_rnDeriv_eq _ _ hac]

/-- At positive scale, the production stable source kernel agrees with the one used in the
arbitrary-source compact-L1 theorem. -/
theorem stableScaledKappaEReal_eq_sourceStableScaledDisplacementReal_ae
    (M : SourceModelData) (hα2 : M.α < 2) [Nonempty (Fin M.d)]
    {lam : ℝ} (hlam : 0 < lam) :
    stableScaledKappaEReal M.S M.hα hα2 lam =ᵐ[volume]
      sourceStableScaledDisplacementReal M hα2 lam := by
  have hk := stableKappaEJointDensity_eq_sourceDisplacementDensity M hα2
  filter_upwards [(volume.quasiMeasurePreserving_smul
    (inv_ne_zero hlam.ne')).tendsto_ae hk] with x hx
  unfold stableScaledKappaEReal sourceStableScaledDisplacementReal
  unfold stableScaledKappaEJointDensity
  rw [hx]

/-- The actual arbitrary-source stable clause of Lemma I.5.35 for the production source density. -/
theorem lemma_I_5_35_sourceStableDisplacementDensity
    (M : SourceModelData) (hα2 : M.α < 2) (hd : M.α < (M.d : ℝ))
    {D : Set (EuclideanSpace ℝ (Fin M.d))} (hD : IsCompact D) :
    Tendsto (fun lam : ℝ => ∫ x in D,
      |sourceStableScaledDisplacementReal M hα2 lam x -
        stableGreenEReal M.S M.hα hα2 x|) atTop (𝓝 0) := by
  have h := lemma_I_5_35_stable_sourceNorm M.S M.hα hα2 hd hD
  apply Tendsto.congr' _ h
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  have heq := stableScaledKappaEReal_eq_sourceStableScaledDisplacementReal_ae M hα2 hlam
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae heq] with x hx
  rw [hx]

/-- The explicit covariance-transported real kernel is the production Gaussian source density. -/
theorem sourceGaussianDisplacementDensity_eq_transportedKappaReal_ae
    {M : SourceModelData} (G : SourceGaussianRegime M) (hd : 2 < M.d) :
    sourceDisplacementDensity (SourceDisplacementRegime.gaussian G) =ᵐ[volume]
      (fun x => ENNReal.ofReal (transportedKappaReal (matrixCovarianceMap G.covariance)
        (det_sqrt_toEuclideanCLM_ne_zero G.covariance_posDef) x)) := by
  let f := matrixCovarianceMap G.covariance
  let hf := det_sqrt_toEuclideanCLM_ne_zero G.covariance_posDef
  have hreal : Measurable (transportedKappaReal f hf) := by
    unfold transportedKappaReal isoKappaReal
    exact measurable_const.mul ((measurable_isoResolventReal 1).comp
      (covarianceRoot f hf).symm.continuous.measurable)
  apply (withDensity_eq_iff_of_sigmaFinite
    (measurable_sourceDisplacementDensity _).aemeasurable
    hreal.ennreal_ofReal.aemeasurable).mp
  rw [withDensity_sourceDisplacementDensity]
  have hd' : 2 < Fintype.card (Fin M.d) := by simpa using hd
  exact (withDensity_matrixCovarianceKappaReal hd' G.covariance_posDef).symm

/-- At positive scale the production Gaussian source density has the explicit transported
Brownian normalization, including its covariance Jacobian. -/
theorem sourceGaussianScaledDisplacementReal_eq_transportedBrownianScaled_ae
    {M : SourceModelData} (G : SourceGaussianRegime M) (hd : 2 < M.d)
    {lam : ℝ} (hlam : 0 < lam) :
    sourceGaussianScaledDisplacementReal G lam =ᵐ[volume]
      transportedBrownianScaled (matrixCovarianceMap G.covariance)
        (det_sqrt_toEuclideanCLM_ne_zero G.covariance_posDef) lam := by
  let f := matrixCovarianceMap G.covariance
  let hf := det_sqrt_toEuclideanCLM_ne_zero G.covariance_posDef
  have hk := sourceGaussianDisplacementDensity_eq_transportedKappaReal_ae G hd
  filter_upwards [(volume.quasiMeasurePreserving_smul
    (inv_ne_zero hlam.ne')).tendsto_ae hk] with x hx
  have hκ : 0 ≤ transportedKappaReal f hf (lam⁻¹ • x) := by
    unfold transportedKappaReal isoKappaReal
    apply mul_nonneg
    · simp [covarianceDensityFactor]
    · exact isoResolventReal_nonneg 1 _
  unfold sourceGaussianScaledDisplacementReal transportedBrownianScaled
  rw [hx, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hlam.le _), ENNReal.toReal_ofReal hκ]
  simp only [f, Fintype.card_fin]

/-- **Brownian clause of Lemma I.5.35 for the production arbitrary-source density.**
The covariance is the one identified by the source Gaussian regime, every compact set is allowed,
and the density transport carries its exact Jacobian. -/
theorem lemma_I_5_35_sourceGaussianDisplacementDensity
    {M : SourceModelData} (G : SourceGaussianRegime M) (hd : 2 < M.d)
    {D : Set (EuclideanSpace ℝ (Fin M.d))} (hD : IsCompact D) :
    Tendsto (fun lam : ℝ => ∫ x in D,
      |sourceGaussianScaledDisplacementReal G lam x -
        transportedGreenReal (matrixCovarianceMap G.covariance)
          (det_sqrt_toEuclideanCLM_ne_zero G.covariance_posDef) x|) atTop (𝓝 0) := by
  have hd' : 2 < Fintype.card (Fin M.d) := by simpa using hd
  let i : Fin M.d := ⟨0, M.hd⟩
  have h := lemma_I_5_35_covariance_brownian hd' i G.covariance_posDef hD
  apply Tendsto.congr' _ h
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  have heq := sourceGaussianScaledDisplacementReal_eq_transportedBrownianScaled_ae G hd hlam
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae heq] with x hx
  rw [hx]

/-- **Lemma I.5.35 for the production two-regime source displacement density.**
The exponent is `min 2 α`; each branch uses its actual Green kernel and its actual stopped law. -/
theorem lemma_I_5_35_sourceDisplacementDensity
    {M : SourceModelData} (R : SourceDisplacementRegime M)
    (hd : min 2 M.α < (M.d : ℝ))
    {D : Set (EuclideanSpace ℝ (Fin M.d))} (hD : IsCompact D) :
    Tendsto (fun lam : ℝ => ∫ x in D,
      |(match R with
        | .stable h => sourceStableScaledDisplacementReal M h lam x
        | .gaussian G => sourceGaussianScaledDisplacementReal G lam x) -
       (match R with
        | .stable h => stableGreenEReal M.S M.hα h x
        | .gaussian G => transportedGreenReal (matrixCovarianceMap G.covariance)
            (det_sqrt_toEuclideanCLM_ne_zero G.covariance_posDef) x)|)
      atTop (𝓝 0) := by
  cases R with
  | stable h =>
      exact lemma_I_5_35_sourceStableDisplacementDensity M h
        (by simpa [min_eq_right h.le] using hd) hD
  | gaussian G =>
      exact lemma_I_5_35_sourceGaussianDisplacementDensity G
        (by simpa [min_eq_left G.alpha_ge_two] using hd) hD

end SourceSpace

#print axioms SourceSpace.sourceStableDisplacementLaw_eq_piOneE_mixture
#print axioms SourceSpace.stableKappaEJointDensity_eq_sourceDisplacementDensity
#print axioms SourceSpace.stableScaledKappaEReal_eq_sourceStableScaledDisplacementReal_ae
#print axioms SourceSpace.lemma_I_5_35_sourceStableDisplacementDensity
#print axioms SourceSpace.sourceGaussianDisplacementDensity_eq_transportedKappaReal_ae
#print axioms SourceSpace.sourceGaussianScaledDisplacementReal_eq_transportedBrownianScaled_ae
#print axioms SourceSpace.lemma_I_5_35_sourceGaussianDisplacementDensity
#print axioms SourceSpace.lemma_I_5_35_sourceDisplacementDensity

end PercLib.CriticalLRP.LevyAnalysis.I535
