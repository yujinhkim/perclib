module

public import PercLib.CriticalLRP.LevyAnalysis.LevyTransition.SourceNorm.Displacement.Defs

/-!
# Characterization of the source displacement objects

This file proves the definition-level interfaces for the distinguished objects in
`Defs.lean`.  Cluster scaling convergence is deliberately not a premise or conclusion.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.unusedSectionVars false

open MeasureTheory Metric Set Filter ProbabilityTheory
open Module Complex
open scoped ENNReal NNReal Topology Pointwise BigOperators MeasureTheory

namespace PercLib.CriticalLRP.LevyAnalysis

open PercLib.CriticalLRP.Orchestration
open scoped Matrix MatrixOrder RealInnerProductSpace

variable (M : SourceModelData)

local instance : Nonempty (Fin M.d) := ⟨⟨0, M.hd⟩⟩

/-- The stable scale is literally `r`, without passing through `toReal`. -/
theorem sourceScaleE_of_alpha_lt {r : ℝ} (hα2 : M.α < 2) :
    sourceScaleE M r = ENNReal.ofReal r := by
  simp [sourceScaleE, hα2]

/-- The Gaussian scale is the extended-nonnegative square root of `xi2sq`. -/
theorem sourceScaleE_of_alpha_ge {r : ℝ} (hα2 : 2 ≤ M.α) :
    sourceScaleE M r = (Orchestration.M2.xi2sq M r) ^ (1 / 2 : ℝ) := by
  simp [sourceScaleE, not_lt_of_ge hα2]

/-- Squaring the extended-nonnegative Gaussian scale recovers `xi2sq`, including at zero and
infinity. -/
theorem sourceScaleE_sq_of_alpha_ge {r : ℝ} (hα2 : 2 ≤ M.α) :
    (sourceScaleE M r) ^ 2 = Orchestration.M2.xi2sq M r := by
  rw [sourceScaleE_of_alpha_ge M hα2, ← ENNReal.rpow_natCast,
    ← ENNReal.rpow_mul]
  norm_num

/-- A source covariance limit is unique, independently of the chosen regime witness. -/
theorem sourceGaussianRegime_covariance_unique {M : SourceModelData}
    (G G' : SourceGaussianRegime M) : G.covariance = G'.covariance := by
  exact tendsto_nhds_unique G.tendsto_normalizedCovariance
    G'.tendsto_normalizedCovariance

/-- The stable distinguished law has precisely the source exponential-time characteristic
function of the literal source-norm `Pi_1` process. -/
theorem charFun_sourceStableDisplacementLaw (hα2 : M.α < 2)
    (u : EuclideanSpace ℝ (Fin M.d)) :
    charFun (sourceStableDisplacementLaw M hα2 :
      Measure (EuclideanSpace ℝ (Fin M.d))) u =
        ((1 + levyPsi (sourceModelPiOne M) u : ℝ) : ℂ)⁻¹ := by
  let hPi := sourceModelPiOne_levyMeasure M hα2
  let hsymm := sourceModelPiOne_symm M
  change charFun (expOne.bind (fun t : ℝ =>
    (levyTransition (sourceModelPiOne M) hPi hsymm t.toNNReal :
      Measure (EuclideanSpace ℝ (Fin M.d))))) u = _
  exact charFun_expOne_bind_levyTransition (sourceModelPiOne M) hPi hsymm u

/-- The Gaussian distinguished law has precisely the source covariance characteristic
function; the covariance is the matrix identified by `SourceGaussianRegime`. -/
theorem charFun_sourceGaussianDisplacementLaw {M : SourceModelData}
    (G : SourceGaussianRegime M) (u : EuclideanSpace ℝ (Fin M.d)) :
    charFun (sourceGaussianDisplacementLaw G :
      Measure (EuclideanSpace ℝ (Fin M.d))) u =
        (1 + ((inner ℝ
          ((Matrix.toEuclideanCLM (n := Fin M.d) (𝕜 := ℝ) G.covariance) u) u : ℝ) : ℂ) /
            2)⁻¹ := by
  exact charFun_expGaussianMixture_multivariateGaussian_zero
    G.covariance_posDef.posSemidef u

/-- Characteristic-function uniqueness identifies every stable source law with the explicit
exponential mixture, independently of any classical choice used to construct another one. -/
theorem eq_sourceStableDisplacementLaw_of_charFun (hα2 : M.α < 2)
    (ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin M.d)))
    (hν : ∀ u : EuclideanSpace ℝ (Fin M.d),
      charFun (ν : Measure (EuclideanSpace ℝ (Fin M.d))) u =
        ((1 + levyPsi (sourceModelPiOne M) u : ℝ) : ℂ)⁻¹) :
    ν = sourceStableDisplacementLaw M hα2 := by
  exact eq_of_charFun_levy (sourceModelPiOne M) hν
    (charFun_sourceStableDisplacementLaw M hα2)

/-- Characteristic-function uniqueness likewise identifies every Gaussian source law with
the explicit exponential-Gaussian mixture for the same source covariance. -/
theorem eq_sourceGaussianDisplacementLaw_of_charFun {M : SourceModelData}
    (G : SourceGaussianRegime M) (ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin M.d)))
    (hν : ∀ u : EuclideanSpace ℝ (Fin M.d),
      charFun (ν : Measure (EuclideanSpace ℝ (Fin M.d))) u =
        (1 + ((inner ℝ
          ((Matrix.toEuclideanCLM (n := Fin M.d) (𝕜 := ℝ) G.covariance) u) u : ℝ) : ℂ) /
            2)⁻¹) : ν = sourceGaussianDisplacementLaw G := by
  exact eq_expGaussianMixture_multivariateGaussian_zero_of_charFun
    G.covariance_posDef.posSemidef ν hν

/-- The stable distinguished law is symmetric. -/
theorem sourceStableDisplacementLaw_symm (hα2 : M.α < 2) :
    Measure.map (fun x : EuclideanSpace ℝ (Fin M.d) => -x)
      (sourceStableDisplacementLaw M hα2 : Measure (EuclideanSpace ℝ (Fin M.d))) =
        (sourceStableDisplacementLaw M hα2 :
          Measure (EuclideanSpace ℝ (Fin M.d))) := by
  apply map_neg_eq_self_of_charFun_real
  intro u
  rw [charFun_sourceStableDisplacementLaw M hα2 u]
  have hre : ((Complex.ofReal (1 + levyPsi (sourceModelPiOne M) u))⁻¹).re =
      (1 + levyPsi (sourceModelPiOne M) u)⁻¹ := by
    rw [← Complex.ofReal_inv, Complex.ofReal_re]
  rw [hre, ← Complex.ofReal_inv]

/-- The Gaussian distinguished law is symmetric. -/
theorem sourceGaussianDisplacementLaw_symm {M : SourceModelData}
    (G : SourceGaussianRegime M) :
    Measure.map (fun x : EuclideanSpace ℝ (Fin M.d) => -x)
      (sourceGaussianDisplacementLaw G : Measure (EuclideanSpace ℝ (Fin M.d))) =
        (sourceGaussianDisplacementLaw G :
          Measure (EuclideanSpace ℝ (Fin M.d))) := by
  apply map_neg_eq_self_of_charFun_real
  intro u
  rw [charFun_sourceGaussianDisplacementLaw G u]
  let q : ℝ := inner ℝ
    ((Matrix.toEuclideanCLM (n := Fin M.d) (𝕜 := ℝ) G.covariance) u) u
  have hq : (1 + (q : ℂ) / 2) = ((1 + q / 2 : ℝ) : ℂ) := by
    push_cast
    ring
  change (1 + (q : ℂ) / 2)⁻¹ = (((1 + (q : ℂ) / 2)⁻¹).re : ℂ)
  rw [hq, ← Complex.ofReal_inv, Complex.ofReal_re]

/-- The two-branch distinguished law is symmetric in either regime. -/
theorem sourceDisplacementLaw_symm {M : SourceModelData}
    (R : SourceDisplacementRegime M) :
    Measure.map (fun x : EuclideanSpace ℝ (Fin M.d) => -x)
      (sourceDisplacementLaw R : Measure (EuclideanSpace ℝ (Fin M.d))) =
        (sourceDisplacementLaw R : Measure (EuclideanSpace ℝ (Fin M.d))) := by
  cases R with
  | stable h => exact sourceStableDisplacementLaw_symm M h
  | gaussian G => exact sourceGaussianDisplacementLaw_symm G

/-- **Stable branch of Lemma I.5.17 for the distinguished law.** -/
theorem sourceStableDisplacementLaw_ac (hα2 : M.α < 2) :
    (sourceStableDisplacementLaw M hα2 :
      Measure (EuclideanSpace ℝ (Fin M.d))) ≪ volume := by
  let hPi := sourceModelPiOne_levyMeasure M hα2
  let hsymm := sourceModelPiOne_symm M
  change expOne.bind (fun t : ℝ =>
    (levyTransition (sourceModelPiOne M) hPi hsymm t.toNNReal :
      Measure (EuclideanSpace ℝ (Fin M.d)))) ≪ volume
  apply expOne_bind_levyTransition_absolutelyContinuous_of_pos volume _
  intro t ht
  exact sourceNormPiOne_levyTransition_absolutelyContinuous_of_pos volume
    (sourceModelRadius_zero M) (sourceModelRadius_nonneg M)
    (sourceModelRadius_continuous M) (fun _ hx => sourceModelRadius_pos M hx)
    (sourceModelRadius_hom M) (sourceModelRadius_neg M) M.hα hα2 ht

/-- **Gaussian branch of Lemma I.5.17 for the distinguished law.** -/
theorem sourceGaussianDisplacementLaw_ac {M : SourceModelData}
    (G : SourceGaussianRegime M) :
    (sourceGaussianDisplacementLaw G : Measure (EuclideanSpace ℝ (Fin M.d))) ≪ volume := by
  exact expGaussianMixture_multivariateGaussian_zero_absolutelyContinuous
    G.covariance_posDef

/-- **Lemma I.5.17 for the distinguished two-branch law.** -/
theorem sourceDisplacementLaw_ac {M : SourceModelData}
    (R : SourceDisplacementRegime M) :
    (sourceDisplacementLaw R : Measure (EuclideanSpace ℝ (Fin M.d))) ≪ volume := by
  cases R with
  | stable h => exact sourceStableDisplacementLaw_ac M h
  | gaussian G => exact sourceGaussianDisplacementLaw_ac G

/-- The canonical density is measurable. -/
theorem measurable_sourceDisplacementDensity {M : SourceModelData}
    (R : SourceDisplacementRegime M) : Measurable (sourceDisplacementDensity R) := by
  exact Measure.measurable_rnDeriv _ _

/-- The canonical density integrates back to the distinguished displacement law. -/
theorem withDensity_sourceDisplacementDensity {M : SourceModelData}
    (R : SourceDisplacementRegime M) :
    volume.withDensity (sourceDisplacementDensity R) =
      (sourceDisplacementLaw R : Measure (EuclideanSpace ℝ (Fin M.d))) := by
  exact Measure.withDensity_rnDeriv_eq _ _ (sourceDisplacementLaw_ac R)

/-- The explicit stable law does not depend on the proof of the regime inequality. -/
theorem sourceStableDisplacementLaw_proof_independent (h h' : M.α < 2) :
    sourceStableDisplacementLaw M h = sourceStableDisplacementLaw M h' := by
  rfl

/-- The Gaussian law depends on the source regime only through its identified covariance. -/
theorem sourceGaussianDisplacementLaw_eq_of_covariance_eq {M : SourceModelData}
    {G G' : SourceGaussianRegime M} (h : G.covariance = G'.covariance) :
    sourceGaussianDisplacementLaw G = sourceGaussianDisplacementLaw G' := by
  apply ProbabilityMeasure.toMeasure_injective
  change expGaussianMixture (multivariateGaussian 0 G.covariance) =
    expGaussianMixture (multivariateGaussian 0 G'.covariance)
  rw [h]

/-- Any two complete Gaussian source-regime witnesses give the same distinguished law. -/
theorem sourceGaussianDisplacementLaw_regime_independent {M : SourceModelData}
    (G G' : SourceGaussianRegime M) :
    sourceGaussianDisplacementLaw G = sourceGaussianDisplacementLaw G' := by
  exact sourceGaussianDisplacementLaw_eq_of_covariance_eq
    (sourceGaussianRegime_covariance_unique G G')

/-
SOURCE_COMPARISON (Hutchcroft, arXiv:2508.18807v1, Definition I.5.16,
Lemma I.5.17; covariance introduced in Proposition I.5.2):

* `sourceScaleE` is exactly `r` for `alpha < 2` and the extended-nonnegative square root
  of `Orchestration.M2.xi2sq` for `alpha >= 2`.  The latter is
  `gyrationMoment / cutMoment 1`, so no infinite cluster moment is sent to real zero.
* `SourceDisplacementRegime` has only the source's two alternatives.  A Gaussian regime
  supplies `Sigma`, `2 <= alpha`, `Sigma.PosDef`, eventual finiteness of the gyration
  numerator, and convergence of the actual `normalizedCutoffCovariance` matrices to that
  same `Sigma`.  These are the remaining model inlets for the source covariance promised
  by Proposition I.5.2.  A stable regime supplies only `alpha < 2`; it has no arbitrary
  covariance parameter.
* `sourceStableDisplacementLaw` is the explicit `Exp(1)` mixture of the fixed-time laws
  for the literal source-norm `Pi_1` accepted from the arbitrary-norm packet.
  `sourceGaussianDisplacementLaw` is the explicit `Exp(1)`-Gaussian mixture for the
  identified `Sigma`.  Neither law is obtained by choosing an existential witness.
* The characteristic-function theorems retain the exact `Pi_1` and `Sigma`.  The uniqueness
  theorems identify any other law with the same characteristic function with the explicit
  choice.  Covariance-limit uniqueness and proof independence rule out hidden dependence
  on source witnesses.  Both branches are symmetric and Lebesgue-AC; `kappa` is their
  canonical measurable Radon--Nikodym derivative.
* This completes the object-definition interface conditionally on the stated source-model
  inlets.  It does not prove those covariance inlets from the abstract `SourceModelData`,
  nor does it prove convergence of the rescaled size-biased cluster point.  The latter is
  the separate assertion of Propositions I.5.14/I.5.22 and is not needed for Lemma I.5.17.
  No cadlag process, CRT, Bessel density formula, or percolation convergence is introduced.
-/

#print axioms sourceScaleE_of_alpha_lt
#print axioms sourceScaleE_of_alpha_ge
#print axioms sourceScaleE_sq_of_alpha_ge
#print axioms sourceGaussianRegime_covariance_unique
#print axioms charFun_sourceStableDisplacementLaw
#print axioms charFun_sourceGaussianDisplacementLaw
#print axioms eq_sourceStableDisplacementLaw_of_charFun
#print axioms eq_sourceGaussianDisplacementLaw_of_charFun
#print axioms sourceStableDisplacementLaw_symm
#print axioms sourceGaussianDisplacementLaw_symm
#print axioms sourceDisplacementLaw_symm
#print axioms sourceStableDisplacementLaw_ac
#print axioms sourceGaussianDisplacementLaw_ac
#print axioms sourceDisplacementLaw_ac
#print axioms measurable_sourceDisplacementDensity
#print axioms withDensity_sourceDisplacementDensity
#print axioms sourceStableDisplacementLaw_proof_independent
#print axioms sourceGaussianDisplacementLaw_eq_of_covariance_eq
#print axioms sourceGaussianDisplacementLaw_regime_independent

end PercLib.CriticalLRP.LevyAnalysis
