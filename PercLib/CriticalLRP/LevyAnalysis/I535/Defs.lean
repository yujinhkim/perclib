/-
Source-norm carrier for the stable part of Lemma I.5.35.
The Euclidean coordinates are retained, but the norm defining the jump cutoffs is the
actual `SourceNormData.ρ`, not a Euclidean replacement.
-/

module

public import PercLib.CriticalLRP.LevyAnalysis.LevyTransition.SourceNorm.Basic
public import PercLib.CriticalLRP.LevyAnalysis.LevyTransition.SourceNorm.Displacement.Basic
public import PercLib.CriticalLRP.LevyAnalysis.LevyTransition.Coercive.Basic

/-!
# The arbitrary source-norm carrier and cutoff data.
-/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.unusedSectionVars false

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter ProbabilityTheory
open Module Complex
open scoped ENNReal NNReal Topology Pointwise BigOperators RealInnerProductSpace

namespace PercLib.CriticalLRP.LevyAnalysis.I535

open PercLib.CriticalLRP.Orchestration

/-- The source coordinate space endowed with its literal source norm. -/
structure SourceSpace {d : ℕ} (_S : SourceNormData d) where
  /-- The underlying real coordinate vector. -/
  ofSource ::
  toVector : Fin d → ℝ

namespace SourceSpace

variable {d : ℕ} (S : SourceNormData d)

/-- The identity equivalence to the source coordinate vectors. -/
def equivVector : SourceSpace S ≃ (Fin d → ℝ) where
  toFun := SourceSpace.toVector
  invFun := SourceSpace.ofSource
  left_inv _ := rfl
  right_inv _ := rfl

instance : AddCommGroup (SourceSpace S) := (equivVector S).addCommGroup

/-- The identity additive equivalence to the source coordinate vectors. -/
def addEquivVector : SourceSpace S ≃+ (Fin d → ℝ) where
  toEquiv := equivVector S
  map_add' _ _ := rfl

instance : Module ℝ (SourceSpace S) := (addEquivVector S).module ℝ

instance : Norm (SourceSpace S) := ⟨fun x => S.ρ x.toVector⟩

/-- The source norm is nonnegative, as follows from its triangle inequality and evenness. -/
theorem rho_nonneg (x : Fin d → ℝ) : 0 ≤ S.ρ x := by
  have h := S.ρ_add_le x (-x)
  rw [add_neg_cancel, S.ρ_zero, S.ρ_neg] at h
  linarith

/-- The norm on `SourceSpace` is the literal source radius. -/
@[simp] theorem norm_toVector (x : SourceSpace S) : ‖x‖ = S.ρ x.toVector := rfl

/-- The core normed-space laws of the literal source norm. -/
theorem normedSpaceCore : NormedSpace.Core ℝ (SourceSpace S) where
  norm_nonneg x := rho_nonneg S x.toVector
  norm_smul c x := by
    change S.ρ (c • x.toVector) = ‖c‖ * S.ρ x.toVector
    rw [S.ρ_smul]
    rfl
  norm_triangle x y := S.ρ_add_le x.toVector y.toVector
  norm_eq_zero_iff x := by
    constructor
    · intro hx
      apply (equivVector S).injective
      by_contra hne
      have hp := S.ρ_pos x.toVector hne
      change S.ρ x.toVector = 0 at hx
      rw [hx] at hp
      exact lt_irrefl 0 hp
    · rintro rfl
      exact S.ρ_zero

instance : NormedAddCommGroup (SourceSpace S) :=
  NormedAddCommGroup.ofCore (normedSpaceCore S)

instance : NormedSpace ℝ (SourceSpace S) := NormedSpace.ofCore (normedSpaceCore S)

instance : MeasurableSpace (SourceSpace S) := borel (SourceSpace S)
instance : BorelSpace (SourceSpace S) := ⟨rfl⟩

/-- The identity linear equivalence from source-radius space to the Euclidean Fourier carrier. -/
def linearEquivEuclidean : SourceSpace S ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun x := (EuclideanSpace.equiv (Fin d) ℝ).symm x.toVector
  invFun x := SourceSpace.ofSource (EuclideanSpace.equiv (Fin d) ℝ x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

instance : FiniteDimensional ℝ (SourceSpace S) :=
  (linearEquivEuclidean S).symm.finiteDimensional

/-- The identity is a continuous linear equivalence in finite dimensions. -/
noncomputable def continuousLinearEquivEuclidean :
    SourceSpace S ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (linearEquivEuclidean S).toContinuousLinearEquiv

instance [Nonempty (Fin d)] : Nontrivial (SourceSpace S) :=
  (linearEquivEuclidean S).toEquiv.nontrivial

/-- Haar measure obtained by transporting Euclidean volume along the identity coordinates. -/
noncomputable def haar : Measure (SourceSpace S) :=
  Measure.map (continuousLinearEquivEuclidean S).symm volume

/-- The transported source Haar measure is genuinely additive Haar. -/
instance [Nonempty (Fin d)] : (haar S).IsAddHaarMeasure :=
  (continuousLinearEquivEuclidean S).symm.isAddHaarMeasure_map volume

/-- The Euclidean closed ball corresponding to the source closed unit ball. -/
theorem preimage_closedBall :
    (continuousLinearEquivEuclidean S).symm ⁻¹' (Metric.closedBall (0 : SourceSpace S) 1) =
      {v : EuclideanSpace ℝ (Fin d) |
        S.ρ (EuclideanSpace.equiv (Fin d) ℝ v) ≤ 1} := by
  ext v
  simp [continuousLinearEquivEuclidean, linearEquivEuclidean, Metric.closedBall,
    dist_zero_right]

/-- The Euclidean open ball corresponding to the source open unit ball. -/
theorem preimage_ball :
    (continuousLinearEquivEuclidean S).symm ⁻¹' (Metric.ball (0 : SourceSpace S) 1) =
      {v : EuclideanSpace ℝ (Fin d) |
        S.ρ (EuclideanSpace.equiv (Fin d) ℝ v) < 1} := by
  ext v
  simp [continuousLinearEquivEuclidean, linearEquivEuclidean, Metric.ball, dist_zero_right]

/-- The canonical Euclidean-to-coordinate map preserves the source unit-ball volume. -/
theorem volume_closed_sourceBall :
    volume {v : EuclideanSpace ℝ (Fin d) |
      S.ρ (EuclideanSpace.equiv (Fin d) ℝ v) ≤ 1} = 1 := by
  have hm : NullMeasurableSet {v : Fin d → ℝ | S.ρ v ≤ 1} volume :=
    (isClosed_le S.ρ_continuous continuous_const).measurableSet.nullMeasurableSet
  have h := ((PiLp.volume_preserving_ofLp (Fin d)).measure_preimage hm).trans
    S.unitBall_volume
  exact h

/-- The closed source unit ball has exactly the normalized Haar mass. -/
theorem haar_closedBall_zero_one [Nonempty (Fin d)] :
    haar S (Metric.closedBall 0 1) = 1 := by
  rw [haar, Measure.map_apply (continuousLinearEquivEuclidean S).symm.continuous.measurable
    measurableSet_closedBall, preimage_closedBall, volume_closed_sourceBall]

/-- The open source unit ball also has mass one: finite-dimensional additive Haar measure
vanishes on spheres. -/
theorem haar_ball_zero_one [Nonempty (Fin d)] :
    haar S (Metric.ball 0 1) = 1 := by
  rw [← haar_closedBall_zero_one S, Measure.addHaar_closedBall_eq_addHaar_ball]

/-- The stably normalized real density of the production source displacement law. -/
noncomputable def sourceStableScaledDisplacementReal (M : SourceModelData) (hα2 : M.α < 2)
    (lam : ℝ) (x : EuclideanSpace ℝ (Fin M.d)) : ℝ :=
  (ENNReal.ofReal (lam ^ (M.α - (M.d : ℝ))) *
    sourceDisplacementDensity (SourceDisplacementRegime.stable hα2) (lam⁻¹ • x)).toReal

/-- The Brownian-normalized real density of the production source displacement law. -/
noncomputable def sourceGaussianScaledDisplacementReal {M : SourceModelData}
    (G : SourceGaussianRegime M) (lam : ℝ) (x : EuclideanSpace ℝ (Fin M.d)) : ℝ :=
  (ENNReal.ofReal (lam ^ (2 - (M.d : ℝ))) *
    sourceDisplacementDensity (SourceDisplacementRegime.gaussian G) (lam⁻¹ • x)).toReal

/-- Scalar dilations of the source open unit ball have the source-normalized mass. -/
theorem haar_ball_zero_one_eq_unitBall [Nonempty (Fin d)] :
    haar S (Metric.ball 0 1) = volume {v : Fin d → ℝ | S.ρ v ≤ 1} := by
  rw [haar_ball_zero_one, S.unitBall_volume]

end SourceSpace

end PercLib.CriticalLRP.LevyAnalysis.I535
