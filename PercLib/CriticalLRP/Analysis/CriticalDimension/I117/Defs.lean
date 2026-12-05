/-
Theorem I.1.17 support: exact critical-dimension scales and stable spatial law.

The volume moments are those of the actual loop-safe source cutoff.  The stable
spatial density uses the arbitrary normalized source norm, transported to the
standard Euclidean carrier by the identity equivalence.  No canonical
integrated-superprocess excursion measure is defined here.
-/
module

public import PercLib.CriticalLRP.Analysis.CriticalDimension.MomentFactor.Main
public import PercLib.CriticalLRP.LevyAnalysis.LevyTransition.SourceNorm.Basic

/-!
# Exact scales and stable spatial density for Theorem I.1.17

These are source-data definitions only.  The measurable-space and weak-limit
assembly of the integrated superprocess is outside this definitions file.
-/

set_option linter.hashCommand false

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal Topology

namespace PercLib.CriticalLRP.I117

open PercLib.CriticalLRP Orchestration
open PercLib.CriticalLRP.LevyAnalysis

/-- The volume scale `ζ(r) = E_r|K|² / (4 E_r|K|)` of Theorem I.1.17. -/
noncomputable def zeta (M : SourceModelData) (r : ℝ) : ℝ :=
  (1 / 4) * ((M.cutMoment 2 r).toReal / (M.cutMoment 1 r).toReal)

/-- The inverse intensity scale `η(r) = 4 (E_r|K|)² / E_r|K|²` of I.1.17. -/
noncomputable def eta (M : SourceModelData) (r : ℝ) : ℝ :=
  4 * ((M.cutMoment 1 r).toReal ^ 2 / (M.cutMoment 2 r).toReal)

/-- Density of the uncut stable spatial motion in I.1.17, at the actual source
norm. Its scalar prefactor and power are exactly `α/(d+α)` and `-d-α`. -/
noncomputable def stableSpatialDensity (M : SourceModelData) :
    EuclideanSpace ℝ (Fin M.d) → ℝ≥0∞ := fun x =>
  ENNReal.ofReal (M.α / ((M.d : ℝ) + M.α) *
    (sourceModelRadius M x) ^ (-(M.d : ℝ) - M.α))

/-- The uncut stable spatial Lévy measure named by Theorem I.1.17. -/
noncomputable def stableSpatialLevyMeasure (M : SourceModelData) :
    Measure (EuclideanSpace ℝ (Fin M.d)) :=
  volume.withDensity (stableSpatialDensity M)

/-- The stable density is measurable. -/
theorem measurable_stableSpatialDensity (M : SourceModelData) :
    Measurable (stableSpatialDensity M) := by
  unfold stableSpatialDensity
  refine ENNReal.measurable_ofReal.comp (measurable_const.mul ?_)
  exact (measurable_rpow_const' _).comp (sourceModelRadius_continuous M).measurable

/-- The stable spatial Lévy measure is absolutely continuous with respect to
the carrier's Lebesgue measure. -/
theorem stableSpatialLevyMeasure_ac (M : SourceModelData) :
    stableSpatialLevyMeasure M ≪ (volume : Measure (EuclideanSpace ℝ (Fin M.d))) := by
  exact withDensity_absolutelyContinuous _ _

/-- Reflection preserves the source-norm stable density. -/
theorem stableSpatialDensity_neg (M : SourceModelData)
    (x : EuclideanSpace ℝ (Fin M.d)) :
    stableSpatialDensity M (-x) = stableSpatialDensity M x := by
  simp only [stableSpatialDensity, sourceModelRadius_neg]

end PercLib.CriticalLRP.I117

#print axioms PercLib.CriticalLRP.I117.measurable_stableSpatialDensity
#print axioms PercLib.CriticalLRP.I117.stableSpatialLevyMeasure_ac
#print axioms PercLib.CriticalLRP.I117.stableSpatialDensity_neg
