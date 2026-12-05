/-
Integrated from member packet `smx9hs04l/m2` after coordinator source review
and independent strict compilation. Detailed source mappings are retained in
the batch documentation. This is PARTIAL support, not a FULL promotion.
-/
module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I54.Basic
public import PercLib.CriticalLRP.Analysis.GyrationMoments.I57HydroMixed.Diagonal

/-! # Exact off-diagonal input for the I.5.4 hydrodynamic boundary

The two predicates in this file name the remaining actual second-window inputs;
they do not replace the source model or truncate any moment.  They are kept in a
`Basic` module so that later theorems can state the dependency without duplicating
the large integral expressions.
-/

set_option autoImplicit false
set_option linter.style.longLine false

@[expose] public section

noncomputable section

open Filter MeasureTheory Topology Set
open scoped ENNReal NNReal BigOperators

namespace PercLib.CriticalLRP.I54Boundary

open PercLib.CriticalLRP Orchestration
open MeasureTheory PercLib.Probability PercLib.Percolation.Bond
open PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS
open PercLib.CriticalLRP.Orchestration.M2

/-- The full second-window limit used by the marginal-Hydro mixed-moment
reduction.  The maximum and all real conversions are exactly those of the
production theorem `mixedSpatialRatio_tendsto_zero_of_secondWindow`. -/
def SecondWindowLimit (M : SourceModelData) (u : Fin M.d → ℝ) : Prop :=
  Tendsto (fun r : ℝ =>
    (∫⁻ ω, clusterVolIn ω (0 : M.V) (M.ball r) ^ 2 *
        spatialMomentENN (fun x => M2.dot (toVec x) u ^ 2) (0 : M.V) ω
      ∂(M.cutLaw r)).toReal /
      (r ^ (4 * M.α) * max (M2.displacementMoment M 1 r u).toReal
        (r ^ 2 * (M.cutMoment 1 r).toReal))) atTop (𝓝 0)

/-- The sharper remaining input after the accepted diagonal decomposition:
only pairwise-distinct rooted indices occur in this weighted four-point sum. -/
def DistinctSecondWindowLimit (M : SourceModelData) (u : Fin M.d → ℝ) : Prop :=
  Tendsto (fun r : ℝ =>
    (∑ y ∈ (M.finite_ball r).toFinset, ∑ z ∈ (M.finite_ball r).toFinset,
      ∑' x : M.V,
        if ((0 : M.V) ≠ y ∧ (0 : M.V) ≠ z ∧ (0 : M.V) ≠ x ∧
          y ≠ z ∧ y ≠ x ∧ z ≠ x) then
            ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
              M.cutLaw r (jointConn (↑({0, y, z, x} : Finset M.V) : Set M.V))
        else 0).toReal /
      (r ^ (4 * M.α) * max (M2.displacementMoment M 1 r u).toReal
        (r ^ 2 * (M.cutMoment 1 r).toReal))) atTop (𝓝 0)

end PercLib.CriticalLRP.I54Boundary
