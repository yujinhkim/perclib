/-
# Lemma I.5.8: genuine two-cluster covariance and weighted connected majorants

Definitions for the separated-minus-independent cross terms and their nonnegative
majorants at the actual normalized cutoff law.  The signed terms are real `tsum`s;
all dominating quantities are `ℝ≥0∞`, so no cancellation of infinite quantities is
built into the definitions.
-/
module

public import PercLib.CriticalLRP.Correlation.HgapClusterWeights
public import PercLib.CriticalLRP.Analysis.GyrationMoments.I58Cancellation.Basic
public import PercLib.CriticalLRP.Analysis.GyrationMoments.I58MomentInputs.Basic

/-! Definitions for the genuine separated covariance and its nonnegative connected majorants. -/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.hashCommand false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

@[expose] public section

noncomputable section

open MeasureTheory Measure Finset Filter
open scoped ENNReal NNReal Topology

namespace PercLib.CriticalLRP.I58Covariance

open PercLib.CriticalLRP Orchestration
open PercLib.CriticalLRP.I58FluxTransport

/-- The second spatial moment on `K_o ∩ W`, with no finiteness assumption on the
cluster or on `W`. -/
noncomputable def spatialMomentInENN {V : Type*} (q : V → ℝ) (o : V) (W : Set V)
    (ω : Config V) : ℝ≥0∞ :=
  ∑' x : V, ((Percolation.Bond.cluster ω o) ∩ W).indicator
    (fun x => ENNReal.ofReal (q x)) x

namespace SourceModelData

variable (M : SourceModelData)

/-- The source's per-triple covariance `P(0↔x ↮ y↔z) - P(0↔x)P(y↔z)` at the
actual separated-cluster event. -/
noncomputable def cutCov (r : ℝ) (x y z : M.V) : ℝ :=
  (M.cutLaw r).real (pairDisjSet (0 : M.V) x y z) -
    M.cutTwoPoint r 0 x * M.cutTwoPoint r y z

/-- The signed T3 covariance sum, with the independent-product part removed by
`independentT3_eq_zero`. -/
noncomputable def crossT3 (r : ℝ) (u : Fin M.d → ℝ) (y : M.V) : ℝ :=
  ∑' x, ∑' z, cutCov M r x y z * (dotR u x * dotR u (z - y))

/-- The signed T4 covariance sum, with the independent-product part removed by
`independentT4_eq_zero`. -/
noncomputable def crossT4 (r : ℝ) (u : Fin M.d → ℝ) (y : M.V) : ℝ :=
  ∑' x, ∑' z, cutCov M r x y z * (dotR u x * dotR u y)

/-- Absolute T3 summands.  This is a majorant, not a replacement for `crossT3`. -/
noncomputable def absCrossT3 (r : ℝ) (u : Fin M.d → ℝ) (y : M.V) : ℝ≥0∞ :=
  ∑' x, ∑' z, ENNReal.ofReal |cutCov M r x y z * (dotR u x * dotR u (z - y))|

/-- Absolute T4 summands. -/
noncomputable def absCrossT4 (r : ℝ) (u : Fin M.d → ℝ) (y : M.V) : ℝ≥0∞ :=
  ∑' x, ∑' z, ENNReal.ofReal |cutCov M r x y z * (dotR u x * dotR u y)|

/-- The four-point connected majorant weighted by `q(x)`. -/
noncomputable def connectedX (r : ℝ) (u : Fin M.d → ℝ) (y : M.V) : ℝ≥0∞ :=
  ∑' x, ∑' z, M.cutLaw r (pairAllSet (0 : M.V) x y z) * qWeight u x

/-- The four-point connected majorant weighted by `q(z-y)`. -/
noncomputable def connectedZ (r : ℝ) (u : Fin M.d → ℝ) (y : M.V) : ℝ≥0∞ :=
  ∑' x, ∑' z, M.cutLaw r (pairAllSet (0 : M.V) x y z) * qWeight u (z - y)

/-- The four-point connected majorant weighted by `q(y)`. -/
noncomputable def connectedY (r : ℝ) (u : Fin M.d → ℝ) (y : M.V) : ℝ≥0∞ :=
  ∑' x, ∑' z, M.cutLaw r (pairAllSet (0 : M.V) x y z) * qWeight u y

end SourceModelData
end PercLib.CriticalLRP.I58Covariance
