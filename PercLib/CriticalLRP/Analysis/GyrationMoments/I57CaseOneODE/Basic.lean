module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I57CaseOne.Leading
public import PercLib.CriticalLRP.Analysis.GyrationMoments.I57Case1Mixed.Main

/-!
# The assembled Case-1 error for the second directional-moment ODE

The constant `C` is the directional quadratic-to-source-norm comparison supplied
by I.5.8, and `I_u` is the positive source-ball directional integral.  The two
normalization weights are bounded on the eventual Case-1 tail: the ball weight by
`2^(d+1)` and the Riemann weight by `4 / I_u`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

@[expose] public section

noncomputable section

open MeasureTheory Measure Finset Filter Topology Set
open scoped ENNReal NNReal Topology BigOperators

namespace PercLib.CriticalLRP.I57CaseOneODE

open PercLib.CriticalLRP Orchestration
open I513.CoefficientAssembly

/-- The nonnegative Case-1 error dominating the normalized derivative against
`I513.CoefficientAssembly.sourceLeading M u r`.

The first term is the squared-volume/window error, the next two are the mixed
spatial error charged to the two leading terms, and the last two are the exact
source-coefficient replacement errors. -/
def i57CaseOneODEError (M : SourceModelData) (C : ℝ) (u : Fin M.d → ℝ) (r : ℝ) : ℝ :=
  (3 * C * (4 / M2.DirectionalCovariance.sourceBallMoment M.S u)) *
      M.i57FirstVolumeWindowError r +
    (6 * (2 : ℝ) ^ (M.d + 1)) * I57Case1Mixed.Orchestration.SourceModelData.mixedSpatialRatio M u r +
    (6 * (4 / M2.DirectionalCovariance.sourceBallMoment M.S u)) *
      I57Case1Mixed.Orchestration.SourceModelData.mixedSpatialRatio M u r +
    |firstCoefficientError M r| + |secondCoefficientError M u r|

end PercLib.CriticalLRP.I57CaseOneODE
