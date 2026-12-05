module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I52CaseOne.Interface
public import PercLib.CriticalLRP.Analysis.GyrationMoments.I513.LogErrorCorrection.Main
public import PercLib.CriticalLRP.Analysis.GyrationMoments.I54.BoundaryODE

/-! # Inputs for the uniform four-regime assembly of Lemma I.5.7

`DirectionalGyrationLower` is the static directional-versus-radial second-moment
comparison in the inline display (I.5.13) of the source proof. It contains no
derivative, asymptotic ODE, or target conclusion. The eventual formulation is
the large-radius correction used throughout the reviewed I.5.8/I.5.13 packages;
for a fixed nonzero direction, homogeneous scaling gives the present arbitrary
constant from the source's unit-vector comparison.
-/

set_option autoImplicit false
set_option linter.style.longLine false

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal Topology

namespace PercLib.CriticalLRP.I57Uniform

open PercLib.CriticalLRP Orchestration

/-- The source's directional lower second-moment comparison, on the corrected
large-radius domain. The constant is allowed to depend on the model and on the
fixed nonzero direction, as in the source's `succeq` notation. -/
def DirectionalGyrationLower (M : SourceModelData) (u : Fin M.d → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ r : ℝ in atTop,
    c * (M2.gyrationMoment M r).toReal ≤
      (M2.displacementMoment M 1 r u).toReal

end PercLib.CriticalLRP.I57Uniform
