module

public import PercLib.CriticalLRP.Analysis.LatticeConvolution.NormShell

/-!
# Definitions for Proposition I.3.1

The near and far summands of the restored-degree majorant live on the full
source lattice. Neither is a finite-volume approximation to a cluster law.
-/

set_option autoImplicit false

@[expose] public section

open Set
open scoped BigOperators

noncomputable section

namespace PercLib.CriticalLRP.Analysis.I31

open PercLib.CriticalLRP PercLib.CriticalLRP.Orchestration
open CriticalLRPConv

/-- A radius/`r^(-d-α)` majorant supported on the source-norm ball. -/
noncomputable def restorationNear (M : SourceModelData) (A r : ℝ) : M.V → ℝ :=
  (M.ball r).indicator (fun _ => A * r ^ (-(M.d : ℝ) - M.α))

/-- A weighted-kernel majorant supported strictly outside the source ball. -/
noncomputable def restorationFar (M : SourceModelData) (D r : ℝ) : M.V → ℝ :=
  {z : M.V | r < M.S.ρ (toVec z)}.indicator
    (fun z => D * Wt ((M.d : ℝ) + M.α) 0 (M.S.ρ (toVec z)))

/-- Sum of the near-ball and far-tail majorants. -/
noncomputable def restorationMajorant (M : SourceModelData) (A D r : ℝ) : M.V → ℝ :=
  fun z => restorationNear M A r z + restorationFar M D r z

end PercLib.CriticalLRP.Analysis.I31
