module

public import PercLib.CriticalLRP.LevyAnalysis.LevyTransition.SourceNorm.Displacement.Defs

/-!
# Unit trace for the source Gaussian regime

The normalized cutoff covariance has unit trace actually, not merely toward
a positive-definite matrix selected arbitrarily.
-/

set_option autoImplicit false
set_option linter.hashCommand false

open Filter MeasureTheory
open scoped Topology

@[expose] public section

namespace PercLib.CriticalLRP.LevyAnalysis

open PercLib.CriticalLRP.Orchestration

/-- The source covariance has unit trace. Positive-definiteness of the limit
forces the gyration normalizer itself to be eventually nonzero, after which
`trace_eq_one_of_tendsto_normalizedCutoffCovariance` applies. -/
theorem sourceGaussianRegime_covariance_trace {M : SourceModelData}
    (G : SourceGaussianRegime M) : G.covariance.trace = 1 := by
  let _ : Nonempty (Fin M.d) := ⟨⟨0, M.hd⟩⟩
  have ht : Tendsto (fun r => (Orchestration.M2.normalizedCutoffCovariance M r).trace)
      atTop (𝓝 G.covariance.trace) :=
    (continuous_id.matrix_trace.tendsto G.covariance).comp G.tendsto_normalizedCovariance
  have hpos : ∀ᶠ r in atTop, (Orchestration.M2.gyrationMoment M r).toReal ≠ 0 := by
    filter_upwards [G.eventually_gyration_ne_top,
      ht.eventually (eventually_gt_nhds G.covariance_posDef.trace_pos)] with r _ htr
    intro hz
    have hzero : (Orchestration.M2.normalizedCutoffCovariance M r).trace = 0 := by
      simp [Orchestration.M2.normalizedCutoffCovariance, hz]
    linarith
  exact Orchestration.M2.trace_eq_one_of_tendsto_normalizedCutoffCovariance M
    G.tendsto_normalizedCovariance G.eventually_gyration_ne_top hpos

#print axioms sourceGaussianRegime_covariance_trace

end PercLib.CriticalLRP.LevyAnalysis
