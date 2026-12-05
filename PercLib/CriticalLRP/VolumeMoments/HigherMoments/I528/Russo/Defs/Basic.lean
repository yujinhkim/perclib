module

public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I528.FinitePartition
public import PercLib.CriticalLRP.VolumeMoments.SpatialPivot

/-! # Finite-volume ordered-product observable for the I.5.28 Russo bridge -/

set_option autoImplicit false

@[expose] public section

namespace PercLib.CriticalLRP.I528.FiniteVolume

open PercLib.CriticalLRP
open PercLib.CriticalLRP.FiniteVolume

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {n : ℕ}

/-- The ordered `n`-fold sum of arbitrary weights on a finite-graph cluster.
Unlike the ordinary higher moments, the weights may be signed and may differ at
different indices. -/
noncomputable def clusterWeightMoment (s t : E → V) (q : Fin n → V → ℝ) (o : V)
    (ω : Finset E) : ℝ :=
  finiteWeightSum q (PercLib.CriticalLRP.FiniteVolume.cluster s t ω o)

end PercLib.CriticalLRP.I528.FiniteVolume
