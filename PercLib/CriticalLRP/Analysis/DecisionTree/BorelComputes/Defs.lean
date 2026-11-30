/-
The halting-delay witness from the accepted `.ultramath/smx3b3o7d/m1/UnboundedHalting.lean`.
-/
module
public import PercLib.CriticalLRP.Analysis.SecondMomentCase3.CriticalVolumeTail.Entropy.InfiniteInstance

/-! # A configuration with one late open edge in the canonical star -/

set_option autoImplicit false

@[expose] public section

namespace LRP.ClusterReveal.BorelCompute.StarWitness

open LRP.Reveal.Inf

/-- The single-open-edge configuration, as an update of the all-closed star. -/
abbrev oneOpen (j : ℕ) : ℕ → Bool :=
  Function.update LRP.Reveal.Inf.starClosed j true

end LRP.ClusterReveal.BorelCompute.StarWitness
