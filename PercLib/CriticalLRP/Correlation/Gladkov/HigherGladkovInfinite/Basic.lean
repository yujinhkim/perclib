/-
Finite-window events for the native higher-Gladkov limit.
Original formalization for Ultramath `smx7w3hjd`, member `m4`.
-/

module

public import PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.HigherRouteGeometry.Assembly.NativePartition.Basic
public import PercLib.Percolation.Bond.LocalConnectivity

/-!
# Finite-window events for native higher Gladkov

This module contains only the internal joint-connection event used by the
measure-preserving restriction and exhaustion proofs in `Main`.
-/

set_option autoImplicit false

@[expose] public section

namespace PercLib.CriticalLRP.Correlation.Gladkov.Higher

open PercLib.Percolation.Bond

variable {V : Type*}

/-- Joint connection of `A` inside the vertex domain `S`.  If a terminal is
outside `S`, the event is empty.  The existential endpoint form makes the
event monotone in `S` and agrees with `FiniteDFS.jointConn A` in the limit. -/
def internalJointConn (S A : Set V) : Set (Config V) :=
  {ω | ∀ x ∈ A, ∀ y ∈ A, ∃ hx : x ∈ S, ∃ hy : y ∈ S,
    ((PercLib.Percolation.Bond.openGraph ω).induce S).Reachable ⟨x, hx⟩ ⟨y, hy⟩}

end PercLib.CriticalLRP.Correlation.Gladkov.Higher
