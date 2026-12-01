/-
Copyright (c) 2026 PercLib contributors. Released under Apache 2.0.

A concrete ordered DFS on a five-vertex finite graph for Gladkov's finite-graph
proof (arXiv:2408.08457v2, Section 6.2).  The graph is a rooted triangle
attached by a stem, together with a dead-end side branch visited first.
-/
module

public import PercLib.CriticalLRP.Correlation.Gladkov.SquareAssembly
public import PercLib.Percolation.Bond.Host
public import PercLib.Probability.Exploration.Transcript

/-!
# A five-vertex ordered DFS

The definitions carry the actual stopping routes, the explicit side-branch
backtrack, and an inhomogeneous law on the native bond configuration space.
-/

set_option autoImplicit false

@[expose] public section

namespace PercLib.CriticalLRP.Correlation.Gladkov.DFSFive

attribute [local instance] Classical.propDecidable

open PercLib.Percolation.Bond

/-- Root. -/
def a : Fin 5 := 0
/-- First target. -/
def b : Fin 5 := 1
/-- Second target. -/
def c : Fin 5 := 2
/-- Cut vertex at the far end of the stem. -/
def d : Fin 5 := 3
/-- Dead-end vertex explored before the stem. -/
def u : Fin 5 := 4

/-- Root-to-cut-vertex edge. -/
def stem : Sym2 (Fin 5) := s(a, d)
/-- Cut-vertex-to-first-target edge. -/
def armB : Sym2 (Fin 5) := s(d, b)
/-- Cut-vertex-to-second-target edge. -/
def armC : Sym2 (Fin 5) := s(d, c)
/-- Target-to-target edge. -/
def cross : Sym2 (Fin 5) := s(b, c)
/-- Ordered dead-end branch. -/
def side : Sym2 (Fin 5) := s(a, u)

/-- Exactly the host bonds, with no diagonal bonds included. -/
def hostEdges : Set (Sym2 (Fin 5)) := {stem, armB, armC, cross, side}

/-- The finite host graph. -/
def host : SimpleGraph (Fin 5) := SimpleGraph.fromEdgeSet hostEdges

/-- Five open probabilities, in the order `stem, armB, armC, cross, side`;
every other coordinate, including every diagonal, has probability zero. -/
def profile (p : Fin 5 → unitInterval) : Sym2 (Fin 5) → unitInterval :=
  fun e => if e = stem then p 0 else if e = armB then p 1 else
    if e = armC then p 2 else if e = cross then p 3 else if e = side then p 4 else 0

/-- Uniform probability `1/2` on each of the five host-edge slots. -/
noncomputable def halfParams : Fin 5 → unitInterval := fun _ => ⟨1 / 2, by norm_num⟩

/-- One entry of the explicit DFS execution.  A `backtrack v` entry records
returning from a completed vertex `v` to its parent in the DFS stack. -/
inductive Entry where
  | reveal (e : Sym2 (Fin 5)) (isOpen : Bool)
  | backtrack (v : Fin 5)
  deriving DecidableEq

/-- Reveal one host coordinate in the execution. -/
noncomputable def reveal (ω : Config (Fin 5)) (e : Sym2 (Fin 5)) : Entry :=
  .reveal e (decide (e ∈ ω))

/-- The continuation after the dead-end side branch.  The target order at `d`
is `b` then `c`; execution stops immediately on reaching a target. -/
noncomputable def stemTrace (ω : Config (Fin 5)) : List Entry :=
  reveal ω stem ::
    if stem ∉ ω then [] else
      reveal ω armB ::
        if armB ∈ ω then [] else
          reveal ω armC :: if armC ∈ ω then [] else [.backtrack d]

/-- The actual ordered DFS stopping log.  If the first side edge is open, `u`
is visited and exhausted before the root exploration backtracks and reveals
`stem`.  The closed side-edge branch has no such backtracking entry. -/
noncomputable def dfsTrace (ω : Config (Fin 5)) : List Entry :=
  reveal ω side ::
    (if side ∈ ω then [.backtrack u] else []) ++ stemTrace ω

/-- The target at which the ordered DFS stops, or `none` if the root component
contains neither target. -/
noncomputable def firstTarget (ω : Config (Fin 5)) : Option (Fin 5) :=
  if stem ∈ ω then
    if armB ∈ ω then some b else if armC ∈ ω then some c else none
  else none

/-- The event that ordered DFS reaches `b` first. -/
def routeB : Set (Config (Fin 5)) := {ω | firstTarget ω = some b}

/-- The event that ordered DFS reaches `c` first. -/
def routeC : Set (Config (Fin 5)) := {ω | firstTarget ω = some c}

/-- The native three-point event. -/
def threePoint : Set (Config (Fin 5)) := conn a b ∩ conn a c

/-- The first-target route intersected with the three-point event. -/
def routeBThree : Set (Config (Fin 5)) := routeB ∩ threePoint

/-- The second-target route intersected with the three-point event. -/
def routeCThree : Set (Config (Fin 5)) := routeC ∩ threePoint

/-- First-route continuation witnessing the second target directly through
`armC`; the cross coordinate is unconstrained. -/
def routeBViaArmC : Set (Config (Fin 5)) :=
  {ω | stem ∈ ω ∧ armB ∈ ω ∧ armC ∈ ω}

/-- First-route continuation witnessing the second target through `cross`
after finding `armC` closed. -/
def routeBViaCross : Set (Config (Fin 5)) :=
  {ω | stem ∈ ω ∧ armB ∈ ω ∧ armC ∉ ω ∧ cross ∈ ω}

/-- Exact second-route three-point witness: the first arm is closed, while the
second arm and the target-to-target cross edge are open. -/
def routeCThreeWitness : Set (Config (Fin 5)) :=
  {ω | stem ∈ ω ∧ armB ∉ ω ∧ armC ∈ ω ∧ cross ∈ ω}

/-- Direct stem-plus-second-arm connection, used in the exact two-point law. -/
def routeCDirect : Set (Config (Fin 5)) := {ω | stem ∈ ω ∧ armC ∈ ω}

/-- Direct target-to-target connection. -/
def crossOpen : Set (Config (Fin 5)) := {ω | cross ∈ ω}

/-- Connection between targets through both arms after finding the cross edge
closed. -/
def armsWithoutCross : Set (Config (Fin 5)) :=
  {ω | cross ∉ ω ∧ armB ∈ ω ∧ armC ∈ ω}

end PercLib.CriticalLRP.Correlation.Gladkov.DFSFive
