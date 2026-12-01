/-
Accepted and independently rebuilt from Ultramath `smx434dkv`, member `m4`.
Production review base `e6e1939aa3f80ee19b5a921ee9540a6982690476`;
reviewed scratch source `.ultramath/smx434dkv/m4/Defs.lean`.

Copyright (c) 2026 PercLib contributors. Released under Apache 2.0.

A terminating ordered depth-first exploration of an arbitrary finite simple
host graph, for Gladkov, arXiv:2408.08457v2, Section 6.2.  All coordinates
live on the native bond configuration space `Set (Sym2 V)`.
-/
module

public import PercLib.Percolation.Bond.Host

/-!
# Concrete ordered DFS on a finite simple host graph

The execution state records actual revealed coordinates and backtracking on
the native bond configuration space. It is a finite-graph component of the
Gladkov route, not a finite or infinite Gladkov theorem by itself.
-/

@[expose] public section

namespace PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS

attribute [local instance] Classical.propDecidable

open PercLib.Percolation.Bond

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The ordered, not-yet-scanned neighbours of one DFS stack frame. -/
structure Frame (V : Type*) where
  vertex : V
  remaining : List V

/-- An entry of the stopping DFS execution. -/
inductive Entry (V : Type*) where
  | reveal (e : Sym2 V) (isOpen : Bool)
  | backtrack (v : V)

/-- The complete state of the finite-graph DFS.  `completed` is the set of
vertices whose frames have been popped after scanning every incident host
edge. -/
structure State (V : Type*) [Fintype V] [DecidableEq V] where
  visited : Finset V
  revealed : Finset (Sym2 V)
  completed : Finset V
  stack : List (Frame V)
  queries : List (Sym2 V)
  trace : List (Entry V)
  halted : Prop
  hit : Option V

/-- Freshness of the query log: every queried coordinate agrees with the
revealment set, and no coordinate is queried twice. -/
structure Fresh (st : State V) : Prop where
  queries_nodup : st.queries.Nodup
  mem_queries : ∀ e, e ∈ st.queries ↔ e ∈ st.revealed

/-- The host-neighbour order used by DFS.  No property of the particular
finite-set enumeration is needed for the route invariants. -/
def neighbours (G : SimpleGraph V) (v : V) : List V :=
  (G.neighborFinset v).toList

/-- One ordered DFS transition.  Already revealed edges are scanned without
being queried a second time.  An open edge to a new vertex pushes a frame;
when all neighbours have been scanned the frame is backtracked. -/
def step (G : SimpleGraph V) (ω : Config V) (targets : Finset V)
    (st : State V) : State V :=
  if st.halted then st else
    match st.stack with
    | [] => st
    | fr :: rest =>
      match fr.remaining with
      | [] =>
          { st with
            completed := insert fr.vertex st.completed
            stack := rest
            trace := st.trace ++ [.backtrack fr.vertex] }
      | w :: ws =>
          let base : State V :=
            { st with stack := ⟨fr.vertex, ws⟩ :: rest }
          let e : Sym2 V := s(fr.vertex, w)
          if e ∈ st.revealed then base else
            let queried : State V :=
              { base with
                revealed := insert e st.revealed
                queries := st.queries ++ [e]
                trace := st.trace ++ [.reveal e (decide (e ∈ ω))] }
            if e ∈ ω ∧ w ∉ st.visited then
              let newFrame : Frame V := ⟨w, neighbours G w⟩
              { queried with
                visited := insert w st.visited
                stack := newFrame :: queried.stack
                halted := w ∈ targets
                hit := if w ∈ targets then some w else st.hit }
            else queried

/-- The initial DFS state.  A target root stops at depth zero. -/
def initial (G : SimpleGraph V) (root : V) (targets : Finset V) : State V :=
  { visited := {root}
    revealed := ∅
    completed := ∅
    stack := [⟨root, neighbours G root⟩]
    queries := []
    trace := []
    halted := root ∈ targets
    hit := if root ∈ targets then some root else none }

/-- Stack work still to be done, including one unit for backtracking each
frame. -/
def pending (st : State V) : ℕ :=
  (st.stack.map fun fr => fr.remaining.length + 1).sum

/-- A termination credit.  Discovering a vertex replaces one unit of credit
per possible undiscovered vertex by its actual neighbour list and frame. -/
def work (st : State V) : ℕ :=
  pending st + (Fintype.card V - st.visited.card) * (Fintype.card V + 1)

/-- Execute at most `fuel` transitions. -/
def run (G : SimpleGraph V) (ω : Config V) (targets : Finset V) :
    ℕ → State V → State V
  | 0, st => st
  | fuel + 1, st =>
      if st.halted ∨ st.stack = [] then st else run G ω targets fuel (step G ω targets st)

/-- The terminating finite-graph DFS.  Its fuel is the exact initial credit
plus one; `run_terminal` proves that this is sufficient. -/
def dfs (G : SimpleGraph V) (root : V) (targets : Finset V) (ω : Config V) : State V :=
  run G ω targets (work (initial G root targets) + 1) (initial G root targets)

/-- The first target reached by DFS, if any. -/
def firstTarget (G : SimpleGraph V) (root : V) (targets : Finset V)
    (ω : Config V) : Option V := (dfs G root targets ω).hit

/-- The native event that DFS first reaches the particular target `t`. -/
def routeAt (G : SimpleGraph V) (root : V) (targets : Finset V) (t : V) :
    Set (Config V) := {ω | firstTarget G root targets ω = some t}

/-- The native event that DFS reaches some target in the prescribed set. -/
def routeTargets (G : SimpleGraph V) (root : V) (targets : Finset V) :
    Set (Config V) := {ω | ∃ t ∈ targets, firstTarget G root targets ω = some t}

/-- The event that the root is connected to at least one prescribed target. -/
def connTargets (root : V) (targets : Finset V) : Set (Config V) :=
  {ω | ∃ t ∈ targets, ω ∈ conn root t}

/-- The route invariants of a DFS state.  Pending neighbours are host
neighbours; processed incident edges are revealed; open revealed edges have
visited endpoints; and every visited vertex is connected to the root by an
open host path. -/
structure Valid (G : SimpleGraph V) (ω : Config V) (root : V) (targets : Finset V)
    (st : State V) : Prop where
  root_mem : root ∈ st.visited
  reachable : ∀ v ∈ st.visited, (openGraph ω).Reachable root v
  stack_mem : ∀ fr ∈ st.stack, fr.vertex ∈ st.visited
  completed_mem : ∀ v ∈ st.completed, v ∈ st.visited
  active_cover : ∀ v ∈ st.visited,
    v ∈ st.completed ∨ ∃ fr ∈ st.stack, fr.vertex = v
  remaining_neighbours : ∀ fr ∈ st.stack, ∀ w ∈ fr.remaining, G.Adj fr.vertex w
  frame_scanned : ∀ fr ∈ st.stack, ∀ w ∈ neighbours G fr.vertex,
    w ∈ fr.remaining ∨ s(fr.vertex, w) ∈ st.revealed
  completed_scanned : ∀ v ∈ st.completed, ∀ w ∈ neighbours G v,
    s(v, w) ∈ st.revealed
  open_revealed : ∀ v w, s(v, w) ∈ st.revealed → s(v, w) ∈ ω →
    v ∈ st.visited ∧ w ∈ st.visited
  hit_valid : ∀ t, st.hit = some t → t ∈ st.visited ∧ t ∈ targets
  target_hit : ∀ t ∈ st.visited, t ∈ targets → st.hit ≠ none
  halted_iff : st.halted ↔ ∃ t, st.hit = some t

end

end PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS
