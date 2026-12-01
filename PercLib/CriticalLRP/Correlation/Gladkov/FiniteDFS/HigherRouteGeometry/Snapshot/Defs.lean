/-
New work in Ultramath `smx58k2i8`, member `m2`, direction `d6`.
Production source base `371f2ac671d4397ff3dc6f47be97d824a3a6fe57`.
Original formalization; no third-party source code is copied.
-/

module

public import PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.RouteGeometry.Basic

/-!
# Multi-terminal stopped DFS definitions

The proof of Theorem II.3.1 of arXiv:2508.18808v1, cited by Lemma I.5.10 of
arXiv:2508.18807v1, stops a depth-first exploration when all terminals except
one have been discovered.  The original finite DFS stops at its first target.
These definitions implement the former stopping rule while retaining the
original native `Set (Sym2 V)` configurations and concrete `step` function.
-/

set_option autoImplicit false

@[expose] public section

namespace PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS

open MeasureTheory PercLib.Probability PercLib.Percolation.Bond Set

noncomputable section

attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every terminal other than `missing` has been visited. -/
def retainedFound (A : Finset V) (missing : V) (st : State V) : Prop :=
  A.erase missing ⊆ st.visited

/-- Execute the concrete DFS with no first-target stop, halting instead when
`A.erase missing` is contained in the visited set.  Exhausting the stack also
terminates the run, exactly as in the source exploration. -/
def higherRun (G : SimpleGraph V) (ω : Config V) (A : Finset V)
    (missing : V) : ℕ → State V → State V
  | 0, st => st
  | fuel + 1, st =>
      if retainedFound A missing st ∨ st.halted ∨ st.stack = [] then st else
        higherRun G ω A missing fuel (step G ω ∅ st)

/-- The terminating multi-terminal DFS, with the original finite-graph work
bound as fuel. -/
def higherDfs (G : SimpleGraph V) (root : V) (A : Finset V) (missing : V)
    (ω : Config V) : State V :=
  higherRun G ω A missing (work (initial G root ∅) + 1) (initial G root ∅)

/-- The source route indexed by the terminal not explored in the first stage.
The final conjunct records that this terminal itself was not visited. -/
def higherRouteAt (G : SimpleGraph V) (root : V) (A : Finset V) (missing : V) :
    Set (Config V) :=
  {ω | missing ∈ A.erase root ∧
    retainedFound A missing (higherDfs G root A missing ω) ∧
    missing ∉ (higherDfs G root A missing ω).visited}

/-- An open host walk all of whose edges were revealed by the exploration. -/
def HasRevealedWalk (G : SimpleGraph V) (ω : Config V)
    (S : Finset (Sym2 V)) (root v : V) : Prop :=
  ∃ p : G.Walk root v, ∀ e ∈ p.edges, e ∈ ω ∧ e ∈ S

/-- The original route invariants together with a revealed discovery walk from
the root to every visited vertex. -/
structure SnapshotValid (G : SimpleGraph V) (ω : Config V) (root : V)
    (st : State V) : Prop where
  routeValid : RouteValid G ω root ∅ st
  revealed_walk : ∀ v ∈ st.visited, HasRevealedWalk G ω st.revealed root v

/-- The graph discovered by a valid snapshot: its vertices are exactly the
visited vertices and its edges are open, revealed host edges.  Validity proves
that every such edge has both endpoints in the visited set. -/
def discoverySubgraph (G : SimpleGraph V) (ω : Config V) (root : V)
    (st : State V) (hV : Valid G ω root ∅ st) : G.Subgraph where
  verts := (st.visited : Set V)
  Adj u v := G.Adj u v ∧ s(u, v) ∈ ω ∧ s(u, v) ∈ st.revealed
  adj_sub h := h.1
  edge_vert h := (hV.open_revealed _ _ h.2.2 h.2.1).1
  symm := ⟨by
    intro u v h
    exact ⟨h.1.symm, by simpa [Sym2.eq_swap] using h.2.1,
      by simpa [Sym2.eq_swap] using h.2.2⟩⟩

end

end PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS
