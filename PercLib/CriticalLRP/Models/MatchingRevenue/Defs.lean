/-
Derived from the accepted `.ultramath/smx3a0vub/m1/SourceRevenue.lean`.
The unit-weight perfect matching supplies a normalisation witness and a controlled counterexample.
-/
module
public import PercLib.CriticalLRP.Analysis.DecisionTree.Revealment.IncidentWeight

/-! # Matching weights and a non-repeating two-edge tree -/

set_option autoImplicit false

@[expose] public section

namespace SourceRevenue.MatchModel

/-- The perfect-matching edge `{2i, 2i+1}`. -/
def matchEdge (i : ℕ) : Sym2 ℕ := s(2 * i, 2 * i + 1)

/-- The unit-weight perfect matching of `ℕ`. -/
noncomputable def matchJ (e : Sym2 ℕ) : ℝ :=
  (Set.range matchEdge).indicator (fun _ => (1 : ℝ)) e

/-- The vertex matched to `v`. -/
def partner (v : ℕ) : ℕ := 2 * (v / 2) + 1 - v % 2

end SourceRevenue.MatchModel

namespace SourceRevenue.Counterexample

variable {V : Type*} [DecidableEq V]

/-- The non-repeating two-edge adaptive tree: query `e₁`, then `e₂`, then halt. -/
def twoEdgeTree (e₁ e₂ : Sym2 V) : LRP.Tree.DecisionTree (Sym2 V) :=
  ⟨fun L =>
    if e₁ ∈ L.map Prod.fst then
      (if e₂ ∈ L.map Prod.fst then none else some e₂)
    else some e₁⟩

end SourceRevenue.Counterexample
