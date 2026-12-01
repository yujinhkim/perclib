/-
Copyright (c) 2026 PercLib contributors. Released under Apache 2.0.

A binary adaptive decision-tree family for Gladkov's Theorem 3.2.
-/
module

public import PercLib.CriticalLRP.Correlation.Gladkov.DecisionTree.HK.Basic
public import PercLib.CriticalLRP.Correlation.Gladkov.DecisionTree.FixedSet
public import PercLib.Probability.Harris

/-!
# Adaptive nonrepeating-list decision trees

The root branching bit selects whether all of an arbitrary finite list is
revealed into `S`, making `twoEdgeTree` the length-one instance.
-/

set_option autoImplicit false

@[expose] public section

namespace PercLib.GladkovAmalgam

variable {ι : Type*}

/-- Query `e` with decision `S̄`. If its first-copy value is open, query the
entries of `L` in order, all with decision `S`; otherwise stop. Thus the revealed
set is `{i | i ∈ L}` on the open branch and `∅` on the closed branch. -/
noncomputable def branchListTree (e : ι) (L : List ι) : Tree ι := fun τ => by
  classical
  exact match τ with
    | [] => some (e, false)
    | r :: rs =>
        if r.edge = e ∧ r.v1 then (L[rs.length]?).map fun i => (i, true) else none

end PercLib.GladkovAmalgam

set_option linter.hashCommand false

#print axioms PercLib.GladkovAmalgam.branchListTree
