/-
Copyright (c) 2026 PercLib contributors. Released under Apache 2.0.

The joint event for Gladkov's decision-tree Harris--Kleitman inequality,
arXiv:2408.08457v2, Theorem 3.2.
-/
module

public import PercLib.CriticalLRP.Correlation.Gladkov.DecisionTree.AdaptiveExample
public import PercLib.Probability.Harris

/-!
# The decision-tree HK joint event

`TreeJointEvent` retains both the first configuration and the adaptive
amalgamation, with no weakening of the event in Gladkov's Theorem 3.2.
-/

set_option autoImplicit false

@[expose] public section

open PercLib.Probability

namespace PercLib.GladkovAmalgam

variable {ι : Type*}

/-- The joint event in Theorem 3.2: `A` holds in `C1` and `B` holds in the
amalgamation `C1 →_S C2` built by the decision tree. -/
def TreeJointEvent (σ : Tree ι) [Fintype ι]
    (A B : Set (Set ι)) : Set (Set (ι × Bool)) :=
  {ν | copy false ν ∈ A ∧ treeFirst σ ν ∈ B}

end PercLib.GladkovAmalgam

set_option linter.hashCommand false

#print axioms PercLib.GladkovAmalgam.TreeJointEvent
