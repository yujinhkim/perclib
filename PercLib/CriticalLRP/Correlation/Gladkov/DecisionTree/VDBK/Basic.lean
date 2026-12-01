/-
Copyright (c) 2026 PercLib contributors. Released under Apache 2.0.

Gladkov's decision-tree disjoint occurrence, arXiv:2408.08457v2,
Definition 4.2.  The intersection of the witnesses is contained in the
complement of the set built by the tree.
-/
module

public import PercLib.CriticalLRP.Correlation.Gladkov.DecisionTree.AdaptiveExample
public import PercLib.Probability.DisjointOccurrence

/-!
# Decision-tree disjoint occurrence

Universal forcing certificates are attached to the genuine adaptive
amalgamation, with their intersection constrained to `Sᶜ`.
-/

set_option autoImplicit false

@[expose] public section

open PercLib.Probability

namespace PercLib.GladkovAmalgam

variable {ι : Type*}

/-- Gladkov's `A □_S B`.  `I` forces `A` in the first configuration `C1`,
`J` forces `B` in `C1 →_S C2`, and `I ∩ J ⊆ Sᶜ`.  In particular,
`S = univ` gives ordinary disjoint occurrence and `S = ∅` gives the product
event, exactly as in Definition 4.2. -/
def TreeDisjointOccurrence (σ : Tree ι) [Fintype ι]
    (A B : Set (Set ι)) : Set (Set (ι × Bool)) :=
  {ν | ∃ I J : Set ι,
    ForcesOn A (copy false ν) I ∧
    ForcesOn B (treeFirst σ ν) J ∧
    I ∩ J ⊆ (treeSet σ ν)ᶜ}

/-- The event obtained by forcing coordinate `i` open. -/
def ForcedOpen (i : ι) (A : Set (Set ι)) : Set (Set ι) :=
  {ω | insert i ω ∈ A}

/-- Non-vacuity: forcing the pivotal coordinate open makes its singleton
open event certain. -/
example : (ForcedOpen true {ω : Set Bool | true ∈ ω}) = Set.univ := by
  ext ω
  simp [ForcedOpen]

end PercLib.GladkovAmalgam

set_option linter.hashCommand false

#print axioms PercLib.GladkovAmalgam.TreeDisjointOccurrence
#print axioms PercLib.GladkovAmalgam.ForcedOpen
