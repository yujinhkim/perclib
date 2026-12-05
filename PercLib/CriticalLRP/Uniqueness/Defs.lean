module
public import PercLib.Probability.FiniteEnergy.Insertion
public import PercLib.Percolation.Bond.Ergodic
public import PercLib.CriticalLRP.Orchestration.SourceModelPositivity

/-! # Interfaces for finite-energy infinite-cluster mergers -/

open MeasureTheory Set PercLib.Probability
open scoped ENNReal NNReal

noncomputable section

@[expose] public section

namespace PercLib.CriticalLRP.Uniqueness

/-- The configurations having an `A`-witness with the same coordinates outside `F`. -/
def outsideWitness {ι : Type*} (F : Set ι) (A : Set (Set ι)) : Set (Set ι) :=
  {ω | ∃ η ∈ A, η \ F = ω \ F}

/-- The infinite open clusters, represented as vertex sets. -/
def giants {V : Type*} (ω : PercLib.Percolation.Bond.Config V) : Set (Set V) :=
  {C | C.Infinite ∧ ∃ x, C = PercLib.Percolation.Bond.cluster ω x}

/-- The extended number of infinite open clusters. -/
def giantCount {V : Type*} (ω : PercLib.Percolation.Bond.Config V) : ℕ∞ :=
  (giants ω).encard

open Classical in
/-- A selected old giant contained in `D`, when one exists. -/
noncomputable def ancestor {V : Type*}
    (η _ω : PercLib.Percolation.Bond.Config V) (D : Set V) : Set V :=
  if h : ∃ C ∈ giants η, C ⊆ D then Classical.choose h else D

/-- Two roots lie in different infinite clusters. -/
def Separated {V : Type*} (ω : PercLib.Percolation.Bond.Config V) (x y : V) : Prop :=
  (PercLib.Percolation.Bond.cluster ω x).Infinite ∧
    (PercLib.Percolation.Bond.cluster ω y).Infinite ∧
    ω ∉ PercLib.Percolation.Bond.conn x y

/-- Every two infinite roots belong to the same open cluster. -/
def AllInfiniteConnected {V : Type*} (ω : PercLib.Percolation.Bond.Config V) : Prop :=
  ∀ x y, (PercLib.Percolation.Bond.cluster ω x).Infinite →
    (PercLib.Percolation.Bond.cluster ω y).Infinite →
    ω ∈ PercLib.Percolation.Bond.conn x y

end PercLib.CriticalLRP.Uniqueness
