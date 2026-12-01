/-
Copyright (c) 2026 PercLib contributors. Released under Apache 2.0.

Coordinate blocks for exact fresh-revealment identities in Gladkov's finite
configuration-pair decision trees (arXiv:2408.08457v2, Definition 2.4).
-/
module

public import PercLib.CriticalLRP.Correlation.Gladkov.DecisionTree.Main

/-!
# Coordinate blocks for fresh revealment

These definitions keep the two copies of a queried edge separate from the
history on all remaining edges.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open PercLib.Probability

namespace PercLib.GladkovAmalgam

variable {ι : Type*}

/-- The coordinates outside the two copies of edge `i`. -/
def offEdge (i : ι) : Set (ι × Bool) := {x | x.1 ≠ i}

/-- The two coordinates belonging to edge `i`. -/
def onEdge (i : ι) : Set (ι × Bool) := {x | x.1 = i}

/-- View a configuration on a subtype of coordinates as a configuration on all
coordinates, closed everywhere outside the subtype. -/
def spread {κ : Type*} (S : Set κ) (a : Set S) : Set κ :=
  {x | ∃ h : x ∈ S, (⟨x, h⟩ : S) ∈ a}

theorem preimage_spread {κ : Type*} (S : Set κ) (a : Set S) :
    Subtype.val ⁻¹' (spread S a) = a := by
  ext x
  obtain ⟨x, hx⟩ := x
  simp [spread]

theorem spread_preimage {κ : Type*} (S : Set κ) (ν : Set κ) :
    spread S (Subtype.val ⁻¹' ν) = ν ∩ S := by
  ext x
  constructor
  · rintro ⟨hx, hν⟩
    exact ⟨hν, hx⟩
  · rintro ⟨hν, hx⟩
    exact ⟨hx, hν⟩

@[simp] theorem mem_offEdge {i : ι} {x : ι × Bool} :
    x ∈ offEdge i ↔ x.1 ≠ i := Iff.rfl

@[simp] theorem mem_onEdge {i : ι} {x : ι × Bool} :
    x ∈ onEdge i ↔ x.1 = i := Iff.rfl

theorem disjoint_offEdge_onEdge (i : ι) : Disjoint (offEdge i) (onEdge i) := by
  rw [Set.disjoint_left]
  intro x hoff hon
  exact hoff hon

/-- Non-vacuity: the off-edge block retains every coordinate of every other
edge, while the on-edge block contains exactly the two copies of `i`. -/
example : (false, false) ∈ offEdge (true : Bool) ∧
    (false, false) ∉ onEdge (true : Bool) ∧
    (true, false) ∈ onEdge (true : Bool) ∧
    (true, true) ∈ onEdge (true : Bool) := by
  simp [offEdge, onEdge]

end PercLib.GladkovAmalgam

set_option linter.hashCommand false

#print axioms PercLib.GladkovAmalgam.offEdge
#print axioms PercLib.GladkovAmalgam.onEdge
#print axioms PercLib.GladkovAmalgam.spread
#print axioms PercLib.GladkovAmalgam.spread_preimage
