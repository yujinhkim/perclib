module
public import PercLib.Percolation.Bond.ClusterPartition
public import Mathlib.Combinatorics.SimpleGraph.Ends.Properties

/-!
# B — infinite clusters survive finite vertex deletion

The graph-ends compactness argument gives an infinite connected component
outside every finite vertex set.  This is the deterministic finite-deletion
geometry needed before constructing trifurcations; it is not an encounter-point
or uniqueness theorem.
-/

open Set

set_option autoImplicit false
set_option linter.hashCommand false

noncomputable section

@[expose] public section

namespace PercLib.CriticalLRP.Uniqueness

open PercLib.Percolation.Bond

/-- A locally finite, preconnected infinite graph has an infinite connected
component outside every finite vertex set. -/
theorem exists_infinite_componentCompl
    {V : Type} (G : SimpleGraph V) [G.LocallyFinite] [Fact G.Preconnected]
    [Infinite V] (K : Finset V) :
    ∃ D : G.ComponentCompl (K : Set V), D.supp.Infinite ∧ D.toSimpleGraph.Connected := by
  obtain ⟨e, he⟩ := G.nonempty_ends_of_infinite
  let E : G.end := ⟨e, he⟩
  exact ⟨E.1 (Opposite.op K), G.end_componentCompl_infinite E (Opposite.op K),
    SimpleGraph.ConnectedComponent.connected_toSimpleGraph _⟩

/-- The same survival statement inside an arbitrary infinite connected subset.
The removed set is pulled back to the subtype, so the retained component lives
inside `C` and avoids the original finite set `K`. -/
theorem exists_infinite_componentCompl_induce
    {V : Type} (G : SimpleGraph V) [G.LocallyFinite] {C : Set V}
    (hC : C.Infinite) (hconn : (G.induce C).Preconnected) (K : Finset V) :
    ∃ D : (G.induce C).ComponentCompl
        ((K.preimage ((↑) : C → V) Subtype.val_injective.injOn : Finset C) : Set C),
      D.supp.Infinite ∧ D.toSimpleGraph.Connected := by
  let _ : Infinite C := hC.to_subtype
  let _ : Fact (G.induce C).Preconnected := ⟨hconn⟩
  let _ : (G.induce C).LocallyFinite := fun v => by
    classical
    have hsub : ((↑) '' ((G.induce C).neighborSet v) : Set V) ⊆
        G.neighborSet v.1 := by
      rintro _ ⟨w, hw, rfl⟩
      exact hw
    have hfin : (((↑) : C → V) '' ((G.induce C).neighborSet v)).Finite :=
      (G.neighborSet v.1).toFinite.subset hsub
    exact (hfin.of_finite_image Subtype.val_injective.injOn).fintype
  exact exists_infinite_componentCompl (G.induce C)
    (K.preimage ((↑) : C → V) Subtype.val_injective.injOn)

/-- An infinite open cluster of a locally finite configuration retains an
infinite connected component after deletion of any finite vertex set. -/
theorem exists_infinite_componentCompl_cluster
    {V : Type} (ω : Config V) [(openGraph ω).LocallyFinite] {x : V}
    (hx : (cluster ω x).Infinite) (K : Finset V) :
    ∃ D : ((openGraph ω).induce (cluster ω x)).ComponentCompl
        ((K.preimage ((↑) : cluster ω x → V) Subtype.val_injective.injOn :
          Finset (cluster ω x)) : Set (cluster ω x)),
      D.supp.Infinite ∧ D.toSimpleGraph.Connected := by
  apply exists_infinite_componentCompl_induce (openGraph ω) hx _ K
  rw [cluster_eq_component_supp]
  exact ((openGraph ω).connectedComponentMk x).connected_toSimpleGraph.preconnected

end PercLib.CriticalLRP.Uniqueness

#print axioms PercLib.CriticalLRP.Uniqueness.exists_infinite_componentCompl
#print axioms PercLib.CriticalLRP.Uniqueness.exists_infinite_componentCompl_induce
#print axioms PercLib.CriticalLRP.Uniqueness.exists_infinite_componentCompl_cluster
