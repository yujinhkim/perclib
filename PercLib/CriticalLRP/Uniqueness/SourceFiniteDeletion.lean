module
public import PercLib.CriticalLRP.Uniqueness.FiniteDeletionGeometry
public import PercLib.CriticalLRP.Uniqueness.ModelFacts

/-!
# B — finite deletion at the arbitrary normalized critical source law

The finite critical edge row gives simultaneous local finiteness, so the
finite-deletion survival theorem applies to every infinite source cluster at
almost every configuration.  This does not exclude infinitely many giants.
-/

open MeasureTheory Set

set_option autoImplicit false
set_option linter.hashCommand false

noncomputable section

@[expose] public section

namespace PercLib.CriticalLRP.Orchestration.SourceModelData

open PercLib.Percolation.Bond

/-- Almost surely, each infinite cluster of the actual arbitrary normalized
critical source model retains an infinite connected component outside every
finite vertex set. -/
theorem ae_exists_infinite_componentCompl_cluster (M : SourceModelData) :
    ∀ᵐ ω ∂M.criticalLaw, ∀ (x : M.V), (cluster ω x).Infinite →
      ∀ K : Finset M.V,
        ∃ D : ((openGraph ω).induce (cluster ω x)).ComponentCompl
            ((K.preimage ((↑) : cluster ω x → M.V) Subtype.val_injective.injOn :
              Finset (cluster ω x)) : Set (cluster ω x)),
          D.supp.Infinite ∧ D.toSimpleGraph.Connected := by
  filter_upwards [PercLib.CriticalLRP.Uniqueness.SourceModelData.ae_all_finite_neighbors M]
    with ω hω
  intro x hx K
  let _ : (openGraph ω).LocallyFinite := fun v => (hω v).fintype
  exact PercLib.CriticalLRP.Uniqueness.exists_infinite_componentCompl_cluster ω hx K

#print axioms ae_exists_infinite_componentCompl_cluster

end PercLib.CriticalLRP.Orchestration.SourceModelData
