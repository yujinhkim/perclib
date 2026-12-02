/-
Source-faithful second-copy openness for the stopped higher DFS.
Original formalization in Ultramath smx5its8m, member m5, direction d6.
No production files are modified.
-/
module

public import
  PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.HigherRouteGeometry.HostSplit.Basic
public import
  PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.HigherRouteGeometry.Continuation.Symmetry.Basic

/-!
# Second-copy openness in the native higher continuation

The built set of the native continuation is exactly the revealed set of the
stopped higher DFS. On that set the first amalgamation is definitionally the
`false` copy. Consequently, a revealed edge which is open in the false copy is
open in the first amalgamation, without any appeal to joint connectivity.

We apply this identity to the right half of the actual host shared-tree split.
The first connector and left tree use the false copy; the right tree and second
connector use the native first amalgamation. Both connectors avoid the exact
built set. The resulting realization retains the accepted retained-terminal
cover. It does not assert that this cover is a root-free terminal partition or
choose the good orientation for copy exchange.
-/

set_option autoImplicit false

@[expose] public section

namespace PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS

open MeasureTheory PercLib.Probability PercLib.Percolation.Bond Set
open PercLib.GladkovAmalgam.FiniteTree.GladkovCS
open PercLib.GladkovAmalgam

noncomputable section

attribute [local instance] Classical.propDecidable

variable {V : Type*}

/-- On its built set, a finite tree's first amalgamation agrees exactly with
its false copy. This is the coordinate-level reason that revealed open edges
remain open in the second configuration used by the adaptive joint event. -/
theorem mem_evalFirst_iff_copy_false_of_mem_evalSet {ι : Type*}
    (T : FiniteTree ι) (ν : Set (ι × Bool)) {e : ι}
    (he : e ∈ FiniteTree.evalSet T ν) :
    e ∈ FiniteTree.evalFirst T ν ↔ e ∈ copy false ν := by
  simp only [FiniteTree.evalFirst, amalFirst, Set.mem_ofPred_eq, he, true_and,
    not_true_eq_false, false_and, or_false, copy]

variable [Fintype V] [DecidableEq V]

/-- Revealed open edges of the concrete stopped higher DFS are open in the
first amalgamation of its native complete continuation. -/
theorem mem_nativeHigherDfsContinuation_evalFirst_of_revealed
    (G : SimpleGraph V) (root missing : V) (A : Finset V)
    (ν : Set (Sym2 V × Bool)) {e : Sym2 V}
    (he : e ∈ (higherDfs G root A missing (copy false ν)).revealed)
    (hopen : e ∈ copy false ν) :
    e ∈ FiniteTree.evalFirst (nativeHigherDfsContinuation G root A missing) ν := by
  apply (mem_evalFirst_iff_copy_false_of_mem_evalSet _ _ ?_).2 hopen
  rw [evalSet_nativeHigherDfsContinuation]
  exact he

/-- The native first amalgamation is host-supported whenever both original
copies are host-supported. The proof inspects the two coordinate cases rather
than replacing the amalgamation by an independent copy. -/
theorem nativeHigherDfsContinuation_evalFirst_subset
    {G : SimpleGraph V} {root missing : V} {A : Finset V}
    {ν : Set (Sym2 V × Bool)}
    (hfalse : copy false ν ⊆ G.edgeSet) (htrue : copy true ν ⊆ G.edgeSet) :
    FiniteTree.evalFirst (nativeHigherDfsContinuation G root A missing) ν ⊆
      G.edgeSet := by
  intro e he
  simp only [FiniteTree.evalFirst, evalSet_nativeHigherDfsContinuation,
    amalFirst, Set.mem_ofPred_eq] at he
  rcases he with he | he
  · exact hfalse he.2
  · exact htrue he.2

/-- The native first amalgamation agrees with the false copy on every edge
revealed by the corresponding concrete stopped higher DFS. -/
theorem nativeHigherDfsContinuation_evalFirst_eq_on_revealed
    (G : SimpleGraph V) (root missing : V) (A : Finset V)
    (ν : Set (Sym2 V × Bool)) {e : Sym2 V}
    (he : e ∈ (higherDfs G root A missing (copy false ν)).revealed) :
    e ∈ FiniteTree.evalFirst (nativeHigherDfsContinuation G root A missing) ν ↔
      e ∈ copy false ν := by
  apply mem_evalFirst_iff_copy_false_of_mem_evalSet
  rw [evalSet_nativeHigherDfsContinuation]
  exact he

/-- **Actual second-copy host realization.** On the diagonal native joint
route/four-point event, the accepted higher-DFS geometry yields a literal
`SharedTreeSplitRealization`. In particular every right-tree edge is open in
`evalFirst`, both connectors use their prescribed copies, and both avoid its
exact built set. The retained-terminal cover is returned separately; no
root-free partition or copy-exchange orientation is asserted. -/
theorem exists_sharedTreeSplitRealization_nativeHigherDfsContinuation
    {G : SimpleGraph V} {root missing : V} {A : Finset V}
    {ν : Set (Sym2 V × Bool)}
    (hfalse : copy false ν ⊆ G.edgeSet) (htrue : copy true ν ⊆ G.edgeSet)
    (hrootA : root ∈ A) (hnonroot : ((A.erase missing).erase root).Nonempty)
    (hν : ν ∈ FiniteTree.joint (nativeHigherDfsContinuation G root A missing)
      (higherRouteAt G root A missing ∩ jointConn (↑A : Set V))
      (higherRouteAt G root A missing ∩ jointConn (↑A : Set V))) :
    ∃ L R : Set V,
      SharedTreeSplitRealization G (nativeHigherDfsContinuation G root A missing)
        ν L R missing ∧
      ∀ x ∈ A.erase missing, x ∈ L ∨ x ∈ R := by
  let T := nativeHigherDfsContinuation G root A missing
  let σ := copy false ν
  let τ := FiniteTree.evalFirst T ν
  have hτ : τ ⊆ G.edgeSet := by
    exact nativeHigherDfsContinuation_evalFirst_subset hfalse htrue
  have hagree : ∀ e ∈ (higherDfs G root A missing σ).revealed,
      e ∈ τ → e ∈ σ := by
    intro e he heτ
    exact (nativeHigherDfsContinuation_evalFirst_eq_on_revealed
      G root missing A ν he).1 heτ
  obtain ⟨v₁, v₂, q₁, q₂, H, L, R, hv₂, hsubL, hsubR, hL0, hR0,
    hcover, hq₁σ, hq₂τ, hq₁S, hq₂S, _hu₁, _hu₂, hleft, hright⟩ :=
    exists_higherDfs_host_geometry hfalse hτ hrootA hnonroot hν.1.1 hν.1.2
      hν.2.2 hagree
  have hleftσ : ∀ e ∈ H.left.edgeSet, e ∈ σ := by
    intro e he
    exact (hleft e he).1
  have hrightτ : ∀ e ∈ H.right.edgeSet, e ∈ τ := by
    intro e he
    exact mem_nativeHigherDfsContinuation_evalFirst_of_revealed
      G root missing A ν (hright e he).2 (hright e he).1
  have hq₁ : ∀ e ∈ q₁.edges, e ∉ FiniteTree.evalSet T ν := by
    intro e he
    rw [show T = nativeHigherDfsContinuation G root A missing from rfl,
      evalSet_nativeHigherDfsContinuation]
    exact hq₁S e he
  have hq₂ : ∀ e ∈ q₂.edges, e ∉ FiniteTree.evalSet T ν := by
    intro e he
    rw [show T = nativeHigherDfsContinuation G root A missing from rfl,
      evalSet_nativeHigherDfsContinuation]
    exact hq₂S e he
  refine ⟨L, R, ⟨v₁, v₂, H, q₁, q₂, hL0, hR0, hsubL, hsubR, hv₂,
    hleftσ, hrightτ, hq₁σ, hq₂τ, hq₁, hq₂⟩, hcover⟩

end

end PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS

set_option linter.hashCommand false

namespace PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS

#print axioms mem_evalFirst_iff_copy_false_of_mem_evalSet
#print axioms mem_nativeHigherDfsContinuation_evalFirst_of_revealed
#print axioms nativeHigherDfsContinuation_evalFirst_subset
#print axioms nativeHigherDfsContinuation_evalFirst_eq_on_revealed
#print axioms exists_sharedTreeSplitRealization_nativeHigherDfsContinuation

end PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS
