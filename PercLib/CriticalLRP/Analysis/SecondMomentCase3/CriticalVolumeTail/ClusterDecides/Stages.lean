module

public import PercLib.CriticalLRP.Analysis.SecondMomentCase3.CriticalVolumeTail.ClusterDecides.Witness

/-! # Canonical cluster-tail exploration and finite witnesses -/

/-
Direction (C) of swarm `smx2xm106`, member `m2`.

# The canonical tail probability is the supremum of its finite-stage certificates

Along any surjective enumeration of the edge set, `S6Witness.stageSet e k v N` is the event that
`|K_v| ≥ k` is certified using only the first `N` enumerated edges.  These events are monotone in
`N` and their union is the tail event
(`S6Witness.iUnion_stageSet_eq`).  Continuity from below of the measure therefore gives

  `P_β(|K_0| ≥ k) = ⨆_N P_β(certified using only the first N edges)`.

The right-hand side is a supremum over *fixed finite* coordinate sets: this is a representation
statement about the event, not the adaptive revealment budget (which is a sum over *adaptively*
queried edges) and not the adaptive KL chain.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace PercLib.CriticalLRP

/-- **The canonical tail is the supremum of its finite-stage certificate probabilities.** -/
theorem lawTailAt_eq_iSup_stage (M : Orchestration.SourceModelData) (β : ℝ≥0) (k : ℕ)
    (e : ℕ → Sym2 M.V) (he : Function.Surjective e) :
    M.lawTailAt β k = ⨆ N, (M.law β) (stageSet e k (0 : M.V) N) := by
  rw [Orchestration.SourceModelData.lawTailAt_def, ← iUnion_stageSet_eq e he k (0 : M.V)]
  exact Monotone.measure_iUnion (fun a b hab => stageSet_mono e hab)

/-- A surjective enumeration of the canonical edge type exists, so the previous theorem is not
vacuous. -/
theorem exists_surjective_edgeEnum (M : Orchestration.SourceModelData) :
    ∃ e : ℕ → Sym2 M.V, Function.Surjective e := by
  letI : Encodable (Sym2 M.V) := Encodable.ofCountable _
  exact ⟨fun n => (Encodable.decode (α := Sym2 M.V) n).getD s(0, 0),
    fun x => ⟨Encodable.encode x, by simp⟩⟩

end PercLib.CriticalLRP
