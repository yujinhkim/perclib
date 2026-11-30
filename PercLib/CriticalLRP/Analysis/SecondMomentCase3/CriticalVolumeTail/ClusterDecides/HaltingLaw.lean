module

public import PercLib.CriticalLRP.Analysis.SecondMomentCase3.CriticalVolumeTail.ClusterDecides.Endpoints
public import PercLib.CriticalLRP.Analysis.SecondMomentCase3.CriticalVolumeTail.CanonicalTail

/-! # Canonical cluster-tail exploration and finite witnesses -/

/-
Direction (C) of swarm `smx2xm106`, member `m2`.

# The canonical decision tree halts exactly on the cluster tail `{|K_0| ≥ n}`

This file assembles `S3Replay` and `S4Canonical`:

* `canonical_halting_iff` — for the canonical long-range edge type `Sym2 V` with the constructed
  endpoint maps `lftSym`, `rgtSym`, the cap-`n` canonical replay tree halts at a finite time **iff**
  `(n : ℝ≥0∞) ≤ |K_root|`;
* `canonical_haltingSet` — the same as an identity of sets of configurations, using the canonical
  Boolean reading `LRP.Window.bitOf`;
* `model_lawTailAt_eq` — at the model law `M.law β` of Hutchcroft's normalized long-range model,
  the tail probability `P_β(|K_0| ≥ n)` (`M.lawTailAt`, the `ℝ≥0∞` layer-cake object of
  `CriticalVolumeTail/CanonicalTail`) is **exactly** the probability that the canonical decision
  tree halts.

That last identity is the canonical cluster-event / decision-tree compatibility: the event whose
probability the source's tail is about is *decided* by the canonical exploration.  Nothing about
probabilities, halting or finite support is assumed: off the tail event the tree's answer stream is
`none` at every depth (`S3Replay.replayTree_step_some_of_not_tail`), and the closed-star instance of
`Entropy/InfiniteInstance` shows that this really happens.
-/

set_option autoImplicit false
set_option warn.classDefReducibility false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace LRP
namespace ClusterReveal

/-- **The canonical vertex type is infinite.** -/
theorem infinite_modelV (d : ℕ) (hd : 1 ≤ d) : Infinite (Fin d → ℤ) :=
  Infinite.of_injective (fun z : ℤ => fun _ : Fin d => z) (by
    intro z z' h
    have h' := congrFun h ⟨0, hd⟩
    simpa using h')

/-- `Sym2` of a countable vertex type is encodable; this is the instance the canonical
exploration needs at `E = Sym2 V`. -/
noncomputable def sym2Encodable (V : Type*) [Countable V] : Encodable (Sym2 V) :=
  Encodable.ofCountable (Sym2 V)


section Canonical

variable {V : Type*} [Encodable V] [DecidableEq V] [Infinite V]
variable [DecidableEq (Sym2 V)] [Encodable (Sym2 V)]

/-- **The canonical cap-`n` replay tree halts exactly on `{|K_root| ≥ n}`.** -/
theorem canonical_halting_iff (n : ℕ) (root : V) (u : Sym2 V → Bool) :
    (∃ k, (ClusterReplay.replayTree lftSym rgtSym n root).step
        (Tree.transcriptFrom (ClusterReplay.replayTree lftSym rgtSym n root) u [] k) = none) ↔
      (n : ℝ≥0∞) ≤ PercLib.CriticalLRP.clusterVol (configOf u) root := by
  rw [clusterVol_configOf]
  rw [show (n : ℝ≥0∞) = ENat.toENNReal (n : ℕ∞) from (ENat.toENNReal_coe n).symm,
    ENat.toENNReal_strictMono.le_iff_le]
  exact ClusterReplay.replayTree_halts_iff_clusterCard lftSym rgtSym n root
    (fun S hS Q => exists_cand_sym2 S hS Q) u

omit [DecidableEq V] [DecidableEq (Sym2 V)] in
/-- The canonical Boolean reading of a configuration recovers the configuration. -/
theorem configOf_bitOf (ω : PercLib.CriticalLRP.Config V) :
    configOf (Window.bitOf ω) = ω := by
  classical
  ext e
  exact mem_configOf.trans Window.bitOf_true

/-- **The halting set of the canonical decision tree is the cluster-tail event**, as an identity
of sets of edge configurations. -/
theorem canonical_haltingSet (n : ℕ) (root : V) :
    {ω : PercLib.CriticalLRP.Config V |
        ∃ k, (ClusterReplay.replayTree lftSym rgtSym n root).step
          (Tree.transcriptFrom (ClusterReplay.replayTree lftSym rgtSym n root)
            (Window.bitOf ω) [] k) = none} =
      {ω : PercLib.CriticalLRP.Config V |
        (n : ℝ≥0∞) ≤ PercLib.CriticalLRP.clusterVol ω root} := by
  ext ω
  have h := canonical_halting_iff (V := V) n root (Window.bitOf ω)
  rw [configOf_bitOf] at h
  exact h

end Canonical

/-! ## The model law: the tail is the halting probability

At `V = Fin M.d → ℤ` the two instance hypotheses of the previous section are discharged: the
vertex type is infinite by `infinite_modelV` and `Sym2 V` is encodable by `sym2Encodable`. -/

section Model

attribute [local instance] sym2Encodable

variable (M : PercLib.CriticalLRP.Orchestration.SourceModelData)

/-- **`P_β(|K_0| ≥ n)` is the probability that the canonical decision tree halts.**

`M.lawTailAt β n` is the extended-nonnegative canonical tail of
`CriticalVolumeTail/CanonicalTail`; the right-hand side is the `M.law β`-measure of the set of
configurations on which the canonical cap-`n` exploration eventually discovers `n` vertices of the
cluster of the origin. -/
theorem model_lawTailAt_eq (β : ℝ≥0) (n : ℕ) :
    M.lawTailAt β n =
      (M.law β) {ω : PercLib.CriticalLRP.Config M.V |
        ∃ k, (ClusterReplay.replayTree (lftSym (V := M.V)) (rgtSym (V := M.V)) n (0 : M.V)).step
          (Tree.transcriptFrom
            (ClusterReplay.replayTree (lftSym (V := M.V)) (rgtSym (V := M.V)) n (0 : M.V))
            (Window.bitOf ω) [] k) = none} := by
  haveI hInf : Infinite M.V := infinite_modelV M.d M.hd
  rw [PercLib.CriticalLRP.Orchestration.SourceModelData.lawTailAt_def]
  exact congrArg (fun s : Set (PercLib.CriticalLRP.Config M.V) => (M.law β) s)
    (canonical_haltingSet (V := M.V) n 0).symm

end Model

end ClusterReveal
end LRP
