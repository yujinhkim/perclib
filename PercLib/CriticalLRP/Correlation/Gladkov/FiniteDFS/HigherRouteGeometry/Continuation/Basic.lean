/-
New work in Ultramath `smx58k2i8`, member `m3`, direction `d7`.
Read-only production base `371f2ac671d4397ff3dc6f47be97d824a3a6fe57`.
Source: arXiv:2508.18808v1, Theorem II.3.1, displays (II.3.4)--(II.3.5).
Original formalization; no third-party source code is copied.
-/
module

public import PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.HigherRouteGeometry.TreeSplit.Basic
public import PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.Continuation.Adapter

/-!
# Continuation/HK assembly for a four-point shared-tree split

For a fixed missing terminal, the source event is a higher-DFS route event
intersected with the literal four-point connection event. The preliminary
snapshot, its continuation, and that last-discovery route are explicit inputs:
the old first-target `routeAt` is not substituted for the source's higher DFS.
Complete revelation of the continuation gives continuation/HK without any
sectionwise or independence substitute. Its numerator uses the same four-point
route event in both copies.

A shared-tree realization supplies both connected pieces, both retained
terminal sets, and two connectors avoiding the adaptive revealed set in the
literal complement sense. Allowing either orientation retains the source's
factor two. The estimate concerns one terminal split only; it does not sum
terminal partitions, assemble the square over missing terminals, or claim I.5.10.
-/

set_option autoImplicit false

@[expose] public section

namespace PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS

open MeasureTheory PercLib.Probability PercLib.Percolation.Bond Set
open PercLib.GladkovAmalgam.FiniteTree.GladkovCS

noncomputable section

variable {V : Type*}

/-- Connector data required from the higher DFS at a fixed terminal split.
The first copy is `copy false ν`; the second is the actual adaptive
`evalFirst T ν`. Both connectors avoid all of `evalSet T ν`. -/
def SharedTreeSplitRealization (G : SimpleGraph V)
    (T : PercLib.GladkovAmalgam.FiniteTree (Sym2 V))
    (ν : Set (Sym2 V × Bool)) (L R : Set V) (z : V) : Prop :=
  ∃ v v₂ : V, ∃ H : SharedTreeSplit G v,
    ∃ q₁ : G.Walk z v, ∃ q₂ : G.Walk z v₂,
      L.Nonempty ∧ R.Nonempty ∧ L ⊆ H.left.verts ∧ R ⊆ H.right.verts ∧
      v₂ ∈ H.right.verts ∧
      (∀ e ∈ H.left.edgeSet, e ∈ PercLib.GladkovAmalgam.copy false ν) ∧
      (∀ e ∈ H.right.edgeSet,
        e ∈ PercLib.GladkovAmalgam.FiniteTree.evalFirst T ν) ∧
      (∀ e ∈ q₁.edges, e ∈ PercLib.GladkovAmalgam.copy false ν) ∧
      (∀ e ∈ q₂.edges,
        e ∈ PercLib.GladkovAmalgam.FiniteTree.evalFirst T ν) ∧
      (∀ e ∈ q₁.edges,
        e ∉ PercLib.GladkovAmalgam.FiniteTree.evalSet T ν) ∧
      (∀ e ∈ q₂.edges,
        e ∉ PercLib.GladkovAmalgam.FiniteTree.evalSet T ν)

/-- A higher-DFS route refined by the literal four-point connection event. -/
def fourPointRefinement (route : Set (Config V)) (root y z w : V) : Set (Config V) :=
  route ∩ jointConn ({root, y, z, w} : Set V)

variable [Finite (Sym2 V)]

omit [Finite (Sym2 V)] in
/-- A realization for one ordered split gives membership in its adaptive vdBK event. -/
theorem mem_vdbk_of_sharedTreeSplitRealization {G : SimpleGraph V}
    {T : PercLib.GladkovAmalgam.FiniteTree (Sym2 V)}
    {ν : Set (Sym2 V × Bool)} {L R : Set V} {z : V}
    (h : SharedTreeSplitRealization G T ν L R z) :
    ν ∈ PercLib.GladkovAmalgam.FiniteTree.vdbkEvent T
      (jointConn (insert z L)) (jointConn (insert z R)) := by
  obtain ⟨v, v₂, H, q₁, q₂, hL₀, hR₀, hL, hR, hv₂,
    hLσ, hRτ, hq₁σ, hq₂τ, hq₁, hq₂⟩ := h
  exact mem_sharedTreeSplit_vdbk_of_connectors T H hL₀ hR₀ hL hR q₁ q₂ hv₂
    hLσ hRτ hq₁σ hq₂τ hq₁ hq₂

/-- **Continuation/HK and adaptive vdBK for one four-point terminal split.**
The preliminary tree decides the supplied higher-DFS route and the continued
tree reveals every coordinate. The numerator is the adaptive joint event for
that route intersected with the four-point event in both copies. The only
geometric input is a shared-tree realization in one of two orientations. -/
theorem fourPointRefinement_sq_le_two_mul_route_mul_sharedTreeSplit_of_realization
    (G : SimpleGraph V)
    (T₁ T₂ : PercLib.GladkovAmalgam.FiniteTree (Sym2 V))
    (route : Set (Config V)) (root y z w : V) (q : Sym2 V → unitInterval)
    (L R : Set V)
    (hcont : PercLib.GladkovAmalgam.FiniteTree.GladkovCS.Continues T₁ T₂)
    (hS : PercLib.GladkovAmalgam.FiniteTree.GladkovCS.AllS T₁)
    (hT₁ : PercLib.GladkovAmalgam.FiniteTree.WellFormed T₁)
    (hT₂ : PercLib.GladkovAmalgam.FiniteTree.WellFormed T₂)
    (hdec : PercLib.GladkovAmalgam.FiniteTree.GladkovCS.Decides T₁ route)
    (hreveal : ∀ ν, PercLib.GladkovAmalgam.FiniteTree.evalRevealed T₂ ν = Set.univ)
    (hreal : ∀ ν ∈ PercLib.GladkovAmalgam.FiniteTree.joint T₂
        (fourPointRefinement route root y z w)
        (fourPointRefinement route root y z w),
      SharedTreeSplitRealization G T₂ ν L R w ∨
        SharedTreeSplitRealization G T₂ ν R L w) :
    law q (fourPointRefinement route root y z w) ^ 2 ≤
      2 * law q route *
        (law q (jointConn (insert w L)) * law q (jointConn (insert w R))) := by
  let A : Set (Config V) := route
  let D : Set (Config V) := jointConn ({root, y, z, w} : Set V)
  let B : Set (Config V) := A ∩ D
  let μ := prodBernoulli (PercLib.GladkovAmalgam.twoProfile q)
  let C : Set (Config V) := jointConn (insert w L)
  let E : Set (Config V) := jointConn (insert w R)
  have hBA : fourPointRefinement route root y z w = A ∩ D := rfl
  have hlower : law q B ^ 2 ≤ law q A * μ
      (PercLib.GladkovAmalgam.FiniteTree.joint T₂ B B) := by
    exact PercLib.GladkovAmalgam.FiniteTree.GladkovCS.continuation_hk_sq_of_isUpperSet
      q T₁ T₂ hcont hS hT₁ hT₂ hdec
      (gladkovCS_decides_of_evalRevealed_eq_univ hreveal B)
      rfl (isUpperSet_jointConn _)
  have hsub : PercLib.GladkovAmalgam.FiniteTree.joint T₂ B B ⊆
      PercLib.GladkovAmalgam.FiniteTree.vdbkEvent T₂ C E ∪
        PercLib.GladkovAmalgam.FiniteTree.vdbkEvent T₂ E C := by
    intro ν hν
    have hν' : ν ∈ PercLib.GladkovAmalgam.FiniteTree.joint T₂
        (fourPointRefinement route root y z w)
        (fourPointRefinement route root y z w) := by
      simpa only [B, hBA] using hν
    rcases hreal ν hν' with h | h
    · exact Set.mem_union_left _ (mem_vdbk_of_sharedTreeSplitRealization h)
    · exact Set.mem_union_right _ (mem_vdbk_of_sharedTreeSplitRealization h)
  have hCE : μ (PercLib.GladkovAmalgam.FiniteTree.vdbkEvent T₂ C E) ≤
      law q C * law q E := jointConn_vdbk_le T₂ hT₂ q L R w
  have hEC : μ (PercLib.GladkovAmalgam.FiniteTree.vdbkEvent T₂ E C) ≤
      law q C * law q E := by
    calc
      μ (PercLib.GladkovAmalgam.FiniteTree.vdbkEvent T₂ E C) ≤
          law q E * law q C := jointConn_vdbk_le T₂ hT₂ q R L w
      _ = law q C * law q E := mul_comm _ _
  have hupper : μ (PercLib.GladkovAmalgam.FiniteTree.joint T₂ B B) ≤
      2 * (law q C * law q E) := by
    calc
      μ (PercLib.GladkovAmalgam.FiniteTree.joint T₂ B B) ≤
          μ (PercLib.GladkovAmalgam.FiniteTree.vdbkEvent T₂ C E ∪
            PercLib.GladkovAmalgam.FiniteTree.vdbkEvent T₂ E C) :=
        measure_mono hsub
      _ ≤ μ (PercLib.GladkovAmalgam.FiniteTree.vdbkEvent T₂ C E) +
          μ (PercLib.GladkovAmalgam.FiniteTree.vdbkEvent T₂ E C) :=
        measure_union_le _ _
      _ ≤ (law q C * law q E) + (law q C * law q E) := add_le_add hCE hEC
      _ = 2 * (law q C * law q E) := by ring
  change law q B ^ 2 ≤ 2 * law q A * (law q C * law q E)
  calc
    law q B ^ 2 ≤ law q A * μ
        (PercLib.GladkovAmalgam.FiniteTree.joint T₂ B B) := hlower
    _ ≤ law q A * (2 * (law q C * law q E)) := by gcongr
    _ = 2 * law q A * (law q C * law q E) := by ring

end

end PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS

set_option linter.hashCommand false

namespace PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS

#print axioms SharedTreeSplitRealization
#print axioms fourPointRefinement
#print axioms mem_vdbk_of_sharedTreeSplitRealization
#print axioms fourPointRefinement_sq_le_two_mul_route_mul_sharedTreeSplit_of_realization

end PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS
