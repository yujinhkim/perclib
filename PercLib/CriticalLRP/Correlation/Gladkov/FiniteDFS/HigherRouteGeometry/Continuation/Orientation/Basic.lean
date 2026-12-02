/-
Source-faithful good orientation for the stopped higher DFS.
Original formalization in Ultramath smx5its8m, member m6, direction d8.
Read-only production base: 18b562102574abf825be5b1255aebcb2702cc8ee.
Source: arXiv:2508.18808v1, Theorem II.3.1, displays (II.3.4)--(II.3.5),
the deferred proof cited by arXiv:2508.18807v1, Lemma I.5.10.
-/
module

public import
  PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.HigherRouteGeometry.Continuation.Symmetry.Basic
public import PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.HigherRouteGeometry.HostSplit.Basic

/-!
# Good orientation for the higher-DFS copy exchange

The source good event records a shared-tree split and two off-revealed
continuations. Its new geometric condition is a path from the root to the
first attachment which meets the second continuation only at its own endpoint.
The two orders of the attachments on the active DFS path give the event either
as written or after the actual adaptive copy exchange.

Off-host edges cannot be controlled by the host DFS. Consequently the cover is
proved almost everywhere under the explicit host-support condition on the edge
probabilities, exactly as for the accepted one-route geometry. Terminal sets
remain arbitrary nonempty retained covers; no root-free strengthening or
terminal-sum assembly is asserted here.
-/

set_option autoImplicit false

@[expose] public section

namespace PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS

open MeasureTheory PercLib.Probability PercLib.Percolation.Bond Set
open PercLib.GladkovAmalgam.FiniteTree.GladkovCS
open PercLib.GladkovAmalgam

noncomputable section

attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The source good-orientation event for the actual native higher-DFS
continuation. Both pieces of `H` are open in both copies and revealed in the
first stage. The root path ends at the first attachment and avoids the second
continuation except possibly at that endpoint. The retained sets are nonempty
and cover `A.erase missing`; they are not claimed to be root-free. -/
def HigherGoodOrientation (G : SimpleGraph V) (root : V)
    (A : Finset V) (missing : V) (ν : Set (Sym2 V × Bool)) : Prop :=
  ∃ (v₁ v₂ : V) (q₁ : G.Walk missing v₁) (q₂ : G.Walk missing v₂)
    (H : SharedTreeSplit G v₁) (L R : Set V) (p : G.Walk root v₁),
    v₂ ∈ H.right.verts ∧ L.Nonempty ∧ R.Nonempty ∧
    L ⊆ H.left.verts ∧ R ⊆ H.right.verts ∧
    (∀ x ∈ A.erase missing, x ∈ L ∨ x ∈ R) ∧
    (∀ e ∈ H.left.edgeSet,
      e ∈ (higherDfs G root A missing (copy false ν)).revealed ∧
      e ∈ copy false ν ∧
      e ∈ FiniteTree.evalFirst (nativeHigherDfsContinuation G root A missing) ν) ∧
    (∀ e ∈ H.right.edgeSet,
      e ∈ (higherDfs G root A missing (copy false ν)).revealed ∧
      e ∈ copy false ν ∧
      e ∈ FiniteTree.evalFirst (nativeHigherDfsContinuation G root A missing) ν) ∧
    (∀ e ∈ q₁.edges, e ∈ copy false ν) ∧
    (∀ e ∈ q₂.edges,
      e ∈ FiniteTree.evalFirst (nativeHigherDfsContinuation G root A missing) ν) ∧
    (∀ e ∈ q₁.edges,
      e ∉ (higherDfs G root A missing (copy false ν)).revealed) ∧
    (∀ e ∈ q₂.edges,
      e ∉ (higherDfs G root A missing (copy false ν)).revealed) ∧
    (∀ w ∈ q₁.support, w ∈ (higherDfs G root A missing
      (copy false ν)).visited → w = v₁) ∧
    (∀ w ∈ q₂.support, w ∈ (higherDfs G root A missing
      (copy false ν)).visited → w = v₂) ∧
    v₁ ∈ pathVertices (higherDfs G root A missing (copy false ν)) ∧
    v₂ ∈ pathVertices (higherDfs G root A missing (copy false ν)) ∧
    p.IsPath ∧ p.support ⊆ finalPath (higherDfs G root A missing (copy false ν)) ∧
    (∀ e ∈ p.edges,
      e ∈ (higherDfs G root A missing (copy false ν)).revealed ∧
      e ∈ copy false ν ∧
      e ∈ FiniteTree.evalFirst (nativeHigherDfsContinuation G root A missing) ν) ∧
    ∀ w ∈ p.support, w ∈ q₂.support → w = v₁

/-- Revealed host edges have identical truth values in the first copy and the
native adaptive first amalgamation. -/
theorem mem_evalFirst_native_iff_of_mem_revealed (G : SimpleGraph V) (root : V)
    (A : Finset V) (missing : V) (ν : Set (Sym2 V × Bool)) {e : Sym2 V}
    (he : e ∈ (higherDfs G root A missing (copy false ν)).revealed) :
    e ∈ FiniteTree.evalFirst (nativeHigherDfsContinuation G root A missing) ν ↔
      e ∈ copy false ν := by
  simp [FiniteTree.evalFirst, evalSet_nativeHigherDfsContinuation, amalFirst, he]
  rfl

/-- The actual higher copy exchange leaves the stopped first-stage run fixed. -/
theorem higherDfs_higherCopyExchange (G : SimpleGraph V) (root : V)
    (A : Finset V) (missing : V) (ν : Set (Sym2 V × Bool)) :
    higherDfs G root A missing (copy false (higherCopyExchange G root A missing ν)) =
      higherDfs G root A missing (copy false ν) := by
  simpa [higherCopyExchange, evalSet_nativeHigherDfsContinuation] using
    (higherDfs_flipConfig_revealed G root A missing ν)

/-- The good-orientation data immediately gives the existing shared-tree
realization, with an explicit nonempty retained-terminal cover. -/
theorem exists_sharedTreeSplitRealization_of_higherGoodOrientation
    {G : SimpleGraph V} {root missing : V} {A : Finset V}
    {ν : Set (Sym2 V × Bool)}
    (hgood : HigherGoodOrientation G root A missing ν) :
    ∃ L R : Set V, L.Nonempty ∧ R.Nonempty ∧
      (∀ x ∈ A.erase missing, x ∈ L ∨ x ∈ R) ∧
      SharedTreeSplitRealization G (nativeHigherDfsContinuation G root A missing)
        ν L R missing := by
  obtain ⟨v₁, v₂, q₁, q₂, H, L, R, p, hv₂, hL0, hR0, hL, hR, hcover,
    hleft, hright, hq₁, hq₂, hq₁S, hq₂S, hu₁, hu₂, hv₁, hv₂path,
    hp, hpsupport, hpopen, havoid⟩ := hgood
  refine ⟨L, R, hL0, hR0, hcover, v₁, v₂, H, q₁, q₂,
    hL0, hR0, hL, hR, hv₂, ?_, ?_, hq₁, hq₂, ?_, ?_⟩
  · intro e he
    exact (hleft e he).2.1
  · intro e he
    exact (hright e he).2.2
  · intro e he
    rw [evalSet_nativeHigherDfsContinuation]
    exact hq₁S e he
  · intro e he
    rw [evalSet_nativeHigherDfsContinuation]
    exact hq₂S e he

/-- The source good event is realized by its literal adaptive vdBK event for
one of its retained terminal covers. -/
theorem exists_vdbk_of_higherGoodOrientation
    {G : SimpleGraph V} {root missing : V} {A : Finset V}
    {ν : Set (Sym2 V × Bool)}
    (hgood : HigherGoodOrientation G root A missing ν) :
    ∃ L R : Set V, L.Nonempty ∧ R.Nonempty ∧
      (∀ x ∈ A.erase missing, x ∈ L ∨ x ∈ R) ∧
      ν ∈ FiniteTree.vdbkEvent (nativeHigherDfsContinuation G root A missing)
        (jointConn (insert missing L)) (jointConn (insert missing R)) := by
  obtain ⟨L, R, hL0, hR0, hcover, hreal⟩ :=
    exists_sharedTreeSplitRealization_of_higherGoodOrientation hgood
  exact ⟨L, R, hL0, hR0, hcover, mem_vdbk_of_sharedTreeSplitRealization hreal⟩


omit [Fintype V] in
/-- If two vertices of a simple path precede one another in the two prefix
orders, they are equal. -/
theorem eq_of_mem_takeUntil_of_order {G : SimpleGraph V} {a b v₁ v₂ : V}
    {p : G.Walk a b} (hp : p.IsPath) (h₁ : v₁ ∈ p.support) (h₂ : v₂ ∈ p.support)
    (horder : v₁ ∈ (p.takeUntil v₂ h₂).support)
    (hback : v₂ ∈ (p.takeUntil v₁ h₁).support) : v₂ = v₁ := by
  by_contra hne
  have hnot := SimpleGraph.Walk.endpoint_notMem_support_takeUntil
    (hp.takeUntil h₂) horder hne
  rw [p.takeUntil_takeUntil h₂ horder] at hnot
  exact hnot hback

/-- Host support of the two original copies implies host support of the actual
native adaptive copy. -/
theorem evalFirst_native_subset_host {G : SimpleGraph V} {root missing : V}
    {A : Finset V} {ν : Set (Sym2 V × Bool)}
    (hfalse : copy false ν ⊆ G.edgeSet) (htrue : copy true ν ⊆ G.edgeSet) :
    FiniteTree.evalFirst (nativeHigherDfsContinuation G root A missing) ν ⊆
      G.edgeSet := by
  intro e he
  simp only [FiniteTree.evalFirst, evalSet_nativeHigherDfsContinuation,
    amalFirst, Set.mem_ofPred_eq] at he
  rcases he with ⟨_, he⟩ | ⟨_, he⟩
  · exact hfalse he
  · exact htrue he

/-- **Good/opposite orientation at the actual higher copy exchange.**  The two
orders of the first-hit attachments on the stopped active path give the source
good event as written or after exchange.  Both original copies must be
host-supported; this condition is later discharged almost everywhere. -/
theorem higherGoodOrientation_or_exchange {G : SimpleGraph V} {root missing : V}
    {A : Finset V} {ν : Set (Sym2 V × Bool)}
    (hrootA : root ∈ A) (hnonroot : ((A.erase missing).erase root).Nonempty)
    (hfalse : copy false ν ⊆ G.edgeSet) (htrue : copy true ν ⊆ G.edgeSet)
    (hroute : copy false ν ∈ higherRouteAt G root A missing)
    (hAfalse : copy false ν ∈ jointConn A)
    (hAfirst : FiniteTree.evalFirst (nativeHigherDfsContinuation G root A missing) ν ∈
      jointConn A) :
    HigherGoodOrientation G root A missing ν ∨
      HigherGoodOrientation G root A missing (higherCopyExchange G root A missing ν) := by
  let st := higherDfs G root A missing (copy false ν)
  let σ := copy false ν
  let τ := FiniteTree.evalFirst (nativeHigherDfsContinuation G root A missing) ν
  have hτhost : τ ⊆ G.edgeSet := evalFirst_native_subset_host hfalse htrue
  have hagree : ∀ e ∈ st.revealed, e ∈ τ → e ∈ σ := by
    intro e he heτ
    exact (mem_evalFirst_native_iff_of_mem_revealed G root A missing ν he).mp heτ
  have hinit : ¬retainedFound A missing (initial G root ∅) := by
    intro hf
    obtain ⟨x, hx⟩ := hnonroot
    have hxA : x ∈ A.erase missing := Finset.mem_of_mem_erase hx
    have hxroot : x ≠ root := (Finset.mem_erase.mp hx).1
    have hxf := hf hxA
    have hxeq : x = root := by simpa [initial] using hxf
    exact hxroot hxeq
  obtain ⟨_, _, _, _, v₁, q₁, v₂, q₂, hv₁, hv₂, hq₁σ, hq₁S, hu₁,
    hq₂τ, hq₂S, hu₂⟩ := exists_snapshot_tree_and_unique_connectors
      hfalse hτhost hroute hrootA hAfalse hAfirst hagree
  have hS := snapshotValid_higherDfs G root A missing σ
  obtain ⟨last, hlastA, hgetLast⟩ := exists_retained_getLast_higherRun G σ A missing
    (work (initial G root ∅) + 1) (initial G root ∅) hinit hroute.2.1
  change (finalPath st).getLast? = some last at hgetLast
  have hpathne : finalPath st ≠ [] := by
    intro hnil
    rw [hnil] at hgetLast
    simp at hgetLast
  have hstack : st.stack ≠ [] := by
    intro hs
    apply hpathne
    simp [finalPath, hs]
  have hhead := (finalPath_head hS.routeValid).resolve_left hstack
  obtain ⟨p, hsupp, hp, hpopen⟩ := exists_walk_of_pathGood hpathne
    (finalPath_nodup hS.routeValid) (finalPath_pathGood hS.routeValid) hhead hgetLast
  have h₁ : v₁ ∈ p.support := by
    rw [hsupp]
    exact mem_finalPath_iff_mem_pathVertices.mpr hv₁
  have h₂ : v₂ ∈ p.support := by
    rw [hsupp]
    exact mem_finalPath_iff_mem_pathVertices.mpr hv₂
  have hshared {e : Sym2 V} (he : e ∈ p.edges) :
      e ∈ st.revealed ∧ e ∈ σ ∧ e ∈ τ := by
    have h := hpopen e he
    exact ⟨h.2, h.1, (mem_evalFirst_native_iff_of_mem_revealed
      G root A missing ν h.2).mpr h.1⟩
  have hHshared {e : Sym2 V} (he : e ∈ st.revealed) (heσ : e ∈ σ) :
      e ∈ st.revealed ∧ e ∈ σ ∧ e ∈ τ :=
    ⟨he, heσ, (mem_evalFirst_native_iff_of_mem_revealed
      G root A missing ν he).mpr heσ⟩
  rcases mem_takeUntil_or_mem_takeUntil_rev p h₁ h₂ with horder | horder
  · obtain ⟨H, L, R, hv₂H, hL0, hR0, hsubL, hsubR, hcover, hleftE, hrightE⟩ :=
      exists_host_sharedTreeSplit_higherDfs_certificate hrootA hinit hroute hv₁ hv₂
    let pre := p.takeUntil v₁ h₁
    have hprepath : pre.IsPath := hp.takeUntil h₁
    have hpresupp : pre.support ⊆ finalPath st := by
      intro x hx
      rw [← hsupp]
      exact (p.support_takeUntil_prefix_support h₁).subset hx
    have hpreopen : ∀ e ∈ pre.edges, e ∈ st.revealed ∧ e ∈ σ ∧ e ∈ τ := by
      intro e he
      exact hshared (p.edges_takeUntil_subset_edges h₁ he)
    refine Or.inl ⟨v₁, v₂, q₁, q₂, H, L, R, pre, hv₂H, hL0, hR0,
      hsubL, hsubR, hcover, ?_, ?_, hq₁σ, hq₂τ, hq₁S, hq₂S, hu₁, hu₂,
      hv₁, hv₂, hprepath, hpresupp, hpreopen, ?_⟩
    · intro e he
      exact hHshared (hleftE e he).2 (hleftE e he).1
    · intro e he
      exact hHshared (hrightE e he).2 (hrightE e he).1
    · intro w hw hwq
      have hwvis : w ∈ st.visited := visited_of_mem_finalPath hS.routeValid
        (hpresupp hw)
      have hwv₂ : w = v₂ := hu₂ w hwq hwvis
      subst w
      exact eq_of_mem_takeUntil_of_order hp h₁ h₂ horder hw
  · obtain ⟨H, L, R, hv₁H, hL0, hR0, hsubL, hsubR, hcover, hleftE, hrightE⟩ :=
      exists_host_sharedTreeSplit_higherDfs_certificate hrootA hinit hroute hv₂ hv₁
    let η := higherCopyExchange G root A missing ν
    let pre := p.takeUntil v₂ h₂
    have hηfalse : copy false η = τ := copy_false_higherCopyExchange G root A missing ν
    have hηfirst : FiniteTree.evalFirst (nativeHigherDfsContinuation G root A missing) η =
        σ := evalFirst_higherCopyExchange G root A missing ν
    have hst : higherDfs G root A missing (copy false η) = st :=
      higherDfs_higherCopyExchange G root A missing ν
    have hprepath : pre.IsPath := hp.takeUntil h₂
    have hpresupp : pre.support ⊆ finalPath st := by
      intro x hx
      rw [← hsupp]
      exact (p.support_takeUntil_prefix_support h₂).subset hx
    have hpreopen : ∀ e ∈ pre.edges,
        e ∈ (higherDfs G root A missing (copy false η)).revealed ∧
        e ∈ copy false η ∧
        e ∈ FiniteTree.evalFirst (nativeHigherDfsContinuation G root A missing) η := by
      intro e he
      have h := hshared (p.edges_takeUntil_subset_edges h₂ he)
      rw [hst, hηfalse, hηfirst]
      exact ⟨h.1, h.2.2, h.2.1⟩
    refine Or.inr ⟨v₂, v₁, q₂, q₁, H, L, R, pre, hv₁H, hL0, hR0,
      hsubL, hsubR, hcover, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      hprepath, ?_, hpreopen, ?_⟩
    · intro e he
      have h := hHshared (hleftE e he).2 (hleftE e he).1
      rw [hst, hηfalse, hηfirst]
      exact ⟨h.1, h.2.2, h.2.1⟩
    · intro e he
      have h := hHshared (hrightE e he).2 (hrightE e he).1
      rw [hst, hηfalse, hηfirst]
      exact ⟨h.1, h.2.2, h.2.1⟩
    · change ∀ e ∈ q₂.edges, e ∈ copy false η
      simpa only [hηfalse] using hq₂τ
    · change ∀ e ∈ q₁.edges,
        e ∈ FiniteTree.evalFirst (nativeHigherDfsContinuation G root A missing) η
      simpa only [hηfirst] using hq₁σ
    · intro e he
      rw [hst]
      exact hq₂S e he
    · intro e he
      rw [hst]
      exact hq₁S e he
    · intro w hw hvis
      rw [hst] at hvis
      exact hu₂ w hw hvis
    · intro w hw hvis
      rw [hst] at hvis
      exact hu₁ w hw hvis
    · rw [hst]
      exact hv₂
    · rw [hst]
      exact hv₁
    · rw [hst]
      exact hpresupp
    · intro w hw hwq
      have hwvis : w ∈ (higherDfs G root A missing (copy false η)).visited := by
        rw [hst]
        exact visited_of_mem_finalPath hS.routeValid (hpresupp hw)
      have hwv₁ : w = v₁ := by
        apply hu₁ w hwq
        rwa [hst] at hwvis
      subst w
      exact eq_of_mem_takeUntil_of_order hp h₂ h₁ horder hw


/-- The good event on Assembly's exact diagonal route/`jointConn A` event. -/
def HigherGoodRouteJoint (G : SimpleGraph V) (root : V)
    (A : Finset V) (missing : V) : Set (Set (Sym2 V × Bool)) :=
  FiniteTree.joint (nativeHigherDfsContinuation G root A missing)
    (higherRouteAt G root A missing ∩ jointConn (↑A : Set V))
    (higherRouteAt G root A missing ∩ jointConn (↑A : Set V)) ∩
    {ν | HigherGoodOrientation G root A missing ν}

/-- The almost-everywhere form of the exact exchange numerator replacement.
Host support is supplied separately, so no pointwise assertion is made about
configurations supported outside the host. -/
theorem prodBernoulli_le_two_mul_good_of_ae_exchange_cover
    (G : SimpleGraph V) (root : V) (A : Finset V) (missing : V)
    (q : Sym2 V → unitInterval) (E Gd : Set (Set (Sym2 V × Bool)))
    (hcover : E ≤ᵐ[prodBernoulli (twoProfile q)]
      Gd ∪ higherCopyExchange G root A missing '' Gd) :
    prodBernoulli (twoProfile q) E ≤ 2 * prodBernoulli (twoProfile q) Gd := by
  let μ := prodBernoulli (twoProfile q)
  calc
    μ E ≤ μ (Gd ∪ higherCopyExchange G root A missing '' Gd) := measure_mono_ae hcover
    _ ≤ μ Gd + μ (higherCopyExchange G root A missing '' Gd) := measure_union_le _ _
    _ = 2 * μ Gd := by
      rw [prodBernoulli_image_higherCopyExchange]
      ring

/-- **Almost-everywhere good/opposite exchanged-image cover.**  This is the
source symmetry statement on Assembly's literal native diagonal route event. -/
theorem higherRouteJoint_le_ae_good_union_exchange
    (G : SimpleGraph V) (root : V) (A : Finset V) (missing : V)
    (q : Sym2 V → unitInterval) (hrootA : root ∈ A)
    (hnonroot : ((A.erase missing).erase root).Nonempty)
    (hq : ∀ e, e ∉ G.edgeSet → q e = 0) :
    let B := higherRouteAt G root A missing ∩ jointConn (↑A : Set V)
    FiniteTree.joint (nativeHigherDfsContinuation G root A missing) B B ≤ᵐ[
      prodBernoulli (twoProfile q)]
      HigherGoodRouteJoint G root A missing ∪
        higherCopyExchange G root A missing '' HigherGoodRouteJoint G root A missing := by
  let B := higherRouteAt G root A missing ∩ jointConn (↑A : Set V)
  let μ := prodBernoulli (twoProfile q)
  have hfalse : ∀ᵐ ν ∂μ, copy false ν ⊆ G.edgeSet := by
    apply (ae_map_iff (measurable_copy false).aemeasurable
      (MeasurableSet.of_discrete : MeasurableSet {ω : Config V | ω ⊆ G.edgeSet})).1
    rw [map_copy q false]
    exact ae_config_subset_host G q hq
  have htrue : ∀ᵐ ν ∂μ, copy true ν ⊆ G.edgeSet := by
    apply (ae_map_iff (measurable_copy true).aemeasurable
      (MeasurableSet.of_discrete : MeasurableSet {ω : Config V | ω ⊆ G.edgeSet})).1
    rw [map_copy q true]
    exact ae_config_subset_host G q hq
  filter_upwards [hfalse, htrue] with ν hfalseν htrueν
  intro hν
  have hgood := higherGoodOrientation_or_exchange hrootA hnonroot hfalseν htrueν
    hν.1.1 hν.1.2 hν.2.2
  rcases hgood with hgood | hgood
  · exact Or.inl ⟨hν, hgood⟩
  · apply Or.inr
    refine ⟨higherCopyExchange G root A missing ν,
      ⟨mem_joint_higherCopyExchange G root A missing B hν, hgood⟩, ?_⟩
    exact higherCopyExchange_involutive G root A missing ν

/-- The native diagonal joint numerator is bounded by twice the actual source
good event, with the exact measure-preserving higher copy exchange. -/
theorem prodBernoulli_higherRouteJoint_le_two_mul_good
    (G : SimpleGraph V) (root : V) (A : Finset V) (missing : V)
    (q : Sym2 V → unitInterval) (hrootA : root ∈ A)
    (hnonroot : ((A.erase missing).erase root).Nonempty)
    (hq : ∀ e, e ∉ G.edgeSet → q e = 0) :
    let B := higherRouteAt G root A missing ∩ jointConn (↑A : Set V)
    prodBernoulli (twoProfile q)
      (FiniteTree.joint (nativeHigherDfsContinuation G root A missing) B B) ≤
        2 * prodBernoulli (twoProfile q) (HigherGoodRouteJoint G root A missing) := by
  intro B
  exact prodBernoulli_le_two_mul_good_of_ae_exchange_cover G root A missing q _ _
    (higherRouteJoint_le_ae_good_union_exchange G root A missing q hrootA hnonroot hq)

/-- **Per-route square bound into the actual good event.**  Continuation/HK
supplies the lower bound and the source good/opposite cover supplies the exact
factor `2`.  Conversion of the good event to the full root-free terminal sum is
not assumed. -/
theorem higherRouteJoint_sq_le_two_mul_route_mul_good
    (G : SimpleGraph V) (root : V) (A : Finset V) (missing : V)
    (q : Sym2 V → unitInterval) (hrootA : root ∈ A)
    (hnonroot : ((A.erase missing).erase root).Nonempty)
    (hq : ∀ e, e ∉ G.edgeSet → q e = 0) :
    law q (higherRouteAt G root A missing ∩ jointConn (↑A : Set V)) ^ 2 ≤
      2 * law q (higherRouteAt G root A missing) *
        prodBernoulli (twoProfile q) (HigherGoodRouteJoint G root A missing) := by
  let B := higherRouteAt G root A missing ∩ jointConn (↑A : Set V)
  let J := FiniteTree.joint (nativeHigherDfsContinuation G root A missing) B B
  let Gd := HigherGoodRouteJoint G root A missing
  let μ := prodBernoulli (twoProfile q)
  have hlower : law q B ^ 2 ≤ law q (higherRouteAt G root A missing) * μ J := by
    exact FiniteTree.GladkovCS.continuation_hk_sq_of_isUpperSet q _ _
      (higherDfsTree_continues_nativeHigherDfsContinuation G root A missing)
      (higherDfsTree_allS G root A missing)
      (higherDfsTree_wellFormed G root A missing)
      (nativeHigherDfsContinuation_wellFormed G root A missing)
      (higherDfsTree_gladkovCS_decides_higherRouteAt G root A missing)
      (FiniteTree.GladkovCS.gladkovCS_decides_of_evalRevealed_eq_univ
        (evalRevealed_nativeHigherDfsContinuation G root A missing) B)
      rfl (isUpperSet_jointConn _)
  have hupper : μ J ≤ 2 * μ Gd := by
    exact prodBernoulli_higherRouteJoint_le_two_mul_good
      G root A missing q hrootA hnonroot hq
  change law q B ^ 2 ≤ 2 * law q (higherRouteAt G root A missing) * μ Gd
  calc
    law q B ^ 2 ≤ law q (higherRouteAt G root A missing) * μ J := hlower
    _ ≤ law q (higherRouteAt G root A missing) * (2 * μ Gd) := by gcongr
    _ = 2 * law q (higherRouteAt G root A missing) * μ Gd := by ring

end

end PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS

set_option linter.hashCommand false

namespace PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS

#print axioms mem_evalFirst_native_iff_of_mem_revealed
#print axioms higherDfs_higherCopyExchange
#print axioms exists_sharedTreeSplitRealization_of_higherGoodOrientation
#print axioms exists_vdbk_of_higherGoodOrientation
#print axioms higherGoodOrientation_or_exchange
#print axioms higherRouteJoint_le_ae_good_union_exchange
#print axioms prodBernoulli_higherRouteJoint_le_two_mul_good
#print axioms higherRouteJoint_sq_le_two_mul_route_mul_good

end PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS
