/-
New work in Ultramath `smx5its8m`, member `m1`, direction `d5`.
Production base `4a97f6679c333f484d245d983c36fbbb032dd829`.
Original formalization; no third-party source code is copied.
-/

module

public import
  PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.HigherRouteGeometry.HostSplit.Basic
public import
  PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.HigherRouteGeometry.Continuation.Symmetry.Basic

/-!
# Root-free terminal splits from the higher DFS

The final retained terminal of the stopped higher DFS is discovered at the
first time that all retained terminals have been found. It is therefore not
the root. Its side of the accepted host split supplies the nonempty root-free
set required by the source terminal sum; the complementary set contains the
root and need not be root-free.
-/

set_option autoImplicit false

@[expose] public section

namespace PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS

open MeasureTheory PercLib.Probability PercLib.Percolation.Bond Set

noncomputable section

attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- At the first successful higher-DFS step, the new final endpoint is a
retained terminal different from the already visited root. -/
theorem exists_retained_getLast_step_ne_root (G : SimpleGraph V) (ω : Config V)
    (A : Finset V) (missing root : V) (st : State V)
    (hroot : root ∈ st.visited)
    (hn : ¬retainedFound A missing st)
    (hf : retainedFound A missing (step G ω ∅ st))
    (hh : ¬st.halted) (hs : st.stack ≠ []) :
    ∃ x ∈ (A.erase missing).erase root,
      (finalPath (step G ω ∅ st)).getLast? = some x := by
  classical
  obtain ⟨x, hxA, hx⟩ := Finset.not_subset.mp hn
  obtain ⟨fr, rest, hstack⟩ := List.exists_cons_of_ne_nil hs
  obtain ⟨v, remaining⟩ := fr
  cases remaining with
  | nil =>
      exfalso
      apply hn
      have hv : (step G ω ∅ st).visited = st.visited := by
        simp [step, hh, hstack]
      rw [retainedFound, ← hv]
      exact hf
  | cons w ws =>
      by_cases he : s(v, w) ∈ st.revealed
      · exfalso
        apply hn
        have hv : (step G ω ∅ st).visited = st.visited := by
          simp [step, hh, hstack, he]
        rw [retainedFound, ← hv]
        exact hf
      · by_cases hnew : s(v, w) ∈ ω ∧ w ∉ st.visited
        · have hxi : x ∈ insert w st.visited := by
            have hxf := hf hxA
            simpa [step, hh, hstack, he, hnew] using hxf
          have hxw : x = w := by
            rw [Finset.mem_insert] at hxi
            exact hxi.resolve_right hx
          subst x
          have hwr : w ≠ root := by
            intro hwr
            subst w
            exact hnew.2 hroot
          refine ⟨w, Finset.mem_erase.mpr ⟨hwr, hxA⟩, ?_⟩
          simp [finalPath, step, hh, hstack, he, hnew, List.getLast?_reverse]
        · exfalso
          apply hn
          have hv : (step G ω ∅ st).visited = st.visited := by
            simp [step, hh, hstack, he, hnew]
          rw [retainedFound, ← hv]
          exact hf

/-- The active path of a successful stopped higher run ends at a root-free
retained terminal whenever the run starts from a valid nonterminal snapshot. -/
theorem exists_retained_getLast_higherRun_ne_root
    (G : SimpleGraph V) (ω : Config V) (A : Finset V) (missing root : V)
    (fuel : ℕ) :
    ∀ st : State V, SnapshotValid G ω root st →
      ¬retainedFound A missing st →
      retainedFound A missing (higherRun G ω A missing fuel st) →
      ∃ x ∈ (A.erase missing).erase root,
        (finalPath (higherRun G ω A missing fuel st)).getLast? = some x := by
  induction fuel with
  | zero =>
      intro st _ hn hf
      exact (hn hf).elim
  | succ fuel ih =>
      intro st hS hn hf
      rw [higherRun] at hf ⊢
      by_cases ht : retainedFound A missing st ∨ st.halted ∨ st.stack = []
      · simp only [ht, ↓reduceIte] at hf
        exact (hn hf).elim
      · simp only [ht, ↓reduceIte] at hf ⊢
        push Not at ht
        by_cases hfstep : retainedFound A missing (step G ω ∅ st)
        · obtain ⟨x, hxA, hx⟩ := exists_retained_getLast_step_ne_root
            G ω A missing root st hS.routeValid.valid.root_mem ht.1 hfstep
              ht.2.1 ht.2.2
          have heq : higherRun G ω A missing fuel (step G ω ∅ st) =
              step G ω ∅ st := by
            cases fuel with
            | zero => rfl
            | succ fuel => simp [higherRun, hfstep]
          rw [heq]
          exact ⟨x, hxA, hx⟩
        · exact ih _ (snapshotValid_step G ω root st hS ht.2.1 ht.2.2) hfstep hf

end

end PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS


namespace PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS

open MeasureTheory PercLib.Probability PercLib.Percolation.Bond Set

noncomputable section

attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The accepted concrete host split can be chosen using a retained endpoint
which is distinct from the root as well as from the missing terminal. -/
theorem exists_host_sharedTreeSplit_higherDfs_ne_root
    {G : SimpleGraph V} {σ : Config V} {root missing split q₂ : V} {A : Finset V}
    (hinit : ¬retainedFound A missing (initial G root ∅))
    (hroute : σ ∈ higherRouteAt G root A missing)
    (hsplit : split ∈ pathVertices (higherDfs G root A missing σ))
    (hq₂ : q₂ ∈ pathVertices (higherDfs G root A missing σ)) :
    ∃ (H : SharedTreeSplit G split) (last : V),
      last ∈ (A.erase missing).erase root ∧ q₂ ∈ H.right.verts ∧
      ((root ∈ H.left.verts ∧ last ∈ H.right.verts) ∨
        (last ∈ H.left.verts ∧ root ∈ H.right.verts)) ∧
      ∀ x : (higherDfs G root A missing σ).visited,
        x.val ∈ H.left.verts ∨ x.val ∈ H.right.verts := by
  classical
  let st := higherDfs G root A missing σ
  have hS := snapshotValid_higherDfs G root A missing σ
  obtain ⟨last, hlastA, hgetLast⟩ := exists_retained_getLast_higherRun_ne_root
    G σ A missing root (work (initial G root ∅) + 1) (initial G root ∅)
      (snapshotValid_initial G root σ) hinit hroute.2.1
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
  have hlastPath : last ∈ finalPath st := by
    rw [← hsupp]
    exact p.end_mem_support
  have hlast := visited_of_mem_finalPath hS.routeValid hlastPath
  have hsplitPath : split ∈ finalPath st :=
    mem_finalPath_iff_mem_pathVertices.mpr hsplit
  have hq₂Path : q₂ ∈ finalPath st := mem_finalPath_iff_mem_pathVertices.mpr hq₂
  have hsplitVis := visited_of_mem_finalPath hS.routeValid hsplitPath
  have hq₂Vis := visited_of_mem_finalPath hS.routeValid hq₂Path
  obtain ⟨T, hT, hedge, pT, hpT, hsuppT⟩ :=
    exists_snapshot_tree_containing_path hS p hp hpopen hlast
  have hsplitT : (⟨split, hsplitVis⟩ : st.visited) ∈ pT.support := by
    apply hsuppT
    rw [hsupp]
    exact hsplitPath
  have hKG : T.spanningCoe ≤ G := by
    intro x y hxy
    rcases (SimpleGraph.map_adj
      (Function.Embedding.subtype (st.visited : Set V)) T x y).mp hxy with
      ⟨u, v, huv, hx, hy⟩
    rw [← hx, ← hy]
    exact (hedge u v huv).1
  obtain ⟨H, hq₂H, hterm, hcover⟩ := exists_host_sharedTreeSplit_of_tree_path
    hT hKG (q₂ := ⟨q₂, hq₂Vis⟩) pT hpT hsplitT
  exact ⟨H, last, hlastA, hq₂H, hterm, hcover⟩

end

end PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS


namespace PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS

open MeasureTheory PercLib.Probability PercLib.Percolation.Bond Set

noncomputable section

attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
/-- A root/last terminal cover gives the exact source terminal split. The
root-free side consists of all non-root retained terminals on the last
terminal's side; the complementary side contains the root. -/
theorem exists_source_terminal_split_of_root_last
    {G : SimpleGraph V} {A : Finset V} {root missing last split : V}
    (H : SharedTreeSplit G split)
    (hroot : root ∈ A.erase missing)
    (hlast : last ∈ (A.erase missing).erase root)
    (hterm : (root ∈ H.left.verts ∧ last ∈ H.right.verts) ∨
      (last ∈ H.left.verts ∧ root ∈ H.right.verts))
    (hcover : ∀ x ∈ A.erase missing, x ∈ H.left.verts ∨ x ∈ H.right.verts) :
    ∃ S ∈ ((A.erase root).erase missing).powerset.erase ∅,
      ((A \ S).erase missing).Nonempty ∧
      (((↑S : Set V) ⊆ H.left.verts ∧
          (↑((A \ S).erase missing) : Set V) ⊆ H.right.verts) ∨
        ((↑((A \ S).erase missing) : Set V) ⊆ H.left.verts ∧
          (↑S : Set V) ⊆ H.right.verts)) := by
  classical
  let B : Finset V := A.erase missing
  let U : Finset V := B.erase root
  have hsubU (S : Finset V) (hS : S ⊆ U) :
      S ⊆ (A.erase root).erase missing := by
    intro x hx
    have hxU := hS hx
    have hxne : x ≠ root := (Finset.mem_erase.mp hxU).1
    have hxB : x ∈ A.erase missing := Finset.mem_of_mem_erase hxU
    have hxB' := Finset.mem_erase.mp hxB
    exact Finset.mem_erase.mpr
      ⟨hxB'.1, Finset.mem_erase.mpr ⟨hxne, hxB'.2⟩⟩
  have hrootA : root ∈ A := Finset.mem_of_mem_erase hroot
  have hrootNe : root ≠ missing := (Finset.mem_erase.mp hroot).1
  rcases hterm with hterm | hterm
  · let S : Finset V := U.filter (fun x => x ∈ H.right.verts)
    have hSsub : S ⊆ U := Finset.filter_subset _ _
    have hlastS : last ∈ S := by
      exact Finset.mem_filter.mpr ⟨hlast, hterm.2⟩
    have hS0 : S ≠ ∅ := by
      intro hS0
      rw [hS0] at hlastS
      simp at hlastS
    have hSU : S ∈ ((A.erase root).erase missing).powerset.erase ∅ := by
      exact Finset.mem_erase.mpr
        ⟨hS0, Finset.mem_powerset.mpr (hsubU S hSsub)⟩
    have hrootS : root ∉ S := by
      intro hrS
      exact (Finset.mem_erase.mp (hSsub hrS)).1 rfl
    have hrootComp : root ∈ (A \ S).erase missing := by
      exact Finset.mem_erase.mpr
        ⟨hrootNe, Finset.mem_sdiff.mpr ⟨hrootA, hrootS⟩⟩
    refine ⟨S, hSU, ⟨root, hrootComp⟩, Or.inr ⟨?_, ?_⟩⟩
    · intro x hx
      have hxB : x ∈ B := Finset.mem_erase.mpr
        ⟨(Finset.mem_erase.mp hx).1,
          (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hx)).1⟩
      rcases hcover x hxB with hxL | hxR
      · exact hxL
      · by_cases hxr : x = root
        · subst x
          exact hterm.1
        · exfalso
          have hxS : x ∈ S := by
            apply Finset.mem_filter.mpr
            exact ⟨Finset.mem_erase.mpr ⟨hxr, hxB⟩, hxR⟩
          exact (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hx)).2 hxS
    · intro x hx
      exact (Finset.mem_filter.mp hx).2
  · let S : Finset V := U.filter (fun x => x ∈ H.left.verts)
    have hSsub : S ⊆ U := Finset.filter_subset _ _
    have hlastS : last ∈ S := by
      exact Finset.mem_filter.mpr ⟨hlast, hterm.1⟩
    have hS0 : S ≠ ∅ := by
      intro hS0
      rw [hS0] at hlastS
      simp at hlastS
    have hSU : S ∈ ((A.erase root).erase missing).powerset.erase ∅ := by
      exact Finset.mem_erase.mpr
        ⟨hS0, Finset.mem_powerset.mpr (hsubU S hSsub)⟩
    have hrootS : root ∉ S := by
      intro hrS
      exact (Finset.mem_erase.mp (hSsub hrS)).1 rfl
    have hrootComp : root ∈ (A \ S).erase missing := by
      exact Finset.mem_erase.mpr
        ⟨hrootNe, Finset.mem_sdiff.mpr ⟨hrootA, hrootS⟩⟩
    refine ⟨S, hSU, ⟨root, hrootComp⟩, Or.inl ⟨?_, ?_⟩⟩
    · intro x hx
      exact (Finset.mem_filter.mp hx).2
    · intro x hx
      have hxB : x ∈ B := Finset.mem_erase.mpr
        ⟨(Finset.mem_erase.mp hx).1,
          (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hx)).1⟩
      rcases hcover x hxB with hxL | hxR
      · by_cases hxr : x = root
        · subst x
          exact hterm.2
        · exfalso
          have hxS : x ∈ S := by
            apply Finset.mem_filter.mpr
            exact ⟨Finset.mem_erase.mpr ⟨hxr, hxB⟩, hxL⟩
          exact (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hx)).2 hxS
      · exact hxR

end

end PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS


namespace PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS

open MeasureTheory PercLib.Probability PercLib.Percolation.Bond Set

noncomputable section

attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
/-- Every subset of the retained terminals gives the exact complementary
finite partition used by the source sum. -/
theorem source_terminal_partition (A S : Finset V) (missing : V)
    (hS : S ⊆ A.erase missing) :
    S ∪ ((A \ S).erase missing) = A.erase missing ∧
      Disjoint S ((A \ S).erase missing) := by
  classical
  constructor
  · ext x
    constructor
    · intro hx
      rcases Finset.mem_union.mp hx with hxS | hxC
      · exact hS hxS
      · exact Finset.mem_erase.mpr
          ⟨(Finset.mem_erase.mp hxC).1,
            (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hxC)).1⟩
    · intro hx
      by_cases hxS : x ∈ S
      · exact Finset.mem_union.mpr (Or.inl hxS)
      · apply Finset.mem_union.mpr
        apply Or.inr
        exact Finset.mem_erase.mpr
          ⟨(Finset.mem_erase.mp hx).1,
            Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase hx, hxS⟩⟩
  · apply Finset.disjoint_left.mpr
    intro x hxS hxC
    exact (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hxC)).2 hxS

/-- The concrete higher-DFS host split induces the source's nonempty root-free
terminal set and its exact complementary terminal partition, in one of the two
orientations required by the realization interface. -/
theorem exists_host_sharedTreeSplit_higherDfs_rootFree
    {G : SimpleGraph V} {σ : Config V} {root missing split q₂ : V} {A : Finset V}
    (hrootA : root ∈ A)
    (hinit : ¬retainedFound A missing (initial G root ∅))
    (hroute : σ ∈ higherRouteAt G root A missing)
    (hsplit : split ∈ pathVertices (higherDfs G root A missing σ))
    (hq₂ : q₂ ∈ pathVertices (higherDfs G root A missing σ)) :
    ∃ (H : SharedTreeSplit G split) (S : Finset V),
      q₂ ∈ H.right.verts ∧
      S ∈ ((A.erase root).erase missing).powerset.erase ∅ ∧
      ((A \ S).erase missing).Nonempty ∧
      S ∪ ((A \ S).erase missing) = A.erase missing ∧
      Disjoint S ((A \ S).erase missing) ∧
      (((↑S : Set V) ⊆ H.left.verts ∧
          (↑((A \ S).erase missing) : Set V) ⊆ H.right.verts) ∨
        ((↑((A \ S).erase missing) : Set V) ⊆ H.left.verts ∧
          (↑S : Set V) ⊆ H.right.verts)) := by
  classical
  obtain ⟨H, last, hlast, hq₂H, hterm, hcover⟩ :=
    exists_host_sharedTreeSplit_higherDfs_ne_root hinit hroute hsplit hq₂
  have hroot : root ∈ A.erase missing := by
    exact Finset.mem_erase.mpr
      ⟨(Finset.mem_erase.mp hroute.1).1.symm, hrootA⟩
  have hcover' : ∀ x ∈ A.erase missing,
      x ∈ H.left.verts ∨ x ∈ H.right.verts := by
    intro x hx
    exact hcover ⟨x, hroute.2.1 hx⟩
  obtain ⟨S, hSU, hcomp, horient⟩ := exists_source_terminal_split_of_root_last
    H hroot hlast hterm hcover'
  have hSsubU : S ⊆ (A.erase root).erase missing :=
    Finset.mem_powerset.mp (Finset.mem_of_mem_erase hSU)
  have hSsub : S ⊆ A.erase missing := by
    intro x hx
    have hxU := hSsubU hx
    exact Finset.mem_erase.mpr
      ⟨(Finset.mem_erase.mp hxU).1,
        Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hxU)⟩
  obtain ⟨hcoverFin, hdisj⟩ := source_terminal_partition A S missing hSsub
  exact ⟨H, S, hq₂H, hSU, hcomp, hcoverFin, hdisj, horient⟩

end

end PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS


namespace PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS

open MeasureTheory PercLib.Probability PercLib.Percolation.Bond Set

noncomputable section

attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Root-free source terminal data together with the accepted first-copy
revealed/open certificates for both pieces of the actual host split. -/
theorem exists_host_sharedTreeSplit_higherDfs_rootFree_certificate
    {G : SimpleGraph V} {σ : Config V} {root missing split q₂ : V} {A : Finset V}
    (hrootA : root ∈ A)
    (hinit : ¬retainedFound A missing (initial G root ∅))
    (hroute : σ ∈ higherRouteAt G root A missing)
    (hsplit : split ∈ pathVertices (higherDfs G root A missing σ))
    (hq₂ : q₂ ∈ pathVertices (higherDfs G root A missing σ)) :
    ∃ (H : SharedTreeSplit G split) (S : Finset V),
      q₂ ∈ H.right.verts ∧
      S ∈ ((A.erase root).erase missing).powerset.erase ∅ ∧
      S.Nonempty ∧ ((A \ S).erase missing).Nonempty ∧
      S ∪ ((A \ S).erase missing) = A.erase missing ∧
      Disjoint S ((A \ S).erase missing) ∧
      (((↑S : Set V) ⊆ H.left.verts ∧
          (↑((A \ S).erase missing) : Set V) ⊆ H.right.verts) ∨
        ((↑((A \ S).erase missing) : Set V) ⊆ H.left.verts ∧
          (↑S : Set V) ⊆ H.right.verts)) ∧
      (∀ e ∈ H.left.edgeSet,
        e ∈ σ ∧ e ∈ (higherDfs G root A missing σ).revealed) ∧
      (∀ e ∈ H.right.edgeSet,
        e ∈ σ ∧ e ∈ (higherDfs G root A missing σ).revealed) := by
  classical
  let st := higherDfs G root A missing σ
  have hS := snapshotValid_higherDfs G root A missing σ
  obtain ⟨last, hlastA, hgetLast⟩ := exists_retained_getLast_higherRun_ne_root
    G σ A missing root (work (initial G root ∅) + 1) (initial G root ∅)
      (snapshotValid_initial G root σ) hinit hroute.2.1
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
  have hlastPath : last ∈ finalPath st := by
    rw [← hsupp]
    exact p.end_mem_support
  have hlast := visited_of_mem_finalPath hS.routeValid hlastPath
  have hsplitPath : split ∈ finalPath st :=
    mem_finalPath_iff_mem_pathVertices.mpr hsplit
  have hq₂Path : q₂ ∈ finalPath st := mem_finalPath_iff_mem_pathVertices.mpr hq₂
  have hsplitVis := visited_of_mem_finalPath hS.routeValid hsplitPath
  have hq₂Vis := visited_of_mem_finalPath hS.routeValid hq₂Path
  obtain ⟨T, hT, hedge, pT, hpT, hsuppT⟩ :=
    exists_snapshot_tree_containing_path hS p hp hpopen hlast
  have hsplitT : (⟨split, hsplitVis⟩ : st.visited) ∈ pT.support := by
    apply hsuppT
    rw [hsupp]
    exact hsplitPath
  have hKG : T.spanningCoe ≤ G := by
    intro x y hxy
    rcases (SimpleGraph.map_adj
      (Function.Embedding.subtype (st.visited : Set V)) T x y).mp hxy with
      ⟨u, v, huv, hx, hy⟩
    rw [← hx, ← hy]
    exact (hedge u v huv).1
  obtain ⟨H, hq₂H, hterm, hcover, hleftE, hrightE⟩ :=
    exists_host_sharedTreeSplit_of_tree_path_with_edges
      (fun e => e ∈ σ ∧ e ∈ st.revealed) hT hKG (fun u v huv => (hedge u v huv).2)
      (q₂ := ⟨q₂, hq₂Vis⟩) pT hpT hsplitT
  have hroot : root ∈ A.erase missing := by
    exact Finset.mem_erase.mpr
      ⟨(Finset.mem_erase.mp hroute.1).1.symm, hrootA⟩
  have hcover' : ∀ x ∈ A.erase missing,
      x ∈ H.left.verts ∨ x ∈ H.right.verts := by
    intro x hx
    exact hcover ⟨x, hroute.2.1 hx⟩
  obtain ⟨S, hSU, hcomp, horient⟩ := exists_source_terminal_split_of_root_last
    H hroot hlastA hterm hcover'
  have hSnonempty : S.Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    exact (Finset.mem_erase.mp hSU).1
  have hSsubU : S ⊆ (A.erase root).erase missing :=
    Finset.mem_powerset.mp (Finset.mem_of_mem_erase hSU)
  have hSsub : S ⊆ A.erase missing := by
    intro x hx
    have hxU := hSsubU hx
    exact Finset.mem_erase.mpr
      ⟨(Finset.mem_erase.mp hxU).1,
        Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hxU)⟩
  obtain ⟨hcoverFin, hdisj⟩ := source_terminal_partition A S missing hSsub
  exact ⟨H, S, hq₂H, hSU, hSnonempty, hcomp, hcoverFin, hdisj, horient,
    hleftE, hrightE⟩

end

end PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS


namespace PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS

open MeasureTheory PercLib.Probability PercLib.Percolation.Bond Set

noncomputable section

attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Complete first-stage higher-DFS geometry with the exact source terminal
split.  This retains both unique off-revealed connectors and all accepted
first-copy tree-edge certificates.  It deliberately does not assert openness
of the right piece in the second copy. -/
theorem exists_higherDfs_host_geometry_rootFree
    {G : SimpleGraph V} {σ τ : Config V} {root missing : V} {A : Finset V}
    (hσ : σ ⊆ G.edgeSet) (hτ : τ ⊆ G.edgeSet) (hrootA : root ∈ A)
    (hnonroot : ((A.erase missing).erase root).Nonempty)
    (hroute : σ ∈ higherRouteAt G root A missing)
    (hAσ : σ ∈ jointConn A) (hAτ : τ ∈ jointConn A)
    (hagree : ∀ e ∈ (higherDfs G root A missing σ).revealed,
      e ∈ τ → e ∈ σ) :
    ∃ (v₁ v₂ : V) (q₁ : G.Walk missing v₁) (q₂ : G.Walk missing v₂)
      (H : SharedTreeSplit G v₁) (S : Finset V),
      v₂ ∈ H.right.verts ∧
      S ∈ ((A.erase root).erase missing).powerset.erase ∅ ∧
      S.Nonempty ∧ ((A \ S).erase missing).Nonempty ∧
      S ∪ ((A \ S).erase missing) = A.erase missing ∧
      Disjoint S ((A \ S).erase missing) ∧
      (((↑S : Set V) ⊆ H.left.verts ∧
          (↑((A \ S).erase missing) : Set V) ⊆ H.right.verts) ∨
        ((↑((A \ S).erase missing) : Set V) ⊆ H.left.verts ∧
          (↑S : Set V) ⊆ H.right.verts)) ∧
      (∀ e ∈ q₁.edges, e ∈ σ) ∧ (∀ e ∈ q₂.edges, e ∈ τ) ∧
      (∀ e ∈ q₁.edges, e ∉ (higherDfs G root A missing σ).revealed) ∧
      (∀ e ∈ q₂.edges, e ∉ (higherDfs G root A missing σ).revealed) ∧
      (∀ w ∈ q₁.support,
        w ∈ (higherDfs G root A missing σ).visited → w = v₁) ∧
      (∀ w ∈ q₂.support,
        w ∈ (higherDfs G root A missing σ).visited → w = v₂) ∧
      (∀ e ∈ H.left.edgeSet,
        e ∈ σ ∧ e ∈ (higherDfs G root A missing σ).revealed) ∧
      (∀ e ∈ H.right.edgeSet,
        e ∈ σ ∧ e ∈ (higherDfs G root A missing σ).revealed) := by
  classical
  have hinit : ¬retainedFound A missing (initial G root ∅) := by
    intro hf
    obtain ⟨x, hx⟩ := hnonroot
    have hxA : x ∈ A.erase missing := Finset.mem_of_mem_erase hx
    have hxroot : x ≠ root := (Finset.mem_erase.mp hx).1
    have hxf := hf hxA
    have hxeq : x = root := by simpa [initial] using hxf
    exact hxroot hxeq
  obtain ⟨_, _, _, _, v₁, q₁, v₂, q₂, hv₁, hv₂, hq₁σ, hq₁, hu₁,
    hq₂τ, hq₂, hu₂⟩ := exists_snapshot_tree_and_unique_connectors
      hσ hτ hroute hrootA hAσ hAτ hagree
  obtain ⟨H, S, hv₂H, hSU, hS0, hcomp, hcoverFin, hdisj, horient,
    hleftE, hrightE⟩ := exists_host_sharedTreeSplit_higherDfs_rootFree_certificate
      hrootA hinit hroute hv₁ hv₂
  exact ⟨v₁, v₂, q₁, q₂, H, S, hv₂H, hSU, hS0, hcomp, hcoverFin, hdisj,
    horient, hq₁σ, hq₂τ, hq₁, hq₂, hu₁, hu₂, hleftE, hrightE⟩

end

end PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS


namespace PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS

open MeasureTheory PercLib.Probability PercLib.Percolation.Bond Set

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
/-- Membership in the source's powerset domain forces the root into the
complementary terminal set whenever the root is retained. -/
theorem root_mem_source_complement {A S : Finset V} {root missing : V}
    (hroot : root ∈ A.erase missing)
    (hS : S ∈ ((A.erase root).erase missing).powerset.erase ∅) :
    root ∈ (A \ S).erase missing := by
  classical
  have hSsub : S ⊆ (A.erase root).erase missing :=
    Finset.mem_powerset.mp (Finset.mem_of_mem_erase hS)
  have hrootS : root ∉ S := by
    intro hrS
    have hrInner : root ∈ A.erase root := Finset.mem_of_mem_erase (hSsub hrS)
    exact (Finset.mem_erase.mp hrInner).1 rfl
  exact Finset.mem_erase.mpr
    ⟨(Finset.mem_erase.mp hroot).1,
      Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase hroot, hrootS⟩⟩

end

end PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS


set_option linter.hashCommand false

namespace PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS

#print axioms exists_retained_getLast_step_ne_root
#print axioms exists_retained_getLast_higherRun_ne_root
#print axioms exists_host_sharedTreeSplit_higherDfs_ne_root
#print axioms exists_source_terminal_split_of_root_last
#print axioms source_terminal_partition
#print axioms exists_host_sharedTreeSplit_higherDfs_rootFree
#print axioms exists_host_sharedTreeSplit_higherDfs_rootFree_certificate
#print axioms exists_higherDfs_host_geometry_rootFree
#print axioms root_mem_source_complement

end PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS


namespace PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS

open MeasureTheory PercLib.Probability PercLib.Percolation.Bond Set
open PercLib.GladkovAmalgam.FiniteTree.GladkovCS
open PercLib.GladkovAmalgam

noncomputable section

attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Exact Assembly host realization with the root-free terminal split.** On
the diagonal native joint route/connection event, the concrete higher DFS
supplies both orientations of `SharedTreeSplitRealization` for a nonempty set
in the source's powerset domain. The second-copy right-piece certificate uses
only exact evaluation on revealed coordinates, not joint connectivity. -/
theorem exists_source_realization_nativeHigherDfsContinuation_rootFree
    {G : SimpleGraph V} {root missing : V} {A : Finset V}
    {ν : Set (Sym2 V × Bool)}
    (hfalse : copy false ν ⊆ G.edgeSet) (htrue : copy true ν ⊆ G.edgeSet)
    (hrootA : root ∈ A) (hnonroot : ((A.erase missing).erase root).Nonempty)
    (hν : ν ∈ FiniteTree.joint (nativeHigherDfsContinuation G root A missing)
      (higherRouteAt G root A missing ∩ jointConn (↑A : Set V))
      (higherRouteAt G root A missing ∩ jointConn (↑A : Set V))) :
    ∃ S ∈ ((A.erase root).erase missing).powerset.erase ∅,
      SharedTreeSplitRealization G (nativeHigherDfsContinuation G root A missing)
        ν (↑S : Set V) (↑((A \ S).erase missing) : Set V) missing ∨
      SharedTreeSplitRealization G (nativeHigherDfsContinuation G root A missing)
        ν (↑((A \ S).erase missing) : Set V) (↑S : Set V) missing := by
  classical
  let T := nativeHigherDfsContinuation G root A missing
  let σ := copy false ν
  let τ := FiniteTree.evalFirst T ν
  have heval0 (U : FiniteTree (Sym2 V)) (e : Sym2 V)
      (he : e ∈ FiniteTree.evalSet U ν) :
      e ∈ FiniteTree.evalFirst U ν ↔ e ∈ copy false ν := by
    simp only [FiniteTree.evalFirst, amalFirst, Set.mem_ofPred_eq, he, true_and,
      not_true_eq_false, false_and, or_false, copy]
  have heval (e : Sym2 V)
      (he : e ∈ (higherDfs G root A missing (copy false ν)).revealed) :
      e ∈ FiniteTree.evalFirst T ν ↔ e ∈ copy false ν := by
    apply heval0 T
    rw [show T = nativeHigherDfsContinuation G root A missing from rfl,
      evalSet_nativeHigherDfsContinuation]
    exact he
  have hτ : τ ⊆ G.edgeSet := by
    intro e he
    simp only [τ, T, FiniteTree.evalFirst, evalSet_nativeHigherDfsContinuation,
      amalFirst, Set.mem_ofPred_eq] at he
    rcases he with he | he
    · exact hfalse he.2
    · exact htrue he.2
  have hagree : ∀ e ∈ (higherDfs G root A missing σ).revealed,
      e ∈ τ → e ∈ σ := by
    intro e he heτ
    exact (heval e he).1 heτ
  obtain ⟨v₁, v₂, q₁, q₂, H, S, hv₂, hSU, hS0, hcomp0, _hcover, _hdisj,
    horient, hq₁σ, hq₂τ, hq₁S, hq₂S, _hu₁, _hu₂, hleft, hright⟩ :=
    exists_higherDfs_host_geometry_rootFree hfalse hτ hrootA hnonroot hν.1.1
      hν.1.2 hν.2.2 hagree
  have hleftσ : ∀ e ∈ H.left.edgeSet, e ∈ σ := by
    intro e he
    exact (hleft e he).1
  have hrightτ : ∀ e ∈ H.right.edgeSet, e ∈ τ := by
    intro e he
    exact (heval e (hright e he).2).2 (hright e he).1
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
  have hreal {L R : Set V} (hL0 : L.Nonempty) (hR0 : R.Nonempty)
      (hsubL : L ⊆ H.left.verts) (hsubR : R ⊆ H.right.verts) :
      SharedTreeSplitRealization G T ν L R missing :=
    ⟨v₁, v₂, H, q₁, q₂, hL0, hR0, hsubL, hsubR, hv₂,
      hleftσ, hrightτ, hq₁σ, hq₂τ, hq₁, hq₂⟩
  have hS0' : (↑S : Set V).Nonempty := by
    obtain ⟨x, hx⟩ := hS0
    exact ⟨x, hx⟩
  have hcomp0' : (↑((A \ S).erase missing) : Set V).Nonempty := by
    obtain ⟨x, hx⟩ := hcomp0
    exact ⟨x, hx⟩
  refine ⟨S, hSU, ?_⟩
  rcases horient with horient | horient
  · exact Or.inl (hreal hS0' hcomp0' horient.1 horient.2)
  · exact Or.inr (hreal hcomp0' hS0' horient.1 horient.2)

end

end PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS


set_option linter.hashCommand false

namespace PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS

#print axioms exists_source_realization_nativeHigherDfsContinuation_rootFree

end PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS
