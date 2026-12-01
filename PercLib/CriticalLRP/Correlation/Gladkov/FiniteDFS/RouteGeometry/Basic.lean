/-
Accepted and independently rebuilt from Ultramath `smx51hdph`, member `m5`.
Production review base `c3954b993719047facf3e0a2c918785c730bb154`;
reviewed scratch source `.ultramath/smx51hdph/m5/Basic.lean`.

Copyright (c) 2026 PercLib contributors. Released under Apache 2.0.

Derived from the unaccepted Ultramath `smx46t47y/m2/Basic.lean` draft.
Independently checked and repaired by `smx51hdph/m5` against production
`c3954b993719047facf3e0a2c918785c730bb154`.  The repairs qualify
`measurable_copy` and convert connection membership to the reversed
`Reachable` orientation used by the geometric construction.

The actual final DFS path and its off-path geometry, following Gladkov,
arXiv:2408.08457v2, Section 6.2.
-/
module

public import PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.Tree.Basic
public import PercLib.CriticalLRP.Correlation.Gladkov.DecisionTree.VDBK.FiniteTree.Basic
public import PercLib.Percolation.Bond.Forest
public import PercLib.Probability.DisjointOccurrence
public import PercLib.Probability.OpenEventHarris
public import Mathlib.Data.List.Chain

/-!
# The DFS stack is a certified final path

All results here concern `FiniteDFS.dfs` on an arbitrary finite simple host.
No graph finiteness axiom, repeated-query convention, or abstract replacement
for the execution is introduced.
-/

set_option autoImplicit false

@[expose] public section

namespace PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS

open MeasureTheory PercLib.Probability PercLib.Percolation.Bond Set

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The unordered edges between consecutive vertices of a vertex list. -/
def pathEdges : List V → List (Sym2 V)
  | [] => []
  | [_] => []
  | u :: v :: l => s(u, v) :: pathEdges (v :: l)

/-- A list is a host path whose edges are open in `ω` and revealed in `S`. -/
def PathGood (G : SimpleGraph V) (ω : Config V) (S : Finset (Sym2 V)) (l : List V) : Prop :=
  l.IsChain fun u v => G.Adj u v ∧ s(u, v) ∈ ω ∧ s(u, v) ∈ S

/-- The vertices on the path left by backtracking, in root-to-current order. -/
def finalPath (st : State V) : List V :=
  (st.stack.map Frame.vertex).reverse

/-- The vertices on the current DFS stack. -/
def pathVertices (st : State V) : Finset V :=
  (st.stack.map Frame.vertex).toFinset

/-- Gladkov's off-path set `Q`: visited vertices not on the final path. -/
def offPath (st : State V) : Finset V :=
  st.visited \ pathVertices st

/-- The exact final-path invariants of a concrete DFS state. -/
structure RouteValid (G : SimpleGraph V) (ω : Config V) (root : V) (targets : Finset V)
    (st : State V) : Prop where
  valid : Valid G ω root targets st
  stack_nodup : (st.stack.map Frame.vertex).Nodup
  stack_path : PathGood G ω st.revealed (st.stack.map Frame.vertex)
  stack_root : st.stack = [] ∨ (st.stack.map Frame.vertex).getLast? = some root
  completed_stack : ∀ v ∈ st.completed, ∀ fr ∈ st.stack, fr.vertex ≠ v
  hit_eq_of_visited : ∀ v ∈ st.visited, v ∈ targets → st.hit = some v
  hit_head : ∀ t, st.hit = some t → (st.stack.map Frame.vertex).head? = some t

/-- The initial stack is the trivial path at the root. -/
theorem routeValid_initial (G : SimpleGraph V) (root : V) (targets : Finset V) (ω : Config V) :
    RouteValid G ω root targets (initial G root targets) := by
  refine
    { valid := valid_initial G root targets ω
      stack_nodup := by simp [initial]
      stack_path := by simp [PathGood, initial]
      stack_root := Or.inr (by simp [initial])
      completed_stack := by simp [initial]
      hit_eq_of_visited := by
        intro v hv hvt
        by_cases h : root ∈ targets <;> simp_all [initial]
      hit_head := ?_ }
  intro t ht
  by_cases h : root ∈ targets <;> simp_all [initial]

/-- One concrete DFS transition preserves the strengthened path invariant. -/
theorem routeValid_step (G : SimpleGraph V) (ω : Config V) (targets : Finset V)
    (root : V) (st : State V) (hR : RouteValid G ω root targets st)
    (hh : ¬st.halted) (hs : st.stack ≠ []) :
    RouteValid G ω root targets (step G ω targets st) := by
  classical
  have hnohit : st.hit = none := by
    cases hhit : st.hit with
    | none => rfl
    | some t => exact (hh (hR.valid.halted_iff.2 ⟨t, hhit⟩)).elim
  obtain ⟨fr, rest, hstack⟩ := List.exists_cons_of_ne_nil hs
  obtain ⟨v, remaining⟩ := fr
  have hstepV : Valid G ω root targets (step G ω targets st) :=
    valid_step G ω targets root st hR.valid hh hs
  unfold step
  simp only [hh, ↓reduceIte, hstack]
  cases remaining with
  | nil =>
      dsimp only
      have hnd : v ∉ rest.map Frame.vertex ∧ (rest.map Frame.vertex).Nodup := by
        have h := hR.stack_nodup
        simp only [hstack, List.map_cons, List.nodup_cons] at h
        exact h
      have hpath : (rest.map Frame.vertex).IsChain
          (fun u w => G.Adj u w ∧ s(u, w) ∈ ω ∧ s(u, w) ∈ st.revealed) := by
        have h := hR.stack_path
        simp only [PathGood, hstack, List.map_cons] at h
        exact h.of_cons
      refine
        { valid := by simpa [step, hh, hstack] using hstepV
          stack_nodup := hnd.2
          stack_path := hpath
          stack_root := ?_
          completed_stack := ?_
          hit_eq_of_visited := ?_
          hit_head := ?_ }
      · have hroot := hR.stack_root.resolve_left (by simp [hstack])
        cases rest with
        | nil => exact Or.inl rfl
        | cons fr rest =>
            exact Or.inr (by simpa [hstack] using hroot)
      · intro x hx fr hfr
        simp only [Finset.mem_insert] at hx
        rcases hx with rfl | hx
        · intro heq
          apply hnd.1
          exact List.mem_map.2 ⟨fr, hfr, heq⟩
        · exact hR.completed_stack x hx fr (by simp [hstack, hfr])
      · intro x hx hxt
        have h := hR.hit_eq_of_visited x hx hxt
        simp [hnohit] at h
      · intro t ht
        change st.hit = some t at ht
        simp [hnohit] at ht
  | cons w ws =>
      dsimp only
      let e : Sym2 V := s(v, w)
      have hcompleted_base : ∀ x ∈ st.completed,
          ∀ fr ∈ (⟨v, ws⟩ :: rest : List (Frame V)), fr.vertex ≠ x := by
        intro x hx fr hfr
        rcases List.mem_cons.1 hfr with heq | hfr
        · subst fr
          exact hR.completed_stack x hx ⟨v, w :: ws⟩ (by simp [hstack])
        · exact hR.completed_stack x hx fr (by simp [hstack, hfr])
      by_cases he : e ∈ st.revealed
      · simp only [e, he]
        refine
          { valid := by simpa [step, hh, hstack, e, he] using hstepV
            stack_nodup := by simpa [hstack] using hR.stack_nodup
            stack_path := by simpa [PathGood, hstack] using hR.stack_path
            stack_root := by simpa [hstack] using hR.stack_root
            completed_stack := hcompleted_base
            hit_eq_of_visited := ?_
            hit_head := ?_ }
        · intro x hx hxt
          have h := hR.hit_eq_of_visited x hx hxt
          simp [hnohit] at h
        · intro t ht
          change st.hit = some t at ht
          simp [hnohit] at ht
      · by_cases hnew : e ∈ ω ∧ w ∉ st.visited
        · simp only [e, he, hnew, and_true, not_false_eq_true, ↓reduceIte]
          have hvw : G.Adj v w :=
            hR.valid.remaining_neighbours ⟨v, w :: ws⟩ (by simp [hstack]) w (by simp)
          have holdnd : ((⟨v, ws⟩ :: rest).map Frame.vertex).Nodup := by
            simpa [hstack] using hR.stack_nodup
          have holdpath : PathGood G ω st.revealed ((⟨v, ws⟩ :: rest).map Frame.vertex) := by
            simpa [PathGood, hstack] using hR.stack_path
          have hvisited (fr : Frame V)
              (hfr : fr ∈ (⟨v, ws⟩ :: rest : List (Frame V))) : fr.vertex ∈ st.visited := by
            rcases List.mem_cons.1 hfr with heq | hfr
            · subst fr
              exact hR.valid.stack_mem ⟨v, w :: ws⟩ (by simp [hstack])
            · exact hR.valid.stack_mem fr (by simp [hstack, hfr])
          refine
            { valid := by simpa [step, hh, hstack, e, he, hnew] using hstepV
              stack_nodup := ?_
              stack_path := ?_
              stack_root := ?_
              completed_stack := ?_
              hit_eq_of_visited := ?_
              hit_head := ?_ }
          · change (w :: v :: rest.map Frame.vertex).Nodup
            rw [List.nodup_cons]
            refine ⟨?_, holdnd⟩
            intro hw
            change w ∈ (⟨v, ws⟩ :: rest : List (Frame V)).map Frame.vertex at hw
            obtain ⟨fr, hfr, hvert⟩ := List.mem_map.1 hw
            have hv := hvisited fr hfr
            rw [hvert] at hv
            exact hnew.2 hv
          · change (w :: v :: rest.map Frame.vertex).IsChain
              (fun u z => G.Adj u z ∧ s(u, z) ∈ ω ∧ s(u, z) ∈ insert e st.revealed)
            apply List.IsChain.cons_cons
            · exact ⟨hvw.symm, by simpa [e, Sym2.eq_swap] using hnew.1,
                by simp [e, Sym2.eq_swap]⟩
            · exact holdpath.imp fun _ _ h =>
                ⟨h.1, h.2.1, Finset.mem_insert_of_mem h.2.2⟩
          · right
            have hroot := hR.stack_root.resolve_left hs
            rw [hstack] at hroot
            cases rest with
            | nil => simpa using hroot
            | cons fr rest => simpa using hroot
          · intro x hx fr hfr
            rcases List.mem_cons.1 hfr with heq | hfr
            · subst fr
              intro heq
              apply hnew.2
              have hxc := hR.valid.completed_mem x hx
              cases heq
              exact hxc
            · exact hcompleted_base x hx fr hfr
          · intro x hx hxt
            simp only [Finset.mem_insert] at hx
            rcases hx with rfl | hx
            · simp only [hxt, ↓reduceIte]
            · have h := hR.hit_eq_of_visited x hx hxt
              simp [hnohit] at h
          · intro t ht
            by_cases hwt : w ∈ targets
            · simp only [hwt, ↓reduceIte, Option.some.injEq] at ht
              subst t
              change (w :: v :: rest.map Frame.vertex).head? = some w
              rfl
            · simp only [hwt, ↓reduceIte] at ht
              change st.hit = some t at ht
              simp [hnohit] at ht
        · simp only [e, he, hnew, ↓reduceIte]
          have holdpath : PathGood G ω st.revealed ((⟨v, ws⟩ :: rest).map Frame.vertex) := by
            simpa [PathGood, hstack] using hR.stack_path
          refine
            { valid := by simpa [step, hh, hstack, e, he, hnew] using hstepV
              stack_nodup := by simpa [hstack] using hR.stack_nodup
              stack_path := ?_
              stack_root := by simpa [hstack] using hR.stack_root
              completed_stack := hcompleted_base
              hit_eq_of_visited := ?_
              hit_head := ?_ }
          · exact holdpath.imp fun _ _ h =>
              ⟨h.1, h.2.1, Finset.mem_insert_of_mem h.2.2⟩
          · intro x hx hxt
            have h := hR.hit_eq_of_visited x hx hxt
            simp [hnohit] at h
          · intro t ht
            change st.hit = some t at ht
            simp [hnohit] at ht

/-- Every bounded prefix of the concrete run preserves the path invariant. -/
theorem routeValid_run (G : SimpleGraph V) (ω : Config V) (targets : Finset V)
    (root : V) (fuel : ℕ) : ∀ st : State V, RouteValid G ω root targets st →
      RouteValid G ω root targets (run G ω targets fuel st) := by
  induction fuel with
  | zero => intro st hR; exact hR
  | succ fuel ih =>
      intro st hR
      rw [run]
      by_cases ht : st.halted ∨ st.stack = []
      · simpa [ht] using hR
      · simp only [ht, ↓reduceIte]
        push Not at ht
        exact ih _ (routeValid_step G ω targets root st hR ht.1 ht.2)

/-- The complete concrete finite-host DFS satisfies the final-path invariant. -/
theorem routeValid_dfs (G : SimpleGraph V) (root : V) (targets : Finset V) (ω : Config V) :
    RouteValid G ω root targets (dfs G root targets ω) := by
  exact routeValid_run G ω targets root _ _ (routeValid_initial G root targets ω)

variable {G : SimpleGraph V} {ω : Config V} {root : V} {targets : Finset V}

/-- Reversing the stack gives a simple vertex list. -/
theorem finalPath_nodup {st : State V} (hR : RouteValid G ω root targets st) :
    (finalPath st).Nodup := by
  exact List.nodup_reverse.2 hR.stack_nodup

/-- Every consecutive pair of the final path is an open revealed host edge. -/
theorem finalPath_pathGood {st : State V} (hR : RouteValid G ω root targets st) :
    PathGood G ω st.revealed (finalPath st) := by
  unfold finalPath PathGood
  rw [List.isChain_reverse]
  apply hR.stack_path.imp
  intro u v h
  exact ⟨h.1.symm, by simpa [Sym2.eq_swap] using h.2.1,
    by simpa [Sym2.eq_swap] using h.2.2⟩

/-- The final path starts at the DFS root whenever the stack is nonempty. -/
theorem finalPath_head {st : State V} (hR : RouteValid G ω root targets st) :
    st.stack = [] ∨ (finalPath st).head? = some root := by
  rcases hR.stack_root with hs | hs
  · exact Or.inl hs
  · exact Or.inr (by simpa [finalPath, List.head?_reverse] using hs)

/-- If a target has been hit, it is the last vertex of the final path. -/
theorem finalPath_getLast {st : State V} (hR : RouteValid G ω root targets st)
    {t : V} (ht : st.hit = some t) : (finalPath st).getLast? = some t := by
  simpa [finalPath, List.getLast?_reverse] using hR.hit_head t ht

/-- In particular, a hit target makes the final path nonempty. -/
theorem finalPath_ne_nil_of_hit {st : State V} (hR : RouteValid G ω root targets st)
    {t : V} (ht : st.hit = some t) : finalPath st ≠ [] := by
  intro hnil
  have hlast := finalPath_getLast hR ht
  simp [hnil] at hlast

/-- Every final-path vertex was visited by the concrete DFS. -/
theorem visited_of_mem_finalPath {st : State V} (hR : RouteValid G ω root targets st)
    {v : V} (hv : v ∈ finalPath st) : v ∈ st.visited := by
  rw [finalPath, List.mem_reverse] at hv
  obtain ⟨fr, hfr, hv⟩ := List.mem_map.1 hv
  rw [← hv]
  exact hR.valid.stack_mem fr hfr

/-- Membership in the finite version of the final path. -/
theorem mem_pathVertices {st : State V} {v : V} :
    v ∈ pathVertices st ↔ ∃ fr ∈ st.stack, fr.vertex = v := by
  simp [pathVertices]

/-- The vertex set of the reversed stack is the vertex set of the final path. -/
theorem mem_finalPath_iff_mem_pathVertices {st : State V} {v : V} :
    v ∈ finalPath st ↔ v ∈ pathVertices st := by
  simp [finalPath, pathVertices]

/-- **Off-path identification.**  Gladkov's `Q`, the visited vertices not on
`P`, is exactly the set of completed (fully backtracked) DFS frames. -/
theorem offPath_eq_completed {st : State V} (hR : RouteValid G ω root targets st) :
    offPath st = st.completed := by
  ext v
  simp only [offPath, Finset.mem_sdiff, mem_pathVertices]
  constructor
  · rintro ⟨hv, hp⟩
    rcases hR.valid.active_cover v hv with hc | ⟨fr, hfr, hvert⟩
    · exact hc
    · exact (hp ⟨fr, hfr, hvert⟩).elim
  · intro hc
    refine ⟨hR.valid.completed_mem v hc, ?_⟩
    rintro ⟨fr, hfr, hvert⟩
    exact hR.completed_stack v hc fr hfr hvert

/-- Every off-path vertex is in the root's open component. -/
theorem reachable_offPath {st : State V} (hR : RouteValid G ω root targets st)
    {v : V} (hv : v ∈ offPath st) : (openGraph ω).Reachable root v := by
  apply hR.valid.reachable v
  have hsub : v ∈ st.visited := (Finset.mem_sdiff.1 hv).1
  exact hsub

/-- **Off-path revealment.**  Every host edge incident to an off-path vertex,
open or closed in the first copy, was queried by the DFS and lies in the built
set. -/
theorem revealed_incident_offPath {st : State V} (hR : RouteValid G ω root targets st)
    {v w : V} (hv : v ∈ offPath st) (hw : w ∈ neighbours G v) :
    s(v, w) ∈ st.revealed := by
  rw [offPath_eq_completed hR] at hv
  exact hR.valid.completed_scanned v hv w hw

/-- Explicit edge form of final-path permissibility, including the host-edge
statement needed to turn the list into a graph walk. -/
theorem finalPath_rel_of_append {st : State V} (hR : RouteValid G ω root targets st)
    {l₁ l₂ : List V} {u v : V}
    (h : finalPath st = l₁ ++ u :: v :: l₂) :
    G.Adj u v ∧ s(u, v) ∈ ω ∧ s(u, v) ∈ st.revealed := by
  exact (List.isChain_iff_forall_rel_of_append_cons_cons.1 (finalPath_pathGood hR)) h

/-- **First-hit connector to the final path.**  Starting outside the visited
set, follow any open host-supported connection to the root until the current
stack can first be entered.  The resulting host walk has every edge outside
`st.revealed`; the same argument applies in either copy, provided it agrees
with the DFS configuration on revealed edges. -/
theorem exists_offS_connector {st : State V} (hR : RouteValid G ω root targets st)
    {ξ : Config V} (hξ : ∀ e ∈ st.revealed, e ∈ ξ → e ∈ ω)
    (hhost : ξ ⊆ G.edgeSet) {z : V} (hz : z ∉ st.visited)
    (hconn : (openGraph ξ).Reachable z root) :
    ∃ v, ∃ q : G.Walk z v, v ∈ pathVertices st ∧
      (∀ e ∈ q.edges, e ∈ ξ) ∧ (∀ e ∈ q.edges, e ∉ st.revealed) := by
  obtain ⟨p⟩ := hconn
  induction p with
  | nil => exact (hz hR.valid.root_mem).elim
  | cons hadj p ih =>
      rename_i u v w
      have hopen : s(u, v) ∈ ξ := (openGraph_adj_iff ξ u v).1 hadj |>.1
      have hG : G.Adj u v :=
        (SimpleGraph.mem_edgeSet G).1 (hhost ((openGraph_adj_iff ξ u v).1 hadj).1)
      have hnotrev : s(u, v) ∉ st.revealed := by
        intro hrev
        exact hz (hR.valid.open_revealed u v hrev (hξ _ hrev hopen)).1
      by_cases hv : v ∈ st.visited
      · rcases hR.valid.active_cover v hv with hc | ⟨fr, hfr, hvert⟩
        · have hrev := hR.valid.completed_scanned v hc u (mem_neighbours.2 hG.symm)
          exact (hnotrev (by simpa [Sym2.eq_swap] using hrev)).elim
        · refine ⟨v, hG.toWalk, mem_pathVertices.2 ⟨fr, hfr, hvert⟩, ?_, ?_⟩
          · intro e he
            have heq : e = s(u, v) := by simpa using he
            subst e
            exact hopen
          · intro e he
            have heq : e = s(u, v) := by simpa using he
            subst e
            exact hnotrev
      · obtain ⟨x, q, hx, hopenq, hoffq⟩ := ih hR hv
        refine ⟨x, .cons hG q, hx, ?_, ?_⟩
        · intro e he
          simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
          rcases he with rfl | he
          · exact hopen
          · exact hopenq e he
        · intro e he
          simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
          rcases he with rfl | he
          · exact hnotrev
          · exact hoffq e he

omit [Fintype V] in
/-- The finite open edge set of any open host walk is a universal connection
certificate. -/
theorem forcesOn_conn_of_walk {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    {ω : Config V} (hp : ∀ e ∈ p.edges, e ∈ ω) :
    PercLib.Probability.ForcesOn (conn u v) ω (p.edges.toFinset : Set (Sym2 V)) := by
  intro η hη
  apply PercLib.Percolation.Bond.mem_conn_of_walk_edges p
  intro e he
  exact (hη e (by simpa using he)).2 (hp e he)

omit [Fintype V] [DecidableEq V] in
/-- A good nonempty simple list is the support of an actual simple host walk.
All walk edges are open and revealed. -/
theorem exists_walk_of_pathGood {G : SimpleGraph V} {ω : Config V}
    {S : Finset (Sym2 V)} {l : List V} (hne : l ≠ []) (hnodup : l.Nodup)
    (hgood : PathGood G ω S l) {u v : V}
    (hhead : l.head? = some u) (hlast : l.getLast? = some v) :
    ∃ p : G.Walk u v, p.support = l ∧ p.IsPath ∧
      ∀ e ∈ p.edges, e ∈ ω ∧ e ∈ S := by
  let hchain : l.IsChain G.Adj := hgood.imp fun _ _ h => h.1
  let p₀ := SimpleGraph.Walk.ofSupport l hne hchain
  have hu : l.head hne = u := (List.head_eq_iff_head?_eq_some hne).2 hhead
  have hv : l.getLast hne = v := (List.getLast_eq_iff_getLast?_eq_some hne).2 hlast
  subst u
  subst v
  have hsupport : p₀.support = l := SimpleGraph.Walk.support_ofSupport hne hchain
  refine ⟨p₀, hsupport, (SimpleGraph.Walk.isPath_def p₀).2 (by
    rw [hsupport]
    exact hnodup), ?_⟩
  intro e he
  induction e using Sym2.inductionOn with
  | _ x y =>
      have hinf := (SimpleGraph.Walk.infix_support_iff_mem_edges
        (p := p₀) (u' := x) (v' := y)).2 he
      rw [hsupport] at hinf
      have hrel : G.Adj x y ∧ s(x, y) ∈ ω ∧ s(x, y) ∈ S := by
        rcases hinf with hinf | hinf
        · rcases hinf with ⟨l₁, l₂, hl⟩
          exact (List.isChain_iff_forall_rel_of_append_cons_cons.1 hgood)
            (by simpa [List.append_assoc] using hl.symm)
        · rcases hinf with ⟨l₁, l₂, hl⟩
          have h := (List.isChain_iff_forall_rel_of_append_cons_cons.1 hgood)
            (by simpa [List.append_assoc] using hl.symm)
          exact ⟨h.1.symm, by simpa [Sym2.eq_swap] using h.2.1,
            by simpa [Sym2.eq_swap] using h.2.2⟩
      exact ⟨hrel.2.1, hrel.2.2⟩

/-- The final DFS path gives an explicit forcing certificate for connection
from the root to the hit target, contained in its revealed set. -/
theorem finalPath_forcesOn_conn {st : State V} (hR : RouteValid G ω root targets st)
    {t : V} (ht : st.hit = some t) :
    ∃ I : Set (Sym2 V), I ⊆ (st.revealed : Set (Sym2 V)) ∧
      PercLib.Probability.ForcesOn (conn root t) ω I := by
  have hne := finalPath_ne_nil_of_hit hR ht
  have hs : st.stack ≠ [] := by
    intro hs
    apply hne
    simp [finalPath, hs]
  have hhead := (finalPath_head hR).resolve_left hs
  have hlast := finalPath_getLast hR ht
  obtain ⟨p, hsupport, hp, hopen⟩ := exists_walk_of_pathGood hne
    (finalPath_nodup hR) (finalPath_pathGood hR) hhead hlast
  refine ⟨(p.edges.toFinset : Set (Sym2 V)), ?_, forcesOn_conn_of_walk p (fun e he =>
    (hopen e he).1)⟩
  intro e he
  exact (hopen e (by simpa using he)).2

omit [Fintype V] in
/-- Two vertices on a walk occur in one of the two `takeUntil` orders.
The proof only compares their first indices. -/
theorem mem_takeUntil_or_mem_takeUntil_rev {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) {v₁ v₂ : V} (h₁ : v₁ ∈ p.support) (h₂ : v₂ ∈ p.support) :
    v₁ ∈ (p.takeUntil v₂ h₂).support ∨ v₂ ∈ (p.takeUntil v₁ h₁).support := by
  by_cases h : v₁ ∈ (p.takeUntil v₂ h₂).support
  · exact Or.inl h
  · right
    have hnot : ¬p.support.idxOf v₁ < (p.takeUntil v₂ h₂).support.length := by
      intro hi
      have hm : v₁ ∈ (p.takeUntil v₂ h₂).support :=
        ((p.support_takeUntil_prefix_support h₂).mem_iff_idxOf_lt_length v₁).2 hi
      exact h hm
    simp only [SimpleGraph.Walk.length_support, SimpleGraph.Walk.length_takeUntil] at hnot
    apply ((p.support_takeUntil_prefix_support h₁).mem_iff_idxOf_lt_length v₂).2
    simp only [SimpleGraph.Walk.length_support, SimpleGraph.Walk.length_takeUntil]
    omega

omit [Fintype V] in
/-- If `v₁` occurs before `v₂`, the initial and final segments of a trail
have disjoint edge lists. -/
theorem disjoint_edges_takeUntil_dropUntil_of_mem {G : SimpleGraph V} {a b : V}
    {p : G.Walk a b} (hp : p.IsPath) {v₁ v₂ : V}
    (h₁ : v₁ ∈ p.support) (h₂ : v₂ ∈ p.support)
    (horder : v₁ ∈ (p.takeUntil v₂ h₂).support) :
    (p.takeUntil v₁ h₁).edges.Disjoint (p.dropUntil v₂ h₂).edges := by
  have hsub : (p.takeUntil v₁ h₁).edges ⊆ (p.takeUntil v₂ h₂).edges := by
    intro e he
    apply (p.takeUntil v₂ h₂).edges_takeUntil_subset_edges horder
    rw [p.takeUntil_takeUntil h₂ horder]
    exact he
  have hd := hp.isTrail.disjoint_edges_takeUntil_dropUntil h₂
  rw [List.disjoint_left] at hd ⊢
  intro e he₁ he₂
  exact hd (hsub he₁) he₂

/-- **Ordered two-copy path assembly.**  Two off-`S` connectors from `z` to
the final path, together with the ordered initial/final segments, yield a
forcing certificate for `a ↔ z` in the first configuration and `b ↔ z` in
the second.  Their intersection avoids `S`. -/
theorem ordered_twoPoint_certificates {st : State V} {σ τ : Config V} {a b z : V}
    (p : G.Walk a b) (hp : p.IsPath)
    (hpσ : ∀ e ∈ p.edges, e ∈ σ) (hpτ : ∀ e ∈ p.edges, e ∈ τ)
    {v₁ v₂ : V} (q₁ : G.Walk z v₁) (q₂ : G.Walk z v₂)
    (h₁ : v₁ ∈ p.support) (h₂ : v₂ ∈ p.support)
    (horder : v₁ ∈ (p.takeUntil v₂ h₂).support)
    (hqσ : ∀ e ∈ q₁.edges, e ∈ σ) (hqτ : ∀ e ∈ q₂.edges, e ∈ τ)
    (hq₁ : ∀ e ∈ q₁.edges, e ∉ st.revealed)
    (hq₂ : ∀ e ∈ q₂.edges, e ∉ st.revealed) :
    ∃ I J : Set (Sym2 V),
      PercLib.Probability.ForcesOn (conn a z) σ I ∧
      PercLib.Probability.ForcesOn (conn b z) τ J ∧
      I ∩ J ⊆ (st.revealed : Set (Sym2 V))ᶜ := by
  let w₁ := (p.takeUntil v₁ h₁).append q₁.reverse
  let w₂ := (p.dropUntil v₂ h₂).reverse.append q₂.reverse
  have hwσ : ∀ e ∈ w₁.edges, e ∈ σ := by
    intro e he
    simp only [w₁, SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_reverse,
      List.mem_append, List.mem_reverse] at he
    rcases he with he | he
    · exact hpσ e (p.edges_takeUntil_subset_edges h₁ he)
    · exact hqσ e he
  have hwτ : ∀ e ∈ w₂.edges, e ∈ τ := by
    intro e he
    simp only [w₂, SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_reverse,
      List.mem_append, List.mem_reverse] at he
    rcases he with he | he
    · exact hpτ e (p.edges_dropUntil_subset_edges h₂ he)
    · exact hqτ e he
  have hd := disjoint_edges_takeUntil_dropUntil_of_mem hp h₁ h₂ horder
  refine ⟨(w₁.edges.toFinset : Set (Sym2 V)), (w₂.edges.toFinset : Set (Sym2 V)),
    forcesOn_conn_of_walk w₁ hwσ, forcesOn_conn_of_walk w₂ hwτ, ?_⟩
  intro e he
  have he₁ : e ∈ w₁.edges := by simpa using he.1
  have he₂ : e ∈ w₂.edges := by simpa using he.2
  simp only [w₁, w₂, SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_reverse,
    List.mem_append, List.mem_reverse] at he₁ he₂
  change e ∉ st.revealed
  rcases he₁ with he₁ | he₁
  · rcases he₂ with he₂ | he₂
    · exact (List.disjoint_left.1 hd he₁ he₂).elim
    · exact hq₂ e he₂
  · exact hq₁ e he₁

/-- Either endpoint order gives its specified two-copy certificates. -/
theorem twoPoint_certificates_of_order {st : State V} {σ τ : Config V} {a b z : V}
    (p : G.Walk a b) (hp : p.IsPath)
    (hpσ : ∀ e ∈ p.edges, e ∈ σ) (hpτ : ∀ e ∈ p.edges, e ∈ τ)
    {v₁ v₂ : V} (q₁ : G.Walk z v₁) (q₂ : G.Walk z v₂)
    (h₁ : v₁ ∈ p.support) (h₂ : v₂ ∈ p.support)
    (hqσ : ∀ e ∈ q₁.edges, e ∈ σ) (hqτ : ∀ e ∈ q₂.edges, e ∈ τ)
    (hq₁ : ∀ e ∈ q₁.edges, e ∉ st.revealed)
    (hq₂ : ∀ e ∈ q₂.edges, e ∉ st.revealed) :
    (∃ I J : Set (Sym2 V),
      PercLib.Probability.ForcesOn (conn a z) σ I ∧
      PercLib.Probability.ForcesOn (conn b z) τ J ∧
      I ∩ J ⊆ (st.revealed : Set (Sym2 V))ᶜ) ∨
    (∃ I J : Set (Sym2 V),
      PercLib.Probability.ForcesOn (conn b z) σ I ∧
      PercLib.Probability.ForcesOn (conn a z) τ J ∧
      I ∩ J ⊆ (st.revealed : Set (Sym2 V))ᶜ) := by
  rcases mem_takeUntil_or_mem_takeUntil_rev p h₁ h₂ with horder | horder
  · exact Or.inl (ordered_twoPoint_certificates p hp hpσ hpτ q₁ q₂ h₁ h₂ horder
      hqσ hqτ hq₁ hq₂)
  · right
    obtain ⟨I, J, ha, hb, hIJ⟩ := ordered_twoPoint_certificates p hp hpτ hpσ
      q₂ q₁ h₂ h₁ horder hqτ hqσ hq₂ hq₁
    exact ⟨J, I, hb, ha, fun e he => hIJ ⟨he.2, he.1⟩⟩

/-- **Literal complement-`S` route occurrence.**  The final DFS walk and the
two reconstructed off-`S` connectors give membership in Gladkov's two-route
union for the actual `dfsTree`, not in an abstract replacement event. -/
theorem mem_dfs_vdbk_union_of_connectors (G : SimpleGraph V) (root : V) (targets : Finset V)
    (ν : Set (Sym2 V × Bool)) {t z : V} (p : G.Walk root t) (hp : p.IsPath)
    (hsupport : p.support = finalPath (dfs G root targets (PercLib.GladkovAmalgam.copy false ν)))
    (hp₀ : ∀ e ∈ p.edges, e ∈ PercLib.GladkovAmalgam.copy false ν ∧
      e ∈ (dfs G root targets (PercLib.GladkovAmalgam.copy false ν)).revealed)
    {v₁ v₂ : V} (q₁ : G.Walk z v₁) (q₂ : G.Walk z v₂)
    (h₁ : v₁ ∈ finalPath (dfs G root targets (PercLib.GladkovAmalgam.copy false ν)))
    (h₂ : v₂ ∈ finalPath (dfs G root targets (PercLib.GladkovAmalgam.copy false ν)))
    (hq₁₀ : ∀ e ∈ q₁.edges, e ∈ PercLib.GladkovAmalgam.copy false ν)
    (hq₂₀ : ∀ e ∈ q₂.edges, e ∈ PercLib.GladkovAmalgam.FiniteTree.evalFirst
      (dfsTree G root targets) ν)
    (hq₁ : ∀ e ∈ q₁.edges,
      e ∉ (dfs G root targets (PercLib.GladkovAmalgam.copy false ν)).revealed)
    (hq₂ : ∀ e ∈ q₂.edges,
      e ∉ (dfs G root targets (PercLib.GladkovAmalgam.copy false ν)).revealed) :
    ν ∈ PercLib.GladkovAmalgam.FiniteTree.vdbkEvent (dfsTree G root targets)
        (conn root z) (conn t z) ∪
      PercLib.GladkovAmalgam.FiniteTree.vdbkEvent (dfsTree G root targets)
        (conn t z) (conn root z) := by
  have hp₁ : ∀ e ∈ p.edges, e ∈ PercLib.GladkovAmalgam.FiniteTree.evalFirst
      (dfsTree G root targets) ν := by
    intro e he
    have h := hp₀ e he
    simp only [PercLib.GladkovAmalgam.FiniteTree.evalFirst, evalSet_dfsTree,
      PercLib.GladkovAmalgam.amalFirst, Set.mem_ofPred_eq]
    exact Or.inl ⟨h.2, h.1⟩
  have h₁p : v₁ ∈ p.support := by rw [hsupport]; exact h₁
  have h₂p : v₂ ∈ p.support := by rw [hsupport]; exact h₂
  rcases twoPoint_certificates_of_order p hp (fun e he => (hp₀ e he).1) hp₁ q₁ q₂
      h₁p h₂p hq₁₀ hq₂₀ hq₁ hq₂ with h | h
  · left
    obtain ⟨I, J, hI, hJ, hIJ⟩ := h
    exact ⟨I, J, hI, hJ, by simpa only [evalSet_dfsTree] using hIJ⟩
  · right
    obtain ⟨I, J, hI, hJ, hIJ⟩ := h
    exact ⟨I, J, hI, hJ, by simpa only [evalSet_dfsTree] using hIJ⟩

/-- **Section 6.2 final-path/off-path occurrence theorem.**  On an actual
first-target DFS route, if the other target is connected to the root in the
first copy and in the literal adaptive amalgamation, and both original copies
are host-supported, then the two-copy configuration lies in the exact two-term
complement-`S` vdBK union. -/
theorem routeAt_mem_dfs_vdbk_union (G : SimpleGraph V) (root : V) (targets : Finset V)
    (ν : Set (Sym2 V × Bool)) {t z : V}
    (ht : firstTarget G root targets (PercLib.GladkovAmalgam.copy false ν) = some t)
    (hztarget : z ∈ targets) (hzt : z ≠ t)
    (hhost₀ : PercLib.GladkovAmalgam.copy false ν ⊆ G.edgeSet)
    (hhost₁ : PercLib.GladkovAmalgam.copy true ν ⊆ G.edgeSet)
    (hconn₀ : (openGraph (PercLib.GladkovAmalgam.copy false ν)).Reachable z root)
    (hconn₁ : (openGraph (PercLib.GladkovAmalgam.FiniteTree.evalFirst
      (dfsTree G root targets) ν)).Reachable z root) :
    ν ∈ PercLib.GladkovAmalgam.FiniteTree.vdbkEvent (dfsTree G root targets)
        (conn root z) (conn t z) ∪
      PercLib.GladkovAmalgam.FiniteTree.vdbkEvent (dfsTree G root targets)
        (conn t z) (conn root z) := by
  let hR := routeValid_dfs G root targets (PercLib.GladkovAmalgam.copy false ν)
  have hz : z ∉ (dfs G root targets (PercLib.GladkovAmalgam.copy false ν)).visited := by
    intro hz
    have h := hR.hit_eq_of_visited z hz hztarget
    have htz : t = z := Option.some.inj (ht.symm.trans h)
    exact hzt htz.symm
  have hhost : PercLib.GladkovAmalgam.FiniteTree.evalFirst (dfsTree G root targets) ν ⊆
      G.edgeSet := by
    intro e he
    simp only [PercLib.GladkovAmalgam.FiniteTree.evalFirst, evalSet_dfsTree,
      PercLib.GladkovAmalgam.amalFirst, Set.mem_ofPred_eq] at he
    rcases he with ⟨_, h₀⟩ | ⟨_, h₁⟩
    · exact hhost₀ h₀
    · exact hhost₁ h₁
  have hagree : ∀ e ∈ (dfs G root targets (PercLib.GladkovAmalgam.copy false ν)).revealed,
      e ∈ PercLib.GladkovAmalgam.FiniteTree.evalFirst (dfsTree G root targets) ν →
        e ∈ PercLib.GladkovAmalgam.copy false ν := by
    intro e he hopen
    simp only [PercLib.GladkovAmalgam.FiniteTree.evalFirst, evalSet_dfsTree,
      PercLib.GladkovAmalgam.amalFirst, Set.mem_ofPred_eq] at hopen
    rcases hopen with ⟨_, h₀⟩ | ⟨hn, _⟩
    · exact h₀
    · exact (hn he).elim
  obtain ⟨v₁, q₁, hv₁, hq₁₀, hq₁⟩ := exists_offS_connector hR
    (ξ := PercLib.GladkovAmalgam.copy false ν) (fun _ _ h => h) hhost₀ hz hconn₀
  obtain ⟨v₂, q₂, hv₂, hq₂₀, hq₂⟩ := exists_offS_connector hR
    hagree hhost hz hconn₁
  have hne := finalPath_ne_nil_of_hit hR ht
  have hs : (dfs G root targets (PercLib.GladkovAmalgam.copy false ν)).stack ≠ [] := by
    intro hs
    apply hne
    simp [finalPath, hs]
  obtain ⟨p, hsupport, hp, hpEdges⟩ := exists_walk_of_pathGood hne
    (finalPath_nodup hR) (finalPath_pathGood hR)
    ((finalPath_head hR).resolve_left hs) (finalPath_getLast hR ht)
  exact mem_dfs_vdbk_union_of_connectors G root targets ν p hp hsupport hpEdges q₁ q₂
    (mem_finalPath_iff_mem_pathVertices.2 hv₁) (mem_finalPath_iff_mem_pathVertices.2 hv₂)
    hq₁₀ hq₂₀ hq₁ hq₂

/-- The off-path probability estimate for an actual route.  The finite-tree
vdBK inequality bounds each ordered occurrence by the corresponding product;
the two-order union adds the source factor two.  This does not assert the
continuation/HK lower bound needed for the full Gladkov route. -/
theorem routeAt_joint_le_two_prod (G : SimpleGraph V) (root : V) (targets : Finset V)
    {t z : V} (hztarget : z ∈ targets) (hzt : z ≠ t)
    (q : Sym2 V → unitInterval) (hq : ∀ e, e ∉ G.edgeSet → q e = 0) :
    prodBernoulli (PercLib.GladkovAmalgam.twoProfile q)
        {ν | PercLib.GladkovAmalgam.copy false ν ∈ routeAt G root targets t ∩ conn root z ∧
          PercLib.GladkovAmalgam.FiniteTree.evalFirst (dfsTree G root targets) ν ∈ conn root z} ≤
      2 * (prodBernoulli q (conn root z) * prodBernoulli q (conn t z)) := by
  let μ := prodBernoulli (PercLib.GladkovAmalgam.twoProfile q)
  let J : Set (Set (Sym2 V × Bool)) :=
    {ν | PercLib.GladkovAmalgam.copy false ν ∈ routeAt G root targets t ∩ conn root z ∧
      PercLib.GladkovAmalgam.FiniteTree.evalFirst (dfsTree G root targets) ν ∈ conn root z}
  let O₁ := PercLib.GladkovAmalgam.FiniteTree.vdbkEvent (dfsTree G root targets)
    (conn root z) (conn t z)
  let O₂ := PercLib.GladkovAmalgam.FiniteTree.vdbkEvent (dfsTree G root targets)
    (conn t z) (conn root z)
  have hfalse : ∀ᵐ ν ∂μ, PercLib.GladkovAmalgam.copy false ν ⊆ G.edgeSet := by
    apply (ae_map_iff (PercLib.GladkovAmalgam.measurable_copy false).aemeasurable
      (MeasurableSet.of_discrete : MeasurableSet {ω : Config V | ω ⊆ G.edgeSet})).1
    rw [PercLib.GladkovAmalgam.map_copy q false]
    exact ae_config_subset_host G q hq
  have htrue : ∀ᵐ ν ∂μ, PercLib.GladkovAmalgam.copy true ν ⊆ G.edgeSet := by
    apply (ae_map_iff (PercLib.GladkovAmalgam.measurable_copy true).aemeasurable
      (MeasurableSet.of_discrete : MeasurableSet {ω : Config V | ω ⊆ G.edgeSet})).1
    rw [PercLib.GladkovAmalgam.map_copy q true]
    exact ae_config_subset_host G q hq
  have hsub : J ≤ᵐ[μ] O₁ ∪ O₂ := by
    filter_upwards [hfalse, htrue] with ν h₀ h₁
    intro hν
    exact routeAt_mem_dfs_vdbk_union G root targets ν hν.1.1 hztarget hzt h₀ h₁
      ((mem_conn_iff _ _ _).1 hν.1.2).symm ((mem_conn_iff _ _ _).1 hν.2).symm
  have hO₁ : μ O₁ ≤ prodBernoulli q (conn root z) * prodBernoulli q (conn t z) :=
    PercLib.GladkovAmalgam.FiniteTree.prodBernoulli_finiteTree_vdbk
      (dfsTree G root targets) (dfsTree_wellFormed G root targets) q
      (isUpperSet_conn root z) (isUpperSet_conn t z)
  have hO₂ : μ O₂ ≤ prodBernoulli q (conn t z) * prodBernoulli q (conn root z) :=
    PercLib.GladkovAmalgam.FiniteTree.prodBernoulli_finiteTree_vdbk
      (dfsTree G root targets) (dfsTree_wellFormed G root targets) q
      (isUpperSet_conn t z) (isUpperSet_conn root z)
  change μ J ≤ 2 * (prodBernoulli q (conn root z) * prodBernoulli q (conn t z))
  calc
    μ J ≤ μ (O₁ ∪ O₂) := measure_mono_ae hsub
    _ ≤ μ O₁ + μ O₂ := measure_union_le _ _
    _ ≤ prodBernoulli q (conn root z) * prodBernoulli q (conn t z) +
        prodBernoulli q (conn t z) * prodBernoulli q (conn root z) := add_le_add hO₁ hO₂
    _ = 2 * (prodBernoulli q (conn root z) * prodBernoulli q (conn t z)) := by
      rw [two_mul, mul_comm (prodBernoulli q (conn t z)) (prodBernoulli q (conn root z))]

end

end PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS

set_option linter.hashCommand false

#print axioms PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.routeValid_dfs
#print axioms PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.finalPath_pathGood
#print axioms PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.offPath_eq_completed
#print axioms PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.revealed_incident_offPath
#print axioms PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.exists_offS_connector
#print axioms PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.finalPath_forcesOn_conn
#print axioms PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.forcesOn_conn_of_walk
#print axioms PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.ordered_twoPoint_certificates
#print axioms PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.mem_dfs_vdbk_union_of_connectors
#print axioms PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.routeAt_mem_dfs_vdbk_union
#print axioms PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.routeAt_joint_le_two_prod
