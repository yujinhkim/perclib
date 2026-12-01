/-
Accepted and independently rebuilt from Ultramath `smx434dkv`, member `m4`.
Production review base `e6e1939aa3f80ee19b5a921ee9540a6982690476`;
reviewed scratch source `.ultramath/smx434dkv/m4/Main.lean`.
-/
module

public import PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.Defs

/-!
# General finite-host DFS invariants

Termination, route preservation, component exhaustion and native measure
partitions for the concrete ordered depth-first exploration. Route-specific
vdBK and the final Gladkov square bound are not supplied.
-/

@[expose] public section

namespace PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS

open MeasureTheory PercLib.Probability PercLib.Percolation.Bond Set
open scoped ENNReal

attribute [local instance] Classical.propDecidable
set_option linter.hashCommand false

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
@[simp] theorem mem_neighbours {G : SimpleGraph V} {v w : V} :
    w ∈ neighbours G v ↔ G.Adj v w := by
  simp [neighbours]

omit [DecidableEq V] in
theorem neighbours_length_le (G : SimpleGraph V) (v : V) :
    (neighbours G v).length ≤ Fintype.card V := by
  simp only [neighbours, Finset.length_toList]
  exact (G.neighborFinset v).card_le_univ.trans_eq Finset.card_univ

/-- Every actual transition strictly decreases the DFS credit. -/
theorem work_step_lt (G : SimpleGraph V) (ω : Config V) (targets : Finset V)
    (st : State V) (hh : ¬st.halted) (hs : st.stack ≠ []) :
    work (step G ω targets st) < work st := by
  classical
  unfold step
  simp only [hh, ↓reduceIte]
  obtain ⟨fr, rest, hstack⟩ := List.exists_cons_of_ne_nil hs
  rw [hstack]
  obtain ⟨v, remaining⟩ := fr
  cases remaining with
  | nil =>
      simp [work, pending, hstack]
  | cons w ws =>
      let base : State V := { st with stack := ⟨v, ws⟩ :: rest }
      let e : Sym2 V := s(v, w)
      by_cases he : e ∈ st.revealed
      · simp_all [e, work, pending]
      · by_cases hnew : e ∈ ω ∧ w ∉ st.visited
        · have hwcard : w ∉ st.visited := hnew.2
          have hvisited : st.visited.card < Fintype.card V := by
            have hw : st.visited ⊂ Finset.univ := by
              exact Finset.ssubset_iff_of_subset (Finset.subset_univ _) |>.2
                ⟨w, Finset.mem_univ w, hwcard⟩
            exact (Finset.card_lt_card hw).trans_eq Finset.card_univ
          have hlen := neighbours_length_le G w
          have hcredit : Fintype.card V - st.visited.card =
              (Fintype.card V - (st.visited.card + 1)) + 1 := by omega
          simp_all [e, work, pending]
          simp only [Nat.add_mul]
          omega
        · by_cases heω : e ∈ ω
          · by_cases hw : w ∈ st.visited
            · simp_all [e, work, pending]
            · exact (hnew ⟨heω, hw⟩).elim
          · simp_all [e, work, pending]

/-- The prescribed fuel is sufficient to halt at a target or exhaust the stack. -/
theorem run_terminal_of_work_lt (G : SimpleGraph V) (ω : Config V)
    (targets : Finset V) (fuel : ℕ) :
    ∀ st : State V, work st < fuel →
      (run G ω targets fuel st).halted ∨ (run G ω targets fuel st).stack = [] := by
  induction fuel with
  | zero => intro st h; simp at h
  | succ fuel ih =>
      intro st h
      rw [run]
      by_cases ht : st.halted ∨ st.stack = []
      · simp [ht]
      · simp only [ht, ↓reduceIte]
        push Not at ht
        exact ih _ ((work_step_lt G ω targets st ht.1 ht.2).trans_le
          (Nat.le_of_lt_succ h))

theorem dfs_terminal (G : SimpleGraph V) (root : V) (targets : Finset V) (ω : Config V) :
    (dfs G root targets ω).halted ∨ (dfs G root targets ω).stack = [] := by
  exact run_terminal_of_work_lt G ω targets _ _ (Nat.lt_succ_self _)

theorem valid_initial (G : SimpleGraph V) (root : V) (targets : Finset V) (ω : Config V) :
    Valid G ω root targets (initial G root targets) := by
  constructor <;> simp [initial]

/-- Backtracking makes the popped vertex's exhaustion permanent. -/
theorem valid_backtrack (G : SimpleGraph V) (ω : Config V) (targets : Finset V)
    (root v : V) (rest : List (Frame V)) (st : State V)
    (hstack : st.stack = ⟨v, []⟩ :: rest) (hV : Valid G ω root targets st) :
    Valid G ω root targets
      { st with
        completed := insert v st.completed
        stack := rest
        trace := st.trace ++ [.backtrack v] } := by
  refine {
    root_mem := hV.root_mem
    reachable := hV.reachable
    stack_mem := ?_
    completed_mem := ?_
    active_cover := ?_
    remaining_neighbours := ?_
    frame_scanned := ?_
    completed_scanned := ?_
    open_revealed := hV.open_revealed
    hit_valid := hV.hit_valid
    target_hit := hV.target_hit
    halted_iff := hV.halted_iff }
  · intro fr hfr
    exact hV.stack_mem fr (by simp [hstack, hfr])
  · intro x hx
    rw [Finset.mem_insert] at hx
    rcases hx with hxv | hx
    · subst x
      exact hV.stack_mem ⟨v, []⟩ (by simp [hstack])
    · exact hV.completed_mem x hx
  · intro x hx
    rcases hV.active_cover x hx with hc | ⟨fr, hfr, hfx⟩
    · exact Or.inl (Finset.mem_insert_of_mem hc)
    · rw [hstack, List.mem_cons] at hfr
      rcases hfr with rfl | hfr
      · left
        rw [← hfx]
        exact Finset.mem_insert_self _ _
      · exact Or.inr ⟨fr, hfr, hfx⟩
  · intro fr hfr x hx
    exact hV.remaining_neighbours fr (by simp [hstack, hfr]) x hx
  · intro fr hfr x hx
    exact hV.frame_scanned fr (by simp [hstack, hfr]) x hx
  · intro x hx y hy
    rw [Finset.mem_insert] at hx
    rcases hx with hxv | hx
    · subst x
      have h := hV.frame_scanned ⟨v, []⟩ (by simp [hstack]) y hy
      simpa using h
    · exact hV.completed_scanned x hx y hy

/-- Consuming an already revealed edge preserves all route invariants. -/
theorem valid_consume (G : SimpleGraph V) (ω : Config V) (targets : Finset V)
    (root v w : V) (ws : List V) (rest : List (Frame V)) (st : State V)
    (hstack : st.stack = ⟨v, w :: ws⟩ :: rest)
    (he : s(v, w) ∈ st.revealed) (hV : Valid G ω root targets st) :
    Valid G ω root targets { st with stack := ⟨v, ws⟩ :: rest } := by
  refine {
    root_mem := hV.root_mem
    reachable := hV.reachable
    stack_mem := ?_
    completed_mem := hV.completed_mem
    active_cover := ?_
    remaining_neighbours := ?_
    frame_scanned := ?_
    completed_scanned := hV.completed_scanned
    open_revealed := hV.open_revealed
    hit_valid := hV.hit_valid
    target_hit := hV.target_hit
    halted_iff := hV.halted_iff }
  · intro fr hfr
    rw [List.mem_cons] at hfr
    rcases hfr with rfl | hfr
    · exact hV.stack_mem ⟨v, w :: ws⟩ (by simp [hstack])
    · exact hV.stack_mem fr (by simp [hstack, hfr])
  · intro x hx
    rcases hV.active_cover x hx with hc | ⟨fr, hfr, hfx⟩
    · exact Or.inl hc
    · rw [hstack, List.mem_cons] at hfr
      rcases hfr with rfl | hfr
      · exact Or.inr ⟨⟨v, ws⟩, by simp, hfx⟩
      · exact Or.inr ⟨fr, by simp [hfr], hfx⟩
  · intro fr hfr x hx
    rw [List.mem_cons] at hfr
    rcases hfr with rfl | hfr
    · exact hV.remaining_neighbours ⟨v, w :: ws⟩ (by simp [hstack]) x (by simp [hx])
    · exact hV.remaining_neighbours fr (by simp [hstack, hfr]) x hx
  · intro fr hfr x hx
    rw [List.mem_cons] at hfr
    rcases hfr with rfl | hfr
    · have h := hV.frame_scanned ⟨v, w :: ws⟩ (by simp [hstack]) x hx
      rcases h with hmem | hrev
      · rw [List.mem_cons] at hmem
        rcases hmem with hxw | hmem
        · exact Or.inr (hxw ▸ he)
        · exact Or.inl hmem
      · exact Or.inr hrev
    · exact hV.frame_scanned fr (by simp [hstack, hfr]) x hx

/-- A fresh query that does not discover a new vertex preserves the DFS route
invariants.  On an open edge, no discovery means the neighbour was already
visited. -/
theorem valid_query_noDiscovery (G : SimpleGraph V) (ω : Config V) (targets : Finset V)
    (root v w : V) (ws : List V) (rest : List (Frame V)) (st : State V)
    (hstack : st.stack = ⟨v, w :: ws⟩ :: rest)
    (hno : ¬(s(v, w) ∈ ω ∧ w ∉ st.visited)) (hV : Valid G ω root targets st) :
    Valid G ω root targets
      { st with
        stack := ⟨v, ws⟩ :: rest
        revealed := insert s(v, w) st.revealed
        queries := st.queries ++ [s(v, w)]
        trace := st.trace ++ [.reveal s(v, w) (decide (s(v, w) ∈ ω))] } := by
  have hv : v ∈ st.visited := hV.stack_mem ⟨v, w :: ws⟩ (by simp [hstack])
  have hw_of_open : s(v, w) ∈ ω → w ∈ st.visited := by
    intro heω
    by_contra hw
    exact hno ⟨heω, hw⟩
  refine {
    root_mem := hV.root_mem
    reachable := hV.reachable
    stack_mem := ?_
    completed_mem := hV.completed_mem
    active_cover := ?_
    remaining_neighbours := ?_
    frame_scanned := ?_
    completed_scanned := ?_
    open_revealed := ?_
    hit_valid := hV.hit_valid
    target_hit := hV.target_hit
    halted_iff := hV.halted_iff }
  · intro fr hfr
    rw [List.mem_cons] at hfr
    rcases hfr with rfl | hfr
    · exact hv
    · exact hV.stack_mem fr (by simp [hstack, hfr])
  · intro x hx
    rcases hV.active_cover x hx with hc | ⟨fr, hfr, hfx⟩
    · exact Or.inl hc
    · rw [hstack, List.mem_cons] at hfr
      rcases hfr with rfl | hfr
      · exact Or.inr ⟨⟨v, ws⟩, by simp, hfx⟩
      · exact Or.inr ⟨fr, by simp [hfr], hfx⟩
  · intro fr hfr x hx
    rw [List.mem_cons] at hfr
    rcases hfr with rfl | hfr
    · exact hV.remaining_neighbours ⟨v, w :: ws⟩ (by simp [hstack]) x (by simp [hx])
    · exact hV.remaining_neighbours fr (by simp [hstack, hfr]) x hx
  · intro fr hfr x hx
    rw [List.mem_cons] at hfr
    rcases hfr with rfl | hfr
    · have h := hV.frame_scanned ⟨v, w :: ws⟩ (by simp [hstack]) x hx
      rcases h with hmem | hrev
      · rw [List.mem_cons] at hmem
        rcases hmem with rfl | hmem
        · exact Or.inr (Finset.mem_insert_self _ _)
        · exact Or.inl hmem
      · exact Or.inr (Finset.mem_insert_of_mem hrev)
    · rcases hV.frame_scanned fr (by simp [hstack, hfr]) x hx with hmem | hrev
      · exact Or.inl hmem
      · exact Or.inr (Finset.mem_insert_of_mem hrev)
  · intro x hx y hy
    exact Finset.mem_insert_of_mem (hV.completed_scanned x hx y hy)
  · intro x y hxy hopen
    rw [Finset.mem_insert] at hxy
    rcases hxy with heq | hold
    · have hw := hw_of_open (heq ▸ hopen)
      rcases Sym2.eq_iff.mp heq with ⟨hxv, hyw⟩ | ⟨hxw, hyv⟩
      · rw [hxv, hyw]
        exact ⟨hv, hw⟩
      · rw [hxw, hyv]
        exact ⟨hw, hv⟩
    · exact hV.open_revealed x y hold hopen

/-- Open discovery pushes a new frame and extends the root's open path. -/
theorem valid_query_discovery (G : SimpleGraph V) (ω : Config V) (targets : Finset V)
    (root v w : V) (ws : List V) (rest : List (Frame V)) (st : State V)
    (hstack : st.stack = ⟨v, w :: ws⟩ :: rest) (hh : ¬st.halted)
    (hnew : s(v, w) ∈ ω ∧ w ∉ st.visited) (hV : Valid G ω root targets st) :
    Valid G ω root targets
      { st with
        visited := insert w st.visited
        revealed := insert s(v, w) st.revealed
        stack := ⟨w, neighbours G w⟩ :: ⟨v, ws⟩ :: rest
        queries := st.queries ++ [s(v, w)]
        trace := st.trace ++ [.reveal s(v, w) (decide (s(v, w) ∈ ω))]
        halted := w ∈ targets
        hit := if w ∈ targets then some w else st.hit } := by
  have hv : v ∈ st.visited := hV.stack_mem ⟨v, w :: ws⟩ (by simp [hstack])
  have hvw : G.Adj v w := hV.remaining_neighbours ⟨v, w :: ws⟩ (by simp [hstack]) w (by simp)
  have hopenvw : (openGraph ω).Adj v w :=
    (openGraph_adj_iff ω v w).2 ⟨hnew.1, hvw.ne⟩
  have hreachw : (openGraph ω).Reachable root w :=
    (hV.reachable v hv).trans hopenvw.reachable
  have hnooldhit : ¬∃ t, st.hit = some t := fun h => hh (hV.halted_iff.2 h)
  refine {
    root_mem := Finset.mem_insert_of_mem hV.root_mem
    reachable := ?_
    stack_mem := ?_
    completed_mem := fun x hx => Finset.mem_insert_of_mem (hV.completed_mem x hx)
    active_cover := ?_
    remaining_neighbours := ?_
    frame_scanned := ?_
    completed_scanned := ?_
    open_revealed := ?_
    hit_valid := ?_
    target_hit := ?_
    halted_iff := ?_ }
  · intro x hx
    rw [Finset.mem_insert] at hx
    rcases hx with hxw | hx
    · exact hxw ▸ hreachw
    · exact hV.reachable x hx
  · intro fr hfr
    simp only [List.mem_cons] at hfr
    rcases hfr with rfl | rfl | hfr
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem hv
    · exact Finset.mem_insert_of_mem (hV.stack_mem fr (by simp [hstack, hfr]))
  · intro x hx
    rw [Finset.mem_insert] at hx
    rcases hx with hxw | hx
    · refine Or.inr ⟨⟨w, neighbours G w⟩, by simp, ?_⟩
      exact hxw.symm
    · rcases hV.active_cover x hx with hc | ⟨fr, hfr, hfx⟩
      · exact Or.inl hc
      · rw [hstack, List.mem_cons] at hfr
        rcases hfr with rfl | hfr
        · exact Or.inr ⟨⟨v, ws⟩, by simp, hfx⟩
        · exact Or.inr ⟨fr, by simp [hfr], hfx⟩
  · intro fr hfr x hx
    simp only [List.mem_cons] at hfr
    rcases hfr with rfl | rfl | hfr
    · exact mem_neighbours.1 hx
    · exact hV.remaining_neighbours ⟨v, w :: ws⟩ (by simp [hstack]) x (by simp [hx])
    · exact hV.remaining_neighbours fr (by simp [hstack, hfr]) x hx
  · intro fr hfr x hx
    simp only [List.mem_cons] at hfr
    rcases hfr with rfl | rfl | hfr
    · exact Or.inl hx
    · have h := hV.frame_scanned ⟨v, w :: ws⟩ (by simp [hstack]) x hx
      rcases h with hmem | hrev
      · rw [List.mem_cons] at hmem
        rcases hmem with rfl | hmem
        · exact Or.inr (Finset.mem_insert_self _ _)
        · exact Or.inl hmem
      · exact Or.inr (Finset.mem_insert_of_mem hrev)
    · rcases hV.frame_scanned fr (by simp [hstack, hfr]) x hx with hmem | hrev
      · exact Or.inl hmem
      · exact Or.inr (Finset.mem_insert_of_mem hrev)
  · intro x hx y hy
    exact Finset.mem_insert_of_mem (hV.completed_scanned x hx y hy)
  · intro x y hxy hopen
    rw [Finset.mem_insert] at hxy
    rcases hxy with heq | hold
    · rcases Sym2.eq_iff.mp heq with ⟨hxv, hyw⟩ | ⟨hxw, hyv⟩
      · rw [hxv, hyw]
        exact ⟨Finset.mem_insert_of_mem hv, Finset.mem_insert_self _ _⟩
      · rw [hxw, hyv]
        exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hv⟩
    · have h := hV.open_revealed x y hold hopen
      exact ⟨Finset.mem_insert_of_mem h.1, Finset.mem_insert_of_mem h.2⟩
  · intro t ht
    by_cases hwt : w ∈ targets
    · simp only [hwt, ↓reduceIte, Option.some.injEq] at ht
      subst t
      exact ⟨Finset.mem_insert_self _ _, hwt⟩
    · simp only [hwt, ↓reduceIte] at ht
      have h := hV.hit_valid t ht
      exact ⟨Finset.mem_insert_of_mem h.1, h.2⟩
  · intro t htvis httarget
    by_cases hwt : w ∈ targets
    · simp [hwt]
    · rw [Finset.mem_insert] at htvis
      rcases htvis with htw | htold
      · exact (hwt (htw ▸ httarget)).elim
      · simpa [hwt] using hV.target_hit t htold httarget
  · by_cases hwt : w ∈ targets
    · simp [hwt]
    · simp [hwt, hnooldhit]

/-- All route invariants are preserved by an actual DFS transition. -/
theorem valid_step (G : SimpleGraph V) (ω : Config V) (targets : Finset V)
    (root : V) (st : State V) (hV : Valid G ω root targets st)
    (hh : ¬st.halted) (hs : st.stack ≠ []) :
    Valid G ω root targets (step G ω targets st) := by
  classical
  unfold step
  simp only [hh, ↓reduceIte]
  obtain ⟨fr, rest, hstack⟩ := List.exists_cons_of_ne_nil hs
  rw [hstack]
  obtain ⟨v, remaining⟩ := fr
  cases remaining with
  | nil =>
      dsimp only
      simpa only [hh] using valid_backtrack G ω targets root v rest st hstack hV
  | cons w ws =>
      dsimp only
      let base : State V := { st with stack := ⟨v, ws⟩ :: rest }
      let e : Sym2 V := s(v, w)
      by_cases he : e ∈ st.revealed
      · simpa [e, he, hh] using valid_consume G ω targets root v w ws rest st hstack he hV
      · by_cases hnew : e ∈ ω ∧ w ∉ st.visited
        · simpa [e, he, hnew, hh] using
            valid_query_discovery G ω targets root v w ws rest st hstack hh hnew hV
        · simpa [e, he, hnew, hh] using
            valid_query_noDiscovery G ω targets root v w ws rest st hstack hnew hV

/-- Every bounded prefix run preserves the route invariants. -/
theorem valid_run (G : SimpleGraph V) (ω : Config V) (targets : Finset V)
    (root : V) (fuel : ℕ) : ∀ st : State V, Valid G ω root targets st →
      Valid G ω root targets (run G ω targets fuel st) := by
  induction fuel with
  | zero => intro st hV; exact hV
  | succ fuel ih =>
      intro st hV
      rw [run]
      by_cases ht : st.halted ∨ st.stack = []
      · simpa [ht] using hV
      · simp only [ht, ↓reduceIte]
        push Not at ht
        exact ih _ (valid_step G ω targets root st hV ht.1 ht.2)

/-- The concrete finite-graph DFS satisfies every route invariant. -/
theorem valid_dfs (G : SimpleGraph V) (root : V) (targets : Finset V) (ω : Config V) :
    Valid G ω root targets (dfs G root targets ω) := by
  exact valid_run G ω targets root _ _ (valid_initial G root targets ω)

/-- Once DFS has exhausted its stack, every vertex in the root's open host
component has been visited. -/
theorem visited_of_reachable_of_stack_empty (G : SimpleGraph V) (ω : Config V)
    (targets : Finset V) (root v : V) (st : State V)
    (hV : Valid G ω root targets st) (hs : st.stack = []) (hω : ω ⊆ G.edgeSet)
    (hr : (openGraph ω).Reachable root v) : v ∈ st.visited := by
  have hclosed : ∀ x y, x ∈ st.visited → (openGraph ω).Adj x y → y ∈ st.visited := by
    intro x y hx hxy
    have hxcomp : x ∈ st.completed := by
      rcases hV.active_cover x hx with hc | ⟨fr, hfr, -⟩
      · exact hc
      · rw [hs] at hfr
        simp at hfr
    have hopen : s(x, y) ∈ ω := (openGraph_adj_iff ω x y).1 hxy |>.1
    have hxyG : G.Adj x y := (SimpleGraph.mem_edgeSet G).1 (hω hopen)
    have hrev : s(x, y) ∈ st.revealed := hV.completed_scanned x hxcomp y (mem_neighbours.2 hxyG)
    exact (hV.open_revealed x y hrev hopen).2
  rw [SimpleGraph.reachable_eq_reflTransGen] at hr
  induction hr with
  | refl => exact hV.root_mem
  | tail hxy hyz ih => exact hclosed _ _ ih hyz

/-- A particular route is contained in the actual open connection event. -/
theorem routeAt_subset_conn (G : SimpleGraph V) (root : V) (targets : Finset V) (t : V) :
    routeAt G root targets t ⊆ conn root t := by
  intro ω hω
  have h := (valid_dfs G root targets ω).hit_valid t hω
  exact (valid_dfs G root targets ω).reachable t h.1

/-- On every host-supported configuration, DFS finds at least one target
precisely when the root's open component contains a target. -/
theorem mem_routeTargets_iff_of_supported (G : SimpleGraph V) (root : V)
    (targets : Finset V) (ω : Config V) (hω : ω ⊆ G.edgeSet) :
    ω ∈ routeTargets G root targets ↔ ω ∈ connTargets root targets := by
  constructor
  · rintro ⟨t, ht, hfirst⟩
    have hvalid : t ∈ (dfs G root targets ω).visited :=
      ((valid_dfs G root targets ω).hit_valid t hfirst).1
    exact ⟨t, ht, (valid_dfs G root targets ω).reachable t hvalid⟩
  · rintro ⟨t, ht, hconn⟩
    let st := dfs G root targets ω
    have hV := valid_dfs G root targets ω
    cases hhit : st.hit with
    | some u =>
        have hu := hV.hit_valid u hhit
        exact ⟨u, hu.2, hhit⟩
    | none =>
        have hnh : ¬st.halted := by
          intro hh
          obtain ⟨u, hu⟩ := hV.halted_iff.1 hh
          rw [hhit] at hu
          contradiction
        have hs : st.stack = [] := by
          exact (dfs_terminal G root targets ω).resolve_left hnh
        have hvis : t ∈ st.visited :=
          visited_of_reachable_of_stack_empty G ω targets root t st hV hs hω hconn
        exact (hV.target_hit t hvis ht hhit).elim

/-- Distinct targets give disjoint first-target routes. -/
theorem disjoint_routeAt (G : SimpleGraph V) (root : V) (targets : Finset V)
    {b c : V} (hbc : b ≠ c) : Disjoint (routeAt G root targets b) (routeAt G root targets c) := by
  rw [Set.disjoint_left]
  intro ω hb hc
  exact hbc (Option.some.inj (hb.symm.trans hc))

theorem two_routeAt_union (G : SimpleGraph V) (root b c : V) :
    routeAt G root {b, c} b ∪ routeAt G root {b, c} c = routeTargets G root {b, c} := by
  ext ω
  simp [routeAt, routeTargets]

omit [Fintype V] in
theorem two_connTargets (root b c : V) :
    connTargets root {b, c} = conn root b ∪ conn root c := by
  ext ω
  simp [connTargets]

/-- Almost-sure general DFS route partition at the native host-supported law. -/
theorem routeTargets_ae (G : SimpleGraph V) (root : V) (targets : Finset V)
    (q : Sym2 V → unitInterval) (hq : ∀ e, e ∉ G.edgeSet → q e = 0) :
    routeTargets G root targets =ᵐ[law q] connTargets root targets := by
  filter_upwards [ae_config_subset_host G q hq] with ω hω
  exact propext (mem_routeTargets_iff_of_supported G root targets ω hω)

/-- The exact route-mass split from Gladkov, Section 6.2, for an arbitrary
finite host graph and inhomogeneous host-supported Bernoulli law. -/
theorem measure_two_routeAt (G : SimpleGraph V) (root b c : V)
    (q : Sym2 V → unitInterval) (hq : ∀ e, e ∉ G.edgeSet → q e = 0) (hbc : b ≠ c) :
    law q (routeAt G root {b, c} b) + law q (routeAt G root {b, c} c) =
      law q (conn root b ∪ conn root c) := by
  calc
    law q (routeAt G root {b, c} b) + law q (routeAt G root {b, c} c) =
        law q (routeAt G root {b, c} b ∪ routeAt G root {b, c} c) :=
      (measure_union (disjoint_routeAt G root {b, c} hbc) MeasurableSet.of_discrete).symm
    _ = law q (routeTargets G root {b, c}) := by rw [two_routeAt_union]
    _ = law q (connTargets root {b, c}) := measure_congr (routeTargets_ae G root {b, c} q hq)
    _ = law q (conn root b ∪ conn root c) := by rw [two_connTargets]

/-- The native three-point event splits across the two general DFS routes. -/
theorem threePoint_two_routeAt_ae (G : SimpleGraph V) (root b c : V)
    (q : Sym2 V → unitInterval) (hq : ∀ e, e ∉ G.edgeSet → q e = 0) :
    conn root b ∩ conn root c =ᵐ[law q]
      (routeAt G root {b, c} b ∩ (conn root b ∩ conn root c)) ∪
        (routeAt G root {b, c} c ∩ (conn root b ∩ conn root c)) := by
  filter_upwards [ae_config_subset_host G q hq] with ω hω
  apply propext
  constructor
  · intro ht
    have hc : ω ∈ connTargets root {b, c} := by
      rw [two_connTargets]
      exact Or.inl ht.1
    obtain ⟨t, htg, hroute⟩ := (mem_routeTargets_iff_of_supported G root {b, c} ω hω).2 hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at htg
    rcases htg with rfl | rfl
    · exact Or.inl ⟨hroute, ht⟩
    · exact Or.inr ⟨hroute, ht⟩
  · rintro (⟨-, ht⟩ | ⟨-, ht⟩) <;> exact ht

/-- Exact native-mass form of the general three-point route split. -/
theorem measure_threePoint_two_routeAt (G : SimpleGraph V) (root b c : V)
    (q : Sym2 V → unitInterval) (hq : ∀ e, e ∉ G.edgeSet → q e = 0) (hbc : b ≠ c) :
    law q (conn root b ∩ conn root c) =
      law q (routeAt G root {b, c} b ∩ (conn root b ∩ conn root c)) +
        law q (routeAt G root {b, c} c ∩ (conn root b ∩ conn root c)) := by
  calc
    law q (conn root b ∩ conn root c) = law q
        ((routeAt G root {b, c} b ∩ (conn root b ∩ conn root c)) ∪
          (routeAt G root {b, c} c ∩ (conn root b ∩ conn root c))) :=
      measure_congr (threePoint_two_routeAt_ae G root b c q hq)
    _ = _ := by
      apply measure_union
      · exact (disjoint_routeAt G root {b, c} hbc).mono Set.inter_subset_left Set.inter_subset_left
      · exact MeasurableSet.of_discrete

/-- Each first-target route mass is bounded by its native two-point mass. -/
theorem measure_routeAt_le_conn (G : SimpleGraph V) (root : V) (targets : Finset V)
    (t : V) (q : Sym2 V → unitInterval) :
    law q (routeAt G root targets t) ≤ law q (conn root t) :=
  measure_mono (routeAt_subset_conn G root targets t)

theorem fresh_initial (G : SimpleGraph V) (root : V) (targets : Finset V) :
    Fresh (initial G root targets) := by
  constructor <;> simp [initial]

/-- Freshness depends only on the query and revealment projections. -/
theorem Fresh.of_eq {st st' : State V} (hF : Fresh st)
    (hq : st'.queries = st.queries) (hr : st'.revealed = st.revealed) : Fresh st' := by
  refine { queries_nodup := ?_, mem_queries := ?_ }
  · rw [hq]
    exact hF.queries_nodup
  · intro e
    rw [hq, hr]
    exact hF.mem_queries e

theorem fresh_append_query (st : State V) (e : Sym2 V)
    (hF : Fresh st) (he : e ∉ st.revealed) :
    Fresh { st with
      revealed := insert e st.revealed
      queries := st.queries ++ [e] } := by
  have hdisj : ∀ a ∈ st.queries, a ≠ e := by
    intro a ha hae
    subst a
    exact he ((hF.mem_queries e).1 ha)
  refine { queries_nodup := ?_, mem_queries := ?_ }
  · rw [List.nodup_append]
    refine ⟨hF.queries_nodup, by simp, ?_⟩
    simpa [List.disjoint_left] using hdisj
  · intro a
    simp [hF.mem_queries, or_comm]

/-- Actual DFS transitions preserve freshness of the execution log. -/
theorem fresh_step (G : SimpleGraph V) (ω : Config V) (targets : Finset V)
    (st : State V) (hF : Fresh st) (hh : ¬st.halted) (hs : st.stack ≠ []) :
    Fresh (step G ω targets st) := by
  classical
  unfold step
  simp only [hh, ↓reduceIte]
  obtain ⟨fr, rest, hstack⟩ := List.exists_cons_of_ne_nil hs
  rw [hstack]
  obtain ⟨v, remaining⟩ := fr
  cases remaining with
  | nil =>
      dsimp only
      exact hF.of_eq rfl rfl
  | cons w ws =>
      dsimp only
      let base : State V := { st with stack := ⟨v, ws⟩ :: rest }
      let e : Sym2 V := s(v, w)
      by_cases he : e ∈ st.revealed
      · simp only [e, he]
        exact hF.of_eq rfl rfl
      · by_cases hnew : e ∈ ω ∧ w ∉ st.visited
        · simp only [e, he, hnew]
          exact (fresh_append_query st e hF he).of_eq rfl rfl
        · simp only [e, he, hnew]
          exact (fresh_append_query st e hF he).of_eq rfl rfl

theorem fresh_run (G : SimpleGraph V) (ω : Config V) (targets : Finset V)
    (fuel : ℕ) : ∀ st : State V, Fresh st → Fresh (run G ω targets fuel st) := by
  induction fuel with
  | zero => intro st hF; exact hF
  | succ fuel ih =>
      intro st hF
      rw [run]
      by_cases ht : st.halted ∨ st.stack = []
      · simpa [ht] using hF
      · simp only [ht, ↓reduceIte]
        push Not at ht
        exact ih _ (fresh_step G ω targets st hF ht.1 ht.2)

/-- The general DFS has no repeated coordinate queries. -/
theorem fresh_dfs (G : SimpleGraph V) (ω : Config V) (root : V) (targets : Finset V) :
    Fresh (dfs G root targets ω) := by
  exact fresh_run G ω targets _ _ (fresh_initial G root targets)

/-- Non-vacuity on the complete three-vertex host with every bond open
independently with probability one half.  This is not one of the hosted
five-vertex graph's hard-coded profiles. -/
example :
    let G : SimpleGraph (Fin 3) := ⊤
    let p : Sym2 (Fin 3) → unitInterval := fun _ => ⟨1 / 2, by norm_num⟩
    let q : Sym2 (Fin 3) → unitInterval := fun e => if e ∈ G.edgeSet then p e else 0
    law q (routeAt G 0 {1, 2} 1) + law q (routeAt G 0 {1, 2} 2) =
      law q (conn 0 1 ∪ conn 0 2) := by
  let G : SimpleGraph (Fin 3) := ⊤
  let p : Sym2 (Fin 3) → unitInterval := fun _ => ⟨1 / 2, by norm_num⟩
  let q : Sym2 (Fin 3) → unitInterval := fun e => if e ∈ G.edgeSet then p e else 0
  have hq : ∀ e, e ∉ G.edgeSet → q e = 0 := by
    intro e he
    simp [q, he]
  have hnonzero : q s(0, 1) ≠ 0 := by
    have hv : (q s(0, 1) : ℝ) = 1 / 2 := by norm_num [q, G, p]
    intro hz
    rw [hz] at hv
    norm_num at hv
  exact measure_two_routeAt G 0 1 2 q hq (by decide)

#print axioms measure_two_routeAt
#print axioms measure_routeAt_le_conn
#print axioms fresh_dfs
#print axioms valid_dfs

end

end PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS
