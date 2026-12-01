/-
Accepted and independently rebuilt from Ultramath `smx52mqyn`, member `m6`.
Production review base `2aa944bc412e387592af74a505c0c93eb3896598`;
reviewed source `.ultramath/smx52mqyn/m6/` and its concrete continuation adapter.

Concrete DFS adapter for Gladkov's continuation/HK interface.

Production base: e2d8db9dc6fd4e35cfa4ab1ca013ca41ffd21944.
This packet is independent scratch work; no production file is modified.
-/
module

public import PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.Continuation.Basic
public import PercLib.CriticalLRP.Correlation.Gladkov.DecisionTree.HK.Continuation.Main

/-!
# Concrete DFS continuation adapter

The actual continuation retains every old node and class, and every query of
`queryTreeFrom` is in `S`.  The two complete-run decidability predicates in the
continuation files are equivalent.  Full native-coordinate continuation thus
decides every literal event, without encoding the event's truth value in the
tree.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open PercLib.Probability
open PercLib.Percolation.Bond
open scoped ENNReal

namespace PercLib.GladkovAmalgam.FiniteTree.GladkovCS

attribute [local instance] Classical.propDecidable

noncomputable section

variable {ι : Type*}

/-- The branch-faithful `continueFrom` construction is a continuation in the
sense of Theorem 5.2: every old node, class, and four-way child is retained. -/
theorem continues_continueFrom (seen edges : List ι) (t : FiniteTree ι) :
    Continues t (continueFrom seen edges t) := by
  induction t generalizing seen with
  | stop => trivial
  | node e c k ih =>
      exact ⟨rfl, rfl, fun b₁ b₂ => ih b₁ b₂ (e :: seen)⟩

/-- Every complement continuation genuinely continues its old tree. -/
theorem continues_continuation (edges : List ι) (t : FiniteTree ι) :
    Continues t (continuation edges t) :=
  continues_continueFrom [] edges t

/-- A complete path through a continuation has a uniquely shaped old complete
prefix.  The same prefix works for two configurations following the whole
continued path. -/
theorem exists_old_complete_prefix_of_follows_continueFrom
    {seen edges : List ι} {t : FiniteTree ι} :
    ∀ (p : List (Bool × Bool)) (ν η : Set (ι × Bool)),
      Follows (continueFrom seen edges t) p ν →
      Follows (continueFrom seen edges t) p η →
      subtree (continueFrom seen edges t) p = .stop →
      ∃ p₀ p₁ : List (Bool × Bool), p = p₀ ++ p₁ ∧
        Follows t p₀ ν ∧ Follows t p₀ η ∧ subtree t p₀ = .stop := by
  induction t generalizing seen with
  | stop =>
      intro p ν η _ _ _
      exact ⟨[], p, rfl, trivial, trivial, rfl⟩
  | node e c k ih =>
      intro p ν η hν hη hs
      cases p with
      | nil => simp [continueFrom, subtree] at hs
      | cons a p =>
          obtain ⟨b₁, b₂⟩ := a
          simp only [continueFrom, Follows] at hν hη
          simp only [continueFrom, subtree] at hs
          obtain ⟨p₀, p₁, hp, hν₀, hη₀, hs₀⟩ :=
            ih b₁ b₂ (seen := e :: seen) p ν η hν.2.2 hη.2.2 hs
          refine ⟨(b₁, b₂) :: p₀, p₁, by simp [hp], ?_, ?_, ?_⟩
          · exact ⟨hν.1, hν.2.1, hν₀⟩
          · exact ⟨hη.1, hη.2.1, hη₀⟩
          · exact hs₀

/-- Complement continuation preserves the exact adaptive joint event, not only
its built set `S`. -/
theorem joint_continuation (edges : List ι) (t : FiniteTree ι)
    (A B : Set (Set ι)) : joint (continuation edges t) A B = joint t A B := by
  ext ν
  simp only [joint, evalFirst_continuation]

/-- The earlier `FiniteTree.Decides` predicate implies the complete-run
predicate used by continuation/HK. -/
theorem gladkovCS_decides_of_decides {t : FiniteTree ι} {A : Set (Set ι)}
    (h : PercLib.GladkovAmalgam.FiniteTree.Decides t A) : Decides t A := by
  intro ν p hν η hη
  exact h p ν η hν.2 (by trivial) (by trivial) hν.1 hη.1

/-- Conversely, the complete-run predicate implies the earlier interface. -/
theorem decides_of_gladkovCS_decides {t : FiniteTree ι} {A : Set (Set ι)}
    (h : Decides t A) : PercLib.GladkovAmalgam.FiniteTree.Decides t A := by
  intro p ν ν' hs _ _ hν hν'
  exact h ⟨hν, hs⟩ ⟨hν', hs⟩

/-- Complete revelation gives complete-run decidability in the Theorem 5.2
interface. -/
theorem gladkovCS_decides_of_evalRevealed_eq_univ {t : FiniteTree ι}
    (h : ∀ ν, evalRevealed t ν = Set.univ) (A : Set (Set ι)) : Decides t A :=
  gladkovCS_decides_of_decides
    (PercLib.GladkovAmalgam.FiniteTree.decides_of_evalRevealed_eq_univ h A)

end

end PercLib.GladkovAmalgam.FiniteTree.GladkovCS

namespace PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS

attribute [local instance] Classical.propDecidable

open PercLib.GladkovAmalgam

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every fresh node compiled from the concrete DFS has class `S`; backtracking
and consuming revealed edges introduce no nodes. -/
theorem allS_queryTreeFrom (G : SimpleGraph V) (targets : Finset V) :
    ∀ (fuel : ℕ) (st : State V),
      FiniteTree.GladkovCS.AllS (queryTreeFrom G targets fuel st) := by
  intro fuel
  induction fuel with
  | zero => intro st; exact trivial
  | succ fuel ih =>
      intro st
      by_cases ht : st.halted ∨ st.stack = []
      · simp [queryTreeFrom, compileFrom, ht, FiniteTree.GladkovCS.AllS]
      · have hh : ¬st.halted := fun h => ht (Or.inl h)
        have hs : st.stack ≠ [] := fun h => ht (Or.inr h)
        obtain ⟨fr, rest, hstack⟩ := List.exists_cons_of_ne_nil hs
        obtain ⟨v, remaining⟩ := fr
        cases remaining with
        | nil =>
            simpa [queryTreeFrom, compileFrom, hstack, hh] using
              ih (step G (bitConfig false) targets st)
        | cons w ws =>
            by_cases he : s(v, w) ∈ st.revealed
            · simpa [queryTreeFrom, compileFrom, hstack, hh, he] using
                ih (step G (bitConfig false) targets st)
            · simp only [queryTreeFrom, compileFrom, hstack, hh, List.cons_ne_nil,
                or_false, ↓reduceIte, he, FiniteTree.GladkovCS.AllS]
              exact ⟨trivial, fun b₁ b₂ => ih _⟩

/-- The actual finite DFS tree sends every queried edge to `S`. -/
theorem dfsTree_allS (G : SimpleGraph V) (root : V) (targets : Finset V) :
    FiniteTree.GladkovCS.AllS (dfsTree G root targets) :=
  allS_queryTreeFrom G targets _ _

/-- Configurations following the same complete compiled path give literally
the same concrete final DFS state.  The second-copy answers select unused
syntax branches but never affect the concrete run. -/
theorem run_eq_of_follows_queryTreeFrom (G : SimpleGraph V) (targets : Finset V) :
    ∀ (fuel : ℕ) (st : State V) (p : List (Bool × Bool))
      (ν η : Set (Sym2 V × Bool)),
      FiniteTree.Follows (queryTreeFrom G targets fuel st) p ν →
      FiniteTree.Follows (queryTreeFrom G targets fuel st) p η →
      FiniteTree.subtree (queryTreeFrom G targets fuel st) p = .stop →
      run G (copy false ν) targets fuel st = run G (copy false η) targets fuel st := by
  intro fuel
  induction fuel with
  | zero => intro st p ν η _ _ _; rfl
  | succ fuel ih =>
      intro st p ν η hν hη hs
      by_cases ht : st.halted ∨ st.stack = []
      · simp [run, ht]
      · have hh : ¬st.halted := fun h => ht (Or.inl h)
        have hss : st.stack ≠ [] := fun h => ht (Or.inr h)
        obtain ⟨fr, rest, hstack⟩ := List.exists_cons_of_ne_nil hss
        obtain ⟨v, remaining⟩ := fr
        cases remaining with
        | nil =>
            have hstepν := step_eq_bitConfig_of_backtrack G (copy false ν) targets st
              v rest hh hstack
            have hstepη := step_eq_bitConfig_of_backtrack G (copy false η) targets st
              v rest hh hstack
            simp only [run, hh, hstack, List.cons_ne_nil, or_false, ↓reduceIte,
              hstepν, hstepη]
            apply ih _ _ _ _
            · simpa [queryTreeFrom, compileFrom, hstack, hh] using hν
            · simpa [queryTreeFrom, compileFrom, hstack, hh] using hη
            · simpa [queryTreeFrom, compileFrom, hstack, hh] using hs
        | cons w ws =>
            by_cases he : s(v, w) ∈ st.revealed
            · have hstepν := step_eq_bitConfig_of_revealed G (copy false ν) targets st
                v w ws rest hh hstack he
              have hstepη := step_eq_bitConfig_of_revealed G (copy false η) targets st
                v w ws rest hh hstack he
              simp only [run, hh, hstack, List.cons_ne_nil, or_false, ↓reduceIte,
                hstepν, hstepη]
              apply ih _ _ _ _
              · simpa [queryTreeFrom, compileFrom, hstack, hh, he] using hν
              · simpa [queryTreeFrom, compileFrom, hstack, hh, he] using hη
              · simpa [queryTreeFrom, compileFrom, hstack, hh, he] using hs
            · cases p with
              | nil =>
                  simp [queryTreeFrom, compileFrom, hstack, hh, he,
                    FiniteTree.subtree] at hs
              | cons a p =>
                  obtain ⟨b₁, b₂⟩ := a
                  simp only [queryTreeFrom, compileFrom, hstack, hh, List.cons_ne_nil,
                    or_false, ↓reduceIte, he, FiniteTree.Follows,
                    FiniteTree.subtree] at hν hη hs
                  rcases hν with ⟨hν1, hν2, hν⟩
                  rcases hη with ⟨hη1, hη2, hη⟩
                  subst b₁
                  have hbit : s(v, w) ∈ copy false ν ↔
                      bit ν (s(v, w), false) = true := by
                    simp [copy, bit_eq_true]
                  have hbit' : s(v, w) ∈ copy false η ↔
                      bit ν (s(v, w), false) = true := by
                    change (s(v, w), false) ∈ η ↔ bit ν (s(v, w), false) = true
                    rw [← bit_eq_true, hη1]
                  have hstepν := step_eq_bitConfig_of_fresh G (copy false ν) targets st
                    v w ws rest (bit ν (s(v, w), false)) hh hstack he hbit
                  have hstepη := step_eq_bitConfig_of_fresh G (copy false η) targets st
                    v w ws rest (bit ν (s(v, w), false)) hh hstack he hbit'
                  simp only [run, hh, hstack, List.cons_ne_nil, or_false, ↓reduceIte,
                    hstepν, hstepη]
                  exact ih _ _ _ _ hν hη hs

/-- The same complete answer path determines the entire final state of the
actual terminating DFS, not just its set of revealed edges. -/
theorem dfs_eq_of_follows_dfsTree (G : SimpleGraph V) (root : V)
    (targets : Finset V) {p : List (Bool × Bool)} {ν η : Set (Sym2 V × Bool)}
    (hν : FiniteTree.Follows (dfsTree G root targets) p ν)
    (hη : FiniteTree.Follows (dfsTree G root targets) p η)
    (hs : FiniteTree.subtree (dfsTree G root targets) p = .stop) :
    dfs G root targets (copy false ν) = dfs G root targets (copy false η) :=
  run_eq_of_follows_queryTreeFrom G targets _ _ _ _ _ hν hη hs

/-- Complete-run decidability of the literal first-hit event for the actual
finite DFS tree. -/
theorem dfsTree_gladkovCS_decides_routeAt (G : SimpleGraph V) (root : V)
    (targets : Finset V) (t : V) :
    FiniteTree.GladkovCS.Decides (dfsTree G root targets)
      (routeAt G root targets t) := by
  intro ν p hν η hη
  have hd := dfs_eq_of_follows_dfsTree G root targets hν.1 hη.1 hν.2
  change firstTarget G root targets (copy false ν) = some t ↔
    firstTarget G root targets (copy false η) = some t
  unfold firstTarget
  rw [hd]

/-- The union of the literal first-hit events is decided by the actual old
DFS tree, including executions that exhaust the component without a hit. -/
theorem dfsTree_gladkovCS_decides_routeTargets (G : SimpleGraph V) (root : V)
    (targets : Finset V) :
    FiniteTree.GladkovCS.Decides (dfsTree G root targets)
      (routeTargets G root targets) := by
  intro ν p hν η hη
  have hd := dfs_eq_of_follows_dfsTree G root targets hν.1 hη.1 hν.2
  change (∃ t ∈ targets, firstTarget G root targets (copy false ν) = some t) ↔
    ∃ t ∈ targets, firstTarget G root targets (copy false η) = some t
  unfold firstTarget
  rw [hd]

/-- The earlier decidability interface is also available for a literal route. -/
theorem dfsTree_decides_routeAt (G : SimpleGraph V) (root : V)
    (targets : Finset V) (t : V) :
    FiniteTree.Decides (dfsTree G root targets) (routeAt G root targets t) :=
  FiniteTree.GladkovCS.decides_of_gladkovCS_decides
    (dfsTree_gladkovCS_decides_routeAt G root targets t)

/-- The earlier decidability interface for the union of first-hit routes. -/
theorem dfsTree_decides_routeTargets (G : SimpleGraph V) (root : V)
    (targets : Finset V) :
    FiniteTree.Decides (dfsTree G root targets) (routeTargets G root targets) :=
  FiniteTree.GladkovCS.decides_of_gladkovCS_decides
    (dfsTree_gladkovCS_decides_routeTargets G root targets)

/-- The host-edge continuation retains the actual DFS tree node-for-node. -/
theorem dfsTree_continues_dfsContinuation (G : SimpleGraph V) (root : V)
    (targets : Finset V) :
    FiniteTree.GladkovCS.Continues (dfsTree G root targets)
      (dfsContinuation G root targets) :=
  FiniteTree.GladkovCS.continues_continuation _ _

/-- The native-coordinate continuation likewise retains the actual DFS tree. -/
theorem dfsTree_continues_nativeDfsContinuation (G : SimpleGraph V) (root : V)
    (targets : Finset V) :
    FiniteTree.GladkovCS.Continues (dfsTree G root targets)
      (nativeDfsContinuation G root targets) :=
  FiniteTree.GladkovCS.continues_continuation _ _

/-- On all native bond configurations, the full continuation decides every
first-copy event at each complete leaf. -/
theorem nativeDfsContinuation_gladkovCS_decides (G : SimpleGraph V) (root : V)
    (targets : Finset V) (A : Set (Config V)) :
    FiniteTree.GladkovCS.Decides (nativeDfsContinuation G root targets) A :=
  FiniteTree.GladkovCS.gladkovCS_decides_of_evalRevealed_eq_univ
    (evalRevealed_nativeDfsContinuation G root targets) A

/-- Complete continued runs also determine the concrete final state.  This
uses only the old prefix, so it applies to the host continuation without any
off-host coverage claim. -/
theorem dfs_eq_of_runPath_dfsContinuation (G : SimpleGraph V) (root : V)
    (targets : Finset V) {p : List (Bool × Bool)} {ν η : Set (Sym2 V × Bool)}
    (hν : FiniteTree.GladkovCS.RunPath (dfsContinuation G root targets) p ν)
    (hη : FiniteTree.GladkovCS.RunPath (dfsContinuation G root targets) p η) :
    dfs G root targets (copy false ν) = dfs G root targets (copy false η) := by
  obtain ⟨p₀, p₁, hp, hν₀, hη₀, hs₀⟩ :=
    FiniteTree.GladkovCS.exists_old_complete_prefix_of_follows_continueFrom
      p ν η hν.1 hη.1 hν.2
  exact dfs_eq_of_follows_dfsTree G root targets hν₀ hη₀ hs₀

/-- The actual host-edge continuation decides every literal first-hit route,
regardless of unqueried off-host coordinates. -/
theorem dfsContinuation_gladkovCS_decides_routeAt (G : SimpleGraph V) (root : V)
    (targets : Finset V) (t : V) :
    FiniteTree.GladkovCS.Decides (dfsContinuation G root targets)
      (routeAt G root targets t) := by
  intro ν p hν η hη
  have hd := dfs_eq_of_runPath_dfsContinuation G root targets hν hη
  change firstTarget G root targets (copy false ν) = some t ↔
    firstTarget G root targets (copy false η) = some t
  unfold firstTarget
  rw [hd]

/-- The host-edge continuation also decides the union of first-hit routes. -/
theorem dfsContinuation_gladkovCS_decides_routeTargets (G : SimpleGraph V)
    (root : V) (targets : Finset V) :
    FiniteTree.GladkovCS.Decides (dfsContinuation G root targets)
      (routeTargets G root targets) := by
  intro ν p hν η hη
  have hd := dfs_eq_of_runPath_dfsContinuation G root targets hν hη
  change (∃ t ∈ targets, firstTarget G root targets (copy false ν) = some t) ↔
    ∃ t ∈ targets, firstTarget G root targets (copy false η) = some t
  unfold firstTarget
  rw [hd]

/-- The concrete DFS continuation/HK lower bound for a first-hit route and the
literal three-point event.  Full native continuation is used because, without
a host-support restriction, off-host coordinates can affect `conn`. -/
theorem prodBernoulli_nativeDfsContinuation_route_sq (G : SimpleGraph V)
    (root b c t : V) (q : Sym2 V → unitInterval) :
    prodBernoulli q
        (routeAt G root {b, c} t ∩ (conn root b ∩ conn root c)) ^ 2 ≤
      prodBernoulli q (routeAt G root {b, c} t) *
        prodBernoulli (twoProfile q)
          (FiniteTree.joint (nativeDfsContinuation G root {b, c})
            (routeAt G root {b, c} t ∩ (conn root b ∩ conn root c))
            (routeAt G root {b, c} t ∩ (conn root b ∩ conn root c))) := by
  exact FiniteTree.GladkovCS.continuation_hk_sq_of_isUpperSet q _ _
    (dfsTree_continues_nativeDfsContinuation G root {b, c})
    (dfsTree_allS G root {b, c})
    (dfsTree_wellFormed G root {b, c})
    (nativeDfsContinuation_wellFormed G root {b, c})
    (dfsTree_gladkovCS_decides_routeAt G root {b, c} t)
    (nativeDfsContinuation_gladkovCS_decides G root {b, c} _)
    rfl (by
      intro ω η hωη hω
      exact ⟨conn_mono hωη hω.1, conn_mono hωη hω.2⟩)

/-- Ratio form of the actual finite-DFS route lower bound.  Zero route mass is
handled by the abstract theorem, not by an added positivity premise. -/
theorem prodBernoulli_nativeDfsContinuation_route_ratio (G : SimpleGraph V)
    (root b c t : V) (q : Sym2 V → unitInterval) :
    prodBernoulli q
        (routeAt G root {b, c} t ∩ (conn root b ∩ conn root c)) ^ 2 /
        prodBernoulli q (routeAt G root {b, c} t) ≤
      prodBernoulli (twoProfile q)
        (FiniteTree.joint (nativeDfsContinuation G root {b, c})
          (routeAt G root {b, c} t ∩ (conn root b ∩ conn root c))
          (routeAt G root {b, c} t ∩ (conn root b ∩ conn root c))) := by
  exact FiniteTree.GladkovCS.continuation_hk_of_isUpperSet q _ _
    (dfsTree_continues_nativeDfsContinuation G root {b, c})
    (dfsTree_allS G root {b, c})
    (dfsTree_wellFormed G root {b, c})
    (nativeDfsContinuation_wellFormed G root {b, c})
    (dfsTree_gladkovCS_decides_routeAt G root {b, c} t)
    (nativeDfsContinuation_gladkovCS_decides G root {b, c} _)
    rfl (by
      intro ω η hωη hω
      exact ⟨conn_mono hωη hω.1, conn_mono hωη hω.2⟩)

/-- The same route lower bound on the exact old-DFS adaptive joint event used
by route geometry.  No upper-bound superset is identified with this event. -/
theorem prodBernoulli_dfsTree_route_sq (G : SimpleGraph V) (root b c t : V)
    (q : Sym2 V → unitInterval) :
    prodBernoulli q
        (routeAt G root {b, c} t ∩ (conn root b ∩ conn root c)) ^ 2 ≤
      prodBernoulli q (routeAt G root {b, c} t) *
        prodBernoulli (twoProfile q)
          (FiniteTree.joint (dfsTree G root {b, c})
            (routeAt G root {b, c} t ∩ (conn root b ∩ conn root c))
            (routeAt G root {b, c} t ∩ (conn root b ∩ conn root c))) := by
  simpa only [nativeDfsContinuation, FiniteTree.GladkovCS.joint_continuation] using
    prodBernoulli_nativeDfsContinuation_route_sq G root b c t q

/-- Ratio lower bound on the exact old-DFS adaptive joint event. -/
theorem prodBernoulli_dfsTree_route_ratio (G : SimpleGraph V) (root b c t : V)
    (q : Sym2 V → unitInterval) :
    prodBernoulli q
        (routeAt G root {b, c} t ∩ (conn root b ∩ conn root c)) ^ 2 /
        prodBernoulli q (routeAt G root {b, c} t) ≤
      prodBernoulli (twoProfile q)
        (FiniteTree.joint (dfsTree G root {b, c})
          (routeAt G root {b, c} t ∩ (conn root b ∩ conn root c))
          (routeAt G root {b, c} t ∩ (conn root b ∩ conn root c))) := by
  simpa only [nativeDfsContinuation, FiniteTree.GladkovCS.joint_continuation] using
    prodBernoulli_nativeDfsContinuation_route_ratio G root b c t q

/-- The first Gladkov application, with the old tree's literal decided event
`routeTargets`.  The retained left event is explicitly intersected with that
route event; no unsupported-configuration identification with `abc` is made. -/
theorem prodBernoulli_nativeDfsContinuation_routeTargets_inter_sq
    (G : SimpleGraph V) (root b c : V) (q : Sym2 V → unitInterval) :
    prodBernoulli q
        (routeTargets G root {b, c} ∩ (conn root b ∩ conn root c)) ^ 2 ≤
      prodBernoulli q (routeTargets G root {b, c}) *
        prodBernoulli (twoProfile q)
          (FiniteTree.joint (nativeDfsContinuation G root {b, c})
            (routeTargets G root {b, c} ∩ (conn root b ∩ conn root c))
            (routeTargets G root {b, c} ∩ (conn root b ∩ conn root c))) := by
  exact FiniteTree.GladkovCS.continuation_hk_sq_of_isUpperSet q _ _
    (dfsTree_continues_nativeDfsContinuation G root {b, c})
    (dfsTree_allS G root {b, c})
    (dfsTree_wellFormed G root {b, c})
    (nativeDfsContinuation_wellFormed G root {b, c})
    (dfsTree_gladkovCS_decides_routeTargets G root {b, c})
    (nativeDfsContinuation_gladkovCS_decides G root {b, c} _)
    rfl (by
      intro ω η hωη hω
      exact ⟨conn_mono hωη hω.1, conn_mono hωη hω.2⟩)

end

end PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS

set_option linter.hashCommand false

#print axioms PercLib.GladkovAmalgam.FiniteTree.GladkovCS.continues_continuation
#print axioms PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.dfsTree_allS
#print axioms
  PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.nativeDfsContinuation_gladkovCS_decides

#print axioms
  PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.run_eq_of_follows_queryTreeFrom
#print axioms
  PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.dfsTree_gladkovCS_decides_routeAt
#print axioms
  PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.dfsTree_gladkovCS_decides_routeTargets

#print axioms
  PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.prodBernoulli_nativeDfsContinuation_route_sq
#print axioms
  PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.prodBernoulli_nativeDfsContinuation_route_ratio
namespace PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS
#print axioms prodBernoulli_nativeDfsContinuation_routeTargets_inter_sq
end PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS

namespace PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS
#print axioms prodBernoulli_dfsTree_route_sq
#print axioms prodBernoulli_dfsTree_route_ratio
end PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS

namespace PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS
#print axioms dfs_eq_of_runPath_dfsContinuation
#print axioms dfsContinuation_gladkovCS_decides_routeAt
#print axioms dfsContinuation_gladkovCS_decides_routeTargets
end PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS
