/-
Accepted and independently rebuilt from Ultramath `smx44ymlk`, member `m1`.
Production review base `1970065a79e6ee1752b40ff93d4b3c0c48410518`;
reviewed scratch source `.ultramath/smx44ymlk/m1/Basic.lean`.

Copyright (c) 2026 PercLib contributors. Released under Apache 2.0.

Concrete finite DFS as a Gladkov finite four-way decision tree.

Source: Nikita Gladkov, *Percolation Inequalities and Decision Trees*,
arXiv:2408.08457v2, Definition 2.4 and Section 6.2.  The source construction
puts every edge queried by the first-target DFS in `S` and stops when a target
is reached.  This file compiles the actual `FiniteDFS.step` execution, including
backtracking and consumption of already revealed edges, into `FiniteTree`.
-/
module

public import PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.Main
public import PercLib.CriticalLRP.Correlation.Gladkov.DecisionTree.HK.FiniteTree.Basic

/-!
# The concrete DFS decision tree

The four continuations at a query are indexed by both configurations, as in
Gladkov Definition 2.4.  The continuation depends only on the first-copy bit,
because this is the DFS of Section 6.2 run on `C1`.  Backtracking and scanning
an already revealed edge do not create decision-tree nodes.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open PercLib.Probability
open PercLib.Percolation.Bond
open scoped ENNReal

namespace PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS

attribute [local instance] Classical.propDecidable

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A configuration whose value at every edge is the prescribed bit.  At a
fresh query, `step` reads only the bit at that query, so this configuration is
enough to compile each continuation. -/
def bitConfig (b : Bool) : Config V := if b = true then Set.univ else ∅

omit [Fintype V] [DecidableEq V] in
@[simp] theorem mem_bitConfig (b : Bool) (e : Sym2 V) : e ∈ bitConfig b ↔ b = true := by
  cases b <;> simp [bitConfig]

/-- Compile a bounded suffix of the concrete DFS execution to a finite
four-way decision tree.  `cls` may use the state before a fresh query, but not
its answer, exactly as in Gladkov's node semantics. -/
def compileFrom (G : SimpleGraph V) (targets : Finset V)
    (cls : State V → Sym2 V → Bool) : ℕ → State V → GladkovAmalgam.FiniteTree (Sym2 V)
  | 0, _ => .stop
  | fuel + 1, st =>
      if st.halted ∨ st.stack = [] then .stop else
        match st.stack with
        | [] => .stop
        | fr :: _rest =>
            match fr.remaining with
            | [] => compileFrom G targets cls fuel (step G (bitConfig false) targets st)
            | w :: _ws =>
                let e := s(fr.vertex, w)
                if e ∈ st.revealed then
                  compileFrom G targets cls fuel (step G (bitConfig false) targets st)
                else
                  .node e (cls st e) (fun b₁ _ =>
                    compileFrom G targets cls fuel (step G (bitConfig b₁) targets st))

/-- The all-`S` decision tree of a bounded DFS suffix. -/
def queryTreeFrom (G : SimpleGraph V) (targets : Finset V) :
    ℕ → State V → GladkovAmalgam.FiniteTree (Sym2 V) :=
  compileFrom G targets (fun _ _ => true)

/-- The finite four-way decision tree performing the actual first-target DFS
on the first copy and putting every queried edge in `S`. -/
def dfsTree (G : SimpleGraph V) (root : V) (targets : Finset V) :
    GladkovAmalgam.FiniteTree (Sym2 V) :=
  queryTreeFrom G targets (work (initial G root targets) + 1) (initial G root targets)

/-- On a fresh-query transition, the concrete step depends on the
configuration only through the bit at the queried edge. -/
theorem step_eq_bitConfig_of_fresh (G : SimpleGraph V) (ω : Config V)
    (targets : Finset V) (st : State V) (v w : V) (ws : List V)
    (rest : List (Frame V)) (b : Bool) (hh : ¬st.halted)
    (hstack : st.stack = ⟨v, w :: ws⟩ :: rest) (he : s(v, w) ∉ st.revealed)
    (hbit : s(v, w) ∈ ω ↔ b = true) :
    step G ω targets st = step G (bitConfig b) targets st := by
  classical
  simp [step, hh, hstack, he, hbit]

/-- Backtracking does not inspect the configuration. -/
theorem step_eq_bitConfig_of_backtrack (G : SimpleGraph V) (ω : Config V)
    (targets : Finset V) (st : State V) (v : V) (rest : List (Frame V))
    (hh : ¬st.halted) (hstack : st.stack = ⟨v, []⟩ :: rest) :
    step G ω targets st = step G (bitConfig false) targets st := by
  classical
  simp [step, hh, hstack]

/-- Consuming an already revealed edge does not inspect the configuration. -/
theorem step_eq_bitConfig_of_revealed (G : SimpleGraph V) (ω : Config V)
    (targets : Finset V) (st : State V) (v w : V) (ws : List V)
    (rest : List (Frame V)) (hh : ¬st.halted)
    (hstack : st.stack = ⟨v, w :: ws⟩ :: rest) (he : s(v, w) ∈ st.revealed) :
    step G ω targets st = step G (bitConfig false) targets st := by
  classical
  simp [step, hh, hstack, he]

/-- A backtracking step leaves the revealed set unchanged. -/
theorem revealed_step_of_backtrack (G : SimpleGraph V) (ω : Config V)
    (targets : Finset V) (st : State V) (v : V) (rest : List (Frame V))
    (hh : ¬st.halted) (hstack : st.stack = ⟨v, []⟩ :: rest) :
    (step G ω targets st).revealed = st.revealed := by
  classical
  simp [step, hh, hstack]

/-- Consuming an already revealed edge leaves the revealed set unchanged. -/
theorem revealed_step_of_revealed (G : SimpleGraph V) (ω : Config V)
    (targets : Finset V) (st : State V) (v w : V) (ws : List V)
    (rest : List (Frame V)) (hh : ¬st.halted)
    (hstack : st.stack = ⟨v, w :: ws⟩ :: rest) (he : s(v, w) ∈ st.revealed) :
    (step G ω targets st).revealed = st.revealed := by
  classical
  simp [step, hh, hstack, he]

/-- A fresh-query step adds exactly its queried edge to the revealed set. -/
theorem revealed_step_of_fresh (G : SimpleGraph V) (ω : Config V)
    (targets : Finset V) (st : State V) (v w : V) (ws : List V)
    (rest : List (Frame V)) (hh : ¬st.halted)
    (hstack : st.stack = ⟨v, w :: ws⟩ :: rest) (he : s(v, w) ∉ st.revealed) :
    (step G ω targets st).revealed = insert s(v, w) st.revealed := by
  classical
  simp only [step, hh, ↓reduceIte, hstack, he]
  split_ifs <;> rfl

open PercLib.GladkovAmalgam

/-- The compiled suffix and the concrete run reveal exactly the same new
edges.  Keeping the old revealed set on the left makes the identity hold for
an arbitrary suffix, including one whose fuel expires. -/
theorem evalSet_queryTreeFrom_union (G : SimpleGraph V) (targets : Finset V)
    (fuel : ℕ) (st : State V) (ν : Set (Sym2 V × Bool)) :
    (st.revealed : Set (Sym2 V)) ∪ FiniteTree.evalSet (queryTreeFrom G targets fuel st) ν =
      ((run G (copy false ν) targets fuel st).revealed : Set (Sym2 V)) := by
  induction fuel generalizing st with
  | zero => simp [queryTreeFrom, compileFrom, run, FiniteTree.evalSet]
  | succ fuel ih =>
      by_cases ht : st.halted ∨ st.stack = []
      · simp [queryTreeFrom, compileFrom, run, ht, FiniteTree.evalSet]
      · have hh : ¬st.halted := fun h => ht (Or.inl h)
        have hs : st.stack ≠ [] := fun h => ht (Or.inr h)
        obtain ⟨fr, rest, hstack⟩ := List.exists_cons_of_ne_nil hs
        obtain ⟨v, remaining⟩ := fr
        cases remaining with
        | nil =>
            have hstep := step_eq_bitConfig_of_backtrack G (copy false ν) targets st v rest
              hh hstack
            have hrec := ih (step G (bitConfig false) targets st)
            rw [revealed_step_of_backtrack G (bitConfig false) targets st v rest hh hstack] at hrec
            simp only [run, hstack, hh, List.cons_ne_nil, or_false, ↓reduceIte, hstep]
            simpa [queryTreeFrom, compileFrom, hstack, hh] using hrec
        | cons w ws =>
            by_cases he : s(v, w) ∈ st.revealed
            · have hstep := step_eq_bitConfig_of_revealed G (copy false ν) targets st v w ws
                rest hh hstack he
              have hrec := ih (step G (bitConfig false) targets st)
              rw [revealed_step_of_revealed G (bitConfig false) targets st v w ws rest hh
                hstack he] at hrec
              simp only [run, hstack, hh, List.cons_ne_nil, or_false, ↓reduceIte, hstep]
              simpa [queryTreeFrom, compileFrom, hstack, hh, he] using hrec
            · let b := bit ν (s(v, w), false)
              have hbit : s(v, w) ∈ copy false ν ↔ b = true := by
                simp [b, copy, bit_eq_true]
              have hstep := step_eq_bitConfig_of_fresh G (copy false ν) targets st v w ws
                rest b hh hstack he hbit
              have hrec := ih (step G (bitConfig b) targets st)
              rw [revealed_step_of_fresh G (bitConfig b) targets st v w ws rest hh
                hstack he] at hrec
              simp only [run, hstack, hh, List.cons_ne_nil, or_false, ↓reduceIte, hstep,
                queryTreeFrom, compileFrom, he, FiniteTree.evalSet]
              rw [← hrec]
              ext e
              simp [b, queryTreeFrom, or_comm, or_left_comm, or_assoc]

/-- Freshness of the concrete execution implies freshness of every branch of
its compiled tree.  The list `seen` is controlled by the state's revealed set,
so the result also applies to every proper suffix. -/
theorem fresh_compileFrom (G : SimpleGraph V) (targets : Finset V)
    (cls : State V → Sym2 V → Bool) (fuel : ℕ) :
    ∀ (st : State V) (seen : List (Sym2 V)), Fresh st →
      (∀ e ∈ seen, e ∈ st.revealed) →
      FiniteTree.Fresh seen (compileFrom G targets cls fuel st) := by
  induction fuel with
  | zero => intro st seen _ _; exact trivial
  | succ fuel ih =>
      intro st seen hF hseen
      by_cases ht : st.halted ∨ st.stack = []
      · simp [compileFrom, ht, FiniteTree.Fresh]
      · have hh : ¬st.halted := fun h => ht (Or.inl h)
        have hs : st.stack ≠ [] := fun h => ht (Or.inr h)
        obtain ⟨fr, rest, hstack⟩ := List.exists_cons_of_ne_nil hs
        obtain ⟨v, remaining⟩ := fr
        cases remaining with
        | nil =>
            have hstep : st.revealed = (step G (bitConfig false) targets st).revealed :=
              (revealed_step_of_backtrack G (bitConfig false) targets st v rest hh hstack).symm
            simp only [compileFrom, hstack, hh, List.cons_ne_nil, or_false, ↓reduceIte]
            exact ih _ seen (fresh_step G (bitConfig false) targets st hF hh hs)
              (by simpa only [hstep] using hseen)
        | cons w ws =>
            by_cases he : s(v, w) ∈ st.revealed
            · have hstep : st.revealed = (step G (bitConfig false) targets st).revealed :=
                (revealed_step_of_revealed G (bitConfig false) targets st v w ws rest hh
                  hstack he).symm
              simp only [compileFrom, hstack, hh, List.cons_ne_nil, or_false, ↓reduceIte, he]
              exact ih _ seen (fresh_step G (bitConfig false) targets st hF hh hs)
                (by simpa only [hstep] using hseen)
            · simp only [compileFrom, hstack, hh, List.cons_ne_nil, or_false, ↓reduceIte, he,
                FiniteTree.Fresh]
              refine ⟨?_, ?_⟩
              · intro hmem
                exact he (hseen _ hmem)
              · intro b₁ b₂
                apply ih
                · exact fresh_step G (bitConfig b₁) targets st hF hh hs
                · intro e hemem
                  rw [List.mem_cons] at hemem
                  rw [revealed_step_of_fresh G (bitConfig b₁) targets st v w ws rest hh
                    hstack he]
                  rcases hemem with rfl | hemem
                  · exact Finset.mem_insert_self _ _
                  · exact Finset.mem_insert_of_mem (hseen e hemem)

/-- The actual first-target DFS compiles to a well-formed finite four-way
 decision tree. -/
theorem dfsTree_wellFormed (G : SimpleGraph V) (root : V) (targets : Finset V) :
    FiniteTree.WellFormed (dfsTree G root targets) := by
  unfold FiniteTree.WellFormed dfsTree queryTreeFrom
  exact fresh_compileFrom G targets (fun _ _ => true) _ _ []
    (fresh_initial G root targets) (by simp)

/-- The set built by the compiled tree is exactly the concrete DFS's final
revealed set on the first copy. -/
theorem evalSet_dfsTree (G : SimpleGraph V) (root : V) (targets : Finset V)
    (ν : Set (Sym2 V × Bool)) :
    FiniteTree.evalSet (dfsTree G root targets) ν =
      ((dfs G root targets (copy false ν)).revealed : Set (Sym2 V)) := by
  have h := evalSet_queryTreeFrom_union G targets
    (work (initial G root targets) + 1) (initial G root targets) ν
  simpa [dfsTree, dfs, initial] using h

/-- Equivalently, the built set consists of the coordinates in the concrete
DFS query log. -/
theorem evalSet_dfsTree_eq_queryLog (G : SimpleGraph V) (root : V) (targets : Finset V)
    (ν : Set (Sym2 V × Bool)) :
    FiniteTree.evalSet (dfsTree G root targets) ν =
      {e | e ∈ (dfs G root targets (copy false ν)).queries} := by
  rw [evalSet_dfsTree]
  ext e
  exact ((fresh_dfs G (copy false ν) root targets).mem_queries e).symm

/-- **Decision-tree HK instantiated by the actual finite-host DFS.**
Gladkov's Section 6.2 set `S` is literally the set of edges queried by the
first-target DFS on `C1`; no abstract transcript or syntax-equivalence premise
remains. -/
theorem prodBernoulli_dfs_hk (G : SimpleGraph V) (root : V) (targets : Finset V)
    (q : Sym2 V → unitInterval) {A B : Set (Config V)}
    (hA : IsUpperSet A) (hB : IsUpperSet B) :
    prodBernoulli q A * prodBernoulli q B ≤
      prodBernoulli (twoProfile q)
        {ν | copy false ν ∈ A ∧
          amalFirst ((dfs G root targets (copy false ν)).revealed : Set (Sym2 V)) ν ∈ B} := by
  have h := FiniteTree.prodBernoulli_finiteTree_hk (dfsTree G root targets)
    (dfsTree_wellFormed G root targets) q hA hB
  simpa only [FiniteTree.joint, FiniteTree.evalFirst, evalSet_dfsTree] using h

/-- The unique neighbour order on the two-vertex complete host. -/
example : neighbours (⊤ : SimpleGraph (Fin 2)) 0 = [1] := by
  apply Finset.toList_eq_singleton_iff.2
  ext w
  fin_cases w <;> simp [SimpleGraph.mem_neighborFinset]

/-- A non-vacuous evaluation: on the two-vertex complete host with target `1`
and the sole first-copy edge open, the actual tree queries exactly that edge. -/
example (ν : Set (Sym2 (Fin 2) × Bool))
    (h : bit ν (s(0, 1), false) = true) :
    FiniteTree.evalSet (dfsTree (⊤ : SimpleGraph (Fin 2)) 0 {1}) ν = {s(0, 1)} := by
  have hn : neighbours (⊤ : SimpleGraph (Fin 2)) 0 = [1] := by
    apply Finset.toList_eq_singleton_iff.2
    ext w
    fin_cases w <;> simp [SimpleGraph.mem_neighborFinset]
  simp [dfsTree, queryTreeFrom, compileFrom, initial, hn, FiniteTree.evalSet, h,
    PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.step, bitConfig, work, pending]

end

end PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS

set_option linter.hashCommand false

#print axioms PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.evalSet_queryTreeFrom_union
#print axioms PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.fresh_compileFrom
#print axioms PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.dfsTree_wellFormed
#print axioms PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.evalSet_dfsTree
#print axioms PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.evalSet_dfsTree_eq_queryLog
#print axioms PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.prodBernoulli_dfs_hk
