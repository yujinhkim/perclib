/-
Accepted and independently rebuilt from Ultramath `smx46t47y`, member `m3`.
Production review base `36813bdb36aeaf88c9f2b15d6e8e105d0373cdb2`;
reviewed scratch source `.ultramath/smx46t47y/m3/Basic.lean`.

Copyright (c) 2026 PercLib contributors. Released under Apache 2.0.

Branch-faithful complement continuation of a finite four-way decision tree,
and its instantiation by the concrete finite-host DFS of Gladkov Section 6.2.

Primary source: Nikita Gladkov, Percolation Inequalities and Decision Trees,
arXiv:2408.08457v2, Definition 5.1 and Section 6.2 (the tree T' continuing T).
-/
module

public import PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.Tree.Basic

/-!
# Complement continuation

At every old `stop`, `continueFrom` queries precisely the listed coordinates not
on the current old branch.  New queries have class `false` (the complement of
`S`).  Thus the old nodes and their classes are literally preserved, and no
coordinate is repeated on a branch.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open PercLib.Probability
open PercLib.Percolation.Bond
open scoped ENNReal

namespace PercLib.GladkovAmalgam.FiniteTree

attribute [local instance] Classical.propDecidable

noncomputable section

variable {ι : Type*}

/-- The set of all coordinates queried by a run, irrespective of their class. -/
noncomputable def evalRevealed (t : FiniteTree ι) (ν : Set (ι × Bool)) : Set ι :=
  match t with
  | stop => ∅
  | node e _ k =>
      insert e (evalRevealed (k (bit ν (e, false)) (bit ν (e, true))) ν)

/-- A chain querying every listed coordinate not already in `seen`, all with
complement class.  Already seen coordinates are skipped, which also eliminates
repetitions in the supplied list. -/
def complementChain (seen : List ι) : List ι → FiniteTree ι
  | [] => stop
  | e :: es =>
      if e ∈ seen then complementChain seen es else
        node e false (fun _ _ => complementChain (e :: seen) es)

/-- Replace every old `stop` by a complement chain of the coordinates not seen
on that particular branch.  Every old node, class, and four-way child is kept. -/
def continueFrom (seen edges : List ι) : FiniteTree ι → FiniteTree ι
  | stop => complementChain seen edges
  | node e c k =>
      node e c (fun b₁ b₂ => continueFrom (e :: seen) edges (k b₁ b₂))

/-- The branch-faithful continuation querying `edges` after every old leaf. -/
def continuation (edges : List ι) (t : FiniteTree ι) : FiniteTree ι :=
  continueFrom [] edges t

/-- Every new query is in the complement class. -/
theorem allCompl_complementChain (seen edges : List ι) :
    AllCompl (complementChain seen edges) := by
  induction edges generalizing seen with
  | nil => exact trivial
  | cons e es ih =>
      by_cases h : e ∈ seen
      · simpa [complementChain, h] using ih seen
      · simp only [complementChain, h, ↓reduceIte]
        exact ⟨rfl, fun _ _ => ih _⟩

/-- Complement queries do not change the set `S`. -/
theorem evalSet_complementChain (seen edges : List ι) (ν : Set (ι × Bool)) :
    evalSet (complementChain seen edges) ν = ∅ :=
  allCompl_evalSet (allCompl_complementChain seen edges) ν

/-- A complement chain is fresh relative to its initial old-branch coordinates.
No nodup hypothesis is needed: a repeated list entry is skipped after its first
query. -/
theorem fresh_complementChain (seen edges : List ι) :
    Fresh seen (complementChain seen edges) := by
  induction edges generalizing seen with
  | nil => exact trivial
  | cons e es ih =>
      by_cases h : e ∈ seen
      · simpa [complementChain, h] using ih seen
      · simp only [complementChain, h, ↓reduceIte]
        exact ⟨h, fun _ _ => ih _⟩

/-- The exact set queried by a complement chain. -/
theorem evalRevealed_complementChain (seen edges : List ι) (ν : Set (ι × Bool)) :
    evalRevealed (complementChain seen edges) ν =
      {e | e ∈ edges ∧ e ∉ seen} := by
  induction edges generalizing seen with
  | nil => ext e; simp [complementChain, evalRevealed]
  | cons e es ih =>
      by_cases h : e ∈ seen
      · simp only [complementChain, h, ↓reduceIte, ih]
        ext x
        simp only [Set.mem_ofPred_eq, List.mem_cons]
        aesop
      · simp only [complementChain, h, ↓reduceIte, evalRevealed, ih]
        ext x
        simp only [Set.mem_insert_iff, Set.mem_ofPred_eq, List.mem_cons]
        by_cases hxe : x = e <;> simp_all

/-- Continuation preserves freshness of every old branch. -/
theorem fresh_continueFrom (seen edges : List ι) {t : FiniteTree ι}
    (ht : Fresh seen t) : Fresh seen (continueFrom seen edges t) := by
  induction t generalizing seen with
  | stop => exact fresh_complementChain seen edges
  | node e c k ih =>
      exact ⟨ht.1, fun b₁ b₂ => ih b₁ b₂ (e :: seen) (ht.2 b₁ b₂)⟩

/-- The old tree and its complement continuation build exactly the same set `S`.
In particular, the source inclusion `S₁ ⊆ S₂` holds, and every new edge is out
of `S`, rather than merely being omitted from its statement. -/
theorem evalSet_continueFrom (seen edges : List ι) (t : FiniteTree ι)
    (ν : Set (ι × Bool)) :
    evalSet (continueFrom seen edges t) ν = evalSet t ν := by
  induction t generalizing seen with
  | stop => exact evalSet_complementChain seen edges ν
  | node e c k ih =>
      simp only [continueFrom, evalSet, ih]

/-- The first amalgamation is unchanged by complement continuation. -/
theorem evalFirst_continueFrom (seen edges : List ι) (t : FiniteTree ι)
    (ν : Set (ι × Bool)) :
    evalFirst (continueFrom seen edges t) ν = evalFirst t ν := by
  simp only [evalFirst, evalSet_continueFrom]

/-- After continuation, the run reveals the old queries together with every
listed coordinate not already seen on the old branch. -/
theorem evalRevealed_continueFrom (seen edges : List ι) (t : FiniteTree ι)
    (ν : Set (ι × Bool)) :
    evalRevealed (continueFrom seen edges t) ν =
      evalRevealed t ν ∪ {e | e ∈ edges ∧ e ∉ seen} := by
  induction t generalizing seen with
  | stop => simp [continueFrom, evalRevealed, evalRevealed_complementChain]
  | node e c k ih =>
      simp only [continueFrom, evalRevealed, ih]
      ext x
      simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_ofPred_eq,
        List.mem_cons]
      tauto

/-- Well-formedness of the root continuation. -/
theorem wellFormed_continuation (edges : List ι) {t : FiniteTree ι}
    (ht : WellFormed t) : WellFormed (continuation edges t) :=
  fresh_continueFrom [] edges ht

@[simp] theorem evalSet_continuation (edges : List ι) (t : FiniteTree ι)
    (ν : Set (ι × Bool)) :
    evalSet (continuation edges t) ν = evalSet t ν :=
  evalSet_continueFrom [] edges t ν

@[simp] theorem evalFirst_continuation (edges : List ι) (t : FiniteTree ι)
    (ν : Set (ι × Bool)) :
    evalFirst (continuation edges t) ν = evalFirst t ν :=
  evalFirst_continueFrom [] edges t ν

@[simp] theorem evalRevealed_continuation (edges : List ι) (t : FiniteTree ι)
    (ν : Set (ι × Bool)) :
    evalRevealed (continuation edges t) ν =
      evalRevealed t ν ∪ {e | e ∈ edges} := by
  rw [continuation, evalRevealed_continueFrom]
  simp

/-- Full finite-coordinate continuation reveals every coordinate on every run. -/
theorem evalRevealed_continuation_univ [Fintype ι]
    (t : FiniteTree ι) (ν : Set (ι × Bool)) :
    evalRevealed (continuation Finset.univ.toList t) ν = Set.univ := by
  rw [evalRevealed_continuation]
  ext e
  simp

/-- A finite tree decides `A` on `D` when any two configurations in `D` following
the same complete answer path have the same first-copy `A` status. -/
def DecidesOn (t : FiniteTree ι) (D : Set (Set (ι × Bool)))
    (A : Set (Set ι)) : Prop :=
  ∀ p ν ν', subtree t p = stop → ν ∈ D → ν' ∈ D →
    Follows t p ν → Follows t p ν' →
      (copy false ν ∈ A ↔ copy false ν' ∈ A)

/-- A finite tree decides `A` when it does so for every pair of configurations. -/
abbrev Decides (t : FiniteTree ι) (A : Set (Set ι)) : Prop :=
  DecidesOn t Set.univ A

/-- Configurations following one complete path agree in the first copy at every
coordinate queried on that path. -/
theorem copy_false_mem_iff_of_follows {t : FiniteTree ι} {p : List (Bool × Bool)}
    {ν ν' : Set (ι × Bool)} (hs : subtree t p = stop)
    (hν : Follows t p ν) (hν' : Follows t p ν') {e : ι}
    (he : e ∈ evalRevealed t ν) :
    (e ∈ copy false ν ↔ e ∈ copy false ν') := by
  induction p generalizing t with
  | nil =>
      simp only [subtree] at hs
      subst t
      simp [evalRevealed] at he
  | cons b p ih =>
      obtain ⟨b₁, b₂⟩ := b
      cases t with
      | stop => exact hν.elim
      | node f c k =>
          simp only [Follows] at hν hν'
          simp only [subtree] at hs
          simp only [evalRevealed, hν.1, hν.2.1, Set.mem_insert_iff] at he
          rcases he with hef | he
          · subst e
            change (f, false) ∈ ν ↔ (f, false) ∈ ν'
            rw [← bit_eq_true, ← bit_eq_true, hν.1, hν'.1]
          · exact ih hs hν.2.2 hν'.2.2 he

/-- Revealing every coordinate gives genuine leafwise decision, not merely an
algorithm returning a Boolean on one selected run. -/
theorem decides_of_evalRevealed_eq_univ {t : FiniteTree ι}
    (h : ∀ ν, evalRevealed t ν = Set.univ) (A : Set (Set ι)) : Decides t A := by
  intro p ν ν' hs _ _ hν hν'
  have heq : copy false ν = copy false ν' := by
    ext e
    exact copy_false_mem_iff_of_follows hs hν hν' (by rw [h ν]; trivial)
  rw [heq]

end

end PercLib.GladkovAmalgam.FiniteTree


namespace PercLib.GladkovAmalgam.FiniteTree

attribute [local instance] Classical.propDecidable

noncomputable section

variable {ι : Type*}

/-- Every edge in the built set `S` was queried. -/
theorem evalSet_subset_evalRevealed (t : FiniteTree ι) (ν : Set (ι × Bool)) :
    evalSet t ν ⊆ evalRevealed t ν := by
  induction t with
  | stop => simp [evalSet, evalRevealed]
  | node e c k ih =>
      intro x hx
      simp only [evalSet] at hx
      simp only [evalRevealed]
      by_cases hc : c = true
      · simp only [hc, ↓reduceIte, Set.mem_insert_iff] at hx ⊢
        rcases hx with rfl | hx
        · exact Or.inl rfl
        · exact Or.inr (ih _ _ hx)
      · simp only [hc] at hx
        exact Set.mem_insert_of_mem _ (ih _ _ hx)

/-- A coordinate not queried by the old run is not put in `S` by the
complement continuation. -/
theorem not_mem_evalSet_continuation_of_not_mem_old_revealed
    (edges : List ι) (t : FiniteTree ι) (ν : Set (ι × Bool)) {e : ι}
    (he : e ∉ evalRevealed t ν) : e ∉ evalSet (continuation edges t) ν := by
  rw [evalSet_continuation]
  exact fun h => he (evalSet_subset_evalRevealed t ν h)

/-- Coverage of `E` on every run gives leafwise decision for configurations
whose first copy is supported on `E`. -/
theorem decidesOn_of_supported_of_covered {t : FiniteTree ι}
    {D : Set (Set (ι × Bool))} {E : Set ι}
    (hD : ∀ ν ∈ D, copy false ν ⊆ E)
    (hcover : ∀ ν, E ⊆ evalRevealed t ν) (A : Set (Set ι)) : DecidesOn t D A := by
  intro p ν ν' hs hνD hν'D hν hν'
  have heq : copy false ν = copy false ν' := by
    ext e
    by_cases heE : e ∈ E
    · exact copy_false_mem_iff_of_follows hs hν hν' (hcover ν heE)
    · have heν : e ∉ copy false ν := fun h => heE (hD ν hνD h)
      have heν' : e ∉ copy false ν' := fun h => heE (hD ν' hν'D h)
      simp [heν, heν']
  rw [heq]

end

end PercLib.GladkovAmalgam.FiniteTree

namespace PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS

attribute [local instance] Classical.propDecidable

open PercLib.GladkovAmalgam

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Gladkov's `T'` for the actual DFS `T`: continue every old leaf through the
host edges not queried on that branch, with every new edge in complement `S`. -/
def dfsContinuation (G : SimpleGraph V) (root : V) (targets : Finset V) :
    GladkovAmalgam.FiniteTree (Sym2 V) :=
  GladkovAmalgam.FiniteTree.continuation G.edgeFinset.toList (dfsTree G root targets)

/-- The stronger native-coordinate continuation.  It also queries non-host and
diagonal coordinates, which is useful when a statement is quantified over all
native bond configurations rather than host-supported ones. -/
def nativeDfsContinuation (G : SimpleGraph V) (root : V) (targets : Finset V) :
    GladkovAmalgam.FiniteTree (Sym2 V) :=
  GladkovAmalgam.FiniteTree.continuation Finset.univ.toList (dfsTree G root targets)

/-- The actual host continuation has no repeated query on any branch. -/
theorem dfsContinuation_wellFormed (G : SimpleGraph V) (root : V) (targets : Finset V) :
    GladkovAmalgam.FiniteTree.WellFormed (dfsContinuation G root targets) :=
  GladkovAmalgam.FiniteTree.wellFormed_continuation _ (dfsTree_wellFormed G root targets)

/-- The native continuation likewise has no repeated query. -/
theorem nativeDfsContinuation_wellFormed (G : SimpleGraph V) (root : V)
    (targets : Finset V) :
    GladkovAmalgam.FiniteTree.WellFormed (nativeDfsContinuation G root targets) :=
  GladkovAmalgam.FiniteTree.wellFormed_continuation _ (dfsTree_wellFormed G root targets)

/-- The continuation preserves the literal old DFS set `S`, which is exactly the
final revealment set of the concrete execution on the first copy. -/
theorem evalSet_dfsContinuation (G : SimpleGraph V) (root : V) (targets : Finset V)
    (ν : Set (Sym2 V × Bool)) :
    GladkovAmalgam.FiniteTree.evalSet (dfsContinuation G root targets) ν =
      ((dfs G root targets (copy false ν)).revealed : Set (Sym2 V)) := by
  rw [dfsContinuation, GladkovAmalgam.FiniteTree.evalSet_continuation,
    evalSet_dfsTree]

/-- The native continuation has the same old DFS `S`. -/
theorem evalSet_nativeDfsContinuation (G : SimpleGraph V) (root : V)
    (targets : Finset V) (ν : Set (Sym2 V × Bool)) :
    GladkovAmalgam.FiniteTree.evalSet (nativeDfsContinuation G root targets) ν =
      ((dfs G root targets (copy false ν)).revealed : Set (Sym2 V)) := by
  rw [nativeDfsContinuation, GladkovAmalgam.FiniteTree.evalSet_continuation,
    evalSet_dfsTree]

/-- Compatibility of the actual continued tree's first amalgamation with the
old tree, and hence with the concrete DFS revealment set. -/
theorem evalFirst_dfsContinuation (G : SimpleGraph V) (root : V) (targets : Finset V)
    (ν : Set (Sym2 V × Bool)) :
    GladkovAmalgam.FiniteTree.evalFirst (dfsContinuation G root targets) ν =
      amalFirst ((dfs G root targets (copy false ν)).revealed : Set (Sym2 V)) ν := by
  rw [dfsContinuation, GladkovAmalgam.FiniteTree.evalFirst_continuation]
  simp [GladkovAmalgam.FiniteTree.evalFirst, evalSet_dfsTree]

/-- Native-coordinate continuation also preserves the first amalgamation. -/
theorem evalFirst_nativeDfsContinuation (G : SimpleGraph V) (root : V)
    (targets : Finset V) (ν : Set (Sym2 V × Bool)) :
    GladkovAmalgam.FiniteTree.evalFirst (nativeDfsContinuation G root targets) ν =
      amalFirst ((dfs G root targets (copy false ν)).revealed : Set (Sym2 V)) ν := by
  rw [nativeDfsContinuation, GladkovAmalgam.FiniteTree.evalFirst_continuation]
  simp [GladkovAmalgam.FiniteTree.evalFirst, evalSet_dfsTree]

/-- Every remaining host edge is queried after the old DFS leaf. -/
theorem evalRevealed_dfsContinuation (G : SimpleGraph V) (root : V)
    (targets : Finset V) (ν : Set (Sym2 V × Bool)) :
    GladkovAmalgam.FiniteTree.evalRevealed (dfsContinuation G root targets) ν =
      GladkovAmalgam.FiniteTree.evalRevealed (dfsTree G root targets) ν ∪ G.edgeSet := by
  rw [dfsContinuation, GladkovAmalgam.FiniteTree.evalRevealed_continuation]
  ext e
  simp

/-- The native continuation reveals every coordinate on every run. -/
theorem evalRevealed_nativeDfsContinuation (G : SimpleGraph V) (root : V)
    (targets : Finset V) (ν : Set (Sym2 V × Bool)) :
    GladkovAmalgam.FiniteTree.evalRevealed (nativeDfsContinuation G root targets) ν =
      Set.univ :=
  GladkovAmalgam.FiniteTree.evalRevealed_continuation_univ _ _

/-- Any edge not queried by the old DFS remains outside the continued tree's
`S`; this includes every genuinely new host edge revealed by `T'`. -/
theorem not_mem_evalSet_dfsContinuation_of_not_mem_old_revealed
    (G : SimpleGraph V) (root : V) (targets : Finset V)
    (ν : Set (Sym2 V × Bool)) {e : Sym2 V}
    (he : e ∉ GladkovAmalgam.FiniteTree.evalRevealed (dfsTree G root targets) ν) :
    e ∉ GladkovAmalgam.FiniteTree.evalSet (dfsContinuation G root targets) ν :=
  GladkovAmalgam.FiniteTree.not_mem_evalSet_continuation_of_not_mem_old_revealed
    _ _ _ he

/-- Leafwise decision of the literal three-point event for the native
continuation of the actual finite-host DFS. -/
theorem nativeDfsContinuation_decides_abc (G : SimpleGraph V) (root b c : V) :
    GladkovAmalgam.FiniteTree.Decides (nativeDfsContinuation G root {b, c})
      (conn root b ∩ conn root c) :=
  GladkovAmalgam.FiniteTree.decides_of_evalRevealed_eq_univ
    (evalRevealed_nativeDfsContinuation G root {b, c}) _

/-- Source-faithful host version: along every complete continued leaf, `abc`
is decided whenever the two compared first-copy configurations are supported on
the actual finite host.  The support premise is explicit on the native bond
interface and is automatic almost surely for a host-supported product law. -/
theorem dfsContinuation_decidesOn_abc (G : SimpleGraph V) (root b c : V) :
    GladkovAmalgam.FiniteTree.DecidesOn (dfsContinuation G root {b, c})
      {ν | copy false ν ⊆ G.edgeSet} (conn root b ∩ conn root c) := by
  apply GladkovAmalgam.FiniteTree.decidesOn_of_supported_of_covered
    (D := {ν | copy false ν ⊆ G.edgeSet}) (E := G.edgeSet)
  · intro ν hν
    exact hν
  · intro ν e he
    rw [evalRevealed_dfsContinuation]
    exact Set.mem_union_right _ he

/-- The host-supported decidability domain is non-vacuous, with a genuinely open
nonloop coordinate on the complete three-vertex host. -/
example :
    copy false {(s(0, 1), false)} ⊆ (⊤ : SimpleGraph (Fin 3)).edgeSet := by
  intro e he
  have heq : e = s(0, 1) := by simpa [copy] using he
  subst e
  simp

end

end PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS


namespace PercLib.GladkovAmalgam.FiniteTree

attribute [local instance] Classical.propDecidable

noncomputable section

variable {ι : Type*}

/-- Coordinates queried before the end of an explicit old answer path, with the
most recently queried coordinate first. -/
def seenAlong (seen : List ι) (t : FiniteTree ι) : List (Bool × Bool) → List ι
  | [] => seen
  | (b₁, b₂) :: p =>
      match t with
      | stop => seen
      | node e _ k => seenAlong (e :: seen) (k b₁ b₂) p

/-- Freshness can be transported to a smaller initial seen list. -/
theorem fresh_of_fresh_of_subset {seen seen' : List ι} {t : FiniteTree ι}
    (hf : Fresh seen t) (hsub : seen' ⊆ seen) : Fresh seen' t := by
  induction t generalizing seen seen' with
  | stop => exact trivial
  | node e c k ih =>
      refine ⟨fun he => hf.1 (hsub he), fun b₁ b₂ => ?_⟩
      apply ih b₁ b₂ (hf.2 b₁ b₂)
      intro x hx
      simp only [List.mem_cons] at hx ⊢
      rcases hx with rfl | hx
      · exact Or.inl rfl
      · exact Or.inr (hsub hx)

/-- The subtree of an old tree after a run's old answer path is fresh relative
to precisely the coordinates queried on that prefix. -/
theorem fresh_subtree_of_follows {seen : List ι} {t : FiniteTree ι}
    {p : List (Bool × Bool)} {ν : Set (ι × Bool)}
    (hf : Fresh seen t) (hfol : Follows t p ν) :
    Fresh (seenAlong seen t p) (subtree t p) := by
  induction p generalizing seen t with
  | nil => simpa [seenAlong, subtree] using hf
  | cons b p ih =>
      obtain ⟨b₁, b₂⟩ := b
      cases t with
      | stop => exact hfol.elim
      | node e c k =>
          exact ih (hf.2 b₁ b₂) hfol.2.2

/-- A subtree reached along an actual run of a well-formed old tree is itself
well-formed (independently of the conditioned prefix). -/
theorem wellFormed_subtree_of_follows {t : FiniteTree ι} {p : List (Bool × Bool)}
    {ν : Set (ι × Bool)} (hf : WellFormed t) (hfol : Follows t p ν) :
    WellFormed (subtree t p) := by
  exact fresh_of_fresh_of_subset (fresh_subtree_of_follows hf hfol) (by simp)

/-- The same old answer path is followed after continuation: old nodes and all
four of their answer transitions are unchanged. -/
theorem follows_continueFrom_of_follows {seen edges : List ι} {t : FiniteTree ι}
    {p : List (Bool × Bool)} {ν : Set (ι × Bool)} (hfol : Follows t p ν) :
    Follows (continueFrom seen edges t) p ν := by
  induction p generalizing seen t with
  | nil => simp [Follows]
  | cons b p ih =>
      obtain ⟨b₁, b₂⟩ := b
      cases t with
      | stop => exact hfol.elim
      | node e c k =>
          exact ⟨hfol.1, hfol.2.1, ih hfol.2.2⟩

/-- Continuing an old tree and then taking an actually followed old subtree is
the same as first taking that old subtree and continuing it with the prefix's
queries recorded as seen. -/
theorem subtree_continueFrom_of_follows {seen edges : List ι} {t : FiniteTree ι}
    {p : List (Bool × Bool)} {ν : Set (ι × Bool)} (hfol : Follows t p ν) :
    subtree (continueFrom seen edges t) p =
      continueFrom (seenAlong seen t p) edges (subtree t p) := by
  induction p generalizing seen t with
  | nil => simp [seenAlong, subtree]
  | cons b p ih =>
      obtain ⟨b₁, b₂⟩ := b
      cases t with
      | stop => exact hfol.elim
      | node e c k =>
          exact ih hfol.2.2

/-- At an old leaf, every induced continuation query is in the complement class.
This is the local form of Gladkov's construction before conditioning on the
old prefix. -/
theorem subtree_continuation_old_leaf {edges : List ι} {t : FiniteTree ι}
    {p : List (Bool × Bool)} {ν : Set (ι × Bool)}
    (hfol : Follows t p ν) (hs : subtree t p = stop) :
    subtree (continuation edges t) p =
      complementChain (seenAlong [] t p) edges := by
  rw [continuation, subtree_continueFrom_of_follows hfol, hs]
  rfl

/-- The induced old-leaf subtree is fresh relative to its old prefix and hence
well-formed as the standalone tree to which Theorem 5.2 applies HK. -/
theorem wellFormed_subtree_continuation_old_leaf {edges : List ι} {t : FiniteTree ι}
    {p : List (Bool × Bool)} {ν : Set (ι × Bool)}
    (hfol : Follows t p ν) (hs : subtree t p = stop) :
    WellFormed (subtree (continuation edges t) p) := by
  rw [subtree_continuation_old_leaf hfol hs]
  exact fresh_of_fresh_of_subset (fresh_complementChain _ _) (by simp)

/-- After conditioning on an old leaf prefix, all remaining local queries are
complement-class, so the induced local amalgamation reads the second copy.
Together with preservation of the old global `S`, this is the exact induced
old-tree behaviour used in the proof of Theorem 5.2. -/
theorem evalFirst_subtree_continuation_old_leaf {edges : List ι} {t : FiniteTree ι}
    {p : List (Bool × Bool)} {ν ν' : Set (ι × Bool)}
    (hfol : Follows t p ν) (hs : subtree t p = stop) :
    evalFirst (subtree (continuation edges t) p) ν' = copy true ν' := by
  rw [subtree_continuation_old_leaf hfol hs]
  exact allCompl_evalFirst (allCompl_complementChain _ _) _

end

end PercLib.GladkovAmalgam.FiniteTree


namespace PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS

attribute [local instance] Classical.propDecidable

open PercLib.GladkovAmalgam

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Exact induced old-leaf behaviour of the actual DFS continuation.  The
standalone local tree is complement-only and well formed, and its local first
amalgamation is the second copy. -/
theorem dfsContinuation_induced_old_leaf (G : SimpleGraph V) (root : V)
    (targets : Finset V) {p : List (Bool × Bool)} {ν ν' : Set (Sym2 V × Bool)}
    (hfol : GladkovAmalgam.FiniteTree.Follows (dfsTree G root targets) p ν)
    (hs : GladkovAmalgam.FiniteTree.subtree (dfsTree G root targets) p =
      GladkovAmalgam.FiniteTree.stop) :
    GladkovAmalgam.FiniteTree.AllCompl
        (GladkovAmalgam.FiniteTree.subtree (dfsContinuation G root targets) p) ∧
      GladkovAmalgam.FiniteTree.WellFormed
        (GladkovAmalgam.FiniteTree.subtree (dfsContinuation G root targets) p) ∧
      GladkovAmalgam.FiniteTree.evalFirst
        (GladkovAmalgam.FiniteTree.subtree (dfsContinuation G root targets) p) ν' =
        copy true ν' := by
  refine ⟨?_, ?_, ?_⟩
  · rw [dfsContinuation, GladkovAmalgam.FiniteTree.subtree_continuation_old_leaf hfol hs]
    exact GladkovAmalgam.FiniteTree.allCompl_complementChain _ _
  · exact GladkovAmalgam.FiniteTree.wellFormed_subtree_continuation_old_leaf hfol hs
  · exact GladkovAmalgam.FiniteTree.evalFirst_subtree_continuation_old_leaf hfol hs

end

end PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS

namespace PercLib.GladkovAmalgam.FiniteTree

attribute [local instance] Classical.propDecidable

noncomputable section

/-- A genuine continuation step: the new coordinate `true` is revealed, while
`S` remains exactly the old singleton `{false}`. -/
example (ν : Set (Bool × Bool)) :
    evalSet (continuation [true] (leaf false true)) ν = {false} ∧
      evalRevealed (continuation [true] (leaf false true)) ν = {false, true} := by
  constructor <;> ext e <;> cases e <;>
    simp [continuation, continueFrom, complementChain, evalSet, evalRevealed]

end

end PercLib.GladkovAmalgam.FiniteTree

set_option linter.hashCommand false

#print axioms PercLib.GladkovAmalgam.FiniteTree.fresh_continueFrom
#print axioms PercLib.GladkovAmalgam.FiniteTree.evalSet_continueFrom
#print axioms PercLib.GladkovAmalgam.FiniteTree.evalFirst_continueFrom
#print axioms PercLib.GladkovAmalgam.FiniteTree.evalRevealed_continueFrom
#print axioms PercLib.GladkovAmalgam.FiniteTree.decides_of_evalRevealed_eq_univ
#print axioms PercLib.GladkovAmalgam.FiniteTree.decidesOn_of_supported_of_covered
#print axioms PercLib.GladkovAmalgam.FiniteTree.subtree_continuation_old_leaf
#print axioms PercLib.GladkovAmalgam.FiniteTree.wellFormed_subtree_continuation_old_leaf
#print axioms PercLib.GladkovAmalgam.FiniteTree.evalFirst_subtree_continuation_old_leaf
#print axioms PercLib.GladkovAmalgam.FiniteTree.follows_continueFrom_of_follows
#print axioms PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.dfsContinuation_wellFormed
#print axioms PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.nativeDfsContinuation_wellFormed
#print axioms PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.evalSet_dfsContinuation
#print axioms PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.evalSet_nativeDfsContinuation
#print axioms PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.evalFirst_dfsContinuation
#print axioms PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.evalFirst_nativeDfsContinuation
#print axioms PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.evalRevealed_dfsContinuation
#print axioms PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.evalRevealed_nativeDfsContinuation
namespace PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS
#print axioms not_mem_evalSet_dfsContinuation_of_not_mem_old_revealed
end PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS

#print axioms PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.nativeDfsContinuation_decides_abc
#print axioms PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.dfsContinuation_decidesOn_abc
#print axioms PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.dfsContinuation_induced_old_leaf
