/-
Burton–Keane style counting for infinite-range percolation: the two definitions a
formalisation has to keep apart, and a machine-checked refutation of the naive one.

Swarm `smx6stqzi`, member `m1`, direction `d5` (F).  See `../PROOF.md` §2–§3.

Setup.  `V` is the (finite) vertex window, `F` the open graph restricted to it and
`N` a set of "boundary" vertices.  For `x : V`:

* `naiveCount F N x` = number of connected components of `F - x` meeting `N`, the
  count obtained by transcribing the locally finite Burton–Keane boundary count to
  an infinite-range model: it drops the requirement that the component be
  *adjacent* to `x`.

* the **branch** count `BKCount.branchCount` (defined in `BKCount.lean`, the single
  definition used anywhere in this directory) = number of neighbours `y` of `x` whose
  branch (the component of `F - x` through `y`) meets `N`.  For an *acyclic* `F` a
  component of `F - x` contains at most one neighbour of `x`, so this is exactly the
  number of branches of `x` meeting `N`; it is the quantity bounded by `|N|` in the
  counting lemma of `PROOF.md` §3.

Results here (sorry-free):

* `naiveCount_three`: on an instance with no open edges and three boundary
  vertices the naive count is `3` at *every* vertex outside `N`, while the branch
  count `BKCount.branchCount` is `0` there (no neighbours at all).  The naive count
  cannot be bounded by `|N|`; components that have nothing to do with `x` are being
  counted as branches of `x`.

* `naive_unbounded`: for every `m` there is a window with `|N| = 3` and at least
  `m` vertices whose naive count is `3`, so `#{x : 3 ≤ naiveCount F N x} ≤ |N|` is
  false with no room for repair by a nondegeneracy hypothesis on the window.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic

open SimpleGraph

set_option autoImplicit false

@[expose] public section

namespace BKCount

variable {V : Type*}

/-- The component of `F - x` carrying a vertex `n ≠ x`. -/
noncomputable def compMk (F : SimpleGraph V) (x : V) (n : {n : V // n ≠ x}) :
    (F.induce ({x}ᶜ : Set V)).ConnectedComponent :=
  (F.induce ({x}ᶜ : Set V)).connectedComponentMk ⟨n.1, by simpa using n.2⟩

open Classical in
/-- The components of `F - x` that contain a vertex of `N`, counted: the naive
Burton–Keane boundary count without the adjacency condition. -/
noncomputable def naiveCount (F : SimpleGraph V) (N : Finset V) (x : V) : ℕ :=
  ((Finset.subtype (fun n => n ≠ x) N).image (compMk F x)).card

section Empty

variable [Fintype V]

omit [Fintype V] in
open Classical in
/-- In the empty graph the components of `F - x` meeting `N` are in bijection with
`N \ {x}`. -/
theorem naiveCount_bot (N : Finset V) (x : V) :
    naiveCount (⊥ : SimpleGraph V) N x = (N.filter (fun n => n ≠ x)).card := by
  classical
  have hinj : Set.InjOn (compMk (⊥ : SimpleGraph V) x)
      ↑(Finset.subtype (fun n => n ≠ x) N) := by
    intro a _ b _ hab
    have hr : (⊥ : SimpleGraph {v : V // v ∈ ({x}ᶜ : Set V)}).Reachable
        ⟨a.1, by simpa using a.2⟩ ⟨b.1, by simpa using b.2⟩ :=
      SimpleGraph.ConnectedComponent.exact hab
    have heq := SimpleGraph.reachable_bot.mp hr
    exact Subtype.ext (congrArg Subtype.val heq)
  unfold naiveCount
  exact (Finset.card_image_of_injOn hinj).trans (Finset.card_subtype _ N)

omit [Fintype V] in
/-- **The naive transcription fails at a single vertex.**  Three boundary vertices
and no open edges: the naive count is `3` at every vertex outside `N`. -/
theorem naiveCount_three {N : Finset V} {x : V} (hN : N.card = 3) (hx : x ∉ N) :
    naiveCount (⊥ : SimpleGraph V) N x = 3 := by
  classical
  rw [naiveCount_bot, Finset.filter_true_of_mem (fun n hn => ?_), hN]
  rintro rfl
  exact hx hn

end Empty

section Unbounded

/-- **The naive count is unbounded in the window.**  For every `m` there is a finite
window, a boundary set `N` with `|N| = 3`, and `m` vertices `x` with
`3 ≤ naiveCount`.  Hence `#{x : 3 ≤ naiveCount F N x} ≤ |N|` is false, and no
nondegeneracy hypothesis on the window rescues it: only the adjacency condition
built into `branchCount` does. -/
theorem naive_unbounded (m : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (F : SimpleGraph V) (N : Finset V),
      N.card = 3 ∧ ∃ X : Finset V, X.card = m ∧ ∀ x ∈ X, 3 ≤ naiveCount F N x := by
  classical
  refine ⟨Sum (Fin m) (Fin 3), inferInstance, inferInstance, ⊥,
    {Sum.inr 0, Sum.inr 1, Sum.inr 2}, ?_,
    Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    all_goals simp
  · rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
  · intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hx
    have hN : (Sum.inl i) ∉ ({Sum.inr (0 : Fin 3), Sum.inr 1, Sum.inr 2} :
        Finset (Sum (Fin m) (Fin 3))) := by simp
    have hc : ({Sum.inr (0 : Fin 3), Sum.inr 1, Sum.inr 2} :
        Finset (Sum (Fin m) (Fin 3))).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      all_goals simp
    have h3 := naiveCount_three (V := Sum (Fin m) (Fin 3)) (x := Sum.inl i) hc hN
    exact le_of_eq h3.symm

end Unbounded

end BKCount
