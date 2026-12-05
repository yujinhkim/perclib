module

public import Mathlib

/-!
# Diagrammatic moment infrastructure for Lemma I.5.34

Formalization support for T. Hutchcroft, *Critical long-range percolation I: High
effective dimension*, arXiv:2508.18807v1, Lemma I.5.34 (supplied PDF p. 93) and the
diagrammatic moment formula (I.1.11) (supplied PDF p. 13).

The source writes the canonical excursion measure `N` of the integrated superprocess
through the moment formula (I.1.11): for compactly supported continuous
`φ_1, …, φ_n`,

`N[∏ᵢ μ[φᵢ]] = 2^{2n-2} ∑_{T ∈ Tₙ} ∫ … ∫ ∏_{i<j, i∼j} G(xᵢ - xⱼ) ∏ᵢ φᵢ(xᵢ) dx`,

where `Tₙ` is a set of isomorphism class representatives of rooted trees with leaves
labelled `0, …, n-1` and unlabelled internal vertices of degree `3` (the root is the
leaf `0`, so there are `n-1` internal vertices and `2n-2` edges).  The paper says
explicitly (p. 13) that for its purposes "(I.1.11) can essentially be taken as the
definition of `N`".

This file introduces the purely combinatorial and measure-theoretic objects needed
to bound such diagrams:

* `RTree` — rooted ordered binary trees; an `RTree` with `m` leaves models the
  subtree hanging below the vertex adjacent to the root leaf, so a diagram with `n`
  leaves corresponds to a shape with `n - 1` leaves.  Plane orderings overcount the
  source's unrooted tree class, which is harmless for an upper bound and is accounted
  for in the constant of `diagramMoment`.
* `RTree.encode` — a prefix code for tree shapes, giving the finiteness and the
  explicit cardinality bound `4 ^ p` for shapes with `p` leaves.
* `rieszKernel`, `decayWeight` — the Riesz-type domination kernel `‖x-y‖^{-(n-β)}`
  and the polynomial decay weights used in the diagram estimates.
* `diagramWeight`, `diagramIntegral`, `diagramMoment` — the Feynman weight of a
  rooted subtree, the integral of a diagram and the moment functional.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal BigOperators

namespace PercLib.CriticalLRP.Orchestration.I534

/-! ## Tree shapes -/

/-- Rooted ordered binary trees with leaves labelled in `α`. -/
inductive RTree (α : Type*) where
  | leaf (a : α) : RTree α
  | node (l r : RTree α) : RTree α

namespace RTree

variable {α : Type*}

/-- The number of leaves of a rooted binary tree. -/
@[simp] def leafCount : RTree α → ℕ
  | leaf _ => 1
  | node l r => leafCount l + leafCount r

/-- The number of internal (binary) nodes of a rooted binary tree. -/
@[simp] def nodeCount : RTree α → ℕ
  | leaf _ => 0
  | node l r => nodeCount l + nodeCount r + 1

theorem leafCount_pos (T : RTree α) : 0 < leafCount T := by
  induction T with
  | leaf a => simp
  | node l r ihl ihr => simp only [leafCount]; omega

theorem nodeCount_add_one (T : RTree α) : nodeCount T + 1 = leafCount T := by
  induction T with
  | leaf a => simp
  | node l r ihl ihr => simp only [nodeCount, leafCount]; omega

/-! ## A prefix code for tree shapes -/

/-- Polish-notation code of a tree shape: `true` codes a leaf and `false` followed by
the codes of the two children codes a node.  Internal labels are irrelevant, so this
is used on `RTree Unit`. -/
def encode : RTree Unit → List Bool
  | leaf _ => [true]
  | node l r => false :: (encode l ++ encode r)

theorem encode_length (T : RTree Unit) : (encode T).length = 2 * leafCount T - 1 := by
  induction T with
  | leaf a => simp [encode]
  | node l r ihl ihr =>
      have hl := leafCount_pos l
      have hr := leafCount_pos r
      simp only [encode, List.length_cons, List.length_append, leafCount, ihl, ihr]
      omega

/-- The prefix code is uniquely decodable: a common prefix of two codes forces the
trees to be equal. -/
theorem encode_inj_append (T T' : RTree Unit) (u u' : List Bool)
    (h : encode T ++ u = encode T' ++ u') : T = T' ∧ u = u' := by
  induction T generalizing T' u u' with
  | leaf a =>
      cases T' with
      | leaf a' => simpa [encode] using h
      | node l r => simp [encode] at h
  | node l r ihl ihr =>
      cases T' with
      | leaf a' => simp [encode] at h
      | node l' r' =>
          simp only [encode, List.cons_append, List.cons.injEq, List.append_assoc] at h
          obtain ⟨-, h3⟩ := h
          obtain ⟨rfl, h4⟩ := ihl l' (encode r ++ u) (encode r' ++ u') h3
          obtain ⟨rfl, rfl⟩ :=
            ihr r' u u' (by simpa only [List.append_assoc] using h4)
          exact ⟨rfl, rfl⟩

theorem encode_injective : Function.Injective (encode : RTree Unit → List Bool) := by
  intro T T' h
  exact (encode_inj_append T T' [] [] (by simpa using h)).1

/-- The shape of a tree with `p` leaves, read off its code as a function on
`Fin (2 * p - 1)`. -/
def shapeFun {p : ℕ} (T : {T : RTree Unit // leafCount T = p}) (i : Fin (2 * p - 1)) : Bool :=
  (encode T.1).get ⟨i.1, by rw [encode_length, T.2]; exact i.2⟩

theorem shapeFun_injective (p : ℕ) : Function.Injective (shapeFun (p := p)) := by
  intro T T' h
  have key : ∀ T : {T : RTree Unit // leafCount T = p}, List.ofFn (shapeFun T) = encode T.1 := by
    intro T
    apply List.ext_get
    · rw [List.length_ofFn, encode_length, T.2]
    · intro m h1 h2
      rw [List.get_ofFn]
      simp only [shapeFun]
      congr 1
  have hcode : encode T.1 = encode T'.1 := by rw [← key T, ← key T', h]
  exact Subtype.ext (encode_injective hcode)

/-- Finiteness of the set of tree shapes with a prescribed number of leaves. -/
instance instFintypeShape (p : ℕ) : Fintype {T : RTree Unit // leafCount T = p} :=
  Fintype.ofInjective (shapeFun (p := p)) (shapeFun_injective p)

/-- Crude exponential bound for the number of plane tree shapes with `p` leaves. -/
theorem card_shape_le (p : ℕ) :
    Fintype.card {T : RTree Unit // leafCount T = p} ≤ 2 ^ (2 * p - 1) := by
  have h := Fintype.card_le_of_injective (shapeFun (p := p)) (shapeFun_injective p)
  simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] using h

/-- The number of plane shapes with `p` leaves is at most `4 ^ p`. -/
theorem card_shape_le_pow (p : ℕ) :
    Fintype.card {T : RTree Unit // leafCount T = p} ≤ 4 ^ p := by
  refine (card_shape_le p).trans ?_
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · norm_num
  · rw [show 4 ^ p = 2 ^ (2 * p) by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, pow_mul]]
    exact pow_le_pow_right₀ (by norm_num) (by omega)

end RTree

end PercLib.CriticalLRP.Orchestration.I534

namespace PercLib.CriticalLRP.Orchestration.I534

/-! ## Riesz-type kernels and polynomial decay weights -/

section Kernel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The Riesz-type kernel `‖x - y‖^{-(n - β)}`, where `n = finrank ℝ E`.

The source Green function of §I.5.4 is dominated by this kernel with
`β = min {2, α}`: for `α < 2` the Green function of the symmetric `α`-stable process
is exactly a multiple of `‖x‖^{-(d-α)}`, and for `α ≥ 2` the Brownian Green function
is a multiple of `‖x‖^{-(d-2)}` (up to the covariance transport). -/
def rieszKernel (β : ℝ) (x y : E) : ℝ≥0∞ :=
  ENNReal.ofReal (‖x - y‖ ^ (-(Module.finrank ℝ E : ℝ) + β))

/-- The polynomial decay weight `(1 + ‖x‖)^{-δ}`. -/
def decayWeight (δ : ℝ) (x : E) : ℝ≥0∞ := ENNReal.ofReal ((1 + ‖x‖) ^ (-δ))

/-- The Feynman weight of a subtree hanging below a vertex `x`, *including* the edge
from `x` to the subtree's root.

A leaf attached to `x` contributes the edge `G(x, y)` and the leaf weight `f(y)`,
integrated over `y`, i.e. `∫ G(x,y) f(y) dy`.  A binary node attached to `x`
contributes the edge `G(x, v)` to its vertex `v`, at which the two child subtrees hang
independently.  This is the standard Feynman rule of (I.1.11): every edge carries `G`,
every leaf carries `f`, every internal vertex is integrated over. -/
def diagramWeight (G : E → E → ℝ≥0∞) (f : E → ℝ≥0∞) : RTree Unit → E → ℝ≥0∞
  | .leaf _ => fun x => ∫⁻ y, G x y * f y
  | .node l r => fun x =>
      ∫⁻ v, G x v * (diagramWeight G f l v * diagramWeight G f r v)

/-- The full diagram integral of a rooted tree whose root vertex has the two child
subtrees `L` and `R` (the root vertex is integrated over and has no parent edge). -/
def rootDiagram (G : E → E → ℝ≥0∞) (f : E → ℝ≥0∞) (L R : RTree Unit) : ℝ≥0∞ :=
  ∫⁻ v, diagramWeight G f L v * diagramWeight G f R v

/-- The sum of all plane diagrams with `p ≥ 2` leaves: the root vertex splits the
remaining `p` leaves into `k` and `p - k` leaves. -/
def diagramSum (G : E → E → ℝ≥0∞) (f : E → ℝ≥0∞) (p : ℕ) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range (p + 1),
    ∑ L : {L : RTree Unit // RTree.leafCount L = k},
      ∑ R : {R : RTree Unit // RTree.leafCount R = p - k},
        rootDiagram G f L.1 R.1

/-- The diagram side of the source moment formula (I.1.11) with all leaf weights equal
to `f` and the standard labelling multiplicity `p!`.

The source tree class `𝕋_p` has `(2p-3)!!` elements, and every source tree is one of
the plane diagrams counted here with a fixed labelling; hence the source's tree sum is
at most the sum used here.  The single-leaf diagram is the integral of `f`. -/
def diagramMoment (G : E → E → ℝ≥0∞) (f : E → ℝ≥0∞) (p : ℕ) : ℝ≥0∞ :=
  (2 : ℝ≥0∞) ^ (2 * p - 2) * (p.factorial : ℝ≥0∞) *
    (if p = 1 then ∫⁻ x, f x else diagramSum G f p)

end Kernel

end PercLib.CriticalLRP.Orchestration.I534
