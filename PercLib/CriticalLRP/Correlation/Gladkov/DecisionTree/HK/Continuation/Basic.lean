/-
Accepted and independently rebuilt from Ultramath `smx51hdph`, member `m4`.
Production review base `4f348f826f329cf3c8df23a179d1110bcfee1680`;
reviewed scratch source `.ultramath/smx51hdph/m4/Basic.lean` (with the dual module).

Gladkov's continuation/Cauchy--Schwarz argument, Theorem 5.2 of
arXiv:2408.08457v2.  Definitions for exact finite-tree continuations and
one-coordinate event slices.  Proofs are in Main.lean.
-/
module

public import PercLib.CriticalLRP.Correlation.Gladkov.DecisionTree.HK.FiniteTree.Basic

/-!
# Finite-tree continuation interfaces

Old-node continuations, AllS trees, complete-run decidability, one-coordinate
slices and answer-duality constructions used by Gladkov Theorem 5.2.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open PercLib.Probability
open scoped ENNReal BigOperators

namespace PercLib.GladkovAmalgam.FiniteTree.GladkovCS

variable {ι : Type*}

/-- `Continues t₁ t₂` means that every node of `t₁` occurs at the same place
in `t₂`, with the same query and class.  A halt of `t₁` may be replaced by an
arbitrary finite continuation. -/
def Continues : FiniteTree ι → FiniteTree ι → Prop
  | .stop, _ => True
  | .node _ _ _, .stop => False
  | .node e c k, .node f d l =>
      e = f ∧ c = d ∧ ∀ b₁ b₂, Continues (k b₁ b₂) (l b₁ b₂)

/-- Every query in the tree is assigned to `S`. -/
def AllS : FiniteTree ι → Prop
  | .stop => True
  | .node _ c k => c = true ∧ ∀ b₁ b₂, AllS (k b₁ b₂)

/-- Restrict an event to configurations whose value at `e` is overwritten by
`b`.  The restricted event does not depend on the old value at `e`. -/
def slice (e : ι) (b : Bool) (A : Set (Set ι)) : Set (Set ι) :=
  {ω | writeVertex e b ω ∈ A}

/-- A complete run: `p` takes the configuration to a halt, not merely to an
internal node. -/
def RunPath (t : FiniteTree ι) (p : List (Bool × Bool))
    (ν : Set (ι × Bool)) : Prop := Follows t p ν ∧ subtree t p = .stop

/-- A tree decides an event on its first input if any two complete runs ending
at the same leaf give the same truth value. -/
def Decides (t : FiniteTree ι) (A : Set (Set ι)) : Prop :=
  ∀ ⦃ν : Set (ι × Bool)⦄ ⦃p : List (Bool × Bool)⦄, RunPath t p ν →
    ∀ ⦃η : Set (ι × Bool)⦄, RunPath t p η →
      (copy false ν ∈ A ↔ copy false η ∈ A)

/-- Reverse every answer bit of a configuration.  This is the involution used
for the decreasing dual of continuation/HK. -/
def dualEvent (A : Set (Set ι)) : Set (Set ι) := {ω | ωᶜ ∈ A}

/-- Swap the two answer bits at every node without changing its coordinate or
its `S`/complement class.  Running this tree on `νᶜ` follows the same old
branch as running the original tree on `ν`. -/
def dualTree : FiniteTree ι → FiniteTree ι
  | .stop => .stop
  | .node e c k => .node e c (fun b₁ b₂ => dualTree (k (!b₁) (!b₂)))

/-- Complement both answers along an explicit tree path. -/
def dualPath : List (Bool × Bool) → List (Bool × Bool) :=
  List.map (fun b => (!b.1, !b.2))

@[simp] theorem slice_inter (e : ι) (b : Bool) (A D : Set (Set ι)) :
    slice e b (A ∩ D) = slice e b A ∩ slice e b D := by
  ext ω
  rfl

@[simp] theorem slice_univ (e : ι) (b : Bool) :
    slice e b (Set.univ : Set (Set ι)) = Set.univ := by
  ext ω
  simp [slice]

@[simp] theorem slice_empty (e : ι) (b : Bool) :
    slice e b (∅ : Set (Set ι)) = ∅ := by
  ext ω
  simp [slice]

theorem writeVertex_mono (e : ι) (b : Bool) {ω η : Set ι} (h : ω ⊆ η) :
    writeVertex e b ω ⊆ writeVertex e b η := by
  intro i hi
  by_cases hie : i = e
  · subst i
    simpa using hi
  · rw [mem_writeVertex_ne hie] at hi ⊢
    exact h hi

theorem isUpperSet_slice {D : Set (Set ι)} (hD : IsUpperSet D)
    (e : ι) (b : Bool) : IsUpperSet (slice e b D) := by
  intro ω η hωη hω
  apply hD _ hω
  exact writeVertex_mono e b hωη

theorem isLowerSet_slice {D : Set (Set ι)} (hD : IsLowerSet D)
    (e : ι) (b : Bool) : IsLowerSet (slice e b D) := by
  intro ω η hωη hη
  apply hD _ hη
  exact writeVertex_mono e b hωη

theorem writeVertex_idem (e : ι) (b : Bool) (ω : Set ι) :
    writeVertex e b (writeVertex e b ω) = writeVertex e b ω := by
  cases b <;> ext i <;> by_cases h : i = e <;> simp [writeVertex, h]

/-- Changing an already-seen edge cannot change whether a run follows a path. -/
theorem follows_fibre_iff {seen : List ι} {t : FiniteTree ι}
    {p : List (Bool × Bool)} {ν : Set (ι × Bool)} {e : ι}
    (he : e ∈ seen) (hf : Fresh seen t) (b₁ b₂ : Bool) :
    Follows t p (fibre ν e b₁ b₂) ↔ Follows t p ν := by
  induction p generalizing seen t with
  | nil => simp [Follows]
  | cons a p ih =>
      obtain ⟨a₁, a₂⟩ := a
      cases t with
      | stop => simp [Follows]
      | node f c k =>
          have hne : f ≠ e := by
            intro hfe
            subst f
            exact hf.1 he
          constructor
          · rintro ⟨h₁, h₂, hfol⟩
            rw [bit_fibre_of_ne hne] at h₁ h₂
            exact ⟨h₁, h₂, (ih (by simp [he]) (hf.2 a₁ a₂)).1 hfol⟩
          · rintro ⟨h₁, h₂, hfol⟩
            refine ⟨?_, ?_, (ih (by simp [he]) (hf.2 a₁ a₂)).2 hfol⟩ <;>
              rw [bit_fibre_of_ne hne] <;> assumption

/-- The evaluated `S`-set is unchanged by rewriting an edge that the tree
has already seen. -/
theorem evalSet_fibre_of_mem_seen {seen : List ι} {t : FiniteTree ι}
    {ν : Set (ι × Bool)} {e : ι} (he : e ∈ seen) (hf : Fresh seen t)
    (b₁ b₂ : Bool) : evalSet t (fibre ν e b₁ b₂) = evalSet t ν := by
  induction t generalizing seen with
  | stop => rfl
  | node f c k ih =>
      have hne : f ≠ e := by
        intro hfe
        subst f
        exact hf.1 he
      have h₁ : bit (fibre ν e b₁ b₂) (f, false) = bit ν (f, false) :=
        bit_fibre_of_ne hne
      have h₂ : bit (fibre ν e b₁ b₂) (f, true) = bit ν (f, true) :=
        bit_fibre_of_ne hne
      simp only [evalSet, h₁, h₂]
      rw [ih _ _ (by simp [he]) (hf.2 _ _)]

/-- An all-`S` root is copied from the first configuration into the
amalgamation, independently of the subtree. -/
theorem evalFirst_node_true (ν : Set (ι × Bool)) (e : ι)
    (k : Bool → Bool → FiniteTree ι) :
    evalFirst (node e true k) ν =
      writeVertex e (bit ν (e, false))
        (evalFirst (k (bit ν (e, false)) (bit ν (e, true))) ν) := by
  cases h₁ : bit ν (e, false) <;> cases h₂ : bit ν (e, true) <;>
    ext i <;> by_cases hie : i = e <;>
    simp [evalFirst, evalSet, amalFirst, writeVertex, h₁, h₂, hie, ← bit_eq_true]

/-- Decidability descends to any fixed root fibre, with the corresponding
one-coordinate slices of the event. -/
theorem decides_slice_node {e : ι} {c : Bool} {k : Bool → Bool → FiniteTree ι}
    {A : Set (Set ι)} (hf : WellFormed (node e c k))
    (h : Decides (node e c k) A) (b₁ b₂ : Bool) :
    Decides (k b₁ b₂) (slice e b₁ A) := by
  rintro ν p ⟨hν, hstopν⟩ η ⟨hη, hstopη⟩
  have hfresh : Fresh [e] (k b₁ b₂) := hf.2 b₁ b₂
  have hν' : Follows (k b₁ b₂) p (fibre ν e b₁ b₂) :=
    (follows_fibre_iff (by simp) hfresh b₁ b₂).2 hν
  have hη' : Follows (k b₁ b₂) p (fibre η e b₁ b₂) :=
    (follows_fibre_iff (by simp) hfresh b₁ b₂).2 hη
  have hrootν : RunPath (node e c k) ((b₁, b₂) :: p) (fibre ν e b₁ b₂) := by
    exact ⟨⟨by simp, by simp, hν'⟩, hstopν⟩
  have hrootη : RunPath (node e c k) ((b₁, b₂) :: p) (fibre η e b₁ b₂) := by
    exact ⟨⟨by simp, by simp, hη'⟩, hstopη⟩
  have H := h hrootν hrootη
  simpa [slice, copy_false_fibre, writeVertex_idem] using H

@[simp] theorem copy_false_pairConfig (a b : Set ι) :
    copy false (pairConfig a b) = a := by
  ext x
  simp [copy, pairConfig]

/-- A zero-query tree decides only the empty or universal event. -/
theorem decides_stop_eq_empty_or_univ {A : Set (Set ι)}
    (h : Decides (.stop : FiniteTree ι) A) : A = ∅ ∨ A = Set.univ := by
  by_cases h₀ : (∅ : Set ι) ∈ A
  · right
    ext ω
    simp only [Set.mem_univ, iff_true]
    have H : copy false (pairConfig ω ∅) ∈ A ↔
        copy false (pairConfig (∅ : Set ι) ∅) ∈ A :=
      h (p := []) ⟨trivial, rfl⟩ ⟨trivial, rfl⟩
    have H' : ω ∈ A ↔ (∅ : Set ι) ∈ A := by
      simpa only [copy_false_pairConfig] using H
    exact H'.2 h₀
  · left
    ext ω
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hω
    apply h₀
    have H : copy false (pairConfig ω ∅) ∈ A ↔
        copy false (pairConfig (∅ : Set ι) ∅) ∈ A :=
      h (p := []) ⟨trivial, rfl⟩ ⟨trivial, rfl⟩
    have H' : ω ∈ A ↔ (∅ : Set ι) ∈ A := by
      simpa only [copy_false_pairConfig] using H
    exact H'.1 hω

theorem writeVertex_writeVertex (e : ι) (b c : Bool) (ω : Set ι) :
    writeVertex e b (writeVertex e c ω) = writeVertex e b ω := by
  cases b <;> cases c <;> ext i <;> by_cases h : i = e <;> simp [writeVertex, h]

/-- Coordinates away from a fixed edge in a single configuration. -/
abbrev OneOffEdge (e : ι) := {i : ι // i ≠ e}

/-- The off-edge part of a single configuration. -/
def oneOff (e : ι) (ω : Set ι) : Set (OneOffEdge e) :=
  {i | (i : ι) ∈ ω}

/-- Regard a configuration on the off-edge subtype as one on all coordinates,
with arbitrary (irrelevant) value at the omitted edge. -/
def oneInflate {e : ι} (ρ : Set (OneOffEdge e)) : Set ι :=
  {i | ∃ h : i ≠ e, (⟨i, h⟩ : OneOffEdge e) ∈ ρ}

/-- Complete an off-edge configuration with one prescribed bit. -/
def oneFibre {e : ι} (ρ : Set (OneOffEdge e)) (b : Bool) : Set ι :=
  writeVertex e b (oneInflate ρ)

/-- The finite single-configuration space is the product of its off-edge
restriction and the bit at `e`. -/
noncomputable def oneFibreEquiv (e : ι) :
    Set (OneOffEdge e) × Bool ≃ Set ι where
  toFun z := oneFibre z.1 z.2
  invFun ω := (oneOff e ω, bitOf ω e)
  left_inv z := by
    obtain ⟨ρ, b⟩ := z
    apply Prod.ext
    · ext i
      obtain ⟨i, hi⟩ := i
      change (⟨i, hi⟩ : OneOffEdge e) ∈ oneOff e (oneFibre ρ b) ↔
        (⟨i, hi⟩ : OneOffEdge e) ∈ ρ
      simp [oneOff, oneFibre, mem_writeVertex_ne hi, oneInflate, hi]
    · cases b <;> simp [oneFibre, bitOf_eq_false, bitOf_eq_true]
  right_inv ω := by
    apply Set.ext
    intro i
    change i ∈ oneFibre (oneOff e ω) (bitOf ω e) ↔ i ∈ ω
    by_cases hie : i = e
    · subst i
      cases h : bitOf ω e with
      | false =>
          have hω : e ∉ ω := bitOf_eq_false.1 h
          simp [oneFibre, hω]
      | true =>
          have hω : e ∈ ω := bitOf_eq_true.1 h
          simp [oneFibre, hω]
    · simp [oneOff, oneFibre, mem_writeVertex_ne hie, oneInflate, hie]

/-- The part of a single-copy atom's Bernoulli weight away from `e`. -/
noncomputable def oneOffWeight [Fintype ι] (q : ι → unitInterval) (e : ι)
    (ρ : Set (OneOffEdge e)) : ℝ≥0∞ := by
  classical
  exact ∏ i : OneOffEdge e, wt q (i : ι) (bitOf (oneInflate ρ) (i : ι))

end PercLib.GladkovAmalgam.FiniteTree.GladkovCS

set_option linter.hashCommand false

#print axioms PercLib.GladkovAmalgam.FiniteTree.GladkovCS.decides_slice_node
#print axioms PercLib.GladkovAmalgam.FiniteTree.GladkovCS.oneFibreEquiv
