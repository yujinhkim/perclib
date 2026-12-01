/-
Accepted and independently rebuilt from Ultramath `smx434dkv`, member `m5`.
Production review base `e6e1939aa3f80ee19b5a921ee9540a6982690476`;
reviewed scratch source `.ultramath/smx434dkv/m5/Basic.lean`.

Copyright (c) 2026 PercLib contributors. Released under Apache 2.0.

Finite four-way decision trees and the deepest-S operation in Gladkov's
proof of Theorem 3.2 (arXiv:2408.08457v2).
-/
module

public import PercLib.CriticalLRP.Correlation.Gladkov.DecisionTree.HK.Basic
public import PercLib.Probability.FKG

/-!
# Gladkov's finite-tree Harris--Kleitman inequality

The finite four-way syntax records each query, its class and its four answer
continuations. The deepest-`S` induction applies to every well-formed finite
tree, but no adapter to the older transcript or finite-DFS interface is claimed.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open PercLib.Probability
open scoped ENNReal

namespace PercLib.GladkovAmalgam

variable {ι : Type*}

/-- A finite four-way decision tree. At `node e c k`, the two bits at `e`
select one of four continuations; `c = true` assigns the edge to `S`.
A source leaf is represented by `leaf e c`, whose four continuations are all
`stop`, so its query and its decision still contribute to the built set. -/
inductive FiniteTree (ι : Type*) where
  | stop : FiniteTree ι
  | node (edge : ι) (cls : Bool) (children : Bool → Bool → FiniteTree ι) : FiniteTree ι

namespace FiniteTree

/-- A source leaf: query `e`, apply its class, and terminate without reading
the revealed bits. -/
abbrev leaf (e : ι) (c : Bool) : FiniteTree ι := node e c (fun _ _ => stop)

/-- The set built by running a finite tree on a pair of configurations. -/
noncomputable def evalSet (t : FiniteTree ι) (ν : Set (ι × Bool)) : Set ι :=
  match t with
  | stop => ∅
  | node e c k =>
      let s := evalSet (k (bit ν (e, false)) (bit ν (e, true))) ν
      if c = true then insert e s else s

/-- The first amalgamation produced by a finite tree. -/
noncomputable def evalFirst (t : FiniteTree ι) (ν : Set (ι × Bool)) : Set ι :=
  amalFirst (evalSet t ν) ν

/-- The exact joint event of Gladkov's Theorem 3.2 for a finite tree. -/
noncomputable def joint (t : FiniteTree ι) (A B : Set (Set ι)) : Set (Set (ι × Bool)) :=
  {ν | copy false ν ∈ A ∧ evalFirst t ν ∈ B}

/-- Every node of the tree assigns its edge to the complement of `S`. -/
def AllCompl : FiniteTree ι → Prop
  | stop => True
  | node _ c k => c = false ∧ ∀ b₁ b₂, AllCompl (k b₁ b₂)

/-- Number of nodes assigning an edge to `S` (both reachable and unreachable
nodes are counted). -/
def sCount : FiniteTree ι → ℕ
  | stop => 0
  | node _ c k => (if c = true then 1 else 0) +
      ∑ b₁ : Bool, ∑ b₂ : Bool, sCount (k b₁ b₂)

/-- The subtree at an explicit sequence of pairs of answers. -/
def subtree (t : FiniteTree ι) : List (Bool × Bool) → FiniteTree ι
  | [] => t
  | (b₁, b₂) :: p =>
      match t with
      | stop => stop
      | node _ _ k => subtree (k b₁ b₂) p

/-- Change the class at one explicit node from `S` to its complement. The
node itself and every continuation are otherwise left unchanged. -/
def flipClassAt (t : FiniteTree ι) : List (Bool × Bool) → FiniteTree ι
  | [] =>
      match t with
      | stop => stop
      | node e _ k => node e false k
  | (b₁, b₂) :: p =>
      match t with
      | stop => stop
      | node e c k => node e c (fun a₁ a₂ =>
          if (a₁, a₂) = (b₁, b₂) then flipClassAt (k b₁ b₂) p else k a₁ a₂)

/-- `p` points to a deepest `S`-node: its class is `S` and all four of its
continuations assign every edge to the complement of `S`. -/
def DeepestAt (t : FiniteTree ι) (p : List (Bool × Bool)) (e : ι) : Prop :=
  ∃ k, subtree t p = node e true k ∧ ∀ b₁ b₂, AllCompl (k b₁ b₂)

/-- Freshness relative to a list of previously queried edges. -/
def Fresh (seen : List ι) : FiniteTree ι → Prop
  | stop => True
  | node e _ k => e ∉ seen ∧ ∀ b₁ b₂, Fresh (e :: seen) (k b₁ b₂)

/-- No edge is repeated on any branch of the tree. -/
def WellFormed (t : FiniteTree ι) : Prop := Fresh [] t

/-- The run from `ν` follows the explicit answer path `p`. -/
def Follows (t : FiniteTree ι) (p : List (Bool × Bool)) (ν : Set (ι × Bool)) : Prop :=
  match p, t with
  | [], _ => True
  | _ :: _, stop => False
  | (b₁, b₂) :: p, node e _ k =>
      bit ν (e, false) = b₁ ∧ bit ν (e, true) = b₂ ∧ Follows (k b₁ b₂) p ν

/-- Set one Boolean coordinate to a prescribed value, keeping every other
coordinate fixed. -/
def writeBit (x : ι × Bool) (b : Bool) (ν : Set (ι × Bool)) : Set (ι × Bool) :=
  if b = true then insert x ν else ν \ {x}

/-- The four configurations in the source fibre: only the two copies at `e`
are allowed to vary. -/
def fibre (ν : Set (ι × Bool)) (e : ι) (b₁ b₂ : Bool) : Set (ι × Bool) :=
  writeBit (e, true) b₂ (writeBit (e, false) b₁ ν)

/-- Set one edge of a single configuration to a prescribed state. -/
def writeVertex (e : ι) (b : Bool) (ω : Set ι) : Set ι :=
  if b = true then insert e ω else ω \ {e}

@[simp] theorem mem_writeBit (x : ι × Bool) (b : Bool) (ν : Set (ι × Bool)) :
    x ∈ writeBit x b ν ↔ b = true := by
  cases b <;> simp [writeBit]

@[simp] theorem mem_writeBit_ne {x y : ι × Bool} (h : y ≠ x) (b : Bool)
    (ν : Set (ι × Bool)) : y ∈ writeBit x b ν ↔ y ∈ ν := by
  cases b <;> simp [writeBit, h]

@[simp] theorem fibre_fst (ν : Set (ι × Bool)) (e : ι) (b₁ b₂ : Bool) :
    (e, false) ∈ fibre ν e b₁ b₂ ↔ b₁ = true := by
  simp [fibre]

@[simp] theorem fibre_snd (ν : Set (ι × Bool)) (e : ι) (b₁ b₂ : Bool) :
    (e, true) ∈ fibre ν e b₁ b₂ ↔ b₂ = true := by
  change (e, true) ∈ writeBit (e, true) b₂ _ ↔ b₂ = true
  exact mem_writeBit _ _ _

theorem fibre_mem_of_ne {ν : Set (ι × Bool)} {e i : ι} {c b₁ b₂ : Bool}
    (h : i ≠ e) : (i, c) ∈ fibre ν e b₁ b₂ ↔ (i, c) ∈ ν := by
  have h₁ : (i, c) ≠ (e, true) := by simp [h]
  have h₂ : (i, c) ≠ (e, false) := by simp [h]
  simp [fibre, mem_writeBit_ne h₁, mem_writeBit_ne h₂]

@[simp] theorem bit_fibre_fst (ν : Set (ι × Bool)) (e : ι) (b₁ b₂ : Bool) :
    bit (fibre ν e b₁ b₂) (e, false) = b₁ := by
  cases b₁
  · exact bit_eq_false.2 (by simp)
  · exact bit_eq_true.2 (by simp)

@[simp] theorem bit_fibre_snd (ν : Set (ι × Bool)) (e : ι) (b₁ b₂ : Bool) :
    bit (fibre ν e b₁ b₂) (e, true) = b₂ := by
  cases b₂
  · exact bit_eq_false.2 (by simp)
  · exact bit_eq_true.2 (by simp)

theorem bit_fibre_of_ne {ν : Set (ι × Bool)} {e i : ι} {c b₁ b₂ : Bool}
    (h : i ≠ e) : bit (fibre ν e b₁ b₂) (i, c) = bit ν (i, c) := by
  apply bit_congr
  exact fibre_mem_of_ne h

@[simp] theorem copy_false_fibre (ν : Set (ι × Bool)) (e : ι) (b₁ b₂ : Bool) :
    copy false (fibre ν e b₁ b₂) = writeVertex e b₁ (copy false ν) := by
  ext i
  by_cases h : i = e
  · subst i
    cases b₁ <;> simp [copy, writeVertex]
  · change (i, false) ∈ fibre ν e b₁ b₂ ↔ i ∈ writeVertex e b₁ (copy false ν)
    rw [fibre_mem_of_ne h]
    cases b₁ <;> simp [copy, writeVertex, h]

@[simp] theorem mem_writeVertex (e : ι) (b : Bool) (ω : Set ι) :
    e ∈ writeVertex e b ω ↔ b = true := by
  cases b <;> simp [writeVertex]

@[simp] theorem mem_writeVertex_ne {e i : ι} (h : i ≠ e) (b : Bool) (ω : Set ι) :
    i ∈ writeVertex e b ω ↔ i ∈ ω := by
  cases b <;> simp [writeVertex, h]

theorem allCompl_evalSet {t : FiniteTree ι} (h : AllCompl t) (ν : Set (ι × Bool)) :
    evalSet t ν = ∅ := by
  induction t with
  | stop => rfl
  | node e c k ih =>
      obtain ⟨hc, hk⟩ := h
      simp only [evalSet, hc, Bool.false_eq_true, ↓reduceIte]
      exact ih _ _ (hk _ _)

theorem allCompl_evalFirst {t : FiniteTree ι} (h : AllCompl t) (ν : Set (ι × Bool)) :
    evalFirst t ν = copy true ν := by
  simp [evalFirst, allCompl_evalSet h, amalFirst, copy]

theorem fresh_child {seen : List ι} {e : ι} {c : Bool} {k : Bool → Bool → FiniteTree ι}
    (h : Fresh seen (node e c k)) (b₁ b₂ : Bool) : Fresh (e :: seen) (k b₁ b₂) :=
  h.2 b₁ b₂

theorem fresh_flipClassAt {seen : List ι} {t : FiniteTree ι}
    (h : Fresh seen t) (p : List (Bool × Bool)) : Fresh seen (flipClassAt t p) := by
  induction p generalizing seen t with
  | nil =>
      cases t with
      | stop => exact h
      | node e c k =>
          exact ⟨h.1, h.2⟩
  | cons b p ih =>
      obtain ⟨b₁, b₂⟩ := b
      cases t with
      | stop => exact h
      | node e c k =>
          refine ⟨h.1, ?_⟩
          intro a₁ a₂
          by_cases hab : (a₁, a₂) = (b₁, b₂)
          · simp only [hab, ↓reduceIte]
            obtain ⟨rfl, rfl⟩ := hab
            exact ih (h.2 b₁ b₂)
          · simpa [flipClassAt, hab] using h.2 a₁ a₂

/-! ### Exact deepest-`S` fibre identities -/

theorem not_fresh_of_mem_subtree {seen : List ι} {t : FiniteTree ι}
    {p : List (Bool × Bool)} {e : ι} {c : Bool} {k : Bool → Bool → FiniteTree ι}
    (he : e ∈ seen) (hf : Fresh seen t) (hs : subtree t p = node e c k) : False := by
  induction p generalizing seen t with
  | nil =>
      cases t with
      | stop => contradiction
      | node f c' k' =>
          simp only [subtree] at hs
          cases hs
          exact hf.1 he
  | cons b p ih =>
      obtain ⟨b₁, b₂⟩ := b
      cases t with
      | stop => contradiction
      | node f c' k' =>
          apply ih (seen := f :: seen) (t := k' b₁ b₂) (by simp [he]) (hf.2 b₁ b₂)
          exact hs

theorem root_ne_target_of_deepest {seen : List ι} {f e : ι} {c : Bool}
    {k : Bool → Bool → FiniteTree ι} {b₁ b₂ : Bool} {p : List (Bool × Bool)}
    (hf : Fresh seen (node f c k)) (hd : DeepestAt (k b₁ b₂) p e) : f ≠ e := by
  intro hfe
  subst f
  obtain ⟨k', hs, _⟩ := hd
  exact not_fresh_of_mem_subtree (seen := e :: seen) (by simp) (hf.2 b₁ b₂) hs

theorem follows_fibre {seen : List ι} {t : FiniteTree ι} {p : List (Bool × Bool)}
    {ν : Set (ι × Bool)} {e : ι} (hf : Fresh seen t) (hd : DeepestAt t p e)
    (hfol : Follows t p ν) (b₁ b₂ : Bool) : Follows t p (fibre ν e b₁ b₂) := by
  induction p generalizing seen t with
  | nil => simp [Follows]
  | cons b p ih =>
      obtain ⟨a₁, a₂⟩ := b
      cases t with
      | stop => exact hfol.elim
      | node f c k =>
          obtain ⟨hf₁, hf₂, hfol⟩ := hfol
          have hne : f ≠ e := root_ne_target_of_deepest hf hd
          change DeepestAt (k a₁ a₂) p e at hd
          refine ⟨?_, ?_, ?_⟩
          · rw [bit_fibre_of_ne hne, hf₁]
          · rw [bit_fibre_of_ne hne, hf₂]
          · exact ih (hf.2 a₁ a₂) hd hfol

theorem follows_of_fibre {seen : List ι} {t : FiniteTree ι} {p : List (Bool × Bool)}
    {ν : Set (ι × Bool)} {e : ι} (hf : Fresh seen t) (hd : DeepestAt t p e)
    {b₁ b₂ : Bool} (hfol : Follows t p (fibre ν e b₁ b₂)) : Follows t p ν := by
  induction p generalizing seen t with
  | nil => simp [Follows]
  | cons b p ih =>
      obtain ⟨a₁, a₂⟩ := b
      cases t with
      | stop => exact hfol.elim
      | node f c k =>
          obtain ⟨hf₁, hf₂, hfol⟩ := hfol
          have hne : f ≠ e := root_ne_target_of_deepest hf hd
          change DeepestAt (k a₁ a₂) p e at hd
          refine ⟨?_, ?_, ?_⟩
          · rw [← bit_fibre_of_ne (b₁ := b₁) (b₂ := b₂) hne, hf₁]
          · rw [← bit_fibre_of_ne (b₁ := b₁) (b₂ := b₂) hne, hf₂]
          · exact ih (hf.2 a₁ a₂) hd hfol

theorem evalSet_fibre_mem {seen : List ι} {t : FiniteTree ι} {p : List (Bool × Bool)}
    {ν : Set (ι × Bool)} {e : ι} (hf : Fresh seen t) (hd : DeepestAt t p e)
    (hfol : Follows t p ν) (b₁ b₂ : Bool) : e ∈ evalSet t (fibre ν e b₁ b₂) := by
  induction p generalizing seen t b₁ b₂ with
  | nil =>
      obtain ⟨k, hs, hk⟩ := hd
      simp only [subtree] at hs
      subst t
      simp [evalSet]
  | cons b p ih =>
      obtain ⟨a₁, a₂⟩ := b
      cases t with
      | stop => exact hfol.elim
      | node f c k =>
          obtain ⟨hf₁, hf₂, hfol⟩ := hfol
          have hfib := follows_fibre hf hd ⟨hf₁, hf₂, hfol⟩ b₁ b₂
          obtain ⟨hfib₁, hfib₂, hfibfol⟩ := hfib
          change DeepestAt (k a₁ a₂) p e at hd
          have hmem := ih (hf.2 a₁ a₂) hd hfol b₁ b₂
          cases c <;> simp [evalSet, hfib₁, hfib₂, hmem]

theorem evalSet_flip_fibre_not_mem {seen : List ι} {t : FiniteTree ι}
    {p : List (Bool × Bool)} {ν : Set (ι × Bool)} {e : ι}
    (hf : Fresh seen t) (hd : DeepestAt t p e) (hfol : Follows t p ν)
    (b₁ b₂ : Bool) : e ∉ evalSet (flipClassAt t p) (fibre ν e b₁ b₂) := by
  induction p generalizing seen t b₁ b₂ with
  | nil =>
      obtain ⟨k, hs, hk⟩ := hd
      simp only [subtree] at hs
      subst t
      simp [flipClassAt, evalSet, allCompl_evalSet (hk _ _)]
  | cons b p ih =>
      obtain ⟨a₁, a₂⟩ := b
      cases t with
      | stop => exact hfol.elim
      | node f c k =>
          obtain ⟨hf₁, hf₂, hfol⟩ := hfol
          have hne : f ≠ e := root_ne_target_of_deepest hf hd
          have hfib := follows_fibre hf hd ⟨hf₁, hf₂, hfol⟩ b₁ b₂
          obtain ⟨hfib₁, hfib₂, hfibfol⟩ := hfib
          change DeepestAt (k a₁ a₂) p e at hd
          have hmem := ih (hf.2 a₁ a₂) hd hfol b₁ b₂
          cases c with
          | false => simp [flipClassAt, evalSet, hfib₁, hfib₂, hmem]
          | true => simp [flipClassAt, evalSet, hfib₁, hfib₂, hne.symm, hmem]

theorem evalSet_fibre_sdiff {seen : List ι} {t : FiniteTree ι} {p : List (Bool × Bool)}
    {ν : Set (ι × Bool)} {e : ι} (hf : Fresh seen t) (hd : DeepestAt t p e)
    (hfol : Follows t p ν) (b₁ b₂ c₁ c₂ : Bool) :
    evalSet t (fibre ν e b₁ b₂) \ {e} =
      evalSet (flipClassAt t p) (fibre ν e c₁ c₂) \ {e} := by
  induction p generalizing seen t b₁ b₂ c₁ c₂ with
  | nil =>
      obtain ⟨k, hs, hk⟩ := hd
      simp only [subtree] at hs
      subst t
      simp [flipClassAt, evalSet, allCompl_evalSet (hk _ _)]
  | cons b p ih =>
      obtain ⟨a₁, a₂⟩ := b
      cases t with
      | stop => exact hfol.elim
      | node f c k =>
          obtain ⟨hf₁, hf₂, hfol⟩ := hfol
          have hne : f ≠ e := root_ne_target_of_deepest hf hd
          have hfib₁ := follows_fibre hf hd ⟨hf₁, hf₂, hfol⟩ b₁ b₂
          have hfib₂ := follows_fibre hf hd ⟨hf₁, hf₂, hfol⟩ c₁ c₂
          obtain ⟨hfib₁₁, hfib₁₂, _⟩ := hfib₁
          obtain ⟨hfib₂₁, hfib₂₂, _⟩ := hfib₂
          change DeepestAt (k a₁ a₂) p e at hd
          have hrec := ih (hf.2 a₁ a₂) hd hfol b₁ b₂ c₁ c₂
          cases c with
          | false =>
              simpa [flipClassAt, evalSet, hfib₁₁, hfib₁₂, hfib₂₁, hfib₂₂] using hrec
          | true =>
              simp only [flipClassAt, evalSet, hfib₁₁, hfib₁₂, hfib₂₁, hfib₂₂,
                ↓reduceIte]
              ext i
              by_cases hi : i = e
              · simp [hi]
              · have hi' := Set.ext_iff.1 hrec i
                simp only [Set.mem_sdiff, Set.mem_singleton_iff, hi, not_false_eq_true,
                  and_true, Set.mem_insert_iff] at hi' ⊢
                constructor
                · rintro (rfl | hiS)
                  · exact Or.inl rfl
                  · exact Or.inr (hi'.1 hiS)
                · rintro (rfl | hiS)
                  · exact Or.inl rfl
                  · exact Or.inr (hi'.2 hiS)

theorem evalFirst_fibre_sdiff {seen : List ι} {t : FiniteTree ι} {p : List (Bool × Bool)}
    {ν : Set (ι × Bool)} {e : ι} (hf : Fresh seen t) (hd : DeepestAt t p e)
    (hfol : Follows t p ν) (b₁ b₂ c₁ c₂ : Bool) :
    evalFirst t (fibre ν e b₁ b₂) \ {e} =
      evalFirst (flipClassAt t p) (fibre ν e c₁ c₂) \ {e} := by
  have hs := evalSet_fibre_sdiff hf hd hfol b₁ b₂ c₁ c₂
  ext i
  by_cases hi : i = e
  · simp [hi]
  · have hs' := Set.ext_iff.1 hs i
    have hmem₁ := fibre_mem_of_ne (ν := ν) (e := e) (i := i) (c := false)
      (b₁ := b₁) (b₂ := b₂) hi
    have hmem₂ := fibre_mem_of_ne (ν := ν) (e := e) (i := i) (c := true)
      (b₁ := b₁) (b₂ := b₂) hi
    have hmem₃ := fibre_mem_of_ne (ν := ν) (e := e) (i := i) (c := false)
      (b₁ := c₁) (b₂ := c₂) hi
    have hmem₄ := fibre_mem_of_ne (ν := ν) (e := e) (i := i) (c := true)
      (b₁ := c₁) (b₂ := c₂) hi
    simp only [Set.mem_sdiff, Set.mem_singleton_iff, hi, not_false_eq_true, and_true] at hs'
    simp only [evalFirst, amalFirst, Set.mem_sdiff, Set.mem_singleton_iff, hi,
      not_false_eq_true, and_true, Set.mem_ofPred_eq]
    rw [hmem₁, hmem₂, hmem₃, hmem₄]
    constructor
    · rintro (⟨hiS, hν⟩ | ⟨hiS, hν⟩)
      · exact Or.inl ⟨hs'.1 hiS, hν⟩
      · exact Or.inr ⟨fun hiS' => hiS (hs'.2 hiS'), hν⟩
    · rintro (⟨hiS, hν⟩ | ⟨hiS, hν⟩)
      · exact Or.inl ⟨hs'.2 hiS, hν⟩
      · exact Or.inr ⟨fun hiS' => hiS (hs'.1 hiS'), hν⟩

theorem evalFirst_eq_writeVertex_of_mem {t : FiniteTree ι} {ν : Set (ι × Bool)} {e : ι}
    {b₁ b₂ : Bool} (h : e ∈ evalSet t (fibre ν e b₁ b₂)) :
    evalFirst t (fibre ν e b₁ b₂) =
      writeVertex e b₁ (evalFirst t (fibre ν e b₁ b₂) \ {e}) := by
  cases b₁ <;> ext i <;> by_cases hi : i = e
  · subst i
    simp [evalFirst, amalFirst, h, writeVertex]
  · simp [writeVertex, hi]
  · subst i
    simp [evalFirst, amalFirst, h, writeVertex]
  · simp [writeVertex, hi]

theorem evalFirst_eq_writeVertex_of_not_mem {t : FiniteTree ι} {ν : Set (ι × Bool)}
    {e : ι} {b₁ b₂ : Bool} (h : e ∉ evalSet t (fibre ν e b₁ b₂)) :
    evalFirst t (fibre ν e b₁ b₂) =
      writeVertex e b₂ (evalFirst t (fibre ν e b₁ b₂) \ {e}) := by
  cases b₂ <;> ext i <;> by_cases hi : i = e
  · subst i
    simp [evalFirst, amalFirst, h, writeVertex]
  · simp [writeVertex, hi]
  · subst i
    simp [evalFirst, amalFirst, h, writeVertex]
  · simp [writeVertex, hi]

/-- The old amalgamation reads `C₁` at the deepest edge and agrees with the
new amalgamation everywhere else. -/
theorem evalFirst_original_fibre {t : FiniteTree ι} {p : List (Bool × Bool)}
    {ν : Set (ι × Bool)} {e : ι} (hf : WellFormed t) (hd : DeepestAt t p e)
    (hfol : Follows t p ν) (b₁ b₂ : Bool) :
    evalFirst t (fibre ν e b₁ b₂) =
      writeVertex e b₁
        (evalFirst (flipClassAt t p) (fibre ν e false false) \ {e}) := by
  rw [evalFirst_eq_writeVertex_of_mem (evalSet_fibre_mem hf hd hfol b₁ b₂)]
  rw [evalFirst_fibre_sdiff hf hd hfol b₁ b₂ false false]

/-- The edited amalgamation reads `C₂` at the deepest edge and has the same
off-edge part as in `evalFirst_original_fibre`. -/
theorem evalFirst_flip_fibre {t : FiniteTree ι} {p : List (Bool × Bool)}
    {ν : Set (ι × Bool)} {e : ι} (hf : WellFormed t) (hd : DeepestAt t p e)
    (hfol : Follows t p ν) (b₁ b₂ : Bool) :
    evalFirst (flipClassAt t p) (fibre ν e b₁ b₂) =
      writeVertex e b₂
        (evalFirst (flipClassAt t p) (fibre ν e false false) \ {e}) := by
  rw [evalFirst_eq_writeVertex_of_not_mem
    (evalSet_flip_fibre_not_mem hf hd hfol b₁ b₂)]
  have h₀ := evalFirst_fibre_sdiff hf hd hfol b₁ b₂ b₁ b₂
  have h₁ := evalFirst_fibre_sdiff hf hd hfol b₁ b₂ false false
  rw [← h₀, h₁]

/-! ### Runs which do not reach the edited path -/

theorem evalSet_flip_of_not_follows {t : FiniteTree ι} {p : List (Bool × Bool)}
    {ν : Set (ι × Bool)} (h : ¬ Follows t p ν) :
    evalSet (flipClassAt t p) ν = evalSet t ν := by
  induction p generalizing t with
  | nil => exact (h (by simp [Follows])).elim
  | cons b p ih =>
      obtain ⟨a₁, a₂⟩ := b
      cases t with
      | stop => rfl
      | node f c k =>
          by_cases h₁ : bit ν (f, false) = a₁
          · by_cases h₂ : bit ν (f, true) = a₂
            · have hchild : ¬ Follows (k a₁ a₂) p ν := by
                intro hf
                exact h ⟨h₁, h₂, hf⟩
              cases c <;> simp [flipClassAt, evalSet, h₁, h₂, ih hchild]
            · simp [flipClassAt, evalSet, h₁, h₂]
          · simp [flipClassAt, evalSet, h₁]

theorem evalFirst_flip_of_not_follows {t : FiniteTree ι} {p : List (Bool × Bool)}
    {ν : Set (ι × Bool)} (h : ¬ Follows t p ν) :
    evalFirst (flipClassAt t p) ν = evalFirst t ν := by
  simp only [evalFirst, evalSet_flip_of_not_follows h]

/-- Away from a run which follows `p`, changing the node at `p` leaves the
joint event unchanged. -/
theorem mem_joint_flip_of_not_follows {t : FiniteTree ι} {p : List (Bool × Bool)}
    {ν : Set (ι × Bool)} (h : ¬ Follows t p ν) {A B : Set (Set ι)} :
    ν ∈ joint (flipClassAt t p) A B ↔ ν ∈ joint t A B := by
  simp only [joint, Set.mem_ofPred_eq, evalFirst_flip_of_not_follows h]

/-! ### Probability on a deepest fibre -/

theorem writeVertex_false_subset_true (e : ι) (ω : Set ι) :
    writeVertex e false ω ⊆ writeVertex e true ω := by
  intro i hi
  simp only [writeVertex, Bool.false_eq_true, ↓reduceIte, Set.mem_sdiff,
    Set.mem_singleton_iff, Set.mem_insert_iff] at hi ⊢
  exact Or.inr hi.1

open Classical in
/-- The exact four-bit inequality in Gladkov's proof. On a fibre the old event
is `a b₁ ∧ b b₁`, while after the class change it is `a b₁ ∧ b b₂`. -/
theorem four_bit_weighted_comparison (a b : Bool → Prop)
    (ha : a false → a true) (hb : b false → b true) (w : Bool → ℝ≥0∞)
    (hw : w false + w true = 1) :
    (∑ b₁ : Bool, ∑ b₂ : Bool,
        if a b₁ ∧ b b₂ then w b₁ * w b₂ else 0) ≤
      ∑ b₁ : Bool, ∑ b₂ : Bool,
        if a b₁ ∧ b b₁ then w b₁ * w b₂ else 0 := by
  classical
  have hsquare : w true * w true ≤ w true := by
    calc
      w true * w true ≤ w true * (w false + w true) := by
        gcongr
        simp
      _ = w true := by rw [hw, mul_one]
  have hac : (¬ a false ∧ ¬ a true) ∨ (a false ∧ a true) ∨ (¬ a false ∧ a true) := by
    by_cases h0 : a false
    · exact Or.inr (Or.inl ⟨h0, ha h0⟩)
    · by_cases h1 : a true
      · exact Or.inr (Or.inr ⟨h0, h1⟩)
      · exact Or.inl ⟨h0, h1⟩
  have hbc : (¬ b false ∧ ¬ b true) ∨ (b false ∧ b true) ∨ (¬ b false ∧ b true) := by
    by_cases h0 : b false
    · exact Or.inr (Or.inl ⟨h0, hb h0⟩)
    · by_cases h1 : b true
      · exact Or.inr (Or.inr ⟨h0, h1⟩)
      · exact Or.inl ⟨h0, h1⟩
  rcases hac with (⟨ha0, ha1⟩ | ⟨ha0, ha1⟩ | ⟨ha0, ha1⟩) <;>
    rcases hbc with (⟨hb0, hb1⟩ | ⟨hb0, hb1⟩ | ⟨hb0, hb1⟩) <;>
    simp_all [mul_comm]

theorem wt_false_add_true (q : ι → unitInterval) (e : ι) :
    wt q e false + wt q e true = 1 := by
  simpa [wt, add_comm] using PercLib.Probability.toNNReal_add_toNNReal_symm (q e)

open Classical in
/-- Probability comparison on an arbitrary deepest-`S` fibre. This uses the
actual tree events and configurations, with no example-specific bound on depth
or branching history. -/
theorem fibre_flip_weighted_le {t : FiniteTree ι} {p : List (Bool × Bool)}
    {ν : Set (ι × Bool)} {e : ι} (hf : WellFormed t) (hd : DeepestAt t p e)
    (hfol : Follows t p ν) (q : ι → unitInterval) {A B : Set (Set ι)}
    (hA : IsUpperSet A) (hB : IsUpperSet B) :
    (∑ b₁ : Bool, ∑ b₂ : Bool,
        if fibre ν e b₁ b₂ ∈ joint (flipClassAt t p) A B then
          wt q e b₁ * wt q e b₂ else 0) ≤
      ∑ b₁ : Bool, ∑ b₂ : Bool,
        if fibre ν e b₁ b₂ ∈ joint t A B then wt q e b₁ * wt q e b₂ else 0 := by
  classical
  let C₀ := evalFirst (flipClassAt t p) (fibre ν e false false) \ {e}
  let a : Bool → Prop := fun b => writeVertex e b (copy false ν) ∈ A
  let b : Bool → Prop := fun b => writeVertex e b C₀ ∈ B
  have ha : a false → a true := hA (writeVertex_false_subset_true e (copy false ν))
  have hb : b false → b true := hB (writeVertex_false_subset_true e C₀)
  have hlocal := four_bit_weighted_comparison a b ha hb (wt q e) (wt_false_add_true q e)
  have horig (b₁ b₂ : Bool) : evalFirst t (fibre ν e b₁ b₂) =
      writeVertex e b₁ C₀ := by
    dsimp only [C₀]
    exact evalFirst_original_fibre hf hd hfol b₁ b₂
  have hflip (b₁ b₂ : Bool) : evalFirst (flipClassAt t p) (fibre ν e b₁ b₂) =
      writeVertex e b₂ C₀ := by
    dsimp only [C₀]
    exact evalFirst_flip_fibre hf hd hfol b₁ b₂
  simpa only [joint, Set.mem_ofPred_eq, copy_false_fibre, horig, hflip, a, b] using hlocal

/-! ### Restriction away from the edge of a deepest node -/

/-- The type of coordinates outside the two copies of `e`. -/
abbrev OffEdge (e : ι) := {x : ι × Bool // x.1 ≠ e}

/-- Restrict a configuration to the coordinates away from `e`. -/
def offEdge (e : ι) (ν : Set (ι × Bool)) : Set (OffEdge e) := {x | (x : ι × Bool) ∈ ν}

/-- Inflate an off-`e` configuration by assigning both coordinates at `e`
their closed value. -/
def inflate {e : ι} (ρ : Set (OffEdge e)) : Set (ι × Bool) :=
  {x | ∃ h : x.1 ≠ e, (⟨x, h⟩ : OffEdge e) ∈ ρ}

@[simp] theorem mem_inflate {e : ι} {ρ : Set (OffEdge e)} {x : OffEdge e} :
    (x : ι × Bool) ∈ inflate ρ ↔ x ∈ ρ := by
  constructor
  · rintro ⟨h, hx⟩
    simpa only [Subtype.coe_eta] using hx
  · exact fun hx => ⟨x.2, hx⟩

@[simp] theorem offEdge_fibre_inflate {e : ι} (ρ : Set (OffEdge e)) (b₁ b₂ : Bool) :
    offEdge e (fibre (inflate ρ) e b₁ b₂) = ρ := by
  ext x
  simp [offEdge, fibre_mem_of_ne x.2]

@[simp] theorem inflate_offEdge_fibre (ν : Set (ι × Bool)) (e : ι) (b₁ b₂ : Bool) :
    inflate (offEdge e (fibre ν e b₁ b₂)) = inflate (offEdge e ν) := by
  ext x
  by_cases hx : x.1 = e
  · constructor <;> rintro ⟨h, _⟩
    · exact (h hx).elim
    · exact (h hx).elim
  · change (∃ h : x.1 ≠ e, x ∈ fibre ν e b₁ b₂) ↔ ∃ h : x.1 ≠ e, x ∈ ν
    have hmem := fibre_mem_of_ne (ν := ν) (e := e) (i := x.1) (c := x.2)
      (b₁ := b₁) (b₂ := b₂) hx
    constructor <;> rintro ⟨h, hxρ⟩ <;> refine ⟨h, ?_⟩
    · exact hmem.1 hxρ
    · exact hmem.2 hxρ

/-- Reconstruct a configuration from its off-`e` restriction and its two bits
at `e`. -/
theorem fibre_inflate_offEdge (ν : Set (ι × Bool)) (e : ι) :
    fibre (inflate (offEdge e ν)) e (bit ν (e, false)) (bit ν (e, true)) = ν := by
  ext x
  by_cases hx : x.1 = e
  · obtain ⟨i, c⟩ := x
    simp only at hx
    subst i
    cases c
    · rw [fibre_fst]
      exact bit_eq_true
    · rw [fibre_snd]
      exact bit_eq_true
  · rw [fibre_mem_of_ne hx]
    constructor
    · rintro ⟨_, h⟩
      exact h
    · intro h
      exact ⟨hx, h⟩

/-- The finite-configuration space is the product of an off-edge restriction
and the four possibilities for the two copies at `e`. -/
noncomputable def fibreEquiv (e : ι) :
    Set (OffEdge e) × Bool × Bool ≃ Set (ι × Bool) where
  toFun z := fibre (inflate z.1) e z.2.1 z.2.2
  invFun ν := (offEdge e ν, bit ν (e, false), bit ν (e, true))
  left_inv z := by
    obtain ⟨ρ, b₁, b₂⟩ := z
    simp only [offEdge_fibre_inflate, bit_fibre_fst, bit_fibre_snd]
  right_inv ν := fibre_inflate_offEdge ν e

/-- The two coordinates at `e`, indexed by their copy bit. -/
def coordEquiv (e : ι) : Bool ≃ {x : ι × Bool // x.1 = e} where
  toFun b := ⟨(e, b), rfl⟩
  invFun x := x.1.2
  left_inv b := rfl
  right_inv x := by
    obtain ⟨⟨i, b⟩, hi⟩ := x
    simp only at hi
    subst i
    rfl

/-- The part of an atom's Bernoulli weight coming from coordinates away
from `e`. -/
noncomputable def offWeight [Fintype ι] (q : ι → unitInterval) (e : ι)
    (ρ : Set (OffEdge e)) : ℝ≥0∞ := by
  classical
  exact ∏ x : OffEdge e, wt (twoProfile q) (x : ι × Bool) (bitOf (inflate ρ) (x : ι × Bool))

@[simp] theorem bitOf_fibre_inflate_off {e : ι} (ρ : Set (OffEdge e)) (b₁ b₂ : Bool)
    (x : OffEdge e) :
    bitOf (fibre (inflate ρ) e b₁ b₂) (x : ι × Bool) = bitOf (inflate ρ) (x : ι × Bool) := by
  apply bitOf_congr
  exact fibre_mem_of_ne x.2

@[simp] theorem bitOf_fibre_inflate_fst {e : ι} (ρ : Set (OffEdge e)) (b₁ b₂ : Bool) :
    bitOf (fibre (inflate ρ) e b₁ b₂) (e, false) = b₁ := by
  cases b₁
  · exact bitOf_eq_false.2 (by simp)
  · exact bitOf_eq_true.2 (by simp)

@[simp] theorem bitOf_fibre_inflate_snd {e : ι} (ρ : Set (OffEdge e)) (b₁ b₂ : Bool) :
    bitOf (fibre (inflate ρ) e b₁ b₂) (e, true) = b₂ := by
  cases b₂
  · exact bitOf_eq_false.2 (by simp)
  · exact bitOf_eq_true.2 (by simp)

/-- Exact atom-weight factorization on the four-way fibre. -/
theorem prodBernoulli_singleton_fibre [Fintype ι] (q : ι → unitInterval) (e : ι)
    (ρ : Set (OffEdge e)) (b₁ b₂ : Bool) :
    prodBernoulli (twoProfile q) {fibre (inflate ρ) e b₁ b₂} =
      (wt q e b₁ * wt q e b₂) * offWeight q e ρ := by
  classical
  let f : ι × Bool → ℝ≥0∞ := fun x => wt (twoProfile q) x (bitOf (fibre (inflate ρ) e b₁ b₂) x)
  have hsplit := Fintype.prod_subtype_mul_prod_subtype (fun x : ι × Bool => x.1 = e) f
  have hOn : (∏ x : {x : ι × Bool // x.1 = e}, f x) = wt q e b₁ * wt q e b₂ := by
    rw [← (coordEquiv e).prod_comp (fun x : {x : ι × Bool // x.1 = e} => f x)]
    simp [f, coordEquiv, wt_twoProfile_eq, mul_comm]
  have hOff : (∏ x : OffEdge e, f x) = offWeight q e ρ := by
    unfold offWeight
    apply Finset.prod_congr rfl
    intro x hx
    simp only [f, bitOf_fibre_inflate_off]
  rw [prodBernoulli_singleton, ← hsplit, hOn, hOff]

open Classical in
/-- Finite product-law mass as a sum of atom masses. -/
theorem prodBernoulli_eq_sum_ite [Fintype ι] (q : ι → unitInterval)
    (D : Set (Set (ι × Bool))) :
    prodBernoulli (twoProfile q) D =
      ∑ ν : Set (ι × Bool), if ν ∈ D then prodBernoulli (twoProfile q) {ν} else 0 := by
  classical
  rw [measure_eq_sum_filter]
  simp only [Finset.sum_filter]

open Classical in
/-- Pull an off-edge weight outside a four-bit sum. -/
theorem sum_fibre_atom_factor [Fintype ι] (q : ι → unitInterval) (e : ι)
    (ρ : Set (OffEdge e)) (P : Bool → Bool → Prop) :
    (∑ b₁ : Bool, ∑ b₂ : Bool,
        if P b₁ b₂ then (wt q e b₁ * wt q e b₂) * offWeight q e ρ else 0) =
      offWeight q e ρ * ∑ b₁ : Bool, ∑ b₂ : Bool,
        if P b₁ b₂ then wt q e b₁ * wt q e b₂ else 0 := by
  classical
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b₁ hb₁
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b₂ hb₂
  by_cases hP : P b₁ b₂ <;> simp [hP, mul_comm]

/-- **One complete deepest-`S` induction step for arbitrary finite decision
trees.** Changing a deepest `S` node to its complement decreases the actual
joint mass. Freshness is exactly the source's no-repeated-edge condition. -/
theorem prodBernoulli_joint_flip_le [Finite ι] {t : FiniteTree ι}
    {p : List (Bool × Bool)} {e : ι} (hf : WellFormed t) (hd : DeepestAt t p e)
    (q : ι → unitInterval) {A B : Set (Set ι)} (hA : IsUpperSet A) (hB : IsUpperSet B) :
    prodBernoulli (twoProfile q) (joint (flipClassAt t p) A B) ≤
      prodBernoulli (twoProfile q) (joint t A B) := by
  classical
  let _ := Fintype.ofFinite ι
  rw [prodBernoulli_eq_sum_ite, prodBernoulli_eq_sum_ite]
  rw [← (fibreEquiv e).sum_comp
      (fun ν => if ν ∈ joint (flipClassAt t p) A B then prodBernoulli (twoProfile q) {ν} else 0),
    ← (fibreEquiv e).sum_comp
      (fun ν => if ν ∈ joint t A B then prodBernoulli (twoProfile q) {ν} else 0)]
  simp only [fibreEquiv, Equiv.coe_fn_mk, Fintype.sum_prod_type]
  apply Finset.sum_le_sum
  intro ρ hρ
  simp_rw [prodBernoulli_singleton_fibre]
  by_cases hpath : Follows t p (inflate ρ)
  · rw [sum_fibre_atom_factor, sum_fibre_atom_factor]
    exact mul_le_mul_right (fibre_flip_weighted_le hf hd hpath q hA hB) _
  · have heq (b₁ b₂ : Bool) :
        fibre (inflate ρ) e b₁ b₂ ∈ joint (flipClassAt t p) A B ↔
          fibre (inflate ρ) e b₁ b₂ ∈ joint t A B := by
      apply mem_joint_flip_of_not_follows
      intro hfib
      exact hpath (follows_of_fibre hf hd hfib)
    simp only [heq]
    exact le_rfl

/-! ### Iterating the deepest-node step -/

theorem exists_deepest_of_not_allCompl {t : FiniteTree ι} (h : ¬ AllCompl t) :
    ∃ p : List (Bool × Bool), ∃ e : ι, DeepestAt t p e := by
  induction t with
  | stop => exact (h trivial).elim
  | node e c k ih =>
      by_cases hk : ∀ b₁ b₂, AllCompl (k b₁ b₂)
      · by_cases hc : c = true
        · exact ⟨[], e, k, by subst c; rfl, hk⟩
        · exact (h ⟨Bool.eq_false_of_not_eq_true hc, hk⟩).elim
      · push Not at hk
        obtain ⟨b₁, b₂, hk⟩ := hk
        obtain ⟨p, f, k', hs, hk'⟩ := ih b₁ b₂ hk
        exact ⟨(b₁, b₂) :: p, f, k', hs, hk'⟩

theorem sCount_eq_zero_iff {t : FiniteTree ι} : sCount t = 0 ↔ AllCompl t := by
  induction t with
  | stop => simp [sCount, AllCompl]
  | node e c k ih =>
      cases c <;> simp [sCount, AllCompl, ih]
      tauto

/-- A class change at a deepest path reduces the number of `S` nodes by
exactly one. -/
theorem sCount_flipClassAt_add_one {t : FiniteTree ι} {p : List (Bool × Bool)} {e : ι}
    (hd : DeepestAt t p e) : sCount (flipClassAt t p) + 1 = sCount t := by
  induction p generalizing t with
  | nil =>
      obtain ⟨k, hs, hk⟩ := hd
      simp only [subtree] at hs
      subst t
      simp [sCount, flipClassAt]
      omega
  | cons b p ih =>
      obtain ⟨a₁, a₂⟩ := b
      cases t with
      | stop => simp [DeepestAt, subtree] at hd
      | node f c k =>
          change DeepestAt (k a₁ a₂) p e at hd
          have hrec := ih hd
          cases a₁ <;> cases a₂ <;> cases c <;>
            simp [sCount, flipClassAt] <;> omega

/-- The all-complement base case is an equality, with the same normalization
as Gladkov's Theorem 3.2. -/
theorem prodBernoulli_joint_of_allCompl [Finite ι] (t : FiniteTree ι)
    (ht : AllCompl t) (q : ι → unitInterval) (A B : Set (Set ι)) :
    prodBernoulli (twoProfile q) (joint t A B) = prodBernoulli q A * prodBernoulli q B := by
  have hjoint : joint t A B = {ν | copy false ν ∈ A ∧ copy true ν ∈ B} := by
    ext ν
    simp [joint, allCompl_evalFirst ht]
  rw [hjoint]
  simpa [amalFirst, amalSecond, copy] using
    (amalgam_indep q (Set.univ : Set ι)
      (MeasurableSet.of_discrete : MeasurableSet A)
      (MeasurableSet.of_discrete : MeasurableSet B))

/-- **Decision-tree Harris--Kleitman inequality for arbitrary finite four-way
trees.** This is the finite-graph statement of Gladkov, Theorem 3.2, including
the exact `μ(A)μ(B)` normalization. -/
theorem prodBernoulli_finiteTree_hk_aux [Finite ι] (q : ι → unitInterval)
    {A B : Set (Set ι)} (hA : IsUpperSet A) (hB : IsUpperSet B) :
    ∀ n : ℕ, ∀ t : FiniteTree ι, sCount t = n → WellFormed t →
      prodBernoulli q A * prodBernoulli q B ≤
        prodBernoulli (twoProfile q) (joint t A B) := by
  intro n
  induction n with
  | zero =>
      intro t hn hf
      have ht : AllCompl t := sCount_eq_zero_iff.1 hn
      rw [prodBernoulli_joint_of_allCompl t ht]
  | succ n ih =>
      intro t hn hf
      have hnot : ¬ AllCompl t := by
        intro ht
        have hz : sCount t = 0 := sCount_eq_zero_iff.2 ht
        omega
      obtain ⟨p, e, hd⟩ := exists_deepest_of_not_allCompl hnot
      have hcount : sCount (flipClassAt t p) = n := by
        have hs := sCount_flipClassAt_add_one hd
        omega
      exact (ih (flipClassAt t p) hcount (fresh_flipClassAt hf p)).trans
        (prodBernoulli_joint_flip_le hf hd q hA hB)

/-- Arbitrary finite-tree decision-tree HK, without exposing the induction
count in the final statement. -/
theorem prodBernoulli_finiteTree_hk [Finite ι] (t : FiniteTree ι) (hf : WellFormed t)
    (q : ι → unitInterval) {A B : Set (Set ι)} (hA : IsUpperSet A) (hB : IsUpperSet B) :
    prodBernoulli q A * prodBernoulli q B ≤
      prodBernoulli (twoProfile q) (joint t A B) :=
  prodBernoulli_finiteTree_hk_aux q hA hB (sCount t) t rfl hf

/-- A depth-two adaptive tree with both an ancestor and a descendant assigned
to `S`; it is not one of the previously handled root-complement list trees. -/
def adaptiveDeepTree : FiniteTree (Fin 3) :=
  node 0 true (fun b₁ _ =>
    if b₁ = true then leaf 1 true else leaf 2 false)

theorem adaptiveDeepTree_wellFormed : WellFormed adaptiveDeepTree := by
  refine ⟨by simp, ?_⟩
  intro b₁ b₂
  by_cases hb : b₁ = true <;> simp [Fresh, hb]

example : sCount adaptiveDeepTree = 3 := by decide

/-- A concrete nondegenerate run: the root and its second queried edge are
both in the revealed set. -/
example (ν : Set (Fin 3 × Bool)) (h₀ : bit ν (0, false) = true) :
    evalSet adaptiveDeepTree ν = insert 0 (insert 1 (∅ : Set (Fin 3))) := by
  simp [evalSet, adaptiveDeepTree, h₀]

/-- The general theorem applies to this deeper adaptive tree with its original
carrier and normalization. -/
example (q : Fin 3 → unitInterval) {A B : Set (Set (Fin 3))}
    (hA : IsUpperSet A) (hB : IsUpperSet B) :
    prodBernoulli q A * prodBernoulli q B ≤
      prodBernoulli (twoProfile q) (joint adaptiveDeepTree A B) :=
  prodBernoulli_finiteTree_hk adaptiveDeepTree adaptiveDeepTree_wellFormed q hA hB

end FiniteTree
end PercLib.GladkovAmalgam

set_option linter.hashCommand false

#print axioms PercLib.GladkovAmalgam.FiniteTree.evalFirst_original_fibre
#print axioms PercLib.GladkovAmalgam.FiniteTree.evalFirst_flip_fibre
#print axioms PercLib.GladkovAmalgam.FiniteTree.fibre_flip_weighted_le
#print axioms PercLib.GladkovAmalgam.FiniteTree.prodBernoulli_joint_flip_le
#print axioms PercLib.GladkovAmalgam.FiniteTree.sCount_flipClassAt_add_one
#print axioms PercLib.GladkovAmalgam.FiniteTree.prodBernoulli_finiteTree_hk
