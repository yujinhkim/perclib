/-
Integration source: `.ultramath/smx9xhkmx/m4/I521M4/TreeLinearity.lean`.
Production base: 02feb43807cc159ad3ae2fb37bae8b8dfab7a480; Lean 4.35.0.
Remaining source/maths inputs stay explicit at their conditional scope.
-/

module

public import PercLib.CriticalLRP.LevyAnalysis.I521.PolynomialAssembly.Expansion

/-!
# Structural and analytic linearity of signed source-tree diagrams

The global/tree-choice reindexing is proved through actual leaf positions. It
therefore also works when a polynomial support, and hence a choice type, is
empty. The analytic expansion uses only the stated inner and outer real
integrability of supporting monomials.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

attribute [local instance] Classical.propDecidable Classical.decEq

open MeasureTheory Filter Finset
open scoped BigOperators Topology

namespace PercLib.CriticalLRP.I521

open PercLib.CriticalLRP
open PercLib.CriticalLRP.TreeExpansion

/-- Signed subtree weights depend only on tests at their actual leaves. -/
theorem SignedDiagram.subtreeWeight_congr {ι E : Type} [MeasurableSpace E]
    (μ : Measure E) (G : E → E → ℝ) {φ ψ : ι → E → ℝ}
    (t : RTree ι) (h : ∀ i ∈ t.leaves, φ i = ψ i) (x : ι → E) (v : E) :
    subtreeWeight μ G φ t x v = subtreeWeight μ G ψ t x v := by
  induction t generalizing φ ψ v with
  | leaf i =>
      have hi : φ i = ψ i := h i (by simp)
      simp [subtreeWeight_leaf, hi]
  | node l r ihl ihr =>
      simp only [subtreeWeight_node]
      apply integral_congr_ae
      filter_upwards [] with w
      rw [ihl (fun i hi => h i (by simp [RTree.leaves_node, hi])),
        ihr (fun i hi => h i (by simp [RTree.leaves_node, hi]))]

/-- The left-branch formula for a tree-structured test family. -/
theorem treeChoiceTest_node_left {ι E : Type} [DecidableEq ι]
    (κ : ι → Type) (base : ι → E → ℝ) (test : (i : ι) → κ i → E → ℝ)
    {l r : RTree ι} (q : TreeChoice κ (.node l r)) {i : ι}
    (hi : i ∈ l.leaves) :
    treeChoiceTest κ base test (.node l r) q i =
      treeChoiceTest κ base test l q.1 i := by
  simp [treeChoiceTest, hi]

/-- The right-branch formula, using nodup to exclude a duplicate left label. -/
theorem treeChoiceTest_node_right {ι E : Type} [DecidableEq ι]
    (κ : ι → Type) (base : ι → E → ℝ) (test : (i : ι) → κ i → E → ℝ)
    {l r : RTree ι} (hdisj : l.leaves.Disjoint r.leaves)
    (q : TreeChoice κ (.node l r)) {i : ι} (hi : i ∈ r.leaves) :
    treeChoiceTest κ base test (.node l r) q i =
      treeChoiceTest κ base test r q.2 i := by
  have hnot : i ∉ l.leaves := fun hil => hdisj hil hi
  simp [treeChoiceTest, hnot, hi]

/-- A global choice has the expected value at every actual leaf. -/
theorem globalTreeChoice_eq_of_eq_at_mem {ι : Type} (κ : ι → Type)
    {ρ τ : (i : ι) → κ i} (t : RTree ι)
    (h : globalTreeChoice κ ρ t = globalTreeChoice κ τ t)
    {i : ι} (hi : i ∈ t.leaves) : ρ i = τ i := by
  induction t with
  | leaf j =>
      simp only [RTree.leaves_leaf, List.mem_singleton] at hi
      subst i
      exact h
  | node l r ihl ihr =>
      have hl : globalTreeChoice κ ρ l = globalTreeChoice κ τ l :=
        congrArg Prod.fst h
      have hr : globalTreeChoice κ ρ r = globalTreeChoice κ τ r :=
        congrArg Prod.snd h
      rw [RTree.leaves_node] at hi
      rcases List.mem_append.mp hi with hi | hi
      · exact ihl hl hi
      · exact ihr hr hi

/-- Restriction of a global choice commutes with reading a leaf. -/
theorem leafChoiceAt_globalTreeChoice {ι : Type} (κ : ι → Type)
    (ρ : (i : ι) → κ i) (t : RTree ι) (p : RTree.LeafPos t) :
    leafChoiceAt κ t (globalTreeChoice κ ρ t) p = ρ (RTree.leafOfPos t p) := by
  induction t with
  | leaf i => cases p; rfl
  | node l r ihl ihr =>
      cases p with
      | inl p => exact ihl p
      | inr p => exact ihr p

/-- Equality of tree choices can be checked at all actual leaf positions. -/
theorem treeChoice_ext_at {ι : Type} (κ : ι → Type) (t : RTree ι)
    {q q' : TreeChoice κ t}
    (h : ∀ p : RTree.LeafPos t, leafChoiceAt κ t q p = leafChoiceAt κ t q' p) :
    q = q' := by
  induction t with
  | leaf i => exact h PUnit.unit
  | node l r ihl ihr =>
      apply Prod.ext
      · exact ihl (fun p => h (Sum.inl p))
      · exact ihr (fun p => h (Sum.inr p))

/-- A global choice is determined by its values at a fully labelled tree. -/
theorem globalTreeChoice_injective_of_fullyLabelled {ι : Type}
    [Fintype ι] (κ : ι → Type) {t : RTree ι} (ht : RTree.FullyLabelled t) :
    Function.Injective (fun ρ : (i : ι) → κ i => globalTreeChoice κ ρ t) := by
  intro ρ τ h
  funext i
  exact globalTreeChoice_eq_of_eq_at_mem κ t h
    (RTree.mem_leaves_of_fullyLabelled ht i)

/-- Every tree-structured choice on a fully labelled tree is the restriction of
one global choice, including when some `κ i` is empty. -/
theorem globalTreeChoice_surjective_of_fullyLabelled {ι : Type}
    [Fintype ι] (κ : ι → Type) {t : RTree ι} (ht : RTree.FullyLabelled t) :
    Function.Surjective (fun ρ : (i : ι) → κ i => globalTreeChoice κ ρ t) := by
  intro q
  let e : RTree.LeafPos t ≃ ι := Equiv.ofBijective (RTree.leafOfPos t)
    ⟨RTree.leafOfPos_injective ht.1,
      fun i => RTree.exists_leafOfPos t i (RTree.mem_leaves_of_fullyLabelled ht i)⟩
  let qLeaves : (p : RTree.LeafPos t) → κ (RTree.leafOfPos t p) :=
    fun p => leafChoiceAt κ t q p
  let ρ : (i : ι) → κ i := Equiv.piCongrLeft κ e qLeaves
  refine ⟨ρ, treeChoice_ext_at κ t ?_⟩
  intro p
  rw [leafChoiceAt_globalTreeChoice]
  change ρ (e p) = qLeaves p
  exact Equiv.piCongrLeft_apply_apply κ e qLeaves p

/-- A fully labelled tree has a canonical global/tree-choice equivalence, used
locally to reindex finite sums. -/
theorem nonempty_globalTreeChoiceEquiv {ι : Type} [Fintype ι]
    (κ : ι → Type) {t : RTree ι} (ht : RTree.FullyLabelled t) :
    Nonempty (((i : ι) → κ i) ≃ TreeChoice κ t) :=
  ⟨Equiv.ofBijective (fun ρ => globalTreeChoice κ ρ t)
    ⟨globalTreeChoice_injective_of_fullyLabelled κ ht,
      globalTreeChoice_surjective_of_fullyLabelled κ ht⟩⟩

/-- The tests obtained by restricting a global choice agree on every leaf. -/
theorem treeChoiceTest_globalTreeChoice {ι E : Type} [DecidableEq ι]
    (κ : ι → Type) (base : ι → E → ℝ) (test : (i : ι) → κ i → E → ℝ)
    (ρ : (i : ι) → κ i) (t : RTree ι) {i : ι} (hi : i ∈ t.leaves) :
    treeChoiceTest κ base test t (globalTreeChoice κ ρ t) i = test i (ρ i) := by
  induction t with
  | leaf j =>
      simp only [RTree.leaves_leaf, List.mem_singleton] at hi
      subst i
      simp [treeChoiceTest, globalTreeChoice]
  | node l r ihl ihr =>
      change treeChoiceTest κ base test (.node l r)
        (globalTreeChoice κ ρ l, globalTreeChoice κ ρ r) i = test i (ρ i)
      rw [RTree.leaves_node] at hi
      rcases List.mem_append.mp hi with hi | hi
      · simp [treeChoiceTest, hi, ihl hi]
      · by_cases hil : i ∈ l.leaves
        · simp [treeChoiceTest, hil, ihl hil]
        · simp [treeChoiceTest, hil, hi, ihr hi]

/-- Scalar coefficients of a global choice, indexed by actual leaf positions. -/
theorem treeChoiceCoeff_globalTreeChoice_leaves {ι : Type} (κ : ι → Type)
    (coeff : (i : ι) → κ i → ℝ) (ρ : (i : ι) → κ i) (t : RTree ι) :
    treeChoiceCoeff κ coeff t (globalTreeChoice κ ρ t) =
      ∏ p : RTree.LeafPos t, coeff (RTree.leafOfPos t p) (ρ (RTree.leafOfPos t p)) := by
  induction t with
  | leaf i => simp [treeChoiceCoeff, globalTreeChoice, RTree.leafOfPos, RTree.card_leafPos,
        RTree.numLeaves]
  | node l r ihl ihr =>
      change treeChoiceCoeff κ coeff l (globalTreeChoice κ ρ l) *
        treeChoiceCoeff κ coeff r (globalTreeChoice κ ρ r) = _
      rw [ihl, ihr]
      let f : RTree.LeafPos (.node l r) → ℝ := fun p =>
        coeff (RTree.leafOfPos (.node l r) p) (ρ (RTree.leafOfPos (.node l r) p))
      change (∏ p : RTree.LeafPos l, f (Sum.inl p)) *
        (∏ p : RTree.LeafPos r, f (Sum.inr p)) = ∏ p, f p
      exact (Fintype.prod_sum_type f).symm

/-- On a fully labelled tree the scalar coefficient is the global finite product. -/
theorem treeChoiceCoeff_globalTreeChoice {ι : Type} [Fintype ι]
    (κ : ι → Type) (coeff : (i : ι) → κ i → ℝ) (ρ : (i : ι) → κ i)
    {t : RTree ι} (ht : RTree.FullyLabelled t) :
    treeChoiceCoeff κ coeff t (globalTreeChoice κ ρ t) = ∏ i, coeff i (ρ i) := by
  rw [treeChoiceCoeff_globalTreeChoice_leaves]
  let e : RTree.LeafPos t ≃ ι := Equiv.ofBijective (RTree.leafOfPos t)
    ⟨RTree.leafOfPos_injective ht.1,
      fun i => RTree.exists_leafOfPos t i (RTree.mem_leaves_of_fullyLabelled ht i)⟩
  exact e.prod_comp (fun i => coeff i (ρ i))

/-- A finite expanded test at every leaf expands the complete signed subtree
weight. No equality or integrality of the expanded test itself is assumed. -/
theorem SignedDiagram.subtreeWeight_expansion {ι E : Type} [MeasurableSpace E]
    [DecidableEq ι] (μ : Measure E) (G : E → E → ℝ) (κ : ι → Type)
    [(i : ι) → Fintype (κ i)] (base expanded : ι → E → ℝ)
    (test : (i : ι) → κ i → E → ℝ) (coeff : (i : ι) → κ i → ℝ)
    (t : RTree ι) (ht : t.leaves.Nodup)
    (hinner : TreeExpansionInnerIntegrable μ G κ base test t)
    (hexpand : ∀ i y, expanded i y = ∑ k : κ i, coeff i k * test i k y)
    (x : ι → E) (v : E) :
    subtreeWeight μ G expanded t x v =
      ∑ q : TreeChoice κ t, treeChoiceCoeff κ coeff t q *
        subtreeWeight μ G (treeChoiceTest κ base test t q) t x v := by
  induction t generalizing v with
  | leaf i =>
      simp only [subtreeWeight_leaf, treeChoiceCoeff, treeChoiceTest, Function.update_self]
      rw [hexpand, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      ring
  | node l r ihl ihr =>
      rw [RTree.leaves_node] at ht
      obtain ⟨hl, hr, hdisj⟩ := List.nodup_append.mp ht
      rcases hinner with ⟨hinnerl, hinnerr, hint⟩
      simp only [subtreeWeight_node]
      calc
        (∫ w, G v w * subtreeWeight μ G expanded l x w *
            subtreeWeight μ G expanded r x w ∂μ) =
            ∫ w, ∑ q : TreeChoice κ (.node l r),
              treeChoiceCoeff κ coeff (.node l r) q *
                (G v w * subtreeWeight μ G (treeChoiceTest κ base test l q.1) l x w *
                  subtreeWeight μ G (treeChoiceTest κ base test r q.2) r x w) ∂μ := by
          apply integral_congr_ae
          filter_upwards [] with w
          rw [ihl hl hinnerl, ihr hr hinnerr]
          simp only [TreeChoice, treeChoiceCoeff, Fintype.sum_prod_type]
          trans (∑ ql : TreeChoice κ l, treeChoiceCoeff κ coeff l ql *
            subtreeWeight μ G (treeChoiceTest κ base test l ql) l x w) *
            (∑ qr : TreeChoice κ r, G v w * (treeChoiceCoeff κ coeff r qr *
              subtreeWeight μ G (treeChoiceTest κ base test r qr) r x w))
          · rw [← Finset.mul_sum]
            ring
          · rw [Finset.sum_mul_sum]
            apply Finset.sum_congr rfl
            intro ql hql
            apply Finset.sum_congr rfl
            intro qr hqr
            ring
        _ = ∑ q : TreeChoice κ (.node l r),
              ∫ w, treeChoiceCoeff κ coeff (.node l r) q *
                (G v w * subtreeWeight μ G (treeChoiceTest κ base test l q.1) l x w *
                  subtreeWeight μ G (treeChoiceTest κ base test r q.2) r x w) ∂μ := by
          apply integral_finsetSum
          intro q hq
          exact (hint x v q).const_mul (treeChoiceCoeff κ coeff (.node l r) q)
        _ = ∑ q : TreeChoice κ (.node l r),
              treeChoiceCoeff κ coeff (.node l r) q *
                ∫ w, (G v w * subtreeWeight μ G (treeChoiceTest κ base test l q.1) l x w *
                  subtreeWeight μ G (treeChoiceTest κ base test r q.2) r x w) ∂μ := by
          apply Finset.sum_congr rfl
          intro q hq
          rw [integral_const_mul]
        _ = ∑ q : TreeChoice κ (.node l r),
              treeChoiceCoeff κ coeff (.node l r) q *
                ∫ w, G v w *
                  subtreeWeight μ G (treeChoiceTest κ base test (.node l r) q) l x w *
                  subtreeWeight μ G (treeChoiceTest κ base test (.node l r) q) r x w ∂μ := by
          apply Finset.sum_congr rfl
          intro q hq
          congr 1
          apply integral_congr_ae
          filter_upwards [] with w
          have hdisj' : l.leaves.Disjoint r.leaves := by
            intro a ha hb
            exact hdisj a ha a hb rfl
          rw [SignedDiagram.subtreeWeight_congr μ G l
            (fun i hi => treeChoiceTest_node_left κ base test q hi),
            SignedDiagram.subtreeWeight_congr μ G r
              (fun i hi => treeChoiceTest_node_right κ base test hdisj' q hi)]

/-- Exact finite branching count: a choice consists of one supporting term at
each actual leaf. Empty polynomial supports make the product zero as required. -/
theorem card_treeChoice {ι : Type} (κ : ι → Type)
    [(i : ι) → Fintype (κ i)] (t : RTree ι) :
    Fintype.card (TreeChoice κ t) =
      ∏ p : RTree.LeafPos t, Fintype.card (κ (RTree.leafOfPos t p)) := by
  induction t with
  | leaf i =>
      change Fintype.card (κ i) = ∏ _p : PUnit, Fintype.card (κ i)
      simp
  | node l r ihl ihr =>
      change Fintype.card (TreeChoice κ l × TreeChoice κ r) = _
      rw [Fintype.card_prod, ihl, ihr]
      let f : RTree.LeafPos (.node l r) → ℕ := fun p =>
        Fintype.card (κ (RTree.leafOfPos (.node l r) p))
      change (∏ p : RTree.LeafPos l, f (Sum.inl p)) *
        (∏ p : RTree.LeafPos r, f (Sum.inr p)) = ∏ p, f p
      exact (Fintype.prod_sum_type f).symm

/-- The global and tree-structured polynomial expansion types have the same
finite cardinality on every fully labelled tree. -/
theorem card_polynomialChoice_treeChoice {d : ℕ} {ι : Type} [Fintype ι]
    (P : ι → SourcePolynomial d) {t : RTree ι} (ht : RTree.FullyLabelled t) :
    Fintype.card (PolynomialChoice P) =
      Fintype.card (TreeChoice (fun i => (P i).support) t) := by
  let e : PolynomialChoice P ≃ TreeChoice (fun i => (P i).support) t :=
    Equiv.ofBijective (fun ρ => globalTreeChoice (fun i => (P i).support) ρ t)
      ⟨globalTreeChoice_injective_of_fullyLabelled (fun i => (P i).support) ht,
        globalTreeChoice_surjective_of_fullyLabelled (fun i => (P i).support) ht⟩
  exact Fintype.card_congr e

end PercLib.CriticalLRP.I521
