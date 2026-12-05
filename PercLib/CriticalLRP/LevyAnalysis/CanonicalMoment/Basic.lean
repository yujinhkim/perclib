module

public import PercLib.CriticalLRP.TreeExpansion.AtlasRealization.Canonical.Transversal
public import PercLib.CriticalLRP.TreeExpansion.AtlasRealization.ExactCount.Exact

/-!
# The labelled-tree diagram in source formula (I.1.11)

The source tree with root leaf `0` and `n` further labelled leaves is encoded by a
non-plane rooted binary tree on `Fin n`.  The root-parent edge is retained: a leaf
contributes `G v (x a) * φ a (x a)`, and a binary node integrates its root position
with the three incident edge/subtree factors.  This is the continuum analogue of
`TreeExpansion.RTree.wtL`.

The main identities below are combinatorial and measure-theoretic statements about
the diagram side of (I.1.11).  They do not construct the canonical excursion measure
or assert that its moments equal these diagrams.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal BigOperators NNReal

namespace PercLib.CriticalLRP.Orchestration.I111

open PercLib.CriticalLRP.TreeExpansion

variable {E : Type*} [MeasurableSpace E]
variable (μ : Measure E) {n : ℕ}
variable (G : E → E → ℝ≥0∞) (φ : Fin n → E → ℝ≥0∞)

/-- The continuum weight of a rooted labelled subtree, including the edge joining its
root to the supplied parent position `v`.  Every non-root labelled leaf carries its
source test function. -/
def subtreeWeight (μ : Measure E) (G : E → E → ℝ≥0∞)
    (φ : Fin n → E → ℝ≥0∞) : RTree (Fin n) → (Fin n → E) → E → ℝ≥0∞
  | .leaf a, x, v => G v (x a) * φ a (x a)
  | .node l r, x, v => ∫⁻ w, G v w * subtreeWeight μ G φ l x w *
      subtreeWeight μ G φ r x w ∂μ

@[simp] theorem subtreeWeight_leaf (a : Fin n) (x : Fin n → E) (v : E) :
    subtreeWeight μ G φ (.leaf a) x v = G v (x a) * φ a (x a) := rfl

@[simp] theorem subtreeWeight_node (l r : RTree (Fin n)) (x : Fin n → E) (v : E) :
    subtreeWeight μ G φ (.node l r) x v =
      ∫⁻ w, G v w * subtreeWeight μ G φ l x w * subtreeWeight μ G φ r x w ∂μ := rfl

section Rooted

variable [Zero E]

/-- The diagram attached to one labelled plane presentation of a source tree.  The
root leaf is pinned at `x₀ = 0`; all other leaf positions are integrated with the
product Haar measure and all internal positions occur in `subtreeWeight`. -/
def treeDiagram (t : RTree (Fin n)) : ℝ≥0∞ :=
  ∫⁻ x, subtreeWeight μ G φ t x 0 ∂Measure.pi (fun _ : Fin n => μ)

omit [Zero E] in
/-- Exchanging children does not change a subtree diagram.  No measurability or
finiteness premise is needed: only commutativity of products in `ℝ≥0∞` is used. -/
theorem subtreeWeight_eq_of_mem_swapFiber (t : RTree (Fin n)) :
    ∀ {t' : RTree (Fin n)}, t' ∈ RTree.swapFiber t → ∀ (x : Fin n → E) (v : E),
      subtreeWeight μ G φ t' x v = subtreeWeight μ G φ t x v := by
  induction t with
  | leaf a =>
      intro t' h x v
      rw [RTree.swapFiber_leaf, Finset.mem_singleton] at h
      subst t'
      rfl
  | node l r ihl ihr =>
      intro t' h x v
      rw [RTree.swapFiber_node] at h
      rcases Finset.mem_union.mp h with h | h
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h
        obtain ⟨hl, hr⟩ := Finset.mem_product.mp hp
        simp only [subtreeWeight_node]
        exact lintegral_congr fun w => by rw [ihl hl x w, ihr hr x w]
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
        simp only [subtreeWeight_node]
        exact lintegral_congr fun w => by rw [ihl h1 x w, ihr h2 x w]; ac_rfl

/-- A source diagram depends only on the non-plane child-swap class, not on its plane
presentation. -/
theorem treeDiagram_eq_of_mem_swapFiber {t t' : RTree (Fin n)}
    (h : t' ∈ RTree.swapFiber t) : treeDiagram μ G φ t' = treeDiagram μ G φ t := by
  apply lintegral_congr
  intro x
  exact subtreeWeight_eq_of_mem_swapFiber μ G φ t h x 0

/-- The sum of source diagrams over all fully labelled plane presentations. -/
def planeLabelledDiagramSum : ℝ≥0∞ :=
  ∑ t : RTree.LT (Fin n), treeDiagram μ G φ t.1

/-- The sum over isomorphism classes of non-plane labelled source trees, evaluated at
one chosen plane representative of each child-swap orbit. -/
def sourceClassDiagramSum : ℝ≥0∞ :=
  ∑ S ∈ (RTree.swapOrbits (Fin n)).attach,
    treeDiagram μ G φ (RTree.orbitRep (Fin n) S)

/-- The exact plane/non-plane multiplicity.  This is an equality, not the commonly
used plane-tree upper bound. -/
theorem planeLabelledDiagramSum_eq :
    planeLabelledDiagramSum μ G φ = (2 : ℝ≥0∞) ^ (n - 1) * sourceClassDiagramSum μ G φ := by
  unfold planeLabelledDiagramSum sourceClassDiagramSum
  rw [CanonAtlas.OrbitSum.sum_LT_eq_pow_mul_sum_transversal_ennreal _
    (fun t t' h => treeDiagram_eq_of_mem_swapFiber μ G φ h),
    CanonAtlas.OrbitSum.sum_transversal_eq_sum_orbits_ennreal]
  simp only [Fintype.card_fin]

/-- The diagrammatic right-hand side of source formula (I.1.11), with its printed
prefactor `2^(2n-2)` and its non-plane labelled tree class. -/
def canonicalMomentDiagram : ℝ≥0∞ :=
  (2 : ℝ≥0∞) ^ (2 * n - 2) * sourceClassDiagramSum μ G φ

/-- Reconciliation of the printed source prefactor with the plane labelled-tree
coding: forgetting plane order multiplies the diagram sum by exactly `2^(n-1)`. -/
theorem canonicalMomentDiagram_eq_plane :
    canonicalMomentDiagram μ G φ =
      (2 : ℝ≥0∞) ^ (n - 1) * planeLabelledDiagramSum μ G φ := by
  have hpow : (2 : ℝ≥0∞) ^ (2 * n - 2) =
      (2 : ℝ≥0∞) ^ (n - 1) * (2 : ℝ≥0∞) ^ (n - 1) := by
    rw [← pow_add]
    congr 1
    omega
  rw [canonicalMomentDiagram, planeLabelledDiagramSum_eq, hpow, mul_assoc]

/-- The one-leaf source formula has exactly one plane labelled tree and unit
prefactor. -/
theorem canonicalMomentDiagram_one (φ : Fin 1 → E → ℝ≥0∞) :
    canonicalMomentDiagram μ G φ = treeDiagram μ G φ RTree.theLT1.1 := by
  rw [canonicalMomentDiagram_eq_plane]
  simp only [Nat.reduceSub, pow_zero, one_mul]
  unfold planeLabelledDiagramSum
  apply Fintype.sum_eq_single RTree.theLT1
  intro t ht
  exact (ht (RTree.eq_theLT1 t)).elim

/-- With a locally measurable Green factor and test, the one-leaf diagram is the
literal single spatial integral `∫ G(0,x) φ₀(x)`.  This is a nonvacuity check for
both the root-parent edge and the product-Haar normalization. -/
theorem canonicalMomentDiagram_one_eq_lintegral (φ : Fin 1 → E → ℝ≥0∞)
    (hG : Measurable fun x => G 0 x) (hφ : Measurable (φ 0)) :
    canonicalMomentDiagram μ G φ = ∫⁻ x, G 0 x * φ 0 x ∂μ := by
  rw [canonicalMomentDiagram_one]
  have hmp := measurePreserving_piUnique (fun _ : Fin 1 => μ)
  have hcomp := hmp.lintegral_comp (f := fun x => G 0 x * φ 0 x) (hG.mul hφ)
  simpa [treeDiagram, RTree.theLT1, subtreeWeight, MeasurableEquiv.piUnique] using hcomp

/-- The source class has exactly `(2n-3)!!` members in production's double-factorial
encoding.  Here `n` is the number of non-root labelled leaves, so formula (I.1.11)
has `n+1` labelled leaves including the root leaf `0`. -/
theorem card_sourceClasses (hn : 1 ≤ n) :
    (RTree.swapOrbits (Fin n)).card = VolumeMoments.M (n - 1) :=
  RTree.card_swapOrbits_fin_eq_dfactorial n hn

end Rooted

section Formula

variable [TopologicalSpace E]

/-- A nonnegative compactly supported continuous real test, encoded without any
possible infinite value through `ℝ≥0`. -/
structure SourceTest (E : Type*) [TopologicalSpace E] where
  toFun : E → ℝ≥0
  continuous_toFun : Continuous toFun
  hasCompactSupport_toFun : HasCompactSupport toFun

/-- The carrier on which the canonical excursion measure lives: nonzero finite
measures.  The measure on this carrier need not itself be finite. -/
abbrev ExcursionCarrier (E : Type*) [MeasurableSpace E] :=
  {m : Measure E // m ≠ 0 ∧ IsFiniteMeasure m}

/-- Convert a tuple of source tests to the nonnegative extended-real leaf weights. -/
def testWeight {n : ℕ} (φ : Fin n → SourceTest E) : Fin n → E → ℝ≥0∞ :=
  fun i x => (φ i).toFun x

/-- Every source test has the measurability required by the product-Haar and
single-leaf evaluations. -/
theorem measurable_testWeight [BorelSpace E] {n : ℕ} (φ : Fin n → SourceTest E)
    (i : Fin n) : Measurable (testWeight φ i) :=
  (φ i).continuous_toFun.measurable.coe_nnreal_ennreal

/-- The left-hand side of (I.1.11): the `N`-integral of the product of the `n`
random integrals `μ[φᵢ]`. -/
def randomProductMoment (N : Measure (ExcursionCarrier E)) {n : ℕ}
    (φ : Fin n → SourceTest E) : ℝ≥0∞ :=
  ∫⁻ m, ∏ i, ∫⁻ x, testWeight φ i x ∂m.1 ∂N

variable [Zero E]

/-- The complete source formula (I.1.11), as a predicate on an arbitrary candidate
canonical measure.  No declaration below asserts that such an `N` exists or satisfies
this predicate; that remains the canonical-superprocess identity to be supplied. -/
def HasCanonicalMomentFormula (N : Measure (ExcursionCarrier E)) (μ : Measure E)
    (G : E → E → ℝ≥0∞) : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ φ : Fin n → SourceTest E,
    randomProductMoment N φ = canonicalMomentDiagram μ G (testWeight φ)

/-- The source formula is equivalently written over fully labelled plane trees with
coefficient `2^(n-1)`.  This is the exact plane-tree coding reconciliation for the
same candidate `N`, not a proof that a candidate satisfies either side. -/
theorem hasCanonicalMomentFormula_iff_plane (N : Measure (ExcursionCarrier E))
    (μ : Measure E) (G : E → E → ℝ≥0∞) :
    HasCanonicalMomentFormula N μ G ↔
      ∀ (n : ℕ), 1 ≤ n → ∀ φ : Fin n → SourceTest E,
        randomProductMoment N φ =
          (2 : ℝ≥0∞) ^ (n - 1) * planeLabelledDiagramSum μ G (testWeight φ) := by
  constructor
  · intro h n hn φ
    rw [← canonicalMomentDiagram_eq_plane μ G (testWeight φ)]
    exact h n hn φ
  · intro h n hn φ
    rw [canonicalMomentDiagram_eq_plane]
    exact h n hn φ

/-- In the one-leaf case, a candidate satisfying the source formula has exactly the
expected first Green moment on every actual compactly supported continuous test. -/
theorem randomProductMoment_one_of_hasCanonicalMomentFormula [BorelSpace E]
    (N : Measure (ExcursionCarrier E)) (μ : Measure E) (G : E → E → ℝ≥0∞)
    (hN : HasCanonicalMomentFormula N μ G) (φ : Fin 1 → SourceTest E)
    (hG : Measurable fun x => G 0 x) :
    randomProductMoment N φ = ∫⁻ x, G 0 x * testWeight φ 0 x ∂μ := by
  rw [hN 1 (by omega) φ]
  exact canonicalMomentDiagram_one_eq_lintegral μ G (testWeight φ) hG
    (measurable_testWeight φ 0)

end Formula

end PercLib.CriticalLRP.Orchestration.I111

end
