/-
Integration source: `.ultramath/smx9xhkmx/m4/I521M4/Defs.lean`.
Production base: 02feb43807cc159ad3ae2fb37bae8b8dfab7a480; Lean 4.35.0.
Remaining source/maths inputs stay explicit at their conditional scope.
-/

module

public import PercLib.CriticalLRP.LevyAnalysis.I521.MomentAssembly.Capstone

/-!
# Finite polynomial expansion data for I.5.21

The source polynomial class is `MvPolynomial (Fin d) ℝ`. A coordinate exponent
vector is represented by the existing multiset of linear forms. `TreeChoice`
gives a finite, possibly empty, expansion index at every recursive source tree.
The empty case is exactly a zero polynomial and gets no fictitious term.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

attribute [local instance] Classical.propDecidable Classical.decEq

open MeasureTheory Filter Finset
open scoped BigOperators Topology

namespace PercLib.CriticalLRP.I521

open PercLib.CriticalLRP
open PercLib.CriticalLRP.Orchestration
open PercLib.CriticalLRP.TreeExpansion

/-- Canonical finite instance for fully labelled trees on a finite label type. -/
@[instance_reducible] noncomputable instance rTreeLTFintype {ι : Type} [Fintype ι] :
    Fintype (RTree.LT ι) := Fintype.ofEquiv
  (RTree.LT (Fin (Fintype.card ι))) (RTree.LTEquiv (Fintype.equivFin ι)).symm

/-- The source class of real polynomials in the coordinates of `Fin d → ℝ`. -/
abbrev SourcePolynomial (d : ℕ) := MvPolynomial (Fin d) ℝ

/-- The coordinate linear functional, represented as a source direction. -/
def coordinateDirection {d : ℕ} (j : Fin d) : Fin d → ℝ := Pi.single j 1

/-- A coordinate exponent vector as a multiset of source linear forms. -/
def coordinateMonomial {d : ℕ} (m : Fin d →₀ ℕ) : Monomial d :=
  m.toMultiset.map coordinateDirection

/-- Evaluation of a source polynomial on the unchanged continuum carrier. -/
def continuumPolynomialEval {d : ℕ} (P : SourcePolynomial d)
    (x : Fin d → ℝ) : ℝ := MvPolynomial.eval x P

/-- The finite type choosing one supporting coordinate monomial at every label. -/
abbrev PolynomialChoice {d : ℕ} {ι : Type} (P : ι → SourcePolynomial d) :=
  ∀ i, (P i).support

/-- The existing source-monomial family selected by a polynomial choice. -/
def polynomialChoiceMonomial {d : ℕ} {ι : Type}
    (P : ι → SourcePolynomial d) (ρ : PolynomialChoice P) : ι → Monomial d :=
  fun i => coordinateMonomial (ρ i).1

/-- The scalar coefficient of a global choice of supporting monomials. -/
def polynomialChoiceCoeff {d : ℕ} {ι : Type} [Fintype ι]
    (P : ι → SourcePolynomial d) (ρ : PolynomialChoice P) : ℝ :=
  ∏ i, (P i).coeff (ρ i).1

/-- One ordered tuple summand of the existing signed cluster monomial. -/
def scaledClusterMonomialSummand (M : SourceModelData) {ι : Type} [Fintype ι]
    (σ : ℝ) (P : ι → Monomial M.d) (ω : Config M.V) (x : ι → M.V) : ℝ := by
  classical
  exact (∏ i, continuumMonomialEval (P i) (fun j => (x i j : ℝ) / σ)) *
    (if ∀ i, x i ∈ cluster ω 0 then 1 else 0)

/-- The literal scaled cluster expectation for arbitrary source polynomials. -/
def scaledClusterPolynomial (M : SourceModelData) {ι : Type} [Fintype ι]
    (σ : ℝ) (P : ι → SourcePolynomial M.d) (ω : Config M.V) : ℝ := by
  classical
  exact ∑' x : ι → M.V, (∏ i, continuumPolynomialEval (P i)
      (fun j => (x i j : ℝ) / σ)) *
    (if ∀ i, x i ∈ cluster ω 0 then 1 else 0)

/-- Its expectation at the actual cutoff law and actual source scale. -/
def sourceScaledPolynomialMoment (M : SourceModelData) {ι : Type} [Fintype ι]
    (P : ι → SourcePolynomial M.d) (r : ℝ) : ℝ :=
  ∫ ω, scaledClusterPolynomial M (I527.i527Scale M r) P ω ∂(M.cutLaw r)

/-- The mass normalizer for a polynomial family; degrees have already been
absorbed by evaluation at `x / σ(r)`. -/
def sourcePolynomialMassNormalizer (M : SourceModelData) {ι : Type} [Fintype ι]
    (_P : ι → SourcePolynomial M.d) (r : ℝ) : ℝ :=
  sourceScaledPrefactor M (ι := ι) r

/-- The actual signed non-plane tree coefficient of a polynomial family. -/
def polynomialSignedTreeCoefficient {d : ℕ} (μ : Measure (Fin d → ℝ))
    (G : (Fin d → ℝ) → ℝ) {ι : Type} [Fintype ι]
    (P : ι → SourcePolynomial d) : ℝ := by
  classical
  exact ∑ S ∈ (RTree.swapOrbits ι).attach,
    SignedDiagram.positionIntegral μ (fun v x => G (v - x))
      (fun i => continuumPolynomialEval (P i)) (RTree.orbitRep ι S)

/-- One finite supporting-monomial choice at each occurrence in a source tree. -/
def TreeChoice {ι : Type} (κ : ι → Type) : RTree ι → Type
  | .leaf i => κ i
  | .node l r => TreeChoice κ l × TreeChoice κ r

/-- The finite instance for tree-structured choices, including empty supports. -/
@[instance_reducible] noncomputable def treeChoiceFintype {ι : Type} (κ : ι → Type)
    [(i : ι) → Fintype (κ i)] (t : RTree ι) : Fintype (TreeChoice κ t) := by
  induction t with
  | leaf i =>
      change Fintype (κ i)
      infer_instance
  | node l r ihl ihr =>
      letI := ihl
      letI := ihr
      change Fintype (TreeChoice κ l × TreeChoice κ r)
      infer_instance

/-- Finite tree choices as an ordinary typeclass instance. -/
@[instance_reducible] noncomputable instance treeChoiceInstFintype {ι : Type}
    (κ : ι → Type) [(i : ι) → Fintype (κ i)] (t : RTree ι) :
    Fintype (TreeChoice κ t) := treeChoiceFintype κ t

/-- The tests selected at each occurrence. `base` is used only away from the
leaves of the displayed tree and does not alter a nodup tree weight. -/
def treeChoiceTest {ι E : Type} [DecidableEq ι] (κ : ι → Type) (base : ι → E → ℝ)
    (test : (i : ι) → κ i → E → ℝ) :
    (t : RTree ι) → TreeChoice κ t → ι → E → ℝ
  | .leaf i, q => Function.update base i (test i q)
  | .node l r, q => fun i =>
      if i ∈ l.leaves then treeChoiceTest κ base test l q.1 i
      else if i ∈ r.leaves then treeChoiceTest κ base test r q.2 i
      else base i

/-- Product of scalar coefficients along all tree occurrences. -/
def treeChoiceCoeff {ι : Type} (κ : ι → Type)
    (coeff : (i : ι) → κ i → ℝ) : (t : RTree ι) → TreeChoice κ t → ℝ
  | .leaf i, q => coeff i q
  | .node l r, q => treeChoiceCoeff κ coeff l q.1 * treeChoiceCoeff κ coeff r q.2

/-- Forget the tree structure of a global supporting-monomial choice. -/
def globalTreeChoice {ι : Type} (κ : ι → Type) (ρ : (i : ι) → κ i) :
    (t : RTree ι) → TreeChoice κ t
  | .leaf i => ρ i
  | .node l r => (globalTreeChoice κ ρ l, globalTreeChoice κ ρ r)

/-- Read a tree-structured choice at one actual leaf position. -/
def leafChoiceAt {ι : Type} (κ : ι → Type) :
    (t : RTree ι) → TreeChoice κ t →
      (p : RTree.LeafPos t) → κ (RTree.leafOfPos t p)
  | .leaf _, q, _ => q
  | .node l _, q, Sum.inl p => leafChoiceAt κ l q.1 p
  | .node _ r, q, Sum.inr p => leafChoiceAt κ r q.2 p

/-- Exactly the inner real integrability needed for finite expansion at every
recursive source-tree node. No identity or limiting statement is included. -/
def TreeExpansionInnerIntegrable {ι E : Type} [MeasurableSpace E]
    (μ : Measure E) (G : E → E → ℝ) [DecidableEq ι] (κ : ι → Type)
    (base : ι → E → ℝ) (test : (i : ι) → κ i → E → ℝ) : RTree ι → Prop
  | .leaf _ => True
  | .node l r =>
      TreeExpansionInnerIntegrable μ G κ base test l ∧
      TreeExpansionInnerIntegrable μ G κ base test r ∧
      ∀ (x : ι → E) (v : E) (q : TreeChoice κ (.node l r)),
        Integrable (fun w => G v w *
          SignedDiagram.subtreeWeight μ G
            (treeChoiceTest κ base test l q.1) l x w *
          SignedDiagram.subtreeWeight μ G
            (treeChoiceTest κ base test r q.2) r x w) μ

/-- Exactly the outer real integrability needed after expansion of one tree. -/
def TreeExpansionOuterIntegrable {ι E : Type} [MeasurableSpace E] [Zero E]
    (μ : Measure E) (G : E → E → ℝ) [DecidableEq ι] (κ : ι → Type)
    (base : ι → E → ℝ) (test : (i : ι) → κ i → E → ℝ)
    (t : RTree ι) [(i : ι) → Fintype (κ i)] [Fintype ι] : Prop :=
  letI := treeChoiceFintype κ t
  ∀ q : TreeChoice κ t, Integrable
    (fun x => SignedDiagram.subtreeWeight μ G
      (treeChoiceTest κ base test t q) t x 0)
    (Measure.pi fun _ : ι => μ)

/-- The source-monomial tests arising from all coordinate monomials of `P`. -/
def polynomialTreeTest {d : ℕ} {ι : Type} (P : ι → SourcePolynomial d)
    (i : ι) (m : (P i).support) : (Fin d → ℝ) → ℝ :=
  continuumMonomialEval (coordinateMonomial m.1)

/-- Zero is a convenient irrelevant value away from the leaves of a tree. -/
def zeroTreeTest {d : ℕ} {ι : Type} (_i : ι) : (Fin d → ℝ) → ℝ := fun _ => 0

end PercLib.CriticalLRP.I521
