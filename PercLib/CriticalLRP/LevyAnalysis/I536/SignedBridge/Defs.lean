/-
Integrated from
`.ultramath/smx9u3mr3/m7/src/PercLib/CriticalLRP/LevyAnalysis/I536/SignedBridge/Defs.lean`.
Production base: 02feb43807cc159ad3ae2fb37bae8b8dfab7a480; Lean 4.35.0.
Imported from the reviewed smx9u3mr3 packet; remaining source inputs stay explicit.
-/

/-
Independent-leaf real diagrams and their recursive Fubini domain for I.5.36.
-/
module
public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I521.SignedDiagram.Factor
public import PercLib.CriticalLRP.LevyAnalysis.I536.VertexChart.Haar
public import PercLib.CriticalLRP.LevyAnalysis.I533.Basic
public import PercLib.CriticalLRP.LevyAnalysis.CanonicalMoment.Basic

/-! Independent-leaf real diagrams and their recursive Fubini domain. -/

@[expose] public section

noncomputable section

namespace PercLib.CriticalLRP.I536.SignedBridge

open MeasureTheory
open scoped BigOperators
open PercLib.CriticalLRP.TreeExpansion
open PercLib.CriticalLRP.I536.VertexChart
open PercLib.CriticalLRP.Orchestration
open PercLib.CriticalLRP.LevyAnalysis.I533

set_option autoImplicit false

variable {E : Type*} [MeasurableSpace E] [Sub E]

/-- Real signed source weight with independent variables at the leaf positions.
The root-parent edge is included and internal vertices receive no test. -/
def posSubtreeWeight (μ : Measure E) (G : E → E → ℝ) {α : Type*}
    (φ : α → E → ℝ) : (t : RTree α) → (RTree.LeafPos t → E) → E → ℝ
  | .leaf a, y, v => G v (y PUnit.unit) * φ a (y PUnit.unit)
  | .node l r, y, v => ∫ w, G v w *
      posSubtreeWeight μ G φ l (fun q => y (Sum.inl q)) w *
      posSubtreeWeight μ G φ r (fun q => y (Sum.inr q)) w ∂μ

/-- Integral of the signed source weight over all independent leaf positions. -/
def posTreeIntegral (μ : Measure E) (G : E → E → ℝ) {α : Type*}
    (φ : α → E → ℝ) (t : RTree α) (v : E) : ℝ :=
  ∫ y, posSubtreeWeight μ G φ t y v ∂Measure.pi (fun _ : RTree.LeafPos t => μ)

/-- The joint three-factor integrand used to apply Fubini at an internal node
in the independent-leaf representation. -/
def posJoinIntegrand (μ : Measure E) (G : E → E → ℝ) {α : Type*}
    (φ : α → E → ℝ) (l r : RTree α) (v : E)
    (q : ((RTree.LeafPos l → E) × (RTree.LeafPos r → E)) × E) : ℝ :=
  G v q.2 * posSubtreeWeight (μ := μ) G φ l q.1.1 q.2 *
    posSubtreeWeight (μ := μ) G φ r q.1.2 q.2

/-- The same three-factor integrand in root/left/right all-vertex coordinates. -/
def vertexJoinIntegrand {α : Type*} (K : E → ℝ) (φ : α → E → ℝ)
    (l r : RTree α) (v : E)
    (q : E × ((RTree.Pos l → E) × (RTree.Pos r → E))) : ℝ :=
  K (v - q.1) * vertexWeight K φ l q.1 q.2.1 *
    vertexWeight K φ r q.1 q.2.2

/-- The exact recursive signed-Fubini domain needed to identify independent-leaf
and all-vertex integrals. At every internal node both complete three-factor
integrands are jointly integrable; both child obligations hold at every parent
position. No signed Fubini theorem is asserted without these hypotheses. -/
def SignedFubiniReady (μ : Measure E) (K : E → ℝ) {α : Type*}
    (φ : α → E → ℝ) : (t : RTree α) → E → Prop
  | .leaf _, _ => True
  | .node l r, v =>
      Integrable (vertexJoinIntegrand K φ l r v)
        (μ.prod ((Measure.pi fun _ : RTree.Pos l => μ).prod
          (Measure.pi fun _ : RTree.Pos r => μ))) ∧
      Integrable (posJoinIntegrand μ (fun a b => K (a - b)) φ l r v)
        (((Measure.pi fun _ : RTree.LeafPos l => μ).prod
          (Measure.pi fun _ : RTree.LeafPos r => μ)).prod μ) ∧
      (∀ w, SignedFubiniReady μ K φ l w) ∧
      (∀ w, SignedFubiniReady μ K φ r w)


/-- The exact `η(R)⁻¹`-normalized product of arbitrary signed cluster-test
measurements at cutoff `σ⁻¹(sR)`. The spatial rescaling and mass normalization
are those of `scaledClusterMeasure`. -/
def clusterProductMoment (M : SourceModelData) (σInv ζ η : ℝ → ℝ)
    {n : ℕ} (φ : Fin n → UltraM6.Ec M.d → ℝ) (s R : ℝ) : ℝ :=
  (η R)⁻¹ * ∫ ω, ∏ i, pairing (scaledClusterMeasure M R (ζ R) ω) (φ i)
    ∂(M.cutLaw (σInv (s * R)))

/-- The real non-plane source-diagram moment, including the exact
`2^(2n-2)` prefactor and the root parent pinned at zero. -/
def signedRealDiagramMoment {d n : ℕ} (K : UltraM6.Ec d → ℝ)
    (φ : Fin n → UltraM6.Ec d → ℝ) : ℝ :=
  (2 : ℝ) ^ (2 * n - 2) *
    I521.SignedDiagram.sourceClassDiagramSum volume (fun a b => K (a - b)) φ

/-- The signed real integral of a product of arbitrary test measurements under
a candidate canonical excursion measure on nonzero finite measures. -/
def canonicalSignedProductMoment {d : ℕ}
    (N : Measure (I111.ExcursionCarrier (UltraM6.Ec d)))
    {n : ℕ} (φ : Fin n → UltraM6.Ec d → ℝ) : ℝ :=
  ∫ m, ∏ i, ∫ x, φ i x ∂m.1 ∂N

/-- The signed real (I.1.11) input for a canonical candidate. This predicate is
strictly stronger than the already available nonnegative extended-real
`I111.HasCanonicalMomentFormula`: it includes the required signed extension
and real finiteness. It asserts no percolation convergence statement. -/
def HasSignedRealCanonicalMomentFormula {d : ℕ}
    (N : Measure (I111.ExcursionCarrier (UltraM6.Ec d))) (K : UltraM6.Ec d → ℝ) : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ φ : Fin n → UltraM6.Ec d → ℝ,
    (∀ i, Continuous (φ i)) → (∀ i, HasCompactSupport (φ i)) →
    canonicalSignedProductMoment N φ = signedRealDiagramMoment K φ

end PercLib.CriticalLRP.I536.SignedBridge

end
