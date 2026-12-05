module

public import PercLib.CriticalLRP.LevyAnalysis.I521.MomentAssembly.Regimes
public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I527.Conditional.Capstone
public import PercLib.CriticalLRP.LevyAnalysis.I536.VertexChart.Defs
public import PercLib.CriticalLRP.Analysis.TreeRecurrence.Basic

/-!
# Source-normalized cluster monomials and signed tree coefficients for I.5.21

The real tuple sums below are literal (with `tsum`'s totalization); no measurability,
summability, or Bochner-integrability theorem is inferred from the definitions.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

attribute [local instance] Classical.propDecidable

open MeasureTheory Filter Finset
open scoped BigOperators Topology

namespace PercLib.CriticalLRP.I521

open PercLib.CriticalLRP
open PercLib.CriticalLRP.Orchestration
open PercLib.CriticalLRP.TreeExpansion
open PercLib.CriticalLRP.I536.VertexChart

/-- Evaluation of a multiset monomial on the continuum coordinate carrier. -/
def continuumMonomialEval {d : ℕ} (P : Monomial d) (x : Fin d → ℝ) : ℝ :=
  (P.map fun u => ∑ j, u j * x j).prod

/-- The ordered, signed cluster monomial after spatial rescaling. The indicator
is precisely the conjunction `x i ∈ K` for every index; repeated tuple entries
are not removed. -/
def scaledClusterMonomial (M : SourceModelData) {ι : Type} [Fintype ι]
    (σ : ℝ) (P : ι → Monomial M.d) (ω : Config M.V) : ℝ := by
  classical
  exact ∑' x : ι → M.V, (∏ i, continuumMonomialEval (P i)
      (fun j => (x i j : ℝ) / σ)) *
    (if ∀ i, x i ∈ cluster ω 0 then 1 else 0)

/-- Its expectation at the actual loop-safe cutoff law. -/
def sourceMonomialMoment (M : SourceModelData) {ι : Type} [Fintype ι]
    (σ : ℝ) (P : ι → Monomial M.d) (r : ℝ) : ℝ :=
  ∫ ω, scaledClusterMonomial M σ P ω ∂(M.cutLaw r)

/-- The source scale `σ(r)` and all other factors in the I.5.21 normalizer. -/
def sourceNormalizer (M : SourceModelData) {ι : Type} [Fintype ι]
    (P : ι → Monomial M.d) (r : ℝ) : ℝ :=
  I527.i527Scale M r ^ (∑ i, (P i).card) *
    I527.i527SizeBiasedMean M r ^ ((Fintype.card ι : ℝ) - 1) *
      I527.i527FirstMoment M r

/-- The real source monomial moment at the exact scale. -/
def sourceScaledMoment (M : SourceModelData) : RadialCoeff M.d := by
  classical
  exact fun {ι} _ P r => sourceMonomialMoment M (I527.i527Scale M r) P r

/-- The exact scale/normalizer family used by the induction. -/
def sourceUnscaledNormalizer (M : SourceModelData) : RadialCoeff M.d := by
  classical
  exact fun {ι} _ P => sourceNormalizer M P

/-- The unscaled real source moment used for differentiation in (I.5.44). -/
def sourceInductionMoment (M : SourceModelData) : RadialCoeff M.d := by
  classical
  exact fun {ι} _ P r => sourceMonomialMoment M 1 P r

/-- The mass prefactor remaining after the spatial rescaling `x/σ(r)`. -/
def sourceScaledPrefactor (M : SourceModelData) {ι : Type} [Fintype ι] (r : ℝ) : ℝ :=
  I527.i527SizeBiasedMean M r ^ ((Fintype.card ι : ℝ) - 1) *
    I527.i527FirstMoment M r

/-- The mass prefactor as a family independent of the monomial degrees. -/
def sourceScaledMassNormalizer (M : SourceModelData) : RadialCoeff M.d := by
  classical
  exact fun {ι} _ _P => sourceScaledPrefactor M (ι := ι)

/-- The integral of the bridge monomials over the source unit ball. -/
def ballSplitWeight {d : ℕ} (μ : Measure (Fin d → ℝ)) (B : Set (Fin d → ℝ)) :
    {ι : Type} → [Fintype ι] → (P : ι → Monomial d) →
      (I : Finset ι) → ((i : I) → Fin 3 → Monomial d) → ℝ := by
  classical
  exact fun {ι} _ _P _I S =>
    ∫ y in B, ∏ i : _I, continuumMonomialEval (S i 2) y ∂μ

/-- One genuine non-plane signed tree coefficient on an arbitrary finite label
set. Internal vertices carry no tests; the root parent is pinned at zero. -/
def signedTreeCoefficient {d : ℕ} (μ : Measure (Fin d → ℝ)) (G : (Fin d → ℝ) → ℝ) :
    Coeff d := by
  classical
  exact fun {ι} _ P => by
    classical
    letI : Fintype (RTree.LT ι) := Fintype.ofEquiv
      (RTree.LT (Fin (Fintype.card ι)))
      (RTree.LTEquiv (Fintype.equivFin ι)).symm
    exact ∑ S ∈ (RTree.swapOrbits ι).attach,
      SignedDiagram.positionIntegral μ (fun v x => G (v - x))
        (fun i => continuumMonomialEval (P i)) (RTree.orbitRep ι S)

/-- Unit-ball indicator with the source's chosen ball, not a Euclidean-ball replacement. -/
def sourceBallIndicator {d : ℕ} (B : Set (Fin d → ℝ)) (x : Fin d → ℝ) : ℝ := by
  classical
  exact if x ∈ B then 1 else 0

/-- The stable arbitrary-edge replacement `κ * 1_B * κ`. -/
def stableKernelReplacement {d : ℕ} (μ : Measure (Fin d → ℝ)) (B : Set (Fin d → ℝ))
    (G : (Fin d → ℝ) → ℝ) : (Fin d → ℝ) → ℝ :=
  TreeRecurrence.conv μ (TreeRecurrence.conv μ G (sourceBallIndicator B)) G

/-- The Brownian arbitrary-edge replacement `κ * κ`. -/
def brownianKernelReplacement {d : ℕ} (μ : Measure (Fin d → ℝ))
    (G : (Fin d → ℝ) → ℝ) : (Fin d → ℝ) → ℝ :=
  TreeRecurrence.conv μ G G

/-- One edge replaced on the accepted arbitrary intrinsic-tree vertex chart.
Every other source edge occurs exactly once and all signed leaf tests remain. -/
def replacedVertexWeight {ι : Type} {d : ℕ}
    (G R : (Fin d → ℝ) → ℝ)
    (φ : ι → (Fin d → ℝ) → ℝ) (t : RTree ι) (v : Fin d → ℝ)
    (x : RTree.Pos t → Fin d → ℝ) (e : RTree.Pos t) : ℝ := by
  classical
  exact R (vertexChart t v x e) *
    (∏ p ∈ Finset.univ.erase e, G (vertexChart t v x p)) * vertexLeafWeight φ t x

/-- Integrated arbitrary-edge replacement diagram. -/
def replacedVertexDiagram {ι : Type} {d : ℕ} (μ : Measure (Fin d → ℝ))
    (G R : (Fin d → ℝ) → ℝ)
    (φ : ι → (Fin d → ℝ) → ℝ) (t : RTree ι) (v : Fin d → ℝ)
    (e : RTree.Pos t) : ℝ :=
  ∫ x, replacedVertexWeight G R φ t v x e ∂Measure.pi (fun _ : RTree.Pos t => μ)

/-- The exact stable arbitrary-edge atlas equation (I.5.47), on one intrinsic
source tree. `RTree.Pos t` indexes all its edges; the Gaussian/stable distinction
is entirely in the replacement kernel. -/
def StableVertexAtlasEquation {ι : Type} [Fintype ι] {d : ℕ}
    (μ : Measure (Fin d → ℝ)) (B : Set (Fin d → ℝ))
    (G : (Fin d → ℝ) → ℝ) (α : ℝ) (P : ι → Monomial d)
    (t : RTree ι) (v : Fin d → ℝ) : Prop :=
  ((familyDegree P : ℝ) + α * (Fintype.card (RTree.Pos t) : ℝ)) *
      vertexDiagram μ G (fun i => continuumMonomialEval (P i)) t v =
    α * ∑ e : RTree.Pos t,
      replacedVertexDiagram μ G (stableKernelReplacement μ B G)
        (fun i => continuumMonomialEval (P i)) t v e

/-- The exact Brownian arbitrary-edge atlas equation (I.5.47). -/
def BrownianVertexAtlasEquation {ι : Type} [Fintype ι] {d : ℕ}
    (μ : Measure (Fin d → ℝ))
    (G : (Fin d → ℝ) → ℝ) (P : ι → Monomial d)
    (t : RTree ι) (v : Fin d → ℝ) : Prop :=
  ((familyDegree P : ℝ) + 2 * (Fintype.card (RTree.Pos t) : ℝ)) *
      vertexDiagram μ G (fun i => continuumMonomialEval (P i)) t v =
    2 * ∑ e : RTree.Pos t,
      replacedVertexDiagram μ G (brownianKernelReplacement μ G)
        (fun i => continuumMonomialEval (P i)) t v e

/-- Replacing an edge by the unchanged kernel leaves the signed charted
integrand unchanged, with no omitted or duplicated edge. -/
theorem replacedVertexWeight_self {ι : Type} {d : ℕ}
    (G : (Fin d → ℝ) → ℝ) (φ : ι → (Fin d → ℝ) → ℝ)
    (t : RTree ι) (v : Fin d → ℝ) (x : RTree.Pos t → Fin d → ℝ)
    (e : RTree.Pos t) :
    replacedVertexWeight G G φ t v x e = I536.VertexChart.vertexWeight G φ t v x := by
  classical
  unfold replacedVertexWeight I536.VertexChart.vertexWeight vertexKernel
  rw [Finset.mul_prod_erase Finset.univ (fun p => G (vertexChart t v x p))
    (Finset.mem_univ e)]

/-- The accepted intrinsic chart has exactly `2*n-1` source edges on a fully
labelled `Fin n` tree. -/
theorem card_pos_fullyLabelled_fin {n : ℕ} (t : RTree.LT (Fin n)) :
    Fintype.card (RTree.Pos t.1) = 2 * n - 1 := by
  have hle : t.1.numLeaves = n := by
    simpa only [RTree.numLeaves, Fintype.card_fin] using t.2.2
  rw [RTree.card_pos, hle]

/-- At total degree zero every leaf test is one; no scaling or direction is changed. -/
theorem scaledClusterMonomial_of_familyDegree_zero (M : SourceModelData)
    {ι : Type} [Fintype ι] (σ : ℝ) (P : ι → Monomial M.d)
    (hp : familyDegree P = 0) (ω : Config M.V) :
    scaledClusterMonomial M σ P ω =
      ∑' x : ι → M.V, (if ∀ i, x i ∈ cluster ω 0 then (1 : ℝ) else 0) := by
  classical
  have hi : ∀ i, P i = 0 := by
    intro i
    apply Multiset.card_eq_zero.mp
    have hz := (Finset.sum_eq_zero_iff_of_nonneg
      (s := Finset.univ) (f := fun i => (P i).card)
      (fun _ _ => Nat.zero_le _)).mp hp
    exact hz i (Finset.mem_univ i)
  unfold scaledClusterMonomial
  simp [hi, continuumMonomialEval]

end PercLib.CriticalLRP.I521
