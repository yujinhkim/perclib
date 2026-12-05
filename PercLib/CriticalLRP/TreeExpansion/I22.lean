module

public import PercLib.CriticalLRP.TreeExpansion.AtlasRealization.Canonical.Ordinary
public import PercLib.CriticalLRP.Correlation.TreeGraphCanonical
public import PercLib.CriticalLRP.BK.CanonicalBridge

/-! Source-law projections of Lemma I.2.2 and the tree-graph inequalities. -/

@[expose] public section

open MeasureTheory ProbabilityTheory unitInterval
open scoped ENNReal NNReal

namespace CriticalLRP.I22Audit

open PercLib.CriticalLRP
open PercLib.CriticalLRP.TreeExpansion

/-- The canonical mean-volume abbreviation is the literal first cluster moment. -/
theorem meanVol_eq_firstMoment {V : Type*} [Countable V]
    (π : Sym2 V → unitInterval) (x : V) :
    I417.meanVol π x =
      ∫⁻ ω, Percolation.cardFun (PercLib.Percolation.Bond.cluster ω x)
        ∂(edgeMeasure π) := by
  rw [I417.meanVol, I417.tsum_connSet_eq_lintegral]
  apply lintegral_congr
  intro ω
  rw [clusterVol_eq_encard, Percolation.cardFun_eq_encard]

/-- Lemma I.2.2's initial two-cluster covariance estimate at the source law. -/
theorem covariance {V : Type*} [Countable V]
    {J : Sym2 V → ℝ} (hJ : ∀ e, 0 ≤ J e) (β : NNReal) (x y z w : V) :
    0 ≤ (longRangeMeasure J hJ β).real (connSet x y) *
          (longRangeMeasure J hJ β).real (connSet z w) -
        (longRangeMeasure J hJ β).real (apartSet x y z w) ∧
      (longRangeMeasure J hJ β).real (connSet x y) *
          (longRangeMeasure J hJ β).real (connSet z w) -
        (longRangeMeasure J hJ β).real (apartSet x y z w) ≤
      (longRangeMeasure J hJ β).real (allConnSet x y z w) :=
  longRangeMeasure_threePoint hJ β x y z w

/-- Equation (I.2.1), on the unrestricted countable infinite-product source law. -/
theorem threePoint {V : Type*} [Countable V]
    {J : Sym2 V → ℝ} (hJ : ∀ e, 0 ≤ J e) (β : NNReal) (o x b : V) :
    (longRangeMeasure J hJ β) (connSet o x ∩ connSet o b) ≤
      ∑' a : V, (longRangeMeasure J hJ β) (connSet o a) *
        (longRangeMeasure J hJ β) (connSet a x) *
        (longRangeMeasure J hJ β) (connSet a b) := by
  simpa only [longRangeMeasure] using
    twoLeaf_treeGraph (bernoulliEdgeProb J hJ β)
      (fun e => bernoulliEdgeProb_lt_one hJ β e) o x b

/-- Equation (I.2.2): every non-plane labelled tree and every internal position,
with the product over all atlas edges, at the source law. -/
theorem treeGraph {V : Type*} [Countable V]
    {J : Sym2 V → ℝ} (hJ : ∀ e, 0 ≤ J e) (β : NNReal)
    {q : ℕ} (hq : 1 ≤ q) (x : V) (f : Fin q → V) :
    (longRangeMeasure J hJ β) (I417A.labelEvent x f) ≤
      ∑ r ∈ RTree.transversal (Fin q), ∑' φ : r.IPos → V,
        CanonAtlas.Measure.atlasProduct (bernoulliEdgeProb J hJ β) x f r φ := by
  classical
  simpa only [longRangeMeasure] using
    CanonAtlas.measure_labelEvent_le_sum_transversal_bk
      (bernoulliEdgeProb J hJ β) (fun e => bernoulliEdgeProb_lt_one hJ β e)
      hq x f

/-- Equation (I.2.2) after evaluating the internal-position sum as a tree weight. -/
theorem treeGraph_weight {V : Type*} [Countable V]
    {J : Sym2 V → ℝ} (hJ : ∀ e, 0 ≤ J e) (β : NNReal)
    {q : ℕ} (hq : 1 ≤ q) (x : V) (f : Fin q → V) :
    (longRangeMeasure J hJ β) (I417A.labelEvent x f) ≤
      ∑ r ∈ RTree.transversal (Fin q),
        I417Base.wtE (fun a b => (longRangeMeasure J hJ β) (connSet a b)) r
          (fun p => f (RTree.leafOfPos r p)) x := by
  classical
  simpa only [longRangeMeasure] using
    CanonAtlas.Measure.measure_labelEvent_le_wtE_transversal_bk
      (bernoulliEdgeProb J hJ β) (fun e => bernoulliEdgeProb_lt_one hJ β e)
      hq x f

/-- Equation (I.2.3), for every positive integer moment on a vertex-transitive
source law, with both right-hand factors identified as literal cluster moments. -/
theorem moment {V : Type*} [Countable V]
    {J : Sym2 V → ℝ} (hJ : ∀ e, 0 ≤ J e) (β : NNReal)
    {q : ℕ} (hq : 1 ≤ q) (x : V)
    (htrans : ∀ v : V, ∃ g : V ≃ V,
      (∀ e : Sym2 V, J (Sym2.map g e) = J e) ∧ g x = v) :
    (∫⁻ ω, Percolation.cardFun (PercLib.Percolation.Bond.cluster ω x) ^ q
        ∂(longRangeMeasure J hJ β)) ≤
      (VolumeMoments.M (q - 1) : ℝ≥0∞) *
        (∫⁻ ω, Percolation.cardFun (PercLib.Percolation.Bond.cluster ω x)
          ∂(longRangeMeasure J hJ β)) ^ (2 * q - 1) := by
  classical
  have htrans' : ∀ v : V, ∃ g : V ≃ V,
      (∀ e : Sym2 V, bernoulliEdgeProb J hJ β (Sym2.map g e) =
        bernoulliEdgeProb J hJ β e) ∧ g x = v := by
    intro v
    obtain ⟨g, hg, hgx⟩ := htrans v
    refine ⟨g, ?_, hgx⟩
    intro e
    apply Subtype.ext
    rw [bernoulliEdgeProb_coe, bernoulliEdgeProb_coe, hg e]
  have h := CanonAtlas.Measure.lintegral_cardFun_pow_le_dfactorial_of_transitive
    (bernoulliEdgeProb J hJ β) (fun e => bernoulliEdgeProb_lt_one hJ β e)
    hq x htrans'
  rw [meanVol_eq_firstMoment] at h
  simpa only [longRangeMeasure] using h

end CriticalLRP.I22Audit

set_option linter.hashCommand false

#print axioms CriticalLRP.I22Audit.meanVol_eq_firstMoment
#print axioms CriticalLRP.I22Audit.covariance
#print axioms CriticalLRP.I22Audit.threePoint
#print axioms CriticalLRP.I22Audit.treeGraph
#print axioms CriticalLRP.I22Audit.treeGraph_weight
#print axioms CriticalLRP.I22Audit.moment
#print axioms PercLib.CriticalLRP.longRangeMeasure_threePoint
#print axioms PercLib.CriticalLRP.twoLeaf_treeGraph
#print axioms CanonAtlas.measure_labelEvent_le_sum_transversal_bk
#print axioms CanonAtlas.Measure.measure_labelEvent_le_wtE_transversal_bk
#print axioms CanonAtlas.Measure.lintegral_cardFun_pow_le_dfactorial_of_transitive
#print axioms PercLib.CriticalLRP.TreeExpansion.latticeLongRange_cardFun_pow_le_dfactorial
#print axioms CanonAtlas.exists_canonical_realization
#print axioms CanonAtlas.canonCover_subset_transversal_iUnion
#print axioms CanonAtlas.Measure.edgeMeasure_canonAtlasEvent_le_atlasProduct
#print axioms PercLib.CriticalLRP.TreeExpansion.RTree.tsum_wtE_eq
#print axioms PercLib.CriticalLRP.TreeExpansion.RTree.card_swapOrbits_fin_eq_dfactorial
#print axioms PercLib.CriticalLRP.I417A.lintegral_cardFun_pow_eq_tsum
