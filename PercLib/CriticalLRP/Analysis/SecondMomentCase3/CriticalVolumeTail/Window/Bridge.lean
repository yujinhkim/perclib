/-
Ultramath swarm `smx0piwjd`, member `m1`, direction (C): vertex-window <-> finite-edge-box bridge.

Copyright (c) 2026 PercLib contributors. Released under Apache 2.0.

Integrated from the accepted Ultramath candidate `smx0piwjd/m1`, based on production revision
`a7c0592cd8cdeebd55b718d72dde18afaa43fd48`; all candidate proofs are preserved unchanged.

# Non-vacuity of the boundary excess: the window event has strictly larger mass

Source: T. Hutchcroft, *Critical long-range percolation I* (arXiv:2508.18807v1), §I.1.2 (the law
`P_β`) and Proposition I.4.15; T. Hutchcroft, *On the derivation of mean-field percolation critical
exponents from the triangle condition* (arXiv:2106.06400), §3 (the decision-tree/two-intensity
argument, which is stated for the *infinite-volume* event `{|K_0| ≥ n}` and not for a finite box).

`ClusterLink.lean` shows that the finite box computes window volume only when no open edge
leaves the window (`clusterVolIn_eq_clusterF_card`), and `wit_strict` exhibits a configuration where
the window cluster is strictly larger.  This file upgrades that obstruction from a single
configuration to a statement about the law: in the three-vertex example the event

`{s(0,2) open and s(2,1) open}`

forces `clusterVolIn ω 0 {0,1} ≥ 2` while the finite box's internal data are unchanged (`0 -- 1`
closed), and the two-edge cylinder has mass `p_{02} · p_{21} > 0`.  Consequently the window tail has
strictly positive mass on the part of the event that no finite box sees: the finite-box comparison
cannot be lifted to `hwin` without an additional infinite-volume input.
-/
module

public import PercLib.CriticalLRP.Analysis.SecondMomentCase3.CriticalVolumeTail.TwoIntensityWindow
public import PercLib.CriticalLRP.CountableProduct.Compatibility
public import
  PercLib.CriticalLRP.Analysis.SecondMomentCase3.CriticalVolumeTail.Window.CylinderLaw
public import
  PercLib.CriticalLRP.Analysis.SecondMomentCase3.CriticalVolumeTail.Window.ClusterLink

/-!
# The boundary excess has positive mass
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace LRP
namespace Window

/-! ### The interior cluster of the two-vertex window under exterior connections -/

/-- In `ℕ`, if the two exterior edges `0 -- 2` and `2 -- 1` are open, the cluster of `0` inside the
window `{0,1}` is the whole window. -/
theorem clusterIn_pair (ω : PercLib.CriticalLRP.Config ℕ) (h02 : s(0, 2) ∈ ω)
    (h21 : s(2, 1) ∈ ω) : clusterIn ω 0 ({0, 1} : Finset ℕ) = {0, 1} := by
  classical
  have hadj02 : (PercLib.CriticalLRP.openGraph ω).Adj 0 2 := by
    rw [PercLib.CriticalLRP.openGraph_adj]
    exact ⟨by norm_num, h02⟩
  have hadj21 : (PercLib.CriticalLRP.openGraph ω).Adj 2 1 := by
    rw [PercLib.CriticalLRP.openGraph_adj]
    exact ⟨by norm_num, h21⟩
  have hconn1 : PercLib.CriticalLRP.Connects ω 0 1 :=
    ⟨SimpleGraph.Walk.cons hadj02 (SimpleGraph.Walk.cons hadj21 SimpleGraph.Walk.nil)⟩
  have hconn0 : PercLib.CriticalLRP.Connects ω 0 0 := ⟨SimpleGraph.Walk.nil⟩
  ext w
  simp only [clusterIn, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · exact fun h => h.1
  · rintro (rfl | rfl)
    · exact ⟨Or.inl rfl, hconn0⟩
    · exact ⟨Or.inr rfl, hconn1⟩

/-- Consequently the window cluster volume is at least two. -/
theorem two_le_clusterVolIn (ω : PercLib.CriticalLRP.Config ℕ) (h02 : s(0, 2) ∈ ω)
    (h21 : s(2, 1) ∈ ω) :
    2 ≤ PercLib.CriticalLRP.clusterVolIn ω 0 (({0, 1} : Finset ℕ) : Set ℕ) := by
  rw [clusterVolIn_finset, clusterIn_pair ω h02 h21]
  norm_num

/-! ### Mass of a two-edge cylinder -/

theorem edges_02_21_ne : s(0, 2) ≠ s(2, 1) := by
  intro h
  rcases Sym2.eq_iff.mp h with ⟨h1, -⟩ | ⟨h1, -⟩
  · exact absurd h1 (by norm_num)
  · exact absurd h1 (by norm_num)

/-- The mass of the event that both exterior edges `0 -- 2` and `2 -- 1` are open. -/
theorem longRangeMeasure_pair_cylinder (J : Sym2 ℕ → ℝ) (hJ : ∀ e, 0 ≤ J e) (β : ℝ≥0) :
    PercLib.CriticalLRP.longRangeMeasure J hJ β
        {ω : PercLib.CriticalLRP.Config ℕ | s(0, 2) ∈ ω ∧ s(2, 1) ∈ ω}
      = (unitInterval.toNNReal
            (PercLib.CriticalLRP.bernoulliEdgeProb J hJ β s(0, 2)) : ℝ≥0∞)
        * (unitInterval.toNNReal
            (PercLib.CriticalLRP.bernoulliEdgeProb J hJ β s(2, 1)) : ℝ≥0∞) := by
  classical
  have hset : {ω : PercLib.CriticalLRP.Config ℕ | s(0, 2) ∈ ω ∧ s(2, 1) ∈ ω}
      = {ω : PercLib.CriticalLRP.Config ℕ |
          ∀ e ∈ ({s(0, 2), s(2, 1)} : Finset (Sym2 ℕ)), e ∈ ω} := by
    ext ω
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq]
    simp
  rw [hset]
  exact PercLib.CriticalLRP.edgeMeasure_cylinder (PercLib.CriticalLRP.bernoulliEdgeProb J hJ β) _
    |>.trans (Finset.prod_pair edges_02_21_ne)

/-- The canonical one-edge open probability is strictly positive at positive weight and
intensity. -/
theorem toNNReal_bernoulliEdgeProb_pos {V : Type*} [Countable V] {J : Sym2 V → ℝ}
    (hJ : ∀ e, 0 ≤ J e) {β : ℝ≥0} (hβ : 0 < β) {e : Sym2 V} (he : 0 < J e) :
    0 < (unitInterval.toNNReal
      (PercLib.CriticalLRP.bernoulliEdgeProb J hJ β e) : ℝ≥0∞) := by
  rw [toNNReal_bernoulliEdgeProb_eq]
  have hx : 0 < (β : ℝ) * J e := mul_pos (by exact_mod_cast hβ) he
  have hexp : Real.exp (-((β : ℝ) * J e)) < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith
  have hpos : 0 < 1 - Real.exp (-((β : ℝ) * J e)) := by linarith
  exact ENNReal.ofReal_pos.mpr hpos

/-- **The window tail event has strictly positive mass on exterior-only connections.** -/
theorem wit_window_mass_pos (J : Sym2 ℕ → ℝ) (hJ : ∀ e, 0 ≤ J e) {β : ℝ≥0} (hβ : 0 < β)
    (hJ02 : 0 < J (s(0, 2))) (hJ21 : 0 < J (s(2, 1))) :
    0 < PercLib.CriticalLRP.longRangeMeasure J hJ β
      {ω : PercLib.CriticalLRP.Config ℕ |
        2 ≤ PercLib.CriticalLRP.clusterVolIn ω 0 (({0, 1} : Finset ℕ) : Set ℕ)} := by
  have hcyl : 0 < PercLib.CriticalLRP.longRangeMeasure J hJ β
      {ω : PercLib.CriticalLRP.Config ℕ | s(0, 2) ∈ ω ∧ s(2, 1) ∈ ω} := by
    rw [longRangeMeasure_pair_cylinder J hJ β]
    exact ENNReal.mul_pos
      (ne_of_gt (toNNReal_bernoulliEdgeProb_pos hJ hβ hJ02))
      (ne_of_gt (toNNReal_bernoulliEdgeProb_pos hJ hβ hJ21))
  have hsub : {ω : PercLib.CriticalLRP.Config ℕ | s(0, 2) ∈ ω ∧ s(2, 1) ∈ ω}
      ⊆ {ω : PercLib.CriticalLRP.Config ℕ |
          2 ≤ PercLib.CriticalLRP.clusterVolIn ω 0 (({0, 1} : Finset ℕ) : Set ℕ)} := by
    intro ω hω
    exact two_le_clusterVolIn ω hω.1 hω.2
  exact lt_of_lt_of_le hcyl (measure_mono hsub)

/-! ### The finite-box expectation is the canonical window integral -/

variable {V : Type*} [Countable V]

/-- The `Bool`-valued restriction of a configuration to a finite edge index set. -/
noncomputable def edgeOf {ι : Type*} (emb : ι → Sym2 V)
    (ω : PercLib.CriticalLRP.Config V) : ι → Bool := by
  classical
  exact fun i => decide (ω (emb i))

omit [Countable V] in
theorem mem_fibSet_iff_edgeOf {ι : Type*} (emb : ι → Sym2 V) (x : ι → Bool)
    (ω : PercLib.CriticalLRP.Config V) : ω ∈ fibSet emb x ↔ edgeOf emb ω = x := by
  classical
  constructor
  · intro h
    funext i
    have := h i
    simpa [edgeOf] using this
  · intro h i
    have := congrFun h i
    simpa [edgeOf] using this

open Classical in
/-- **The expectation of a function of the box data is the finite-box sum.**  For every
`f : (ι → Bool) → ℝ≥0∞`, the canonical integral of `f` applied to the restriction of the
configuration to the box equals `∑_x f x · ofReal (confWeight J' β x)`, i.e. the finite-box
expectation of `f`. -/
theorem lintegral_edgeOf {ι : Type*} [Fintype ι] (J : Sym2 V → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (β : ℝ≥0) (emb : ι → Sym2 V) (hinj : Function.Injective emb) (f : (ι → Bool) → ℝ≥0∞) :
    ∫⁻ ω, f (edgeOf emb ω) ∂(PercLib.CriticalLRP.longRangeMeasure J hJ β)
      = ∑ x : ι → Bool,
          f x * ENNReal.ofReal (LRP.confWeight (fun i => J (emb i)) (β : ℝ) x) := by
  classical
  have hpt : ∀ ω : PercLib.CriticalLRP.Config V,
      f (edgeOf emb ω)
        = ∑ x : ι → Bool, (fibSet emb x).indicator (fun _ => f x) ω := by
    intro ω
    have hsum : ∑ x : ι → Bool, (fibSet emb x).indicator (fun _ => f x) ω
        = ∑ x : ι → Bool, if edgeOf emb ω = x then f x else 0 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Set.indicator_apply]
      by_cases h : ω ∈ fibSet emb x
      · rw [ite_eq_left h, ite_eq_left ((mem_fibSet_iff_edgeOf emb x ω).mp h)]
      · rw [ite_eq_right h,
          ite_eq_right (fun hh => h ((mem_fibSet_iff_edgeOf emb x ω).mpr hh))]
    rw [hsum]
    simp
  calc ∫⁻ ω, f (edgeOf emb ω) ∂(PercLib.CriticalLRP.longRangeMeasure J hJ β)
      = ∫⁻ ω, ∑ x : ι → Bool, (fibSet emb x).indicator (fun _ => f x) ω
          ∂(PercLib.CriticalLRP.longRangeMeasure J hJ β) := lintegral_congr hpt
    _ = ∑ x : ι → Bool, ∫⁻ ω, (fibSet emb x).indicator (fun _ => f x) ω
          ∂(PercLib.CriticalLRP.longRangeMeasure J hJ β) :=
        lintegral_finsetSum _ (fun x _ =>
          Measurable.indicator measurable_const (measurableSet_fibSet emb x))
    _ = ∑ x : ι → Bool,
          f x * PercLib.CriticalLRP.longRangeMeasure J hJ β (fibSet emb x) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [lintegral_indicator (s := fibSet emb x) (measurableSet_fibSet emb x), lintegral_const]
        simp
    _ = ∑ x : ι → Bool,
          f x * ENNReal.ofReal (LRP.confWeight (fun i => J (emb i)) (β : ℝ) x) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [longRangeMeasure_fibSet J hJ β emb hinj x]

open Classical in
/-- **The finite-box expectation is bounded by the canonical window integral.**  This is the
direction of `hwin` that the finite box *does* supply: the right-hand side of
`LRP.Reveal.finiteBox_comparison`, `∑_ω confWeight J β ω · |K_root(ω)|`, is dominated by the
canonical window susceptibility integral `∫⁻ |K_0 ∩ F|`. -/
theorem finiteBox_expectation_le_window_integral {ι : Type*} [Fintype ι]
    (J : Sym2 V → ℝ) (hJ : ∀ e, 0 ≤ J e) (β : ℝ≥0) (lft rgt : ι → V)
    (hinj : Function.Injective (fun i => s(lft i, rgt i))) (root : V) (F : Finset V) :
    (∑ x : ι → Bool, ((boxCluster lft rgt x root F).card : ℝ≥0∞)
        * ENNReal.ofReal (LRP.confWeight (fun i => J (s(lft i, rgt i))) (β : ℝ) x))
      ≤ ∫⁻ ω, PercLib.CriticalLRP.clusterVolIn ω root (F : Set V)
          ∂(PercLib.CriticalLRP.longRangeMeasure J hJ β) := by
  classical
  rw [← lintegral_edgeOf J hJ β (fun i => s(lft i, rgt i)) hinj
    (fun x => ((boxCluster lft rgt x root F).card : ℝ≥0∞))]
  refine lintegral_mono fun ω => ?_
  have hopen : openEdges lft rgt (edgeOf (fun i => s(lft i, rgt i)) ω) ⊆ ω := by
    intro e he
    obtain ⟨i, hi, htrue⟩ := (mem_openEdges lft rgt _ e).mp he
    rw [← hi]
    exact of_decide_eq_true htrue
  have hcard := boxCluster_card_le_clusterVolIn (lft := lft) (rgt := rgt)
    (σ := edgeOf (fun i => s(lft i, rgt i)) ω) (root := root) (F := F) hopen
  calc ((boxCluster lft rgt (edgeOf (fun i => s(lft i, rgt i)) ω) root F).card : ℝ≥0∞)
      ≤ ((clusterIn ω root F).card : ℝ≥0∞) := Nat.cast_le.mpr hcard
    _ = PercLib.CriticalLRP.clusterVolIn ω root (F : Set V) :=
        (clusterVolIn_finset ω root F).symm

/-- **For every finite edge box, the box's tail event is contained in the window tail event.**  So a
finite-box comparison can only ever bound a *sub-event* of the canonical window event that `hwin`
needs. -/
theorem boxCluster_event_subset {ι : Type*} (lft rgt : ι → V) (root : V)
    (F : Finset V) (n : ℕ) :
    {ω : PercLib.CriticalLRP.Config V |
        n ≤ (boxCluster lft rgt (edgeOf (fun i => s(lft i, rgt i)) ω) root F).card}
      ⊆ {ω : PercLib.CriticalLRP.Config V |
          (n : ℝ≥0∞) ≤ PercLib.CriticalLRP.clusterVolIn ω root (F : Set V)} := by
  classical
  intro ω hω
  have hopen : openEdges lft rgt (edgeOf (fun i => s(lft i, rgt i)) ω) ⊆ ω := by
    intro e he
    obtain ⟨i, hi, htrue⟩ := (mem_openEdges lft rgt _ e).mp he
    rw [← hi]
    exact of_decide_eq_true htrue
  have hcard := boxCluster_card_le_clusterVolIn (lft := lft) (rgt := rgt)
    (σ := edgeOf (fun i => s(lft i, rgt i)) ω) (root := root) (F := F) hopen
  calc (n : ℝ≥0∞) ≤ ((boxCluster lft rgt (edgeOf (fun i => s(lft i, rgt i)) ω) root F).card :
        ℝ≥0∞) := Nat.cast_le.mpr hω
    _ ≤ ((clusterIn ω root F).card : ℝ≥0∞) := Nat.cast_le.mpr hcard
    _ = PercLib.CriticalLRP.clusterVolIn ω root (F : Set V) :=
        (clusterVolIn_finset ω root F).symm

/-! ### Axiom audit -/

namespace LRP.Window

set_option linter.hashCommand false in
#print axioms unitInterval_toNNReal_symm

set_option linter.hashCommand false in
#print axioms edgeMeasure_cylinder_prop

set_option linter.hashCommand false in
#print axioms longRangeMeasure_fibSet

set_option linter.hashCommand false in
#print axioms longRangeMeasure_biUnion_fibSet

set_option linter.hashCommand false in
#print axioms clusterVolIn_finset

set_option linter.hashCommand false in
#print axioms reach_iff_connects

set_option linter.hashCommand false in
#print axioms clusterVolIn_openEdges

set_option linter.hashCommand false in
#print axioms boxCluster_card_le_clusterVolIn

set_option linter.hashCommand false in
#print axioms clusterF_card_eq_boxCluster

set_option linter.hashCommand false in
#print axioms clusterVolIn_openEdges_eq_clusterF_card

set_option linter.hashCommand false in
#print axioms wit_strict

set_option linter.hashCommand false in
#print axioms wit_window_mass_pos

set_option linter.hashCommand false in
#print axioms lintegral_edgeOf

set_option linter.hashCommand false in
#print axioms finiteBox_expectation_le_window_integral

set_option linter.hashCommand false in
#print axioms boxCluster_event_subset

end LRP.Window

end Window
end LRP
