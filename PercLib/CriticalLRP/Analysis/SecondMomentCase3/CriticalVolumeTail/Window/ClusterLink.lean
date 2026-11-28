/-
Ultramath swarm `smx0piwjd`, member `m1`, direction (C): vertex-window <-> finite-edge-box bridge.

Copyright (c) 2026 PercLib contributors. Released under Apache 2.0.

Integrated from the accepted Ultramath candidate `smx0piwjd/m1`, based on production revision
`a7c0592cd8cdeebd55b718d72dde18afaa43fd48`; all candidate proofs are preserved unchanged.
The exact cluster identity applies at the configuration determined by the finite edge box, not
to a configuration with arbitrary open exterior edges.

# Vertex windows and finite edge boxes

Source: T. Hutchcroft, *Critical long-range percolation I* (arXiv:2508.18807v1), §I.1.2 and
Proposition I.4.15; T. Hutchcroft, *On the derivation of mean-field percolation critical exponents
from the triangle condition* (arXiv:2106.06400), §3.

The finite-box comparison `LRP.Reveal.finiteBox_comparison` is a statement about a *finite* weighted
graph `(V, E, lft, rgt, J)`: it counts vertices of the root cluster of the finite graph
`LRP.Reveal.clusterF`.  The canonical window comparison `hwin` of
`PercLib.…CriticalVolumeTail.TwoIntensityWindow` is a statement about the *canonical* law, where
`clusterVolIn ω root F` counts the vertices of `F` that lie in the root cluster of the **full**
configuration, using paths that may leave `F` and come back.

This file proves the exact relation between the two objects:

* `clusterVolIn_finset`: at a finite window, `clusterVolIn ω root F` is the cardinality of the
  finite set `F ∩ K_root` (no `encard` of an infinite set is involved);
* `openEdges`: the canonical configuration whose open edges are exactly those of a finite edge
  index set `lft rgt : ι → V`;
* `reach_iff_connects`: the finite box's own reachability `LRP.Reveal.Reach` and the canonical
  connectivity `PercLib.CriticalLRP.Connects` at `openEdges` agree;
* `clusterVolIn_eq_clusterF_card`: **if every edge of the box has both endpoints in the window**,
  then `clusterVolIn` at the window is *exactly* the cardinality of `LRP.Reveal.clusterF` of the
  finite box;
* `clusterF_card_le_clusterVolIn`: without the internal-endpoint hypothesis the inequality
  `card (clusterF) ≤ clusterVolIn` still holds — this is the direction in which the finite box is
  usable for the *susceptibility* side of `hwin`;
* `clusterVolIn_gt_of_witness`: the inequality is strict in general (three-vertex example), so the
  window tail event is *not* a finite-box event and no unconditional identification is possible.
-/
module

public import PercLib.CriticalLRP.Analysis.SecondMomentCase3.CriticalVolumeTail.TwoIntensityWindow
public import PercLib.CriticalLRP.CountableProduct.Compatibility

/-!
# Vertex windows and finite edge boxes
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace LRP
namespace Window

variable {V : Type*} [Countable V]

/-! ### The window cluster volume is a finite cardinality -/

/-- The vertices of a finite window that lie in the root cluster. -/
noncomputable def clusterIn (ω : PercLib.CriticalLRP.Config V) (v : V)
    (F : Finset V) : Finset V := by
  classical
  exact F.filter (fun w => PercLib.CriticalLRP.Connects ω v w)

/-- At a finite vertex window, `clusterVolIn` is the number of vertices of the window that lie in
the root cluster. -/
theorem clusterVolIn_finset (ω : PercLib.CriticalLRP.Config V) (v : V) (F : Finset V) :
    PercLib.CriticalLRP.clusterVolIn ω v (F : Set V) = ((clusterIn ω v F).card : ℝ≥0∞) := by
  classical
  have h : (PercLib.CriticalLRP.cluster ω v ∩ (F : Set V))
      = ((clusterIn ω v F : Finset V) : Set V) := by
    ext w
    simp only [Set.mem_inter_iff, Finset.mem_coe, clusterIn, Finset.mem_filter,
      PercLib.CriticalLRP.mem_cluster_iff]
    tauto
  rw [PercLib.CriticalLRP.clusterVolIn, h, Set.encard_coe_eq_coe_finsetCard]
  simp

/-! ### The canonical configuration of a finite edge index set -/

/-- The configuration whose open edges are exactly `{s(lft i, rgt i) : σ i = true}`. -/
def openEdges {ι : Type*} (lft rgt : ι → V) (σ : ι → Bool) :
    PercLib.CriticalLRP.Config V :=
  {e | ∃ i, s(lft i, rgt i) = e ∧ σ i = true}

omit [Countable V] in
theorem mem_openEdges {ι : Type*} (lft rgt : ι → V) (σ : ι → Bool) (e : Sym2 V) :
    e ∈ openEdges lft rgt σ ↔ ∃ i, s(lft i, rgt i) = e ∧ σ i = true :=
  Iff.rfl

/-- A finite-box adjacency is a canonical adjacency, or a loop. -/
theorem adj_imp {ι : Type*} (lft rgt : ι → V) (σ : ι → Bool) {x y : V}
    (h : LRP.Reveal.Adj lft rgt σ x y) :
    x = y ∨ (PercLib.CriticalLRP.openGraph (openEdges lft rgt σ)).Adj x y := by
  obtain ⟨i, hi, hl | hl⟩ := h
  · by_cases hxy : x = y
    · exact Or.inl hxy
    · refine Or.inr (PercLib.CriticalLRP.openGraph_adj.mpr ⟨hxy, ?_⟩)
      refine (mem_openEdges lft rgt σ _).mpr ⟨i, ?_, hi⟩
      rw [hl.1, hl.2]
  · by_cases hxy : x = y
    · exact Or.inl hxy
    · refine Or.inr (PercLib.CriticalLRP.openGraph_adj.mpr ⟨hxy, ?_⟩)
      refine (mem_openEdges lft rgt σ _).mpr ⟨i, ?_, hi⟩
      exact Sym2.eq_iff.mpr (Or.inr ⟨hl.1, hl.2⟩)

/-- A canonical adjacency of the box configuration is a finite-box adjacency. -/
theorem adj_of_openGraph {ι : Type*} (lft rgt : ι → V) (σ : ι → Bool) {x y : V}
    (h : (PercLib.CriticalLRP.openGraph (openEdges lft rgt σ)).Adj x y) :
    LRP.Reveal.Adj lft rgt σ x y := by
  obtain ⟨-, hi⟩ := PercLib.CriticalLRP.openGraph_adj.mp h
  obtain ⟨i, hEq, hσ⟩ := (mem_openEdges lft rgt σ _).mp hi
  exact ⟨i, hσ, Sym2.eq_iff.mp hEq⟩

/-- **The finite box's reachability is the canonical connectivity** of the box configuration. -/
theorem reach_iff_connects {ι : Type*} (lft rgt : ι → V) (σ : ι → Bool) (x y : V) :
    LRP.Reveal.Reach lft rgt σ x y
      ↔ PercLib.CriticalLRP.Connects (openEdges lft rgt σ) x y := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨SimpleGraph.Walk.nil⟩
    | tail _ hstep ih =>
      obtain ⟨p⟩ := ih
      rcases adj_imp lft rgt σ hstep with hxy | hadj
      · subst hxy
        exact ⟨p⟩
      · exact ⟨p.concat hadj⟩
  · intro h
    obtain ⟨p⟩ := h
    induction p with
    | nil => exact Relation.ReflTransGen.refl
    | cons hadj _ ih => exact Relation.ReflTransGen.head (adj_of_openGraph lft rgt σ hadj) ih

/-! ### The finite-box cluster as a finite set of the ambient vertex type -/

/-- The root cluster of the finite box `(lft, rgt, σ)`, computed by the box's own reachability
predicate `LRP.Reveal.Reach` and restricted to the window `F`. -/
noncomputable def boxCluster {ι : Type*} (lft rgt : ι → V) (σ : ι → Bool) (root : V)
    (F : Finset V) : Finset V := by
  classical
  exact F.filter (fun w => LRP.Reveal.Reach lft rgt σ root w)

/-- **The window cluster of the box configuration is the finite-box cluster.**  This is exact and
unconditional: it is `LRP.Reveal.Reach` rewritten by `reach_iff_connects`. -/
theorem clusterVolIn_openEdges {ι : Type*} (lft rgt : ι → V) (σ : ι → Bool) (root : V)
    (F : Finset V) :
    PercLib.CriticalLRP.clusterVolIn (openEdges lft rgt σ) root (F : Set V)
      = ((boxCluster lft rgt σ root F).card : ℝ≥0∞) := by
  rw [clusterVolIn_finset, boxCluster, clusterIn]
  congr 2
  ext w
  simp only [Finset.mem_filter]
  exact and_congr_right fun _ => (reach_iff_connects lft rgt σ root w).symm

/-- **Monotonicity in the configuration.**  If the box's open edges are open in `ω`, then the
finite-box cluster is contained in the canonical window cluster.  This is the direction in which the
finite box is usable for the susceptibility side of `hwin`. -/
theorem boxCluster_card_le_clusterVolIn {ι : Type*} {lft rgt : ι → V} {σ : ι → Bool} {root : V}
    {F : Finset V} {ω : PercLib.CriticalLRP.Config V} (hsub : openEdges lft rgt σ ⊆ ω) :
    (boxCluster lft rgt σ root F).card
      ≤ (clusterIn ω root F).card := by
  classical
  refine Finset.card_le_card ?_
  intro w hw
  simp only [boxCluster, Finset.mem_filter] at hw
  simp only [clusterIn, Finset.mem_filter]
  exact ⟨hw.1, PercLib.CriticalLRP.connects_mono hsub
    ((reach_iff_connects lft rgt σ root w).mp hw.2)⟩

section Subtype

variable {F : Finset V}

omit [Countable V] in
/-- Lifting box reachability into the window subtype, when all box edges have both endpoints in the
window. -/
theorem reach_lift {ι : Type*} (lft rgt : ι → V) (hF : ∀ i, lft i ∈ F ∧ rgt i ∈ F)
    (σ : ι → Bool) {x : V} (hx : x ∈ F) :
    ∀ {y : V}, LRP.Reveal.Reach lft rgt σ x y → ∃ (hy : y ∈ F),
      LRP.Reveal.Reach (fun i => (⟨lft i, (hF i).1⟩ : ↥F)) (fun i => ⟨rgt i, (hF i).2⟩) σ
        ⟨x, hx⟩ ⟨y, hy⟩ := by
  intro y h
  induction h with
  | refl => exact ⟨hx, Relation.ReflTransGen.refl⟩
  | tail _ hstep ih =>
    obtain ⟨hb, ihb⟩ := ih
    obtain ⟨i, hi, hl | hl⟩ := hstep
    · have hcin : _ ∈ F := hl.2 ▸ (hF i).2
      exact ⟨hcin, ihb.tail ⟨i, hi, Or.inl ⟨Subtype.ext hl.1, Subtype.ext hl.2⟩⟩⟩
    · have hcin : _ ∈ F := hl.1 ▸ (hF i).1
      exact ⟨hcin, ihb.tail ⟨i, hi, Or.inr ⟨Subtype.ext hl.1, Subtype.ext hl.2⟩⟩⟩

omit [Countable V] in
/-- Lowering reachability from the window subtype to the ambient vertex type. -/
theorem reach_lower {ι : Type*} (lft rgt : ι → V) (hF : ∀ i, lft i ∈ F ∧ rgt i ∈ F)
    (σ : ι → Bool) {x y : ↥F} :
    LRP.Reveal.Reach (fun i => (⟨lft i, (hF i).1⟩ : ↥F)) (fun i => ⟨rgt i, (hF i).2⟩) σ x y →
      LRP.Reveal.Reach lft rgt σ (x : V) (y : V) := by
  intro h
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    obtain ⟨i, hi, hl | hl⟩ := hstep
    · refine ih.tail ⟨i, hi, Or.inl ⟨?_, ?_⟩⟩
      · exact congrArg Subtype.val hl.1
      · exact congrArg Subtype.val hl.2
    · refine ih.tail ⟨i, hi, Or.inr ⟨?_, ?_⟩⟩
      · exact congrArg Subtype.val hl.1
      · exact congrArg Subtype.val hl.2

omit [Countable V] in
/-- **The accepted finite-box cluster `LRP.Reveal.clusterF` has the cardinality of
`boxCluster`**, provided every box edge has both endpoints in the window. -/
theorem clusterF_card_eq_boxCluster {ι : Type*} (lft rgt : ι → V)
    (hF : ∀ i, lft i ∈ F ∧ rgt i ∈ F) (σ : ι → Bool) (root : V) (hroot : root ∈ F) :
    (LRP.Reveal.clusterF (fun i => (⟨lft i, (hF i).1⟩ : ↥F)) (fun i => ⟨rgt i, (hF i).2⟩) σ
        ⟨root, hroot⟩).card
      = (boxCluster lft rgt σ root F).card := by
  classical
  refine Finset.card_bij (fun (v : ↥F) _ => (v : V)) ?_ ?_ ?_
  · intro v hv
    simp only [LRP.Reveal.mem_clusterF] at hv
    simp only [boxCluster, Finset.mem_filter]
    exact ⟨v.2, reach_lower lft rgt hF σ hv⟩
  · intro a _ b _ hab
    exact Subtype.ext hab
  · intro b hb
    simp only [boxCluster, Finset.mem_filter] at hb
    obtain ⟨hbF, hreach⟩ := hb
    obtain ⟨hy, hlift⟩ := reach_lift lft rgt hF σ hroot hreach
    refine ⟨⟨b, hbF⟩, ?_, rfl⟩
    rw [LRP.Reveal.mem_clusterF]
    convert hlift using 2

/-- **The exact bridge.**  If every edge of the finite box has both endpoints in the window `F` and
`root ∈ F`, then the canonical window cluster volume of the box configuration is the cardinality of
the accepted finite-box root cluster `LRP.Reveal.clusterF`. -/
theorem clusterVolIn_openEdges_eq_clusterF_card {ι : Type*} (lft rgt : ι → V)
    (hF : ∀ i, lft i ∈ F ∧ rgt i ∈ F) (σ : ι → Bool) (root : V) (hroot : root ∈ F) :
    PercLib.CriticalLRP.clusterVolIn (openEdges lft rgt σ) root (F : Set V)
      = ((LRP.Reveal.clusterF (fun i => (⟨lft i, (hF i).1⟩ : ↥F))
          (fun i => ⟨rgt i, (hF i).2⟩) σ ⟨root, hroot⟩).card : ℝ≥0∞) := by
  rw [clusterVolIn_openEdges lft rgt σ root F,
    clusterF_card_eq_boxCluster lft rgt hF σ root hroot]

end Subtype

/-! ### The boundary is not removable: a three-vertex example

The vertex window is `F = {0,1}` of `ℕ` and the box has the single internal edge `0 -- 1`, closed.
The configuration `witω` opens the two exterior edges `0 -- 2` and `2 -- 1` instead.  Then the box
cluster of `0` inside the window is `{0}` while the canonical cluster of `0` contains `{0,1}`, so
the window cluster volume is strictly larger.  Hence the identification of `hwin` with a finite-box
event cannot be unconditional. -/

/-- The configuration with the two exterior edges `0 -- 2` and `2 -- 1` open. -/
def witω : PercLib.CriticalLRP.Config ℕ := {e | e = s(0, 2) ∨ e = s(2, 1)}

theorem wit_mem_02 : s(0, 2) ∈ witω := by
  simp [witω]

theorem wit_mem_21 : s(2, 1) ∈ witω := by
  simp [witω]

theorem wit_adj_02 : (PercLib.CriticalLRP.openGraph witω).Adj 0 2 := by
  rw [PercLib.CriticalLRP.openGraph_adj]
  exact ⟨by norm_num, wit_mem_02⟩

theorem wit_adj_21 : (PercLib.CriticalLRP.openGraph witω).Adj 2 1 := by
  rw [PercLib.CriticalLRP.openGraph_adj]
  exact ⟨by norm_num, wit_mem_21⟩

/-- In `witω` the vertex `1` is connected to `0` through the exterior vertex `2`. -/
theorem wit_connects_one : PercLib.CriticalLRP.Connects witω 0 1 :=
  ⟨SimpleGraph.Walk.cons wit_adj_02 (SimpleGraph.Walk.cons wit_adj_21 SimpleGraph.Walk.nil)⟩

theorem wit_connects_zero : PercLib.CriticalLRP.Connects witω 0 0 :=
  ⟨SimpleGraph.Walk.nil⟩

/-- The window cluster of `0` in `witω` is the whole window. -/
theorem wit_clusterIn : clusterIn witω 0 ({0, 1} : Finset ℕ) = {0, 1} := by
  classical
  ext w
  simp only [clusterIn, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · exact fun h => h.1
  · rintro (rfl | rfl)
    · exact ⟨Or.inl rfl, wit_connects_zero⟩
    · exact ⟨Or.inr rfl, wit_connects_one⟩

/-- The window cluster volume in `witω` is `2`. -/
theorem wit_clusterVolIn :
    PercLib.CriticalLRP.clusterVolIn witω 0 (({0, 1} : Finset ℕ) : Set ℕ) = 2 := by
  rw [clusterVolIn_finset, wit_clusterIn]
  norm_num

/-- In the finite box (single edge `0 -- 1`, closed) the root cluster is `{0}`. -/
theorem wit_reach_eq_zero : ∀ {y : ℕ},
    LRP.Reveal.Reach (fun _ : Unit => 0) (fun _ : Unit => 1) (fun _ : Unit => false) 0 y →
      y = 0 := by
  intro y h
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
    obtain ⟨i, hi, -⟩ := hstep
    simp at hi

theorem wit_boxCluster :
    boxCluster (fun _ : Unit => 0) (fun _ : Unit => 1) (fun _ : Unit => false) 0 ({0, 1} : Finset ℕ)
      = {0} := by
  classical
  ext w
  simp only [boxCluster, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨rfl | rfl, h⟩
    · rfl
    · exact absurd (wit_reach_eq_zero h) (by norm_num)
  · rintro rfl
    exact ⟨Or.inl rfl, Relation.ReflTransGen.refl⟩

/-- **The boundary excess is real**: the window cluster volume strictly exceeds the finite-box
cluster at the same window and the same internal data. -/
theorem wit_strict :
    (boxCluster (fun _ : Unit => 0) (fun _ : Unit => 1) (fun _ : Unit => false) 0
        ({0, 1} : Finset ℕ)).card
      < (clusterIn witω 0 ({0, 1} : Finset ℕ)).card := by
  rw [wit_boxCluster, wit_clusterIn]
  norm_num

end Window
end LRP
