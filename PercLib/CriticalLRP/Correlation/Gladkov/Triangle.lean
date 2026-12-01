/-
Copyright (c) 2026 PercLib contributors. Released under Apache 2.0.

The concrete first-hit route events for Gladkov's finite-graph proof of
Theorem 6.2 (arXiv:2408.08457v2, Section 6.2), specialised to a triangle.
The root is 0, the target 1 is examined before the target 2, and the three
unordered pairs are the only possible edges. Loops remain in the native bond
configuration space but are discarded by its open graph.
-/
module

public import PercLib.CriticalLRP.Correlation.Gladkov.SquareAssembly
public import PercLib.Probability.Exploration.Transcript

/-!
# A concrete finite first-hit route partition for Gladkov's inequality

This module treats the arbitrary inhomogeneous triangle with DFS target order 1 then 2. It proves
root isolation after closure of both incident edges, the exact two-route probability calculation and
its application to the generic square assembly. Only the conditional decision-tree/vdBK estimates
remain as hypotheses; the example is not General I.2.7.
-/

set_option autoImplicit false

@[expose] public section

namespace PercLib.CriticalLRP.Correlation.Gladkov.Triangle

open PercLib.Percolation.Bond

/-- The root-to-first-target edge of the triangle. -/
def edgeAB : Sym2 (Fin 3) := s(0, 1)

/-- The root-to-second-target edge of the triangle. -/
def edgeAC : Sym2 (Fin 3) := s(0, 2)

/-- The edge joining the two targets of the triangle. -/
def edgeBC : Sym2 (Fin 3) := s(1, 2)

/-- The event that the depth-first exploration from 0 reaches target 1 first.
On the triangle, with target 1 examined before target 2, this is precisely that
`edgeAB` is open. If it is closed, the exploration next examines `edgeAC`. -/
def routeB : Set (Config (Fin 3)) := {ω | edgeAB ∈ ω}

/-- The complementary first-hit event: the exploration reaches target 2 after
finding `edgeAB` closed. -/
def routeC : Set (Config (Fin 3)) := {ω | edgeAB ∉ ω ∧ edgeAC ∈ ω}

/-- The native three-point event: both targets lie in the root component. -/
def threePoint : Set (Config (Fin 3)) := conn 0 1 ∩ conn 0 2

open MeasureTheory PercLib.Probability
open scoped ENNReal NNReal

/-- Reachability cannot leave a set closed under every open adjacency. -/
theorem mem_of_reachable {A : Set (Fin 3)} {ω : Config (Fin 3)} {x y : Fin 3}
    (h : (openGraph ω).Reachable x y) (hx : x ∈ A)
    (hA : ∀ a ∈ A, ∀ b, (openGraph ω).Adj a b → b ∈ A) : y ∈ A := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact hx
  | tail _ hstep ih => exact hA _ ih _ hstep

/-- If both edges at the root are closed, every vertex in its component is the root. -/
theorem eq_zero_of_conn_of_root_closed {ω : Config (Fin 3)} {y : Fin 3}
    (h : ω ∈ conn 0 y) (hab : edgeAB ∉ ω) (hac : edgeAC ∉ ω) : y = 0 := by
  have hy : y ∈ ({0} : Set (Fin 3)) := mem_of_reachable (A := ({0} : Set (Fin 3))) h
    (by simp) (by
      intro a ha b hadj
      simp only [Set.mem_singleton_iff] at ha ⊢
      subst a
      rw [openGraph_adj_iff] at hadj
      fin_cases b <;> simp_all [edgeAB, edgeAC])
  simpa using hy

/-- On the triangle, the root meets a target exactly when one of its two incident
edges is open. The third edge cannot help before the root has been reached. -/
theorem mem_conn_union_iff (ω : Config (Fin 3)) :
    (ω ∈ conn (0 : Fin 3) 1 ∨ ω ∈ conn 0 2) ↔ edgeAB ∈ ω ∨ edgeAC ∈ ω := by
  constructor
  · intro h
    by_cases hab : edgeAB ∈ ω
    · exact Or.inl hab
    · by_cases hac : edgeAC ∈ ω
      · exact Or.inr hac
      · rcases h with h | h
        · have := eq_zero_of_conn_of_root_closed h hab hac
          norm_num at this
        · have := eq_zero_of_conn_of_root_closed h hab hac
          norm_num at this
  · rintro (hab | hac)
    · exact Or.inl (mem_conn_of_mem (by decide) hab)
    · exact Or.inr (mem_conn_of_mem (by decide) hac)

/-- The two first-hit route events are disjoint. -/
theorem disjoint_routeB_routeC : Disjoint routeB routeC := by
  rw [Set.disjoint_left]
  intro ω hb hc
  exact hc.1 hb

/-- Each route is contained in the connection event to its own target. -/
theorem routeB_subset_conn : routeB ⊆ conn (0 : Fin 3) 1 := by
  intro ω hab
  exact mem_conn_of_mem (by decide) hab

/-- The second route is contained in the connection event to target 2. -/
theorem routeC_subset_conn : routeC ⊆ conn (0 : Fin 3) 2 := by
  intro ω hω
  exact mem_conn_of_mem (by decide) hω.2

/-- The first-hit routes partition the event that the root meets at least one target. -/
theorem route_union : routeB ∪ routeC = conn (0 : Fin 3) 1 ∪ conn 0 2 := by
  ext ω
  simp only [Set.mem_union, routeB, routeC, Set.mem_ofPred_eq]
  rw [mem_conn_union_iff]
  tauto

/-- The exact event-probability split for meeting at least one target. -/
theorem measure_route_union (π : Sym2 (Fin 3) → unitInterval) :
    law π routeB + law π routeC = law π (conn (0 : Fin 3) 1 ∪ conn 0 2) := by
  rw [← route_union]
  exact (measure_union disjoint_routeB_routeC MeasurableSet.of_discrete).symm

/-- Consequently the three-point event has exactly the route split used in
Gladkov's Section 6.2 and in `three_point_sq_le_of_dfs_route_bounds`. -/
theorem threePoint_eq_route_inter_union :
    threePoint = (routeB ∩ threePoint) ∪ (routeC ∩ threePoint) := by
  have hsub : threePoint ⊆ routeB ∪ routeC := by
    rw [route_union]
    intro ω hω
    exact Or.inl hω.1
  ext ω
  constructor
  · intro hω
    rcases hsub hω with hb | hc
    · exact Or.inl ⟨hb, hω⟩
    · exact Or.inr ⟨hc, hω⟩
  · rintro (⟨_, hω⟩ | ⟨_, hω⟩) <;> exact hω

/-- The exact finite three-point probability split, without a measurability or
positivity premise. -/
theorem measure_threePoint_split (π : Sym2 (Fin 3) → unitInterval) :
    law π threePoint = law π (routeB ∩ threePoint) + law π (routeC ∩ threePoint) := by
  conv_lhs => rw [threePoint_eq_route_inter_union]
  apply measure_union
  · rw [Set.disjoint_left]
    rintro ω ⟨hb, -⟩ ⟨hc, -⟩
    exact hc.1 hb
  · exact MeasurableSet.of_discrete

/-- The first route has exactly the mass of its unique open DFS edge. -/
theorem measure_routeB (π : Sym2 (Fin 3) → unitInterval) :
    law π routeB = (unitInterval.toNNReal (π edgeAB) : ℝ≥0∞) := by
  have he : Function.Injective (fun _ : Fin 1 => edgeAB) :=
    fun _ _ _ => Subsingleton.elim _ _
  simpa [law, routeB] using
    (prodBernoulli_transcript π (fun _ : Fin 1 => edgeAB) he (fun _ => true))

/-- The second route has mass `(1-P(edgeAB)) * P(edgeAC)`. This is the exact
adaptive two-query probability, not an independence assumption on the route. -/
theorem measure_routeC (π : Sym2 (Fin 3) → unitInterval) :
    law π routeC =
      (unitInterval.toNNReal (unitInterval.symm (π edgeAB)) : ℝ≥0∞) *
        (unitInterval.toNNReal (π edgeAC) : ℝ≥0∞) := by
  have he : Function.Injective (fun b : Bool => if b then edgeAC else edgeAB) := by
    intro a b hab
    cases a <;> cases b <;> simp_all [edgeAB, edgeAC]
  simpa [law, routeC, Fintype.prod_bool, Bool.forall_bool, mul_comm] using
    (prodBernoulli_transcript π (fun b : Bool => if b then edgeAC else edgeAB) he id)

/-- Each route mass is bounded by the corresponding two-point probability. -/
theorem measure_routeB_le_conn (π : Sym2 (Fin 3) → unitInterval) :
    law π routeB ≤ law π (conn (0 : Fin 3) 1) :=
  measure_mono routeB_subset_conn

/-- The second route mass is bounded by the root-to-target-2 probability. -/
theorem measure_routeC_le_conn (π : Sym2 (Fin 3) → unitInterval) :
    law π routeC ≤ law π (conn (0 : Fin 3) 2) :=
  measure_mono routeC_subset_conn

/-- The concrete triangle routes feed the existing final square assembly
literally. Only Gladkov's two conditional decision-tree/vdBK estimates remain
as hypotheses here; the DFS split and both route-two-point comparisons are
proved above. This is not a proof of the general I.2.7 input. -/
theorem three_point_sq_le_of_triangle_route_bounds
    (π : Sym2 (Fin 3) → unitInterval)
    (hb : law π (routeB ∩ threePoint) ^ 2 ≤
      2 * law π (conn (2 : Fin 3) 0) * law π (conn 1 2) * law π routeB)
    (hc : law π (routeC ∩ threePoint) ^ 2 ≤
      2 * law π (conn 0 1) * law π (conn 1 2) * law π routeC) :
    law π threePoint ^ 2 ≤
      8 * law π (conn (0 : Fin 3) 1) * law π (conn 1 2) * law π (conn 2 0) := by
  simpa only [threePoint] using
    (three_point_sq_le_of_dfs_route_bounds π 0 1 2 routeB routeC
      (by simpa only [threePoint] using measure_threePoint_split π)
      (by simpa only [threePoint] using hb)
      (by simpa only [threePoint] using hc)
      (measure_routeB_le_conn π) (by
        rw [conn_symm]
        exact measure_routeC_le_conn π))

/-- The remaining two hypotheses of the adapter are instantiated at zero
intensity. This is only the smallest-case non-vacuity check; the positive-mass
route check below is separate. -/
example : law (fun _ : Sym2 (Fin 3) => 0) threePoint ^ 2 ≤
    8 * law (fun _ : Sym2 (Fin 3) => 0) (conn (0 : Fin 3) 1) *
      law (fun _ : Sym2 (Fin 3) => 0) (conn 1 2) *
      law (fun _ : Sym2 (Fin 3) => 0) (conn 2 0) := by
  let π : Sym2 (Fin 3) → unitInterval := fun _ => 0
  have hB : law π routeB = 0 := by rw [measure_routeB]; simp [π]
  have hC : law π routeC = 0 := by rw [measure_routeC]; simp [π]
  have hBT : law π (routeB ∩ threePoint) = 0 :=
    measure_mono_null Set.inter_subset_left hB
  have hCT : law π (routeC ∩ threePoint) = 0 :=
    measure_mono_null Set.inter_subset_left hC
  change law π threePoint ^ 2 ≤
    8 * law π (conn (0 : Fin 3) 1) * law π (conn 1 2) * law π (conn 2 0)
  apply three_point_sq_le_of_triangle_route_bounds
  · rw [hBT, hB]
    simp
  · rw [hCT, hC]
    simp

/-- Non-vacuity: at edge probability `1/2`, the two first-hit route masses are
respectively `1/2` and `1/4`, so neither branch of the partition is degenerate. -/
example :
    law (fun _ : Sym2 (Fin 3) => (⟨1/2, by norm_num⟩ : unitInterval)) routeB =
        (1 / 2 : ℝ≥0∞) ∧
      law (fun _ : Sym2 (Fin 3) => (⟨1/2, by norm_num⟩ : unitInterval)) routeC =
        (1 / 4 : ℝ≥0∞) := by
  have hp : (unitInterval.toNNReal (⟨1/2, by norm_num⟩ : unitInterval) : ℝ≥0∞) =
      1 / 2 := by
    change ((1 / 2 : ℝ≥0) : ℝ≥0∞) = _
    simp
  have hpc : (unitInterval.toNNReal
      (unitInterval.symm (⟨1/2, by norm_num⟩ : unitInterval)) : ℝ≥0∞) = 1 / 2 := by
    have h : unitInterval.toNNReal
        (unitInterval.symm (⟨1/2, by norm_num⟩ : unitInterval)) = 1 / 2 := by
      apply NNReal.eq
      norm_num [unitInterval.coe_symm_eq]
    rw [h]
    exact hp
  rw [measure_routeB, measure_routeC]
  constructor
  · exact hp
  · rw [hp, hpc]
    norm_num only [one_div]
    have h4 : (4 : ℝ≥0∞) = ((4 : ℝ≥0) : ℝ≥0∞) := by norm_num
    rw [← ENNReal.coe_inv_two, h4,
      ← ENNReal.coe_inv (by norm_num : (4 : ℝ≥0) ≠ 0), ← ENNReal.coe_mul]
    norm_num

end PercLib.CriticalLRP.Correlation.Gladkov.Triangle

set_option linter.hashCommand false

#print axioms PercLib.CriticalLRP.Correlation.Gladkov.Triangle.route_union
#print axioms PercLib.CriticalLRP.Correlation.Gladkov.Triangle.measure_route_union
#print axioms PercLib.CriticalLRP.Correlation.Gladkov.Triangle.measure_threePoint_split
#print axioms PercLib.CriticalLRP.Correlation.Gladkov.Triangle.measure_routeB
#print axioms PercLib.CriticalLRP.Correlation.Gladkov.Triangle.measure_routeC
#print axioms
  PercLib.CriticalLRP.Correlation.Gladkov.Triangle.three_point_sq_le_of_triangle_route_bounds
