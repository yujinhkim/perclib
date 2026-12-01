/-
Copyright (c) 2026 PercLib contributors. Released under Apache 2.0.

Ordered DFS route partition and exact inhomogeneous route masses for the
five-vertex host in `Defs.lean`.
-/
module

public import PercLib.CriticalLRP.Correlation.Gladkov.DFS.Defs

/-!
# Exact probabilities for the five-vertex DFS

Supported-graph cuts and distinct-coordinate product formulas evaluate the
first-target routes and prove both route estimates without any vdBK input.
-/

set_option autoImplicit false

@[expose] public section

namespace PercLib.CriticalLRP.Correlation.Gladkov.DFSFive

attribute [local instance] Classical.propDecidable

open MeasureTheory PercLib.Probability PercLib.Percolation.Bond
open scoped ENNReal NNReal

/-! ### The supported finite host and its native inhomogeneous law -/

@[simp] theorem stem_mem_hostEdges : stem ∈ hostEdges := by simp [hostEdges]
@[simp] theorem armB_mem_hostEdges : armB ∈ hostEdges := by simp [hostEdges]
@[simp] theorem armC_mem_hostEdges : armC ∈ hostEdges := by simp [hostEdges]
@[simp] theorem cross_mem_hostEdges : cross ∈ hostEdges := by simp [hostEdges]
@[simp] theorem side_mem_hostEdges : side ∈ hostEdges := by simp [hostEdges]

@[simp] theorem stem_mem_host : stem ∈ host.edgeSet := by
  simp [host, hostEdges, stem, a, d]
@[simp] theorem armB_mem_host : armB ∈ host.edgeSet := by
  simp [host, hostEdges, armB, b, d]
@[simp] theorem armC_mem_host : armC ∈ host.edgeSet := by
  simp [host, hostEdges, armC, c, d]
@[simp] theorem cross_mem_host : cross ∈ host.edgeSet := by
  simp [host, hostEdges, cross, b, c]
@[simp] theorem side_mem_host : side ∈ host.edgeSet := by
  simp [host, hostEdges, side, a, u]

@[simp] theorem profile_stem (p : Fin 5 → unitInterval) : profile p stem = p 0 := by
  simp [profile]

@[simp] theorem profile_armB (p : Fin 5 → unitInterval) : profile p armB = p 1 := by
  simp [profile, stem, armB, a, b, d]

@[simp] theorem profile_armC (p : Fin 5 → unitInterval) : profile p armC = p 2 := by
  simp [profile, stem, armB, armC, a, b, c, d]

@[simp] theorem profile_cross (p : Fin 5 → unitInterval) : profile p cross = p 3 := by
  simp [profile, stem, armB, armC, cross, a, b, c, d]

@[simp] theorem profile_side (p : Fin 5 → unitInterval) : profile p side = p 4 := by
  simp [profile, stem, armB, armC, cross, side, a, b, c, d, u]

/-- The native product law charges no bond outside the displayed host. -/
theorem profile_eq_zero_of_not_mem_host (p : Fin 5 → unitInterval)
    {e : Sym2 (Fin 5)} (he : e ∉ host.edgeSet) : profile p e = 0 := by
  simp only [profile]
  split_ifs with hstem hB hC hcross hside
  · subst e
    exact absurd stem_mem_host he
  · subst e
    exact absurd armB_mem_host he
  · subst e
    exact absurd armC_mem_host he
  · subst e
    exact absurd cross_mem_host he
  · subst e
    exact absurd side_mem_host he
  · rfl

/-- Almost surely, a configuration of the native law is supported on the five host bonds. -/
theorem ae_config_subset_hostEdges (p : Fin 5 → unitInterval) :
    ∀ᵐ ω ∂law (profile p), ω ⊆ hostEdges := by
  filter_upwards [ae_config_subset_host host (profile p)
    (fun e he => profile_eq_zero_of_not_mem_host p he)] with ω hω
  intro e he
  have he' : e ∈ hostEdges ∧ ¬e.IsDiag := by
    simpa [host] using hω he
  exact he'.1

/-! ### Pointwise DFS descriptions and direct route inclusions -/

theorem mem_routeB_iff (ω : Config (Fin 5)) :
    ω ∈ routeB ↔ stem ∈ ω ∧ armB ∈ ω := by
  by_cases hs : stem ∈ ω <;> by_cases hb : armB ∈ ω <;>
    simp [routeB, firstTarget, hs, hb, b, c]

theorem mem_routeC_iff (ω : Config (Fin 5)) :
    ω ∈ routeC ↔ stem ∈ ω ∧ armB ∉ ω ∧ armC ∈ ω := by
  by_cases hs : stem ∈ ω <;> by_cases hb : armB ∈ ω <;> by_cases hc : armC ∈ ω <;>
    simp [routeC, firstTarget, hs, hb, hc, b, c]

theorem routeB_subset_routeC_compl : ∀ ω ∈ routeB, ω ∉ routeC := by
  intro ω hb hc
  exact (mem_routeC_iff ω).1 hc |>.2.1 ((mem_routeB_iff ω).1 hb).2

theorem disjoint_routeB_routeC : Disjoint routeB routeC := by
  rw [Set.disjoint_left]
  exact fun ω hb hc => routeB_subset_routeC_compl ω hb hc

theorem routeB_subset_conn : routeB ⊆ conn a b := by
  intro ω hω
  obtain ⟨hs, hb⟩ := (mem_routeB_iff ω).1 hω
  exact (mem_conn_of_mem (by decide : a ≠ d) hs).trans
    (mem_conn_of_mem (by decide : d ≠ b) hb)

theorem routeC_subset_conn : routeC ⊆ conn a c := by
  intro ω hω
  obtain ⟨hs, -, hc⟩ := (mem_routeC_iff ω).1 hω
  exact (mem_conn_of_mem (by decide : a ≠ d) hs).trans
    (mem_conn_of_mem (by decide : d ≠ c) hc)

/-! ### Cut arguments on the actual supported open graph -/

/-- Reachability cannot leave a set closed under every open adjacency. -/
theorem mem_of_reachable {A : Set (Fin 5)} {ω : Config (Fin 5)} {x y : Fin 5}
    (h : (openGraph ω).Reachable x y) (hx : x ∈ A)
    (hA : ∀ v ∈ A, ∀ w, (openGraph ω).Adj v w → w ∈ A) : y ∈ A := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact hx
  | tail _ hstep ih => exact hA _ ih _ hstep

/-- If the stem is closed, the root can only reach itself and the ordered side leaf. -/
theorem root_region_of_reachable_of_stem_closed {ω : Config (Fin 5)}
    (hω : ω ⊆ hostEdges) (hs : stem ∉ ω) {y : Fin 5}
    (h : (openGraph ω).Reachable a y) : y = a ∨ y = u := by
  have hy : y ∈ ({a, u} : Set (Fin 5)) := mem_of_reachable (A := ({a, u} : Set (Fin 5))) h
    (by simp) (by
      intro v hv w hadj
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv ⊢
      rw [openGraph_adj_iff] at hadj
      have he : s(v, w) ∈ hostEdges := hω hadj.1
      rcases hv with rfl | rfl
      · fin_cases w <;> simp_all [hostEdges, stem, armB, armC, cross, side,
          a, b, c, d, u]
      · fin_cases w <;> simp_all [hostEdges, stem, armB, armC, cross, side,
          a, b, c, d, u])
  simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hy

/-- If both target arms are closed, the root cannot escape through either arm. -/
theorem root_region_of_reachable_of_arms_closed {ω : Config (Fin 5)}
    (hω : ω ⊆ hostEdges) (hb : armB ∉ ω) (hc : armC ∉ ω) {y : Fin 5}
    (h : (openGraph ω).Reachable a y) : y = a ∨ y = d ∨ y = u := by
  have hy : y ∈ ({a, d, u} : Set (Fin 5)) :=
    mem_of_reachable (A := ({a, d, u} : Set (Fin 5))) h (by simp) (by
      intro v hv w hadj
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv ⊢
      rw [openGraph_adj_iff] at hadj
      have he : s(v, w) ∈ hostEdges := hω hadj.1
      rcases hv with rfl | rfl | rfl
      · fin_cases w <;> simp_all [hostEdges, stem, armB, armC, cross, side,
          a, b, c, d, u]
      · fin_cases w <;> simp_all [hostEdges, stem, armB, armC, cross, side,
          a, b, c, d, u]
      · fin_cases w <;> simp_all [hostEdges, stem, armB, armC, cross, side,
          a, b, c, d, u])
  simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hy

/-- Any supported root-to-target connection uses the stem. -/
theorem stem_of_conn_of_target {ω : Config (Fin 5)} (hω : ω ⊆ hostEdges)
    {y : Fin 5} (hy : y = b ∨ y = c) (hconn : ω ∈ conn a y) : stem ∈ ω := by
  by_contra hs
  rcases root_region_of_reachable_of_stem_closed hω hs hconn with h | h
  · rcases hy with rfl | rfl <;> simp [a, b, c] at h
  · rcases hy with rfl | rfl <;> simp [b, c, u] at h

/-- Any supported root-to-target connection uses at least one of the two target arms. -/
theorem arm_open_of_conn_of_target {ω : Config (Fin 5)} (hω : ω ⊆ hostEdges)
    {y : Fin 5} (hy : y = b ∨ y = c) (hconn : ω ∈ conn a y) : armB ∈ ω ∨ armC ∈ ω := by
  by_contra h
  push Not at h
  rcases root_region_of_reachable_of_arms_closed hω h.1 h.2 hconn with hr | hr | hr
  · rcases hy with rfl | rfl <;> simp [a, b, c] at hr
  · rcases hy with rfl | rfl <;> simp [b, c, d] at hr
  · rcases hy with rfl | rfl <;> simp [b, c, u] at hr

end PercLib.CriticalLRP.Correlation.Gladkov.DFSFive

namespace PercLib.CriticalLRP.Correlation.Gladkov.DFSFive

attribute [local instance] Classical.propDecidable

open MeasureTheory PercLib.Probability PercLib.Percolation.Bond
open scoped ENNReal NNReal

/-! ### The exact first-target route partition -/

/-- On a host-supported configuration the two ordered first-target routes are
exactly the event that the root meets at least one target. -/
theorem mem_route_union_of_supported {ω : Config (Fin 5)} (hω : ω ⊆ hostEdges) :
    ω ∈ routeB ∪ routeC ↔ ω ∈ conn a b ∪ conn a c := by
  constructor
  · rintro (hb | hc)
    · exact Or.inl (routeB_subset_conn hb)
    · exact Or.inr (routeC_subset_conn hc)
  · rintro (hb | hc)
    · have hs := stem_of_conn_of_target hω (Or.inl rfl) hb
      have harms := arm_open_of_conn_of_target hω (Or.inl rfl) hb
      by_cases hbopen : armB ∈ ω
      · exact Or.inl ((mem_routeB_iff ω).2 ⟨hs, hbopen⟩)
      · exact Or.inr ((mem_routeC_iff ω).2 ⟨hs, hbopen, harms.resolve_left hbopen⟩)
    · have hs := stem_of_conn_of_target hω (Or.inr rfl) hc
      have harms := arm_open_of_conn_of_target hω (Or.inr rfl) hc
      by_cases hbopen : armB ∈ ω
      · exact Or.inl ((mem_routeB_iff ω).2 ⟨hs, hbopen⟩)
      · exact Or.inr ((mem_routeC_iff ω).2 ⟨hs, hbopen, harms.resolve_left hbopen⟩)

theorem route_union_ae (p : Fin 5 → unitInterval) :
    routeB ∪ routeC =ᵐ[law (profile p)] conn a b ∪ conn a c := by
  filter_upwards [ae_config_subset_hostEdges p] with ω hω
  exact propext (mem_route_union_of_supported hω)

/-- Exact mass split for root-to-at-least-one-target. -/
theorem measure_route_union (p : Fin 5 → unitInterval) :
    law (profile p) routeB + law (profile p) routeC =
      law (profile p) (conn a b ∪ conn a c) := by
  calc
    law (profile p) routeB + law (profile p) routeC = law (profile p) (routeB ∪ routeC) :=
      (measure_union disjoint_routeB_routeC MeasurableSet.of_discrete).symm
    _ = law (profile p) (conn a b ∪ conn a c) := measure_congr (route_union_ae p)

/-- The route decomposition of the native three-point event, almost surely. -/
theorem threePoint_eq_route_inter_union_ae (p : Fin 5 → unitInterval) :
    threePoint =ᵐ[law (profile p)]
      (routeB ∩ threePoint) ∪ (routeC ∩ threePoint) := by
  filter_upwards [ae_config_subset_hostEdges p] with ω hω
  apply propext
  constructor
  · intro ht
    have hu : ω ∈ conn a b ∪ conn a c := Or.inl ht.1
    rcases (mem_route_union_of_supported hω).2 hu with hb | hc
    · exact Or.inl ⟨hb, ht⟩
    · exact Or.inr ⟨hc, ht⟩
  · rintro (⟨-, ht⟩ | ⟨-, ht⟩) <;> exact ht

/-- Exact probability split used by the final square assembly. -/
theorem measure_threePoint_split (p : Fin 5 → unitInterval) :
    law (profile p) threePoint =
      law (profile p) (routeB ∩ threePoint) + law (profile p) (routeC ∩ threePoint) := by
  calc
    law (profile p) threePoint = law (profile p)
        ((routeB ∩ threePoint) ∪ (routeC ∩ threePoint)) :=
      measure_congr (threePoint_eq_route_inter_union_ae p)
    _ = law (profile p) (routeB ∩ threePoint) + law (profile p) (routeC ∩ threePoint) := by
      apply measure_union
      · exact disjoint_routeB_routeC.mono Set.inter_subset_left Set.inter_subset_left
      · exact MeasurableSet.of_discrete

/-! ### Exact adaptive route masses -/

theorem measure_routeB (p : Fin 5 → unitInterval) :
    law (profile p) routeB =
      (unitInterval.toNNReal (p 0) : ℝ≥0∞) * (unitInterval.toNNReal (p 1) : ℝ≥0∞) := by
  let e : Bool → Sym2 (Fin 5) := fun i => if i then armB else stem
  have he : Function.Injective e := by
    intro i j hij
    cases i <;> cases j <;> simp_all [e, stem, armB, a, b, d]
  have hset : routeB = {ω : Config (Fin 5) | ∀ i, e i ∈ ω ↔ (fun _ => true) i = true} := by
    ext ω
    rw [Set.mem_ofPred_eq, mem_routeB_iff]
    constructor
    · intro h i
      cases i <;> simp [e, h.1, h.2]
    · intro h
      exact ⟨by simpa [e] using h false, by simpa [e] using h true⟩
  rw [hset]
  simpa [law, e, Fintype.prod_bool, Bool.forall_bool, mul_comm] using
    (prodBernoulli_transcript (profile p) e he (fun _ => true))

theorem measure_routeC (p : Fin 5 → unitInterval) :
    law (profile p) routeC =
      (unitInterval.toNNReal (p 0) : ℝ≥0∞) *
        (unitInterval.toNNReal (unitInterval.symm (p 1)) : ℝ≥0∞) *
          (unitInterval.toNNReal (p 2) : ℝ≥0∞) := by
  let e : Fin 3 → Sym2 (Fin 5) := fun i => if i = 0 then stem else if i = 1 then armB else armC
  let bits : Fin 3 → Bool := fun i => if i = 1 then false else true
  have he : Function.Injective e := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [e, stem, armB, armC, a, b, c, d]
  have hset : routeC = {ω : Config (Fin 5) | ∀ i, e i ∈ ω ↔ bits i = true} := by
    ext ω
    rw [Set.mem_ofPred_eq, mem_routeC_iff]
    constructor
    · intro h i
      fin_cases i <;> simp [e, bits, h.1, h.2.1, h.2.2]
    · intro h
      refine ⟨?_, ?_, ?_⟩
      · simpa [e, bits] using h 0
      · simpa [e, bits] using h 1
      · simpa [e, bits] using h 2
  rw [hset]
  simpa [law, e, bits, Fin.prod_univ_three, Bool.forall_bool] using
    (prodBernoulli_transcript (profile p) e he bits)

/-- Route masses are bounded by the corresponding native two-point masses. -/
theorem measure_routeB_le_conn (p : Fin 5 → unitInterval) :
    law (profile p) routeB ≤ law (profile p) (conn a b) :=
  measure_mono routeB_subset_conn

theorem measure_routeC_le_conn (p : Fin 5 → unitInterval) :
    law (profile p) routeC ≤ law (profile p) (conn a c) :=
  measure_mono routeC_subset_conn

end PercLib.CriticalLRP.Correlation.Gladkov.DFSFive

namespace PercLib.CriticalLRP.Correlation.Gladkov.DFSFive

attribute [local instance] Classical.propDecidable

open MeasureTheory PercLib.Probability PercLib.Percolation.Bond
open scoped ENNReal NNReal

/-! ### Exact route--three-point witness events -/

theorem root_region_of_reachable_of_c_cut {ω : Config (Fin 5)}
    (hω : ω ⊆ hostEdges) (hc : armC ∉ ω) (hx : cross ∉ ω) {y : Fin 5}
    (h : (openGraph ω).Reachable a y) : y = a ∨ y = b ∨ y = d ∨ y = u := by
  have hy : y ∈ ({a, b, d, u} : Set (Fin 5)) :=
    mem_of_reachable (A := ({a, b, d, u} : Set (Fin 5))) h (by simp) (by
      intro v hv w hadj
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv ⊢
      rw [openGraph_adj_iff] at hadj
      have he : s(v, w) ∈ hostEdges := hω hadj.1
      rcases hv with rfl | rfl | rfl | rfl
      all_goals fin_cases w <;> simp_all [hostEdges, stem, armB, armC, cross, side,
        a, b, c, d, u])
  simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hy

theorem root_region_of_reachable_of_b_cut {ω : Config (Fin 5)}
    (hω : ω ⊆ hostEdges) (hb : armB ∉ ω) (hx : cross ∉ ω) {y : Fin 5}
    (h : (openGraph ω).Reachable a y) : y = a ∨ y = c ∨ y = d ∨ y = u := by
  have hy : y ∈ ({a, c, d, u} : Set (Fin 5)) :=
    mem_of_reachable (A := ({a, c, d, u} : Set (Fin 5))) h (by simp) (by
      intro v hv w hadj
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv ⊢
      rw [openGraph_adj_iff] at hadj
      have he : s(v, w) ∈ hostEdges := hω hadj.1
      rcases hv with rfl | rfl | rfl | rfl
      all_goals fin_cases w <;> simp_all [hostEdges, stem, armB, armC, cross, side,
        a, b, c, d, u, Sym2.eq_swap])
  simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hy

theorem mem_routeBThree_of_supported {ω : Config (Fin 5)} (hω : ω ⊆ hostEdges) :
    ω ∈ routeBThree ↔ stem ∈ ω ∧ armB ∈ ω ∧ (armC ∈ ω ∨ cross ∈ ω) := by
  constructor
  · intro ht
    obtain ⟨hs, hb⟩ := (mem_routeB_iff ω).1 ht.1
    by_cases hc : armC ∈ ω
    · exact ⟨hs, hb, Or.inl hc⟩
    by_cases hx : cross ∈ ω
    · exact ⟨hs, hb, Or.inr hx⟩
    rcases root_region_of_reachable_of_c_cut hω hc hx ht.2.2 with hy | hy | hy | hy
    all_goals simp [a, b, c, d, u] at hy
  · rintro ⟨hs, hb, hc | hx⟩
    · have hr : ω ∈ routeB := (mem_routeB_iff ω).2 ⟨hs, hb⟩
      refine ⟨hr, routeB_subset_conn hr, ?_⟩
      exact (mem_conn_of_mem (by decide : a ≠ d) hs).trans
        (mem_conn_of_mem (by decide : d ≠ c) hc)
    · have hr : ω ∈ routeB := (mem_routeB_iff ω).2 ⟨hs, hb⟩
      refine ⟨hr, routeB_subset_conn hr, ?_⟩
      exact conn_trans (routeB_subset_conn hr) (mem_conn_of_mem (by decide : b ≠ c) hx)

theorem mem_routeCThree_of_supported {ω : Config (Fin 5)} (hω : ω ⊆ hostEdges) :
    ω ∈ routeCThree ↔ stem ∈ ω ∧ armB ∉ ω ∧ armC ∈ ω ∧ cross ∈ ω := by
  constructor
  · intro ht
    obtain ⟨hs, hb, hc⟩ := (mem_routeC_iff ω).1 ht.1
    by_cases hx : cross ∈ ω
    · exact ⟨hs, hb, hc, hx⟩
    rcases root_region_of_reachable_of_b_cut hω hb hx ht.2.1 with hy | hy | hy | hy
    all_goals simp [a, b, c, d, u] at hy
  · rintro ⟨hs, hb, hc, hx⟩
    have hr : ω ∈ routeC := (mem_routeC_iff ω).2 ⟨hs, hb, hc⟩
    have hbc : ω ∈ conn b c := mem_conn_of_mem (by decide : b ≠ c) hx
    rw [conn_symm] at hbc
    have hab : ω ∈ conn a b := conn_trans
      ((mem_conn_of_mem (by decide : a ≠ d) hs).trans
        (mem_conn_of_mem (by decide : d ≠ c) hc)) hbc
    exact ⟨hr, hab, routeC_subset_conn hr⟩

theorem routeBThree_eq_witnesses_ae (p : Fin 5 → unitInterval) :
    routeBThree =ᵐ[law (profile p)] routeBViaArmC ∪ routeBViaCross := by
  filter_upwards [ae_config_subset_hostEdges p] with ω hω
  apply propext
  rw [mem_routeBThree_of_supported hω]
  simp only [routeBViaArmC, routeBViaCross, Set.mem_union, Set.mem_ofPred_eq]
  tauto

theorem routeCThree_eq_witness_ae (p : Fin 5 → unitInterval) :
    routeCThree =ᵐ[law (profile p)] routeCThreeWitness := by
  filter_upwards [ae_config_subset_hostEdges p] with ω hω
  exact propext (mem_routeCThree_of_supported hω)

theorem hostEdges3_injective : Function.Injective
    (fun i : Fin 3 => if i = 0 then stem else if i = 1 then armB else armC) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [stem, armB, armC, a, b, c, d]

theorem hostEdges4_injective : Function.Injective
    (fun i : Fin 4 => if i = 0 then stem else if i = 1 then armB else
      if i = 2 then armC else cross) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [stem, armB, armC, cross, a, b, c, d]

theorem measure_routeBViaArmC (p : Fin 5 → unitInterval) :
    law (profile p) routeBViaArmC =
      (unitInterval.toNNReal (p 0) : ℝ≥0∞) * (unitInterval.toNNReal (p 1) : ℝ≥0∞) *
        (unitInterval.toNNReal (p 2) : ℝ≥0∞) := by
  let e : Fin 3 → Sym2 (Fin 5) := fun i => if i = 0 then stem else if i = 1 then armB else armC
  have he : Function.Injective e := hostEdges3_injective
  have hset : routeBViaArmC = {ω : Config (Fin 5) | ∀ i, e i ∈ ω} := by
    ext ω
    rw [Set.mem_ofPred_eq]
    constructor
    · intro h i
      fin_cases i <;> simp_all [e, routeBViaArmC]
    · intro h
      refine ⟨?_, ?_, ?_⟩
      · simpa [e] using h 0
      · simpa [e] using h 1
      · simpa [e] using h 2
  rw [hset]
  have h := prodBernoulli_transcript (profile p) e he (fun _ => true)
  simpa [law, e, Fin.prod_univ_three, Bool.forall_bool] using h

theorem measure_routeBViaCross (p : Fin 5 → unitInterval) :
    law (profile p) routeBViaCross =
      (unitInterval.toNNReal (p 0) : ℝ≥0∞) * (unitInterval.toNNReal (p 1) : ℝ≥0∞) *
        (unitInterval.toNNReal (unitInterval.symm (p 2)) : ℝ≥0∞) *
          (unitInterval.toNNReal (p 3) : ℝ≥0∞) := by
  let e : Fin 4 → Sym2 (Fin 5) := fun i =>
    if i = 0 then stem else if i = 1 then armB else if i = 2 then armC else cross
  let bits : Fin 4 → Bool := fun i => if i = 2 then false else true
  have he : Function.Injective e := hostEdges4_injective
  have hset : routeBViaCross = {ω : Config (Fin 5) | ∀ i, e i ∈ ω ↔ bits i = true} := by
    ext ω
    rw [Set.mem_ofPred_eq]
    constructor
    · intro h i
      fin_cases i <;> simp_all [e, bits, routeBViaCross]
    · intro h
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa [e, bits] using h 0
      · simpa [e, bits] using h 1
      · simpa [e, bits] using h 2
      · simpa [e, bits] using h 3
  rw [hset]
  simpa [law, e, bits, Fin.prod_univ_four, Bool.forall_bool] using
    (prodBernoulli_transcript (profile p) e he bits)

theorem measure_routeCThreeWitness (p : Fin 5 → unitInterval) :
    law (profile p) routeCThreeWitness =
      (unitInterval.toNNReal (p 0) : ℝ≥0∞) *
        (unitInterval.toNNReal (unitInterval.symm (p 1)) : ℝ≥0∞) *
          (unitInterval.toNNReal (p 2) : ℝ≥0∞) * (unitInterval.toNNReal (p 3) : ℝ≥0∞) := by
  let e : Fin 4 → Sym2 (Fin 5) := fun i =>
    if i = 0 then stem else if i = 1 then armB else if i = 2 then armC else cross
  let bits : Fin 4 → Bool := fun i => if i = 1 then false else true
  have he : Function.Injective e := hostEdges4_injective
  have hset : routeCThreeWitness = {ω : Config (Fin 5) | ∀ i, e i ∈ ω ↔ bits i = true} := by
    ext ω
    rw [Set.mem_ofPred_eq]
    constructor
    · intro h i
      fin_cases i <;> simp_all [e, bits, routeCThreeWitness]
    · intro h
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa [e, bits] using h 0
      · simpa [e, bits] using h 1
      · simpa [e, bits] using h 2
      · simpa [e, bits] using h 3
  rw [hset]
  simpa [law, e, bits, Fin.prod_univ_four, Bool.forall_bool] using
    (prodBernoulli_transcript (profile p) e he bits)

/-- The two first-route continuation witnesses are disjoint and have the displayed masses. -/
theorem measure_routeBThree (p : Fin 5 → unitInterval) :
    law (profile p) routeBThree =
      (unitInterval.toNNReal (p 0) : ℝ≥0∞) * (unitInterval.toNNReal (p 1) : ℝ≥0∞) *
        (unitInterval.toNNReal (p 2) : ℝ≥0∞) +
      (unitInterval.toNNReal (p 0) : ℝ≥0∞) * (unitInterval.toNNReal (p 1) : ℝ≥0∞) *
        (unitInterval.toNNReal (unitInterval.symm (p 2)) : ℝ≥0∞) *
          (unitInterval.toNNReal (p 3) : ℝ≥0∞) := by
  have hd : Disjoint routeBViaArmC routeBViaCross := by
    rw [Set.disjoint_left]
    intro ω hω hω'
    exact hω'.2.2.1 hω.2.2
  calc
    law (profile p) routeBThree = law (profile p) (routeBViaArmC ∪ routeBViaCross) :=
      measure_congr (routeBThree_eq_witnesses_ae p)
    _ = law (profile p) routeBViaArmC + law (profile p) routeBViaCross :=
      measure_union hd MeasurableSet.of_discrete
    _ = _ := by rw [measure_routeBViaArmC, measure_routeBViaCross]

theorem measure_routeCThree (p : Fin 5 → unitInterval) :
    law (profile p) routeCThree =
      (unitInterval.toNNReal (p 0) : ℝ≥0∞) *
        (unitInterval.toNNReal (unitInterval.symm (p 1)) : ℝ≥0∞) *
          (unitInterval.toNNReal (p 2) : ℝ≥0∞) * (unitInterval.toNNReal (p 3) : ℝ≥0∞) := by
  calc
    law (profile p) routeCThree = law (profile p) routeCThreeWitness :=
      measure_congr (routeCThree_eq_witness_ae p)
    _ = _ := measure_routeCThreeWitness p

end PercLib.CriticalLRP.Correlation.Gladkov.DFSFive

namespace PercLib.CriticalLRP.Correlation.Gladkov.DFSFive

attribute [local instance] Classical.propDecidable

open MeasureTheory PercLib.Probability PercLib.Percolation.Bond
open scoped ENNReal NNReal

/-! ### Exact two-point masses -/

theorem mem_conn_ab_of_supported {ω : Config (Fin 5)} (hω : ω ⊆ hostEdges) :
    ω ∈ conn a b ↔ stem ∈ ω ∧ (armB ∈ ω ∨ armC ∈ ω ∧ cross ∈ ω) := by
  constructor
  · intro hab
    have hs := stem_of_conn_of_target hω (Or.inl rfl) hab
    refine ⟨hs, ?_⟩
    by_cases hb : armB ∈ ω
    · exact Or.inl hb
    refine Or.inr ⟨?_, ?_⟩
    · by_contra hc
      rcases arm_open_of_conn_of_target hω (Or.inl rfl) hab with hb' | hc' <;> contradiction
    · by_contra hx
      rcases root_region_of_reachable_of_b_cut hω hb hx hab with hy | hy | hy | hy
      all_goals simp [a, b, c, d, u] at hy
  · rintro ⟨hs, hb | ⟨hc, hx⟩⟩
    · exact (mem_conn_of_mem (by decide : a ≠ d) hs).trans
        (mem_conn_of_mem (by decide : d ≠ b) hb)
    · have hac : ω ∈ conn a c := (mem_conn_of_mem (by decide : a ≠ d) hs).trans
        (mem_conn_of_mem (by decide : d ≠ c) hc)
      have hcb : ω ∈ conn c b := by
        have hbc : ω ∈ conn b c := mem_conn_of_mem (by decide : b ≠ c) hx
        rwa [conn_symm] at hbc
      exact conn_trans hac hcb

theorem mem_conn_ac_of_supported {ω : Config (Fin 5)} (hω : ω ⊆ hostEdges) :
    ω ∈ conn a c ↔ stem ∈ ω ∧ (armC ∈ ω ∨ armB ∈ ω ∧ cross ∈ ω) := by
  constructor
  · intro hac
    have hs := stem_of_conn_of_target hω (Or.inr rfl) hac
    refine ⟨hs, ?_⟩
    by_cases hc : armC ∈ ω
    · exact Or.inl hc
    refine Or.inr ⟨?_, ?_⟩
    · by_contra hb
      rcases arm_open_of_conn_of_target hω (Or.inr rfl) hac with hb' | hc' <;> contradiction
    · by_contra hx
      rcases root_region_of_reachable_of_c_cut hω hc hx hac with hy | hy | hy | hy
      all_goals simp [a, b, c, d, u] at hy
  · rintro ⟨hs, hc | ⟨hb, hx⟩⟩
    · exact (mem_conn_of_mem (by decide : a ≠ d) hs).trans
        (mem_conn_of_mem (by decide : d ≠ c) hc)
    · exact conn_trans (routeB_subset_conn ((mem_routeB_iff ω).2 ⟨hs, hb⟩))
        (mem_conn_of_mem (by decide : b ≠ c) hx)

theorem eq_of_reachable_of_b_isolated {ω : Config (Fin 5)}
    (hω : ω ⊆ hostEdges) (hb : armB ∉ ω) (hx : cross ∉ ω) {y : Fin 5}
    (h : (openGraph ω).Reachable b y) : y = b := by
  have hy : y ∈ ({b} : Set (Fin 5)) := mem_of_reachable (A := ({b} : Set (Fin 5))) h
    (by simp) (by
      intro v hv w hadj
      simp only [Set.mem_singleton_iff] at hv ⊢
      subst v
      rw [openGraph_adj_iff] at hadj
      have he : s(b, w) ∈ hostEdges := hω hadj.1
      fin_cases w <;> simp_all [hostEdges, stem, armB, armC, cross, side,
        a, b, c, d, u, Sym2.eq_swap])
  exact Set.mem_singleton_iff.mp hy

theorem eq_of_reachable_of_c_isolated {ω : Config (Fin 5)}
    (hω : ω ⊆ hostEdges) (hc : armC ∉ ω) (hx : cross ∉ ω) {y : Fin 5}
    (h : (openGraph ω).Reachable c y) : y = c := by
  have hy : y ∈ ({c} : Set (Fin 5)) := mem_of_reachable (A := ({c} : Set (Fin 5))) h
    (by simp) (by
      intro v hv w hadj
      simp only [Set.mem_singleton_iff] at hv ⊢
      subst v
      rw [openGraph_adj_iff] at hadj
      have he : s(c, w) ∈ hostEdges := hω hadj.1
      fin_cases w <;> simp_all [hostEdges, stem, armB, armC, cross, side,
        a, b, c, d, u, Sym2.eq_swap])
  exact Set.mem_singleton_iff.mp hy

theorem mem_conn_bc_of_supported {ω : Config (Fin 5)} (hω : ω ⊆ hostEdges) :
    ω ∈ conn b c ↔ cross ∈ ω ∨ armB ∈ ω ∧ armC ∈ ω := by
  constructor
  · intro hbc
    by_cases hx : cross ∈ ω
    · exact Or.inl hx
    by_cases hb : armB ∈ ω
    · refine Or.inr ⟨hb, ?_⟩
      by_contra hc
      have hcb : ω ∈ conn c b := by rwa [conn_symm]
      have h := eq_of_reachable_of_c_isolated hω hc hx hcb
      simp [b, c] at h
    · exfalso
      have h := eq_of_reachable_of_b_isolated hω hb hx hbc
      simp [b, c] at h
  · rintro (hx | ⟨hb, hc⟩)
    · exact mem_conn_of_mem (by decide : b ≠ c) hx
    · have hdb : ω ∈ conn d b := mem_conn_of_mem (by decide : d ≠ b) hb
      rw [conn_symm] at hdb
      exact conn_trans hdb (mem_conn_of_mem (by decide : d ≠ c) hc)

theorem conn_ab_eq_witnesses_ae (p : Fin 5 → unitInterval) :
    conn a b =ᵐ[law (profile p)] routeB ∪ routeCThreeWitness := by
  filter_upwards [ae_config_subset_hostEdges p] with ω hω
  apply propext
  rw [mem_conn_ab_of_supported hω]
  simp only [Set.mem_union, Set.mem_ofPred_eq, mem_routeB_iff, routeCThreeWitness]
  tauto

theorem conn_ac_eq_witnesses_ae (p : Fin 5 → unitInterval) :
    conn a c =ᵐ[law (profile p)] routeCDirect ∪ routeBViaCross := by
  filter_upwards [ae_config_subset_hostEdges p] with ω hω
  apply propext
  rw [mem_conn_ac_of_supported hω]
  simp only [routeCDirect, routeBViaCross, Set.mem_union, Set.mem_ofPred_eq]
  tauto

theorem conn_bc_eq_witnesses_ae (p : Fin 5 → unitInterval) :
    conn b c =ᵐ[law (profile p)] crossOpen ∪ armsWithoutCross := by
  filter_upwards [ae_config_subset_hostEdges p] with ω hω
  apply propext
  rw [mem_conn_bc_of_supported hω]
  simp only [crossOpen, armsWithoutCross, Set.mem_union, Set.mem_ofPred_eq]
  tauto

theorem measure_routeCDirect (p : Fin 5 → unitInterval) :
    law (profile p) routeCDirect =
      (unitInterval.toNNReal (p 0) : ℝ≥0∞) * (unitInterval.toNNReal (p 2) : ℝ≥0∞) := by
  let e : Bool → Sym2 (Fin 5) := fun i => if i then armC else stem
  have he : Function.Injective e := by
    intro i j hij
    cases i <;> cases j <;> simp_all [e, stem, armC, a, c, d]
  have hset : routeCDirect = {ω : Config (Fin 5) | ∀ i, e i ∈ ω ↔ (fun _ => true) i = true} := by
    ext ω
    rw [Set.mem_ofPred_eq]
    constructor
    · intro h i
      cases i <;> simp [e, h.1, h.2]
    · intro h
      refine ⟨?_, ?_⟩
      · simpa [e] using h false
      · simpa [e] using h true
  rw [hset]
  simpa [law, e, Fintype.prod_bool, Bool.forall_bool, mul_comm] using
    (prodBernoulli_transcript (profile p) e he (fun _ => true))

theorem measure_crossOpen (p : Fin 5 → unitInterval) :
    law (profile p) crossOpen = (unitInterval.toNNReal (p 3) : ℝ≥0∞) := by
  simpa [law, crossOpen] using prodBernoulli_setOf_mem (profile p) cross

theorem measure_armsWithoutCross (p : Fin 5 → unitInterval) :
    law (profile p) armsWithoutCross =
      (unitInterval.toNNReal (p 1) : ℝ≥0∞) * (unitInterval.toNNReal (p 2) : ℝ≥0∞) *
        (unitInterval.toNNReal (unitInterval.symm (p 3)) : ℝ≥0∞) := by
  let e : Fin 3 → Sym2 (Fin 5) := fun i =>
    if i = 0 then armB else if i = 1 then armC else cross
  let bits : Fin 3 → Bool := fun i => if i = 2 then false else true
  have he : Function.Injective e := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [e, armB, armC, cross, b, c, d]
  have hset : armsWithoutCross = {ω : Config (Fin 5) | ∀ i, e i ∈ ω ↔ bits i = true} := by
    ext ω
    rw [Set.mem_ofPred_eq]
    constructor
    · intro h i
      fin_cases i <;> simp_all [e, bits, armsWithoutCross]
    · intro h
      refine ⟨?_, ?_, ?_⟩
      · simpa [e, bits] using h 2
      · simpa [e, bits] using h 0
      · simpa [e, bits] using h 1
  rw [hset]
  simpa [law, e, bits, Fin.prod_univ_three, Bool.forall_bool] using
    (prodBernoulli_transcript (profile p) e he bits)

theorem measure_conn_ab (p : Fin 5 → unitInterval) :
    law (profile p) (conn a b) =
      (unitInterval.toNNReal (p 0) : ℝ≥0∞) * (unitInterval.toNNReal (p 1) : ℝ≥0∞) +
      (unitInterval.toNNReal (p 0) : ℝ≥0∞) *
        (unitInterval.toNNReal (unitInterval.symm (p 1)) : ℝ≥0∞) *
          (unitInterval.toNNReal (p 2) : ℝ≥0∞) * (unitInterval.toNNReal (p 3) : ℝ≥0∞) := by
  have hd : Disjoint routeB routeCThreeWitness := by
    rw [Set.disjoint_left]
    intro ω hb hc
    exact hc.2.1 ((mem_routeB_iff ω).1 hb).2
  calc
    law (profile p) (conn a b) = law (profile p) (routeB ∪ routeCThreeWitness) :=
      measure_congr (conn_ab_eq_witnesses_ae p)
    _ = law (profile p) routeB + law (profile p) routeCThreeWitness :=
      measure_union hd MeasurableSet.of_discrete
    _ = _ := by rw [measure_routeB, measure_routeCThreeWitness]

theorem measure_conn_ac (p : Fin 5 → unitInterval) :
    law (profile p) (conn a c) =
      (unitInterval.toNNReal (p 0) : ℝ≥0∞) * (unitInterval.toNNReal (p 2) : ℝ≥0∞) +
      (unitInterval.toNNReal (p 0) : ℝ≥0∞) * (unitInterval.toNNReal (p 1) : ℝ≥0∞) *
        (unitInterval.toNNReal (unitInterval.symm (p 2)) : ℝ≥0∞) *
          (unitInterval.toNNReal (p 3) : ℝ≥0∞) := by
  have hd : Disjoint routeCDirect routeBViaCross := by
    rw [Set.disjoint_left]
    intro ω hc hb
    exact hb.2.2.1 hc.2
  calc
    law (profile p) (conn a c) = law (profile p) (routeCDirect ∪ routeBViaCross) :=
      measure_congr (conn_ac_eq_witnesses_ae p)
    _ = law (profile p) routeCDirect + law (profile p) routeBViaCross :=
      measure_union hd MeasurableSet.of_discrete
    _ = _ := by rw [measure_routeCDirect, measure_routeBViaCross]

theorem measure_conn_bc (p : Fin 5 → unitInterval) :
    law (profile p) (conn b c) =
      (unitInterval.toNNReal (p 3) : ℝ≥0∞) +
      (unitInterval.toNNReal (p 1) : ℝ≥0∞) * (unitInterval.toNNReal (p 2) : ℝ≥0∞) *
        (unitInterval.toNNReal (unitInterval.symm (p 3)) : ℝ≥0∞) := by
  have hd : Disjoint crossOpen armsWithoutCross := by
    rw [Set.disjoint_left]
    intro ω hx h
    exact h.1 hx
  calc
    law (profile p) (conn b c) = law (profile p) (crossOpen ∪ armsWithoutCross) :=
      measure_congr (conn_bc_eq_witnesses_ae p)
    _ = law (profile p) crossOpen + law (profile p) armsWithoutCross :=
      measure_union hd MeasurableSet.of_discrete
    _ = _ := by rw [measure_crossOpen, measure_armsWithoutCross]

/-! ### The exact scalar inequalities at the real unit interval -/

/-- After cancelling the common stem and route factors, the first-route bound
has the nonnegative remainder `y*z*(1-x)*(1-x+x*(y+z-y*z))`. -/
theorem first_route_polynomial {x y z : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    x * (y + (1 - y) * z) ^ 2 ≤
      (y + x * z * (1 - y)) * (z + x * y * (1 - z)) := by
  have hx : 0 ≤ 1 - x := sub_nonneg.mpr hx1
  have hz : 0 ≤ 1 - z := sub_nonneg.mpr hz1
  have hr : 0 ≤ y + z - y * z := by nlinarith [mul_nonneg hy0 hz]
  have hrem : 0 ≤ y * z * (1 - x) * (1 - x + x * (y + z - y * z)) := by positivity
  calc
    x * (y + (1 - y) * z) ^ 2 =
        (y + x * z * (1 - y)) * (z + x * y * (1 - z)) -
          y * z * (1 - x) * (1 - x + x * (y + z - y * z)) := by ring
    _ ≤ _ := sub_le_self _ hrem

/-- The second-route scalar bound; the remainder is the sum of the three
nonnegative terms appearing in the middle line. -/
theorem second_route_polynomial {x y z : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    (1 - x) * y * z ^ 2 ≤ (x + (1 - x) * y * z) * (z + x * y * (1 - z)) := by
  have hx : 0 ≤ 1 - x := sub_nonneg.mpr hx1
  have hz : 0 ≤ 1 - z := sub_nonneg.mpr hz1
  have hrem : 0 ≤ x * z + x ^ 2 * y * (1 - z) + x * (1 - x) * y ^ 2 * z * (1 - z) := by
    positivity
  calc
    (1 - x) * y * z ^ 2 = (x + (1 - x) * y * z) * (z + x * y * (1 - z)) -
        (x * z + x ^ 2 * y * (1 - z) + x * (1 - x) * y ^ 2 * z * (1 - z)) := by ring
    _ ≤ _ := sub_le_self _ hrem

@[simp] theorem weight_toReal (p : unitInterval) :
    (((unitInterval.toNNReal p : ℝ≥0) : ℝ≥0∞)).toReal = (p : ℝ) := by
  simp [unitInterval.coe_toNNReal]

@[simp] theorem symmWeight_toReal (p : unitInterval) :
    (((unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0) : ℝ≥0∞)).toReal =
      1 - (p : ℝ) := by
  simp [unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]

/-- The first conditional route estimate is proved directly for this model,
with one factor to spare relative to the source's constant `2`. -/
theorem measure_routeBThree_sq_le (p : Fin 5 → unitInterval) :
    law (profile p) routeBThree ^ 2 ≤
      law (profile p) (conn a c) * law (profile p) (conn b c) * law (profile p) routeB := by
  rw [measure_routeBThree, measure_conn_ac, measure_conn_bc, measure_routeB,
    ← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_pow, ENNReal.toReal_mul]
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_mul, weight_toReal, unitInterval.coe_symm_eq]
  have hpoly := first_route_polynomial (p 1).2.1 (p 1).2.2 (p 2).2.1 (p 3).2.1 (p 3).2.2
  have hp0 : 0 ≤ (p 0 : ℝ) := (p 0).2.1
  have hp1 : 0 ≤ (p 1 : ℝ) := (p 1).2.1
  have hscaled := mul_le_mul_of_nonneg_left hpoly
    (show 0 ≤ (p 0 : ℝ) ^ 2 * (p 1 : ℝ) by positivity)
  nlinarith [hscaled]

/-- The second conditional route estimate is also proved directly. -/
theorem measure_routeCThree_sq_le (p : Fin 5 → unitInterval) :
    law (profile p) routeCThree ^ 2 ≤
      law (profile p) (conn a b) * law (profile p) (conn b c) * law (profile p) routeC := by
  rw [measure_routeCThree, measure_conn_ab, measure_conn_bc, measure_routeC,
    ← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_pow, ENNReal.toReal_mul]
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_mul, weight_toReal, unitInterval.coe_symm_eq]
  have hpoly := second_route_polynomial (p 1).2.1 (p 1).2.2 (p 2).2.1 (p 3).2.1 (p 3).2.2
  have hp0 : 0 ≤ (p 0 : ℝ) := (p 0).2.1
  have hp1 : 0 ≤ 1 - (p 1 : ℝ) := sub_nonneg.mpr (p 1).2.2
  have hp2 : 0 ≤ (p 2 : ℝ) := (p 2).2.1
  have hscaled := mul_le_mul_of_nonneg_left hpoly
    (show 0 ≤ (p 0 : ℝ) ^ 2 * (1 - (p 1 : ℝ)) * (p 2 : ℝ) by positivity)
  nlinarith [hscaled]

/-- **Gladkov's exact three-point inequality for the rooted, side-branched
five-vertex native model.** No decision-tree/vdBK premise remains here: the DFS
split and exact witness probabilities prove both route estimates above. -/
theorem three_point_sq_le (p : Fin 5 → unitInterval) :
    law (profile p) threePoint ^ 2 ≤
      8 * law (profile p) (conn a b) * law (profile p) (conn b c) *
        law (profile p) (conn c a) := by
  apply three_point_sq_le_of_dfs_route_bounds (profile p) a b c routeB routeC
  · exact measure_threePoint_split p
  · calc
      law (profile p) (routeB ∩ (conn a b ∩ conn a c)) ^ 2 ≤
          law (profile p) (conn a c) * law (profile p) (conn b c) * law (profile p) routeB :=
        measure_routeBThree_sq_le p
      _ ≤ 2 * law (profile p) (conn c a) * law (profile p) (conn b c) *
          law (profile p) routeB := by
        rw [conn_symm a c]
        calc
          law (profile p) (conn c a) * law (profile p) (conn b c) * law (profile p) routeB ≤
              law (profile p) (conn c a) * law (profile p) (conn b c) * law (profile p) routeB +
                law (profile p) (conn c a) * law (profile p) (conn b c) * law (profile p) routeB :=
            le_add_left le_rfl
          _ = _ := by ring
  · calc
      law (profile p) (routeC ∩ (conn a b ∩ conn a c)) ^ 2 ≤
          law (profile p) (conn a b) * law (profile p) (conn b c) * law (profile p) routeC :=
        measure_routeCThree_sq_le p
      _ ≤ 2 * law (profile p) (conn a b) * law (profile p) (conn b c) *
          law (profile p) routeC := by
        calc
          law (profile p) (conn a b) * law (profile p) (conn b c) * law (profile p) routeC ≤
              law (profile p) (conn a b) * law (profile p) (conn b c) * law (profile p) routeC +
                law (profile p) (conn a b) * law (profile p) (conn b c) * law (profile p) routeC :=
            le_add_left le_rfl
          _ = _ := by ring
  · exact measure_routeB_le_conn p
  · rw [conn_symm]
    exact measure_routeC_le_conn p

end PercLib.CriticalLRP.Correlation.Gladkov.DFSFive

namespace PercLib.CriticalLRP.Correlation.Gladkov.DFSFive

attribute [local instance] Classical.propDecidable

open MeasureTheory PercLib.Probability PercLib.Percolation.Bond
open scoped ENNReal NNReal

/-! ### Explicit execution and non-degeneracy checks -/

/-- The open side branch is really visited and backtracked from before the
length-two stem route.  Execution stops at `c`; the cross edge is not queried
by the initial stopping tree. -/
theorem trace_routeC_side_backtracks :
    dfsTrace ({side, stem, armC, cross} : Config (Fin 5)) =
      [.reveal side true, .backtrack u, .reveal stem true,
        .reveal armB false, .reveal armC true] ∧
    firstTarget ({side, stem, armC, cross} : Config (Fin 5)) = some c := by
  simp [dfsTrace, stemTrace, reveal, firstTarget, side, stem, armB, armC, cross,
    a, b, c, d, u]

/-- The alternative route also backtracks from the side branch before stopping
at `b`. -/
theorem trace_routeB_side_backtracks :
    dfsTrace ({side, stem, armB} : Config (Fin 5)) =
      [.reveal side true, .backtrack u, .reveal stem true, .reveal armB true] ∧
    firstTarget ({side, stem, armB} : Config (Fin 5)) = some b := by
  simp [dfsTrace, stemTrace, reveal, firstTarget, side, stem, armB, b]

/-- Both route-three-point branches and the complementary route have positive
mass at the actual native inhomogeneous product law. -/
theorem halfParams_nondegenerate :
    law (profile halfParams) routeB = (1 / 4 : ℝ≥0∞) ∧
    0 < law (profile halfParams) routeC ∧
    0 < law (profile halfParams) routeBThree ∧
    0 < law (profile halfParams) routeCThree := by
  have hp (i : Fin 5) : (unitInterval.toNNReal (halfParams i) : ℝ≥0∞) = 1 / 2 := by
    change (((1 / 2 : ℝ≥0) : ℝ≥0∞)) = 1 / 2
    norm_num [halfParams]
  have hpc (i : Fin 5) :
      (unitInterval.toNNReal (unitInterval.symm (halfParams i)) : ℝ≥0∞) = 1 / 2 := by
    rw [show unitInterval.toNNReal (unitInterval.symm (halfParams i)) = 1 / 2 by
      apply NNReal.eq
      norm_num [halfParams, unitInterval.coe_symm_eq]]
    norm_num
  rw [measure_routeB, measure_routeC, measure_routeBThree, measure_routeCThree]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [hp]
    norm_num only [one_div]
    have h4 : (4 : ℝ≥0∞) = ((4 : ℝ≥0) : ℝ≥0∞) := by norm_num
    rw [← ENNReal.coe_inv_two, h4,
      ← ENNReal.coe_inv (by norm_num : (4 : ℝ≥0) ≠ 0), ← ENNReal.coe_mul]
    norm_num
  · simp only [hp, hpc]
    norm_num [ENNReal.inv_pos]
  · simp only [hp, hpc]
    norm_num [ENNReal.inv_pos]
  · simp only [hp, hpc]
    norm_num [ENNReal.inv_pos]

end PercLib.CriticalLRP.Correlation.Gladkov.DFSFive
