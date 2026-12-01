/-
Accepted and independently rebuilt from Ultramath `smx44ymlk`, member `m4`.
Production review base `3f3e874e3472916176a5c529be720444139090b5`;
reviewed scratch source `.ultramath/smx44ymlk/m4/Main.lean`.

Copyright (c) 2026 PercLib contributors. Released under Apache 2.0.

Exact finite-seed averaging and pivot-flip consequences for native first-target
routes, following Gladkov, arXiv:2408.08457v2, Section 6.2 and Remark 6.4.
-/
module

public import PercLib.CriticalLRP.Correlation.Gladkov.RandomRoutes.Defs

/-!
# Averaged route partitions and the Remark 6.4 half-mass identity

The first group of results concerns an arbitrary route process on native bond
configurations. The final group specializes it to actual executions of the general
finite DFS already in the library. A seed bijection exchanging routes is used only for
the half-mass conclusion, never for the unconditional averaged partition. Fixed-host
ordered PDFS and the pivot involution are not supplied.
-/

set_option autoImplicit false

@[expose] public section

namespace PercLib.CriticalLRP.Correlation.Gladkov.RandomRoutes

open MeasureTheory PercLib.Probability PercLib.Percolation.Bond Set
open scoped ENNReal BigOperators

/-- A seed bijection which changes the `b` route into the `c` route on `A`
identifies the restricted route events fibre by fibre. -/
theorem routeEvent_flip_inter {V Seed : Type*}
    (R : Seed → Config V → Option V) (A : Set (Config V)) (b c : V)
    (flip : Seed ≃ Seed)
    (hflip : ∀ s ω, ω ∈ A → (R (flip s) ω = some c ↔ R s ω = some b))
    (s : Seed) :
    routeEvent R (flip s) c ∩ A = routeEvent R s b ∩ A := by
  ext ω
  constructor
  · intro hω
    exact ⟨(hflip s ω hω.2).1 hω.1, hω.2⟩
  · intro hω
    exact ⟨(hflip s ω hω.2).2 hω.1, hω.2⟩

/-- Reindexing by a route-exchanging bijection gives equality of the two finite
sums of native route masses. -/
theorem sum_measure_route_eq_of_flip {V Seed : Type*} [Fintype Seed]
    (μ : Measure (Config V)) (R : Seed → Config V → Option V)
    (A : Set (Config V)) (b c : V) (flip : Seed ≃ Seed)
    (hflip : ∀ s ω, ω ∈ A → (R (flip s) ω = some c ↔ R s ω = some b)) :
    (∑ s, μ (routeEvent R s b ∩ A)) = ∑ s, μ (routeEvent R s c ∩ A) := by
  calc
    (∑ s, μ (routeEvent R s b ∩ A)) =
        ∑ s, μ (routeEvent R (flip s) c ∩ A) := by
      apply Finset.sum_congr rfl
      intro s _
      rw [routeEvent_flip_inter R A b c flip hflip s]
    _ = ∑ s, μ (routeEvent R s c ∩ A) :=
      flip.sum_comp (fun s => μ (routeEvent R s c ∩ A))

/-- Consequently the two uniform finite-seed averaged masses are equal. -/
theorem averagedRouteMass_eq_of_flip {V Seed : Type*} [Fintype Seed]
    (μ : Measure (Config V)) (R : Seed → Config V → Option V)
    (A : Set (Config V)) (b c : V) (flip : Seed ≃ Seed)
    (hflip : ∀ s ω, ω ∈ A → (R (flip s) ω = some c ↔ R s ω = some b)) :
    averagedRouteMass μ R A b = averagedRouteMass μ R A c := by
  unfold averagedRouteMass
  rw [sum_measure_route_eq_of_flip μ R A b c flip hflip]

/-- Sum of a per-seed exact route partition.  The cardinality factor is the
number of seeds, not a probability borrowed from a route fibre. -/
theorem sum_measure_route_add {V Seed : Type*} [Fintype Seed]
    (μ : Measure (Config V)) (R : Seed → Config V → Option V)
    (A : Set (Config V)) (b c : V)
    (hSplit : ∀ s, μ (routeEvent R s b ∩ A) + μ (routeEvent R s c ∩ A) = μ A) :
    (∑ s, μ (routeEvent R s b ∩ A)) + (∑ s, μ (routeEvent R s c ∩ A)) =
      (Fintype.card Seed : ℝ≥0∞) * μ A := by
  rw [← Finset.sum_add_distrib]
  simp_rw [hSplit]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- The exact route partition survives uniform averaging over any nonempty
finite seed type. -/
theorem averagedRouteMass_add {V Seed : Type*} [Fintype Seed] [Nonempty Seed]
    (μ : Measure (Config V)) (R : Seed → Config V → Option V)
    (A : Set (Config V)) (b c : V)
    (hSplit : ∀ s, μ (routeEvent R s b ∩ A) + μ (routeEvent R s c ∩ A) = μ A) :
    averagedRouteMass μ R A b + averagedRouteMass μ R A c = μ A := by
  have hN0 : (Fintype.card Seed : ℝ≥0∞) ≠ 0 := by
    norm_cast
    exact Fintype.card_ne_zero
  have hNtop : (Fintype.card Seed : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  unfold averagedRouteMass
  rw [← mul_add, sum_measure_route_add μ R A b c hSplit, ← mul_assoc,
    ENNReal.inv_mul_cancel hN0 hNtop, one_mul]

/-- **Gladkov Remark 6.4, finite averaged-route identity.**  If every seed
splits the mass of `A` into its two first-target routes, and a seed bijection
exchanges those routes on `A`, then each averaged mass is exactly `μ A / 2`.
No finiteness, positivity, or independence hypothesis on `μ A` is needed. -/
theorem averagedRouteMass_eq_half {V Seed : Type*} [Fintype Seed] [Nonempty Seed]
    (μ : Measure (Config V)) (R : Seed → Config V → Option V)
    (A : Set (Config V)) (b c : V) (flip : Seed ≃ Seed)
    (hflip : ∀ s ω, ω ∈ A → (R (flip s) ω = some c ↔ R s ω = some b))
    (hSplit : ∀ s, μ (routeEvent R s b ∩ A) + μ (routeEvent R s c ∩ A) = μ A) :
    averagedRouteMass μ R A b = μ A / 2 := by
  apply (ENNReal.eq_div_iff (by norm_num) (by norm_num)).2
  calc
    2 * averagedRouteMass μ R A b =
        averagedRouteMass μ R A b + averagedRouteMass μ R A b := two_mul _
    _ = averagedRouteMass μ R A b + averagedRouteMass μ R A c := by
      rw [averagedRouteMass_eq_of_flip μ R A b c flip hflip]
    _ = μ A := averagedRouteMass_add μ R A b c hSplit

/-- The second route has the same exact half mass. -/
theorem averagedRouteMass_eq_half_right {V Seed : Type*} [Fintype Seed] [Nonempty Seed]
    (μ : Measure (Config V)) (R : Seed → Config V → Option V)
    (A : Set (Config V)) (b c : V) (flip : Seed ≃ Seed)
    (hflip : ∀ s ω, ω ∈ A → (R (flip s) ω = some c ↔ R s ω = some b))
    (hSplit : ∀ s, μ (routeEvent R s b ∩ A) + μ (routeEvent R s c ∩ A) = μ A) :
    averagedRouteMass μ R A c = μ A / 2 := by
  rw [← averagedRouteMass_eq_of_flip μ R A b c flip hflip]
  exact averagedRouteMass_eq_half μ R A b c flip hflip hSplit

/-! ### Non-vacuity on a native three-point event -/

/-- Boolean negation exchanges the two routes of the explicit witness on `A`. -/
theorem twoCoinRoute_flip {V : Type*} (A : Set (Config V)) {b c : V}
    (hbc : b ≠ c) (s : Bool) (ω : Config V) (hω : ω ∈ A) :
    twoCoinRoute A b c (Equiv.boolNot s) ω = some c ↔
      twoCoinRoute A b c s ω = some b := by
  cases s <;> simp [twoCoinRoute, hω, Equiv.boolNot, hbc, Ne.symm hbc]

/-- For each coin the two witness routes decompose the mass of `A`. -/
theorem twoCoinRoute_split {V : Type*} (μ : Measure (Config V))
    (A : Set (Config V)) {b c : V} (hbc : b ≠ c) (s : Bool) :
    μ (routeEvent (twoCoinRoute A b c) s b ∩ A) +
      μ (routeEvent (twoCoinRoute A b c) s c ∩ A) = μ A := by
  cases s
  · have hb : routeEvent (twoCoinRoute A b c) false b ∩ A = A := by
      ext ω
      simp [routeEvent, twoCoinRoute]
    have hc : routeEvent (twoCoinRoute A b c) false c ∩ A = ∅ := by
      ext ω
      simp [routeEvent, twoCoinRoute, hbc]
    rw [hb, hc, measure_empty, add_zero]
  · have hb : routeEvent (twoCoinRoute A b c) true b ∩ A = ∅ := by
      ext ω
      simp [routeEvent, twoCoinRoute, Ne.symm hbc]
    have hc : routeEvent (twoCoinRoute A b c) true c ∩ A = A := by
      ext ω
      simp [routeEvent, twoCoinRoute]
    rw [hb, hc, measure_empty, zero_add]

/-- A native, positive-mass instance: on `Fin 3`, with every pair open almost
surely, each of the two explicitly seeded routes has averaged mass `1/2`. -/
example :
    averagedRouteMass (law (fun _ : Sym2 (Fin 3) => (1 : unitInterval)))
      (twoCoinRoute (conn 0 1 ∩ conn 0 2) 1 2)
      (conn 0 1 ∩ conn 0 2) 1 = 1 / 2 := by
  let q : Sym2 (Fin 3) → unitInterval := fun _ => 1
  have hconn (x y : Fin 3) (hxy : x ≠ y) : law q (conn x y) = 1 := by
    apply le_antisymm prob_le_one
    calc
      (1 : ℝ≥0∞) = law q {ω | s(x, y) ∈ ω} := by
        rw [law, prodBernoulli_setOf_mem]
        rfl
      _ ≤ law q (conn x y) := measure_mono fun _ h => mem_conn_of_mem hxy h
  have hbmem : conn (0 : Fin 3) 1 ∈ ae (law q) :=
    (mem_ae_iff_prob_eq_one (measurableSet_conn 0 1)).2 (hconn 0 1 (by decide))
  have hcmem : conn (0 : Fin 3) 2 ∈ ae (law q) :=
    (mem_ae_iff_prob_eq_one (measurableSet_conn 0 2)).2 (hconn 0 2 (by decide))
  have hAmem : conn (0 : Fin 3) 1 ∩ conn 0 2 ∈ ae (law q) := by
    filter_upwards [hbmem, hcmem] with ω hb hc
    exact ⟨hb, hc⟩
  have hA : law q (conn (0 : Fin 3) 1 ∩ conn 0 2) = 1 :=
    (mem_ae_iff_prob_eq_one ((measurableSet_conn 0 1).inter
      (measurableSet_conn 0 2))).1 hAmem
  calc
    averagedRouteMass (law (fun _ : Sym2 (Fin 3) => (1 : unitInterval)))
        (twoCoinRoute (conn 0 1 ∩ conn 0 2) 1 2)
        (conn 0 1 ∩ conn 0 2) 1 =
      law q (conn (0 : Fin 3) 1 ∩ conn 0 2) / 2 := by
        exact averagedRouteMass_eq_half _ _ _ _ _ Equiv.boolNot
          (twoCoinRoute_flip _ (by decide)) (twoCoinRoute_split _ _ (by decide))
    _ = 1 / 2 := by rw [hA]

/-! ### Actual finite-DFS executions -/

variable {V Seed : Type*} [Fintype V] [DecidableEq V] [Fintype Seed]

omit [Fintype Seed] in
/-- A seedwise host-supported law gives the exact split required by the generic
 averaging theorem for every concrete finite-DFS execution. -/
theorem dfs_route_split (G : Seed → SimpleGraph V) (root b c : V)
    (q : Sym2 V → unitInterval)
    (hq : ∀ s e, e ∉ (G s).edgeSet → q e = 0) (hbc : b ≠ c)
    (s : Seed) :
    law q (routeEvent (dfsRoute G root {b, c}) s b ∩ (conn root b ∩ conn root c)) +
      law q (routeEvent (dfsRoute G root {b, c}) s c ∩ (conn root b ∩ conn root c)) =
        law q (conn root b ∩ conn root c) := by
  exact (FiniteDFS.measure_threePoint_two_routeAt (G s) root b c q (hq s) hbc).symm

/-- Uniform averaging of actual general finite-DFS executions preserves the
native three-point route partition. -/
theorem averaged_dfs_route_add [Nonempty Seed]
    (G : Seed → SimpleGraph V) (root b c : V)
    (q : Sym2 V → unitInterval)
    (hq : ∀ s e, e ∉ (G s).edgeSet → q e = 0) (hbc : b ≠ c) :
    averagedRouteMass (law q) (dfsRoute G root {b, c})
        (conn root b ∩ conn root c) b +
      averagedRouteMass (law q) (dfsRoute G root {b, c})
        (conn root b ∩ conn root c) c = law q (conn root b ∩ conn root c) := by
  exact averagedRouteMass_add _ _ _ _ _ (dfs_route_split G root b c q hq hbc)

/-- **Exact randomized finite-DFS route identity.**  Once a seed bijection is
shown to exchange the actual DFS routes on the three-point event, the averaged
`b`-route has exactly half the three-point mass.  This isolates the precise
pivot-flip obligation of PDFS rather than assuming its probabilistic conclusion. -/
theorem averaged_dfs_route_eq_half [Nonempty Seed]
    (G : Seed → SimpleGraph V) (root b c : V)
    (q : Sym2 V → unitInterval)
    (hq : ∀ s e, e ∉ (G s).edgeSet → q e = 0) (hbc : b ≠ c)
    (flip : Seed ≃ Seed)
    (hflip : ∀ s ω, ω ∈ conn root b ∩ conn root c →
      (dfsRoute G root {b, c} (flip s) ω = some c ↔
        dfsRoute G root {b, c} s ω = some b)) :
    averagedRouteMass (law q) (dfsRoute G root {b, c})
      (conn root b ∩ conn root c) b = law q (conn root b ∩ conn root c) / 2 := by
  exact averagedRouteMass_eq_half _ _ _ _ _ flip hflip
    (dfs_route_split G root b c q hq hbc)

/-- The same exact half-mass identity for the second actual DFS route. -/
theorem averaged_dfs_route_eq_half_right [Nonempty Seed]
    (G : Seed → SimpleGraph V) (root b c : V)
    (q : Sym2 V → unitInterval)
    (hq : ∀ s e, e ∉ (G s).edgeSet → q e = 0) (hbc : b ≠ c)
    (flip : Seed ≃ Seed)
    (hflip : ∀ s ω, ω ∈ conn root b ∩ conn root c →
      (dfsRoute G root {b, c} (flip s) ω = some c ↔
        dfsRoute G root {b, c} s ω = some b)) :
    averagedRouteMass (law q) (dfsRoute G root {b, c})
      (conn root b ∩ conn root c) c = law q (conn root b ∩ conn root c) / 2 := by
  rw [← averagedRouteMass_eq_of_flip _ _ _ _ _ flip hflip]
  exact averaged_dfs_route_eq_half G root b c q hq hbc flip hflip

/-- Smallest interface witness for the actual-DFS specialization.  The host is empty,
so both targets are unreached and the identity seed map exchanges the two empty route
conditions.  This is not a PDFS or positive-mass example; the preceding `Fin 3` example
checks positive mass for the generic probabilistic theorem. -/
example :
    averagedRouteMass (law (fun _ : Sym2 (Fin 3) => (0 : unitInterval)))
      (dfsRoute (fun _ : Unit => (⊥ : SimpleGraph (Fin 3))) 0 {1, 2})
      (conn 0 1 ∩ conn 0 2) 1 =
        law (fun _ : Sym2 (Fin 3) => (0 : unitInterval))
          (conn 0 1 ∩ conn 0 2) / 2 := by
  apply averaged_dfs_route_eq_half
    (fun _ : Unit => (⊥ : SimpleGraph (Fin 3))) 0 1 2
    (fun _ => 0) (by intros; rfl) (by decide) (Equiv.refl Unit)
  intro s ω _
  simp [dfsRoute, FiniteDFS.firstTarget, FiniteDFS.dfs, FiniteDFS.run,
    FiniteDFS.step, FiniteDFS.initial, FiniteDFS.neighbours, FiniteDFS.work,
    FiniteDFS.pending]

end PercLib.CriticalLRP.Correlation.Gladkov.RandomRoutes

set_option linter.hashCommand false

#print axioms PercLib.CriticalLRP.Correlation.Gladkov.RandomRoutes.sum_measure_route_eq_of_flip
#print axioms PercLib.CriticalLRP.Correlation.Gladkov.RandomRoutes.averagedRouteMass_add
#print axioms PercLib.CriticalLRP.Correlation.Gladkov.RandomRoutes.averagedRouteMass_eq_half
#print axioms PercLib.CriticalLRP.Correlation.Gladkov.RandomRoutes.averagedRouteMass_eq_half_right
#print axioms PercLib.CriticalLRP.Correlation.Gladkov.RandomRoutes.dfs_route_split
#print axioms PercLib.CriticalLRP.Correlation.Gladkov.RandomRoutes.averaged_dfs_route_add
#print axioms PercLib.CriticalLRP.Correlation.Gladkov.RandomRoutes.averaged_dfs_route_eq_half
#print axioms PercLib.CriticalLRP.Correlation.Gladkov.RandomRoutes.averaged_dfs_route_eq_half_right
#print axioms PercLib.CriticalLRP.Correlation.Gladkov.RandomRoutes.twoCoinRoute_split
