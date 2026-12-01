/-
Accepted and independently rebuilt from Ultramath `smx434dkv`, member `m3`.
Production review base `e6e1939aa3f80ee19b5a921ee9540a6982690476`;
reviewed scratch source `.ultramath/smx434dkv/m3/GladkovWindowLimit.lean`.

Copyright (c) 2026 PercLib contributors. Released under Apache 2.0.

The finite-to-infinite passage in Gladkov, arXiv:2408.08457v2, Section 6.2,
used by Hutchcroft, arXiv:2508.18807v1, Theorem I.2.7.  No proof body is
copied; the formal argument uses the native bond interface and continuity of
measures from below.
-/
module

public import PercLib.CriticalLRP.Correlation.Gladkov.Defs
public import PercLib.Percolation.Bond.LocalConnectivity
public import PercLib.Probability.Transport.Pullback
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# The infinite-volume limit in Gladkov's three-point inequality

Gladkov's proof of Theorem 6.2 first assumes that the graph is finite and then passes to
infinite graphs by a limit.  This file supplies that limit for the form with constant `8`.
All window probabilities are probabilities for the original native product law, not for a
replacement measure.  The finite-domain law appears only through the exact measurable
restriction `ω ↦ Sym2.map Subtype.val ⁻¹' ω`.
-/

set_option autoImplicit false

@[expose] public section

namespace PercLib.CriticalLRP.Correlation.Gladkov

open MeasureTheory Set Filter PercLib.Probability
open PercLib.Percolation.Bond
open scoped ENNReal

variable {V : Type*}

/-- Internal connection probabilities are exactly those of the restricted native law.
The profile is transported along injective unordered-pair inclusion, and no cutoff or
zero-probability convention outside the window is introduced. -/
theorem law_induce_conn_eq_restrict (π : Sym2 V → unitInterval)
    (S : Set V) [Finite S] (x y : S) :
    law π {ω : Config V | ((openGraph ω).induce S).Reachable x y} =
      law (π ∘ Sym2.map (Subtype.val : S → V)) (conn x y) := by
  have heq : {ω : Config V | ((openGraph ω).induce S).Reachable x y} =
      {ω : Config V | (Sym2.map (Subtype.val : S → V) ⁻¹' ω) ∈ conn x y} := by
    ext ω
    change ((openGraph ω).induce S).Reachable x y ↔
      (openGraph (Sym2.map (Subtype.val : S → V) ⁻¹' ω)).Reachable x y
    rw [openGraph_induce]
  rw [heq]
  exact prodBernoulli_preimage_preimage π
    (Sym2.map.injective (Subtype.val_injective : Function.Injective
      (Subtype.val : S → V))) (measurableSet_conn x y)

/-- The existential packaging of internal endpoints used by the exhaustion API is redundant
once two membership proofs are fixed. -/
theorem law_exists_induce_conn_eq_restrict (π : Sym2 V → unitInterval)
    {S : Set V} [Finite S] {x y : V} (hx : x ∈ S) (hy : y ∈ S) :
    law π {ω : Config V | ∃ hx : x ∈ S, ∃ hy : y ∈ S,
      ((openGraph ω).induce S).Reachable ⟨x, hx⟩ ⟨y, hy⟩} =
      law (π ∘ Sym2.map (Subtype.val : S → V)) (conn ⟨x, hx⟩ ⟨y, hy⟩) := by
  simpa [hx, hy] using law_induce_conn_eq_restrict π S ⟨x, hx⟩ ⟨y, hy⟩

/-- The two internal arms jointly have exactly their probability under the restricted
native law; independence of the arms is neither asserted nor used. -/
theorem law_induce_threePoint_eq_restrict (π : Sym2 V → unitInterval)
    (S : Set V) [Finite S] (x y z : S) :
    law π ({ω : Config V | ((openGraph ω).induce S).Reachable x y} ∩
      {ω : Config V | ((openGraph ω).induce S).Reachable x z}) =
      law (π ∘ Sym2.map (Subtype.val : S → V)) (conn x y ∩ conn x z) := by
  have heq : ({ω : Config V | ((openGraph ω).induce S).Reachable x y} ∩
      {ω : Config V | ((openGraph ω).induce S).Reachable x z}) =
      {ω : Config V | (Sym2.map (Subtype.val : S → V) ⁻¹' ω) ∈ conn x y ∩ conn x z} := by
    ext ω
    change (((openGraph ω).induce S).Reachable x y ∧
      ((openGraph ω).induce S).Reachable x z) ↔
      (openGraph (Sym2.map (Subtype.val : S → V) ⁻¹' ω)).Reachable x y ∧
        (openGraph (Sym2.map (Subtype.val : S → V) ⁻¹' ω)).Reachable x z
    rw [openGraph_induce]
  rw [heq]
  exact prodBernoulli_preimage_preimage π
    (Sym2.map.injective (Subtype.val_injective : Function.Injective
      (Subtype.val : S → V))) ((measurableSet_conn x y).inter (measurableSet_conn x z))

/-- Endpoint-existential form of `law_induce_threePoint_eq_restrict`. -/
theorem law_exists_induce_threePoint_eq_restrict (π : Sym2 V → unitInterval)
    {S : Set V} [Finite S] {x y z : V} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) :
    law π ({ω : Config V | ∃ hx : x ∈ S, ∃ hy : y ∈ S,
      ((openGraph ω).induce S).Reachable ⟨x, hx⟩ ⟨y, hy⟩} ∩
      {ω : Config V | ∃ hx : x ∈ S, ∃ hz : z ∈ S,
        ((openGraph ω).induce S).Reachable ⟨x, hx⟩ ⟨z, hz⟩}) =
      law (π ∘ Sym2.map (Subtype.val : S → V))
        (conn ⟨x, hx⟩ ⟨y, hy⟩ ∩ conn ⟨x, hx⟩ ⟨z, hz⟩) := by
  simpa [hx, hy, hz] using
    law_induce_threePoint_eq_restrict π S ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩

/-- A finite-domain `GladkovInput` proves the internal-window inequality for the
ambient native law, including the exact constant and the two other arms. -/
theorem induce_threePoint_sq_le_of_gladkovInput (π : Sym2 V → unitInterval)
    {S : Set V} [Finite S] {x y z : V} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (h : GladkovInput (π ∘ Sym2.map (Subtype.val : S → V)) ⟨x, hx⟩) :
    law π ({ω : Config V | ∃ hx : x ∈ S, ∃ hy : y ∈ S,
      ((openGraph ω).induce S).Reachable ⟨x, hx⟩ ⟨y, hy⟩} ∩
      {ω : Config V | ∃ hx : x ∈ S, ∃ hz : z ∈ S,
        ((openGraph ω).induce S).Reachable ⟨x, hx⟩ ⟨z, hz⟩}) ^ 2 ≤
      8 * law π {ω : Config V | ∃ hx : x ∈ S, ∃ hy : y ∈ S,
        ((openGraph ω).induce S).Reachable ⟨x, hx⟩ ⟨y, hy⟩} *
      law π {ω : Config V | ∃ hy : y ∈ S, ∃ hz : z ∈ S,
        ((openGraph ω).induce S).Reachable ⟨y, hy⟩ ⟨z, hz⟩} *
      law π {ω : Config V | ∃ hz : z ∈ S, ∃ hx : x ∈ S,
        ((openGraph ω).induce S).Reachable ⟨z, hz⟩ ⟨x, hx⟩} := by
  rw [law_exists_induce_threePoint_eq_restrict π hx hy hz,
    law_exists_induce_conn_eq_restrict π hx hy,
    law_exists_induce_conn_eq_restrict π hy hz,
    law_exists_induce_conn_eq_restrict π hz hx]
  exact h.three_point_sq_le ⟨y, hy⟩ ⟨z, hz⟩

/-- The joint internal three-point events increase with the vertex domains. -/
theorem monotone_induce_threePoint {S : ℕ → Set V} (hS : Monotone S) (x y z : V) :
    Monotone (fun n =>
      {ω : Config V | ∃ hx : x ∈ S n, ∃ hy : y ∈ S n,
        ((openGraph ω).induce (S n)).Reachable ⟨x, hx⟩ ⟨y, hy⟩} ∩
      {ω : Config V | ∃ hx : x ∈ S n, ∃ hz : z ∈ S n,
        ((openGraph ω).induce (S n)).Reachable ⟨x, hx⟩ ⟨z, hz⟩}) := by
  intro n m hnm ω hω
  exact ⟨monotone_localConn hS x y hnm hω.1, monotone_localConn hS x z hnm hω.2⟩

/-- A finite open path for each arm is eventually contained in one common window. -/
theorem threePoint_eq_iUnion_induce {S : ℕ → Set V} (hS : Monotone S)
    (hcover : ∀ v, ∃ n, v ∈ S n) (x y z : V) :
    (conn x y ∩ conn x z : Set (Config V)) = ⋃ n,
      ({ω : Config V | ∃ hx : x ∈ S n, ∃ hy : y ∈ S n,
        ((openGraph ω).induce (S n)).Reachable ⟨x, hx⟩ ⟨y, hy⟩} ∩
       {ω : Config V | ∃ hx : x ∈ S n, ∃ hz : z ∈ S n,
        ((openGraph ω).induce (S n)).Reachable ⟨x, hx⟩ ⟨z, hz⟩}) := by
  rw [conn_eq_iUnion_localConn hS hcover x y, conn_eq_iUnion_localConn hS hcover x z]
  ext ω
  simp only [mem_inter_iff, mem_iUnion]
  constructor
  · rintro ⟨⟨n, hn⟩, ⟨m, hm⟩⟩
    exact ⟨max n m, monotone_localConn hS x y (le_max_left _ _) hn,
      monotone_localConn hS x z (le_max_right _ _) hm⟩
  · rintro ⟨n, hnxy, hnxz⟩
    exact ⟨⟨n, hnxy⟩, ⟨n, hnxz⟩⟩

/-- Native three-point probabilities converge along every increasing vertex exhaustion.
Infinite values cause no issue here: all terms are probabilities, and the argument is
continuity of the measure from below rather than a `toReal` conversion. -/
theorem tendsto_induce_threePoint_probability (π : Sym2 V → unitInterval)
    {S : ℕ → Set V} (hS : Monotone S) (hcover : ∀ v, ∃ n, v ∈ S n) (x y z : V) :
    Tendsto (fun n => law π
      ({ω : Config V | ∃ hx : x ∈ S n, ∃ hy : y ∈ S n,
        ((openGraph ω).induce (S n)).Reachable ⟨x, hx⟩ ⟨y, hy⟩} ∩
       {ω : Config V | ∃ hx : x ∈ S n, ∃ hz : z ∈ S n,
        ((openGraph ω).induce (S n)).Reachable ⟨x, hx⟩ ⟨z, hz⟩})) atTop
      (nhds (law π (conn x y ∩ conn x z))) := by
  have h := tendsto_measure_iUnion_atTop (μ := law π) (monotone_induce_threePoint hS x y z)
  simpa only [← threePoint_eq_iUnion_induce hS hcover, Function.comp_def] using h

/-- **The finite-to-infinite limit in Gladkov's proof of Theorem 6.2.**  If every finite
induced domain satisfies the source-faithful `GladkovInput`, then so does the full graph.
The exhaustion need not consist of balls, and no local-finiteness or finite-degree
hypothesis is needed. -/
theorem three_point_sq_le_of_finite_exhaustion [Countable V] (π : Sym2 V → unitInterval)
    {S : ℕ → Set V} (hS : Monotone S) (hfin : ∀ n, (S n).Finite)
    (hcover : ∀ v, ∃ n, v ∈ S n) (x y z : V)
    (h : ∀ n, ∀ hx : x ∈ S n,
      GladkovInput (π ∘ Sym2.map (Subtype.val : S n → V)) ⟨x, hx⟩) :
    law π (conn x y ∩ conn x z) ^ 2 ≤
      8 * law π (conn x y) * law π (conn y z) * law π (conn z x) := by
  have hwindow : ∀ n,
      law π ({ω : Config V | ∃ hx : x ∈ S n, ∃ hy : y ∈ S n,
        ((openGraph ω).induce (S n)).Reachable ⟨x, hx⟩ ⟨y, hy⟩} ∩
        {ω : Config V | ∃ hx : x ∈ S n, ∃ hz : z ∈ S n,
          ((openGraph ω).induce (S n)).Reachable ⟨x, hx⟩ ⟨z, hz⟩}) ^ 2 ≤
        8 * law π {ω : Config V | ∃ hx : x ∈ S n, ∃ hy : y ∈ S n,
          ((openGraph ω).induce (S n)).Reachable ⟨x, hx⟩ ⟨y, hy⟩} *
        law π {ω : Config V | ∃ hy : y ∈ S n, ∃ hz : z ∈ S n,
          ((openGraph ω).induce (S n)).Reachable ⟨y, hy⟩ ⟨z, hz⟩} *
        law π {ω : Config V | ∃ hz : z ∈ S n, ∃ hx : x ∈ S n,
          ((openGraph ω).induce (S n)).Reachable ⟨z, hz⟩ ⟨x, hx⟩} := by
    intro n
    let _ := (hfin n).fintype
    by_cases hx : x ∈ S n
    · by_cases hy : y ∈ S n
      · by_cases hz : z ∈ S n
        · exact induce_threePoint_sq_le_of_gladkovInput π hx hy hz (h n hx)
        · simp [hz]
      · simp [hy]
    · simp [hx]
  have hthree := tendsto_induce_threePoint_probability π hS hcover x y z
  have hxy := tendsto_localConn_probability π hS hcover x y
  have hyz := tendsto_localConn_probability π hS hcover y z
  have hzx := tendsto_localConn_probability π hS hcover z x
  have h8xy : Tendsto (fun n => 8 * law π
      {ω : Config V | ∃ hx : x ∈ S n, ∃ hy : y ∈ S n,
        ((openGraph ω).induce (S n)).Reachable ⟨x, hx⟩ ⟨y, hy⟩}) atTop
      (nhds (8 * tau π x y)) :=
    ENNReal.Tendsto.const_mul hxy (Or.inr (by norm_num : (8 : ℝ≥0∞) ≠ ∞))
  have h8xy_fin : 8 * tau π x y ≠ ∞ := by
    exact ENNReal.mul_ne_top (by norm_num) (measure_ne_top _ _)
  have h8xy_yz := ENNReal.Tendsto.mul h8xy (Or.inr (measure_ne_top _ _)) hyz
    (Or.inr h8xy_fin)
  have h8xy_yz_fin : 8 * tau π x y * law π (conn y z) ≠ ∞ := by
    exact ENNReal.mul_ne_top h8xy_fin (measure_ne_top _ _)
  have hright := ENNReal.Tendsto.mul h8xy_yz (Or.inr (measure_ne_top _ _)) hzx
    (Or.inr h8xy_yz_fin)
  simpa only [tau] using le_of_tendsto_of_tendsto (ENNReal.Tendsto.pow hthree) hright
    (Eventually.of_forall hwindow)

/-- Package the preceding per-triple limit as the full `GladkovInput` on a countable
vertex type.  This discharges only the infinite-volume passage, not any finite-graph
DFS or decision-tree input. -/
theorem gladkovInput_of_finite_exhaustion [Countable V] (π : Sym2 V → unitInterval) (x : V)
    {S : ℕ → Set V} (hS : Monotone S) (hfin : ∀ n, (S n).Finite)
    (hcover : ∀ v, ∃ n, v ∈ S n)
    (h : ∀ n, ∀ hx : x ∈ S n,
      GladkovInput (π ∘ Sym2.map (Subtype.val : S n → V)) ⟨x, hx⟩) :
    GladkovInput π x := by
  constructor
  intro y z
  exact three_point_sq_le_of_finite_exhaustion π hS hfin hcover x y z h

/-- The genuinely infinite initial-segment exhaustion on `ℕ`, with three distinct marked
points.  This example is not obtained by replacing the graph by a finite graph. -/
example (π : Sym2 ℕ → unitInterval) :
    Tendsto (fun n => law π
      ({ω : Config ℕ | ∃ hx : (0 : ℕ) ∈ Iic n, ∃ hy : (1 : ℕ) ∈ Iic n,
        ((openGraph ω).induce (Iic n)).Reachable ⟨0, hx⟩ ⟨1, hy⟩} ∩
       {ω : Config ℕ | ∃ hx : (0 : ℕ) ∈ Iic n, ∃ hz : (2 : ℕ) ∈ Iic n,
        ((openGraph ω).induce (Iic n)).Reachable ⟨0, hx⟩ ⟨2, hz⟩})) atTop
      (nhds (law π (conn 0 1 ∩ conn 0 2))) := by
  apply tendsto_induce_threePoint_probability π
    (S := fun n => Iic n) (fun _ _ h => Iic_subset_Iic.2 h) (fun v => ⟨v, by simp⟩)

/-- Applicability check for the packaged implication.  Together with the infinite `ℕ`
exhaustion above, this checks that neither the finite-input premise nor the infinite-event
conclusion has been made vacuous by the formalization. -/
example : GladkovInput (fun _ : Sym2 Unit => 0) () := by
  apply gladkovInput_of_finite_exhaustion (fun _ : Sym2 Unit => 0) ()
    (S := fun _ => Set.univ) (fun _ _ _ => le_rfl) (fun _ => Set.finite_univ)
    (fun v => ⟨0, Set.mem_univ v⟩)
  intro n hx
  constructor
  intro y z
  have hy : y = ⟨(), hx⟩ := Subsingleton.elim _ _
  have hz : z = ⟨(), hx⟩ := Subsingleton.elim _ _
  subst y
  subst z
  norm_num [conn]

end PercLib.CriticalLRP.Correlation.Gladkov

set_option linter.hashCommand false

#print axioms PercLib.CriticalLRP.Correlation.Gladkov.law_induce_conn_eq_restrict
#print axioms PercLib.CriticalLRP.Correlation.Gladkov.law_exists_induce_threePoint_eq_restrict
#print axioms PercLib.CriticalLRP.Correlation.Gladkov.induce_threePoint_sq_le_of_gladkovInput
#print axioms PercLib.CriticalLRP.Correlation.Gladkov.threePoint_eq_iUnion_induce
#print axioms PercLib.CriticalLRP.Correlation.Gladkov.tendsto_induce_threePoint_probability
#print axioms PercLib.CriticalLRP.Correlation.Gladkov.three_point_sq_le_of_finite_exhaustion
#print axioms PercLib.CriticalLRP.Correlation.Gladkov.gladkovInput_of_finite_exhaustion
