/-
Shared-path fidelity tests for the arbitrary-weighted-graph reading of
Lemma I.5.10 of arXiv:2508.18807v1.
-/
module

public import PercLib.Percolation.Bond.Forest

/-!
# Pairwise-distinct and `w = x` instances on a Bernoulli ray

This file does not assert anything false about the long-range lattice model.  It evaluates the
literal four-point display on the independent nearest-neighbour ray, which is one of the arbitrary
weighted graphs covered by the proof strategy cited after Lemma I.5.10.  The calculation shows
that a universal arbitrary-weighted-graph formulation needs substantially stronger hypotheses;
no such transfer is used to make a claim about the source's long-range lattice law.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open MeasureTheory Set PercLib.Probability
open scoped ENNReal

namespace PercLib.CriticalLRP.I510Degenerate

set_option linter.hashCommand false

open PercLib.Percolation.Bond

variable (q : Sym2 ℕ → unitInterval) (t : unitInterval)
variable (hedge : ∀ n, q s(n, n + 1) = t)
variable (hz : ∀ m n, m ≠ n → ¬(m + 1 = n ∨ n + 1 = m) → q s(m, n) = 0)

include hedge hz

omit hedge in
/-- On the nearest-neighbour ray, connection from `0` to `3` almost surely implies connection
from `0` to `2`. -/
theorem conn_zero_two_of_conn_zero_three_ae :
    ∀ᵐ ω ∂law q, ω ∈ conn 0 3 → ω ∈ conn 0 2 := by
  obtain ⟨p2, hp2len, hp2supp⟩ := exists_hasse_nat_path (m := 0) (n := 2) (by omega)
  have h23 : (SimpleGraph.hasse ℕ).Adj 2 3 := by simp
  have h3not : 3 ∉ p2.1.support := by
    intro h
    have := hp2supp 3 h
    omega
  let p3 : (SimpleGraph.hasse ℕ).Path 0 3 :=
    ⟨p2.1.concat h23, p2.2.concat h3not h23⟩
  filter_upwards [ae_openGraph_le_hasse_nat q hz] with ω hω h03
  have h3edges :=
    (mem_conn_iff_path_edges_of_le (SimpleGraph.isAcyclic_hasse_of_linearOrder ℕ) p3 hω).mp h03
  apply (mem_conn_iff_path_edges_of_le
    (SimpleGraph.isAcyclic_hasse_of_linearOrder ℕ) p2 hω).mpr
  intro e he
  apply h3edges
  have he2 : e ∈ p2.1.edges := by simpa using he
  have he3 : e ∈ p3.1.edges := by
    simp [p3, SimpleGraph.Walk.edges_concat, he2]
  simpa using he3

omit hedge in
/-- The rooted three-point event at `(0,2,3)` is exactly the event `0 ↔ 3` on the ray. -/
theorem law_joint_zero_two_three :
    law q (conn 0 2 ∩ conn 0 3) = law q (conn 0 3) := by
  apply measure_congr
  filter_upwards [conn_zero_two_of_conn_zero_three_ae (q := q) hz] with ω hω
  exact propext ⟨fun h => h.2, fun h => ⟨hω h, h⟩⟩

/-- Exact homogeneous-ray three-point probability at `(0,2,3)`. -/
theorem law_joint_zero_two_three_eq_pow :
    law q (conn 0 2 ∩ conn 0 3) = (unitInterval.toNNReal t : ℝ≥0∞) ^ 3 := by
  rw [law_joint_zero_two_three (q := q) hz]
  have h := tau_nat_eq_pow_dist q t hedge hz 0 3
  norm_num [Nat.dist] at h ⊢
  exact h

/-- Exact real-valued homogeneous-ray three-point probability at `(0,2,3)`. -/
theorem law_joint_zero_two_three_real :
    (law q (conn (0 : ℕ) 2 ∩ conn 0 3)).toReal = (t : ℝ) ^ 3 := by
  rw [law_joint_zero_two_three_eq_pow q t hedge hz]
  simp

/-- The other rooted three-point event in the `w = x` substitution is `0 ↔ 2`. -/
theorem law_joint_zero_two_zero_real :
    (law q (conn (0 : ℕ) 2 ∩ conn 0 0)).toReal = (t : ℝ) ^ 2 := by
  rw [conn_self, Set.inter_univ]
  have h := tau_nat_eq_pow_dist q t hedge hz 0 2
  norm_num [Nat.dist] at h
  change (tau q 0 2).toReal = _
  rw [h]
  simp

/-- The remaining rooted three-point event in the `w = x` substitution is `0 ↔ 3`. -/
theorem law_joint_zero_three_zero_real :
    (law q (conn (0 : ℕ) 3 ∩ conn 0 0)).toReal = (t : ℝ) ^ 3 := by
  rw [conn_self, Set.inter_univ]
  have h := tau_nat_eq_pow_dist q t hedge hz 0 3
  norm_num [Nat.dist] at h
  change (tau q 0 3).toReal = _
  rw [h]
  simp

/-- Exact two-point probabilities after the `w = x` substitution. -/
theorem tau_three_zero_real : (tau q (3 : ℕ) 0).toReal = (t : ℝ) ^ 3 := by
  have h := tau_nat_eq_pow_dist q t hedge hz 3 0
  norm_num [Nat.dist] at h
  rw [h]
  simp

/-- Exact two-point probability between `2` and `0`. -/
theorem tau_two_zero_real : (tau q (2 : ℕ) 0).toReal = (t : ℝ) ^ 2 := by
  have h := tau_nat_eq_pow_dist q t hedge hz 2 0
  norm_num [Nat.dist] at h
  rw [h]
  simp

/-- Both alternatives on the right of the literal I.5.10 display become `t^8` at
`(x,y,z,w) = (0,2,3,0)` on the homogeneous Bernoulli ray. -/
theorem degenerate_majorant_real :
    max
      ((law q (conn (0 : ℕ) 2 ∩ conn 0 3)).toReal * (tau q 3 0).toReal *
        (law q (conn 0 2 ∩ conn 0 0)).toReal)
      ((law q (conn (0 : ℕ) 2 ∩ conn 0 3)).toReal * (tau q 2 0).toReal *
        (law q (conn 0 3 ∩ conn 0 0)).toReal) = (t : ℝ) ^ 8 := by
  rw [law_joint_zero_two_three_real q t hedge hz, tau_three_zero_real q t hedge hz,
    law_joint_zero_two_zero_real q t hedge hz, tau_two_zero_real q t hedge hz,
    law_joint_zero_three_zero_real q t hedge hz]
  rw [show (t : ℝ) ^ 3 * (t : ℝ) ^ 3 * (t : ℝ) ^ 2 =
    (t : ℝ) ^ 3 * (t : ℝ) ^ 2 * (t : ℝ) ^ 3 by ring, max_self]
  ring

/-- The literal `w = x` display cannot hold with a constant independent of the ray's edge
probability.  The inequality would imply `1 ≤ C * t^2`, contrary to `hCt`. -/
theorem degenerate_display_not_le_of_small (C : ℝ) (ht : 0 < (t : ℝ))
    (hCt : C * (t : ℝ) ^ 2 < 1) :
    ¬ (law q (conn (0 : ℕ) 2 ∩ conn 0 3)).toReal ^ 2 ≤
      C * max
        ((law q (conn (0 : ℕ) 2 ∩ conn 0 3)).toReal * (tau q 3 0).toReal *
          (law q (conn 0 2 ∩ conn 0 0)).toReal)
        ((law q (conn (0 : ℕ) 2 ∩ conn 0 3)).toReal * (tau q 2 0).toReal *
          (law q (conn 0 3 ∩ conn 0 0)).toReal) := by
  rw [degenerate_majorant_real q t hedge hz, law_joint_zero_two_three_real q t hedge hz]
  intro h
  have hpos : 0 < (t : ℝ) ^ 6 * (1 - C * (t : ℝ) ^ 2) :=
    mul_pos (pow_pos ht 6) (sub_pos.mpr hCt)
  nlinarith

omit hedge hz in
/-- For every real constant, some homogeneous independent nearest-neighbour ray violates the
literal degenerate `w = x` instance of the arbitrary-graph four-point display.  This quantifies
over weighted-graph laws, not over the source's positive long-range lattice kernel. -/
theorem exists_ray_degenerate_counterexample (C : ℝ) :
    ∃ (q : Sym2 ℕ → unitInterval),
      C * max
        ((law q (conn (0 : ℕ) 2 ∩ conn 0 3)).toReal * (tau q 3 0).toReal *
          (law q (conn 0 2 ∩ conn 0 0)).toReal)
        ((law q (conn (0 : ℕ) 2 ∩ conn 0 3)).toReal * (tau q 2 0).toReal *
          (law q (conn 0 3 ∩ conn 0 0)).toReal) <
        (law q (conn (0 : ℕ) 2 ∩ conn 0 3)).toReal ^ 2 := by
  let a : ℝ := |C| + 1
  have ha : 0 < a := by
    dsimp [a]
    positivity
  have ha1 : 1 ≤ a := by
    dsimp [a]
    linarith [abs_nonneg C]
  let u : ℝ := 1 / (2 * a)
  have hu : 0 < u := by
    dsimp [u]
    positivity
  have hu1 : u ≤ 1 := by
    dsimp [u]
    apply (div_le_one (by positivity : 0 < 2 * a)).mpr
    linarith
  have habs : |C| * u ^ 2 < 1 := by
    dsimp [u]
    rw [div_pow, one_pow, ← mul_div_assoc, mul_one]
    apply (div_lt_one (by positivity : 0 < (2 * a) ^ 2)).mpr
    dsimp [a]
    nlinarith [sq_nonneg |C|, abs_nonneg C]
  have hCu : C * u ^ 2 < 1 := by
    have hle : C * u ^ 2 ≤ |C| * u ^ 2 :=
      mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg u)
    exact hle.trans_lt habs
  let t : unitInterval := ⟨u, hu.le, hu1⟩
  have ht : 0 < (t : ℝ) := hu
  have hCt : C * (t : ℝ) ^ 2 < 1 := hCu
  let q : Sym2 ℕ → unitInterval := Sym2.lift ⟨fun m n =>
    if m = n then 0 else if m + 1 = n ∨ n + 1 = m then t else 0, by
      intro m n
      dsimp
      by_cases h : m = n
      · subst n
        rfl
      · simp [h, Ne.symm h, or_comm]⟩
  have he (n : ℕ) : q s(n, n + 1) = t := by simp [q]
  have hz (m n : ℕ) (hne : m ≠ n) (h : ¬(m + 1 = n ∨ n + 1 = m)) : q s(m, n) = 0 := by
    simp [q, hne, h]
  refine ⟨q, lt_of_not_ge ?_⟩
  exact degenerate_display_not_le_of_small q t he hz C ht hCt

omit hedge in
/-- On the nearest-neighbour ray, connection from `0` to `2` almost surely implies connection
from `0` to `1`. -/
theorem conn_zero_one_of_conn_zero_two_ae :
    ∀ᵐ ω ∂law q, ω ∈ conn 0 2 → ω ∈ conn 0 1 := by
  obtain ⟨p1, hp1len, hp1supp⟩ := exists_hasse_nat_path (m := 0) (n := 1) (by omega)
  have h12 : (SimpleGraph.hasse ℕ).Adj 1 2 := by simp
  have h2not : 2 ∉ p1.1.support := by
    intro h
    have := hp1supp 2 h
    omega
  let p2 : (SimpleGraph.hasse ℕ).Path 0 2 :=
    ⟨p1.1.concat h12, p1.2.concat h2not h12⟩
  filter_upwards [ae_openGraph_le_hasse_nat q hz] with ω hω h02
  have h2edges :=
    (mem_conn_iff_path_edges_of_le (SimpleGraph.isAcyclic_hasse_of_linearOrder ℕ) p2 hω).mp h02
  apply (mem_conn_iff_path_edges_of_le
    (SimpleGraph.isAcyclic_hasse_of_linearOrder ℕ) p1 hω).mpr
  intro e he
  apply h2edges
  have he1 : e ∈ p1.1.edges := by simpa using he
  have he2 : e ∈ p2.1.edges := by
    simp [p2, SimpleGraph.Walk.edges_concat, he1]
  simpa using he2

omit hedge in
/-- The rooted three-point event at `(0,2,1)` is exactly `0 ↔ 2`. -/
theorem law_joint_zero_two_one :
    law q (conn 0 2 ∩ conn 0 1) = law q (conn 0 2) := by
  apply measure_congr
  filter_upwards [conn_zero_one_of_conn_zero_two_ae (q := q) hz] with ω hω
  exact propext ⟨fun h => h.1, fun h => ⟨h, hω h⟩⟩

omit hedge in
/-- The rooted three-point event at `(0,3,1)` is exactly `0 ↔ 3`. -/
theorem law_joint_zero_three_one :
    law q (conn 0 3 ∩ conn 0 1) = law q (conn 0 3) := by
  apply measure_congr
  filter_upwards [conn_zero_two_of_conn_zero_three_ae (q := q) hz,
    conn_zero_one_of_conn_zero_two_ae (q := q) hz] with ω h32 h21
  exact propext ⟨fun h => h.1, fun h => ⟨h, h21 (h32 h)⟩⟩

/-- Real probability of the `(0,2,1)` three-point event. -/
theorem law_joint_zero_two_one_real :
    (law q (conn (0 : ℕ) 2 ∩ conn 0 1)).toReal = (t : ℝ) ^ 2 := by
  rw [law_joint_zero_two_one (q := q) hz]
  have h := tau_nat_eq_pow_dist q t hedge hz 0 2
  norm_num [Nat.dist] at h
  change (tau q 0 2).toReal = _
  rw [h]
  simp

/-- Real probability of the `(0,3,1)` three-point event. -/
theorem law_joint_zero_three_one_real :
    (law q (conn (0 : ℕ) 3 ∩ conn 0 1)).toReal = (t : ℝ) ^ 3 := by
  rw [law_joint_zero_three_one (q := q) hz]
  have h := tau_nat_eq_pow_dist q t hedge hz 0 3
  norm_num [Nat.dist] at h
  change (tau q 0 3).toReal = _
  rw [h]
  simp

/-- Exact two-point probability between `3` and `1`. -/
theorem tau_three_one_real : (tau q (3 : ℕ) 1).toReal = (t : ℝ) ^ 2 := by
  have h := tau_nat_eq_pow_dist q t hedge hz 3 1
  norm_num [Nat.dist] at h
  rw [h]
  simp

/-- Exact two-point probability between `2` and `1`. -/
theorem tau_two_one_real : (tau q (2 : ℕ) 1).toReal = t := by
  have h := tau_nat_eq_pow_dist q t hedge hz 2 1
  norm_num [Nat.dist] at h
  rw [h]
  simp

omit hedge in
/-- The full four-point event at `(0,2,3,1)` is the `(0,2,3)` three-point event: the
remaining arm `0 ↔ 1` is redundant on the ray. -/
theorem law_four_zero_two_three_one :
    law q (conn 0 2 ∩ conn 0 3 ∩ conn 0 1) = law q (conn 0 2 ∩ conn 0 3) := by
  apply measure_congr
  filter_upwards [conn_zero_one_of_conn_zero_two_ae (q := q) hz] with ω hω
  exact propext ⟨fun h => h.1, fun h => ⟨h, hω h.1⟩⟩

/-- Exact real four-point probability at the pairwise-distinct tuple `(0,2,3,1)`. -/
theorem law_four_zero_two_three_one_real :
    (law q (conn (0 : ℕ) 2 ∩ conn 0 3 ∩ conn 0 1)).toReal = (t : ℝ) ^ 3 := by
  rw [law_four_zero_two_three_one (q := q) hz]
  exact law_joint_zero_two_three_real q t hedge hz

/-- At the pairwise-distinct tuple `(x,y,z,w) = (0,2,3,1)`, both alternatives on the
right of the literal I.5.10 display equal `t^7`. -/
theorem distinct_majorant_real :
    max
      ((law q (conn (0 : ℕ) 2 ∩ conn 0 3)).toReal * (tau q 3 1).toReal *
        (law q (conn 0 2 ∩ conn 0 1)).toReal)
      ((law q (conn (0 : ℕ) 2 ∩ conn 0 3)).toReal * (tau q 2 1).toReal *
        (law q (conn 0 3 ∩ conn 0 1)).toReal) = (t : ℝ) ^ 7 := by
  rw [law_joint_zero_two_three_real q t hedge hz, tau_three_one_real q t hedge hz,
    law_joint_zero_two_one_real q t hedge hz, tau_two_one_real q t hedge hz,
    law_joint_zero_three_one_real q t hedge hz]
  rw [show (t : ℝ) ^ 3 * (t : ℝ) ^ 2 * (t : ℝ) ^ 2 =
    (t : ℝ) ^ 3 * t * (t : ℝ) ^ 3 by ring, max_self]
  ring

/-- Even after imposing pairwise distinctness, the literal display cannot have a universal
constant: at `(0,2,3,1)` it implies `1 ≤ C * t`. -/
theorem distinct_display_not_le_of_small (C : ℝ) (ht : 0 < (t : ℝ))
    (hCt : C * t < 1) :
    ¬ (law q (conn (0 : ℕ) 2 ∩ conn 0 3 ∩ conn 0 1)).toReal ^ 2 ≤
      C * max
        ((law q (conn (0 : ℕ) 2 ∩ conn 0 3)).toReal * (tau q 3 1).toReal *
          (law q (conn 0 2 ∩ conn 0 1)).toReal)
        ((law q (conn (0 : ℕ) 2 ∩ conn 0 3)).toReal * (tau q 2 1).toReal *
          (law q (conn 0 3 ∩ conn 0 1)).toReal) := by
  rw [distinct_majorant_real q t hedge hz, law_four_zero_two_three_one_real q t hedge hz]
  intro h
  have hpos : 0 < (t : ℝ) ^ 6 * (1 - C * t) :=
    mul_pos (pow_pos ht 6) (sub_pos.mpr hCt)
  nlinarith

omit hedge hz in
/-- **Main obstruction.** For every real constant, a homogeneous independent nearest-neighbour
ray violates the literal I.5.10 display at the pairwise-distinct tuple `(0,2,3,1)`.  This is a
counterexample to the universal arbitrary-weighted-graph formulation only.  It neither instantiates
nor refutes the source's positive long-range lattice kernel. -/
theorem exists_ray_pairwise_distinct_counterexample (C : ℝ) :
    ∃ (q : Sym2 ℕ → unitInterval),
      C * max
        ((law q (conn (0 : ℕ) 2 ∩ conn 0 3)).toReal * (tau q 3 1).toReal *
          (law q (conn 0 2 ∩ conn 0 1)).toReal)
        ((law q (conn (0 : ℕ) 2 ∩ conn 0 3)).toReal * (tau q 2 1).toReal *
          (law q (conn 0 3 ∩ conn 0 1)).toReal) <
        (law q (conn (0 : ℕ) 2 ∩ conn 0 3 ∩ conn 0 1)).toReal ^ 2 := by
  let a : ℝ := |C| + 1
  have ha : 0 < a := by
    dsimp [a]
    positivity
  have ha1 : 1 ≤ a := by
    dsimp [a]
    linarith [abs_nonneg C]
  let u : ℝ := 1 / (2 * a)
  have hu : 0 < u := by
    dsimp [u]
    positivity
  have hu1 : u ≤ 1 := by
    dsimp [u]
    apply (div_le_one (by positivity : 0 < 2 * a)).mpr
    linarith
  have habs : |C| * u < 1 := by
    dsimp [u]
    rw [← mul_div_assoc, mul_one]
    apply (div_lt_one (by positivity : 0 < 2 * a)).mpr
    dsimp [a]
    linarith [abs_nonneg C]
  have hCu : C * u < 1 := by
    have hle : C * u ≤ |C| * u := mul_le_mul_of_nonneg_right (le_abs_self C) hu.le
    exact hle.trans_lt habs
  let t : unitInterval := ⟨u, hu.le, hu1⟩
  have ht : 0 < (t : ℝ) := hu
  have hCt : C * t < 1 := hCu
  let q : Sym2 ℕ → unitInterval := Sym2.lift ⟨fun m n =>
    if m = n then 0 else if m + 1 = n ∨ n + 1 = m then t else 0, by
      intro m n
      dsimp
      by_cases h : m = n
      · subst n
        rfl
      · simp [h, Ne.symm h, or_comm]⟩
  have he (n : ℕ) : q s(n, n + 1) = t := by simp [q]
  have hz (m n : ℕ) (hne : m ≠ n) (h : ¬(m + 1 = n ∨ n + 1 = m)) : q s(m, n) = 0 := by
    simp [q, hne, h]
  refine ⟨q, lt_of_not_ge ?_⟩
  exact distinct_display_not_le_of_small q t he hz C ht hCt

#check PercLib.CriticalLRP.I510Degenerate.exists_ray_pairwise_distinct_counterexample

#print axioms PercLib.CriticalLRP.I510Degenerate.law_joint_zero_two_three_eq_pow
#print axioms PercLib.CriticalLRP.I510Degenerate.law_joint_zero_two_three_real
#print axioms PercLib.CriticalLRP.I510Degenerate.law_four_zero_two_three_one_real
#print axioms PercLib.CriticalLRP.I510Degenerate.distinct_majorant_real
#print axioms PercLib.CriticalLRP.I510Degenerate.distinct_display_not_le_of_small
#print axioms PercLib.CriticalLRP.I510Degenerate.exists_ray_pairwise_distinct_counterexample
#print axioms PercLib.CriticalLRP.I510Degenerate.exists_ray_degenerate_counterexample

end PercLib.CriticalLRP.I510Degenerate
