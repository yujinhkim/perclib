/-
Copyright (c) 2026 PercLib contributors. Released under Apache 2.0.

The final square-and-sum step in the proof of Gladkov's Theorem 6.2
(arXiv:2408.08457v2, Section 6.2), used by Hutchcroft's Theorem I.2.7.
The DFS routes and the decision-tree/vdBK estimates remain explicit hypotheses.
-/
module

public import PercLib.CriticalLRP.Correlation.Gladkov.Defs

/-!
# Final square-and-sum step for the Gladkov route decomposition

This module proves only the final algebraic assembly at the native bond law. The DFS route
construction, application of the conditional route estimates, and infinite-volume limit remain
explicit inputs rather than assumed consequences of the square bound.
-/

set_option autoImplicit false

@[expose] public section

namespace PercLib.CriticalLRP.Correlation.Gladkov

open MeasureTheory PercLib.Percolation.Bond
open scoped ENNReal

/-- The elementary square-of-a-sum bound, including the infinite endpoints of
`ℝ≥0∞`. The generic ordered-ring lemma does not apply to `ℝ≥0∞` because addition
at `∞` is not cancellative. -/
theorem add_sq_le_ennreal (a b : ℝ≥0∞) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  induction a using ENNReal.recTopCoe with
  | top => simp
  | coe a =>
    induction b using ENNReal.recTopCoe with
    | top => simp
    | coe b =>
      norm_cast
      exact add_sq_le

/-- **Final algebraic assembly in Gladkov's proof of Theorem I.2.7**, on the
native independent bond law. Here the unnamed three-point event is
`conn x y ∩ conn x z`, and `R_b`, `R_c` stand for the two complementary DFS
first-hit routes from `x`. The two squared route bounds are the bounds obtained
in Gladkov's Section 6.2 after applying his Theorems 5.2 and 4.3.

This theorem proves only the last combination step. It does not construct the
DFS routes, prove the displayed route bounds, or discharge `GladkovInput`. No
finiteness, transitivity, or cutoff assumption is used in this step. -/
theorem three_point_sq_le_of_dfs_route_bounds {V : Type*}
    (π : Sym2 V → unitInterval) (x y z : V)
    (R_b R_c : Set (Config V))
    (hsplit : law π (conn x y ∩ conn x z) =
      law π (R_b ∩ (conn x y ∩ conn x z)) +
        law π (R_c ∩ (conn x y ∩ conn x z)))
    (hb : law π (R_b ∩ (conn x y ∩ conn x z)) ^ 2 ≤
      2 * law π (conn z x) * law π (conn y z) * law π R_b)
    (hc : law π (R_c ∩ (conn x y ∩ conn x z)) ^ 2 ≤
      2 * law π (conn x y) * law π (conn y z) * law π R_c)
    (hRb : law π R_b ≤ law π (conn x y))
    (hRc : law π R_c ≤ law π (conn z x)) :
    law π (conn x y ∩ conn x z) ^ 2 ≤
      8 * law π (conn x y) * law π (conn y z) * law π (conn z x) := by
  have hb' : law π (R_b ∩ (conn x y ∩ conn x z)) ^ 2 ≤
      2 * (law π (conn x y) * law π (conn y z) * law π (conn z x)) := by
    calc
      law π (R_b ∩ (conn x y ∩ conn x z)) ^ 2 ≤
          2 * law π (conn z x) * law π (conn y z) * law π R_b := hb
      _ ≤ 2 * law π (conn z x) * law π (conn y z) * law π (conn x y) := by
        gcongr
      _ = 2 * (law π (conn x y) * law π (conn y z) * law π (conn z x)) := by
        ring
  have hc' : law π (R_c ∩ (conn x y ∩ conn x z)) ^ 2 ≤
      2 * (law π (conn x y) * law π (conn y z) * law π (conn z x)) := by
    calc
      law π (R_c ∩ (conn x y ∩ conn x z)) ^ 2 ≤
          2 * law π (conn x y) * law π (conn y z) * law π R_c := hc
      _ ≤ 2 * law π (conn x y) * law π (conn y z) * law π (conn z x) := by
        gcongr
      _ = 2 * (law π (conn x y) * law π (conn y z) * law π (conn z x)) := by
        ring
  rw [hsplit]
  calc
    (law π (R_b ∩ (conn x y ∩ conn x z)) +
        law π (R_c ∩ (conn x y ∩ conn x z))) ^ 2 ≤
        2 * (law π (R_b ∩ (conn x y ∩ conn x z)) ^ 2 +
          law π (R_c ∩ (conn x y ∩ conn x z)) ^ 2) :=
      add_sq_le_ennreal _ _
    _ ≤ 2 * ((2 * (law π (conn x y) * law π (conn y z) * law π (conn z x))) +
        (2 * (law π (conn x y) * law π (conn y z) * law π (conn z x)))) := by
      gcongr
    _ = 8 * law π (conn x y) * law π (conn y z) * law π (conn z x) := by
      ring

/-- Non-vacuity on the actual native law: take a singleton vertex set, the whole
configuration space as the first route, and the empty event as the second. -/
example :
    law (fun _ : Sym2 Unit => 0) (conn () () ∩ conn () ()) ^ 2 ≤
      8 * law (fun _ : Sym2 Unit => 0) (conn () ()) *
        law (fun _ : Sym2 Unit => 0) (conn () ()) *
        law (fun _ : Sym2 Unit => 0) (conn () ()) := by
  apply three_point_sq_le_of_dfs_route_bounds
    (R_b := (Set.univ : Set (Config Unit))) (R_c := (∅ : Set (Config Unit)))
  all_goals norm_num [conn]

end PercLib.CriticalLRP.Correlation.Gladkov

set_option linter.hashCommand false

#print axioms PercLib.CriticalLRP.Correlation.Gladkov.add_sq_le_ennreal
#print axioms PercLib.CriticalLRP.Correlation.Gladkov.three_point_sq_le_of_dfs_route_bounds
