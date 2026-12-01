/-
Accepted and independently rebuilt from Ultramath `smx55p1yd`, member `m6`.
Production review base `deb0ac22d0d6f02ea59b04ca385bde26cf2a619c`;
current integration base `d815821c3bab8ba642a7df757c35b6f3bf54bcc9`.
Reviewed scratch sources in `.ultramath/smx55p1yd/m6/`.
-/

module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.WeightedTriangle.Case2Seven.Defs
public import PercLib.CriticalLRP.Analysis.GyrationMoments.WeightedTriangle.RadiusOptimization
public import PercLib.CriticalLRP.Analysis.GyrationMoments.WeightedTriangle.Case3.Radius.Main

/-!
# Conditional dimension-seven Case-2 assembly for both weighted triangles

Provenance: new work in Ultramath `smx55p1yd/m6` on production base
`deb0ac22d0d6f02ea59b04ca385bde26cf2a619c`.  Source: Definition I.5.1
(`paper-tex.txt` line 1520) and Lemma I.5.12 (line 1928), arXiv:2508.18807v1.

This module consumes the accepted optimized near/far bounds; it does not
reprove the lattice estimate or the radius arithmetic.  The standalone source
predicate `M.Case2HD` supplies the exact second `(HD)` disjunct.  Its positive
comparison constant is enlarged to meet the accepted `1 ≤ C` interface.

The normalized first-moment limit is used directly on `M.cutMoment 1 r`.  The
existing two-sided comparison lemma obtains both the eventual upper bound and
eventual finiteness: an infinite moment would make the displayed ratio zero,
not asymptotic to one.  Thus no second-moment finiteness hypothesis and no
`toReal ⊤ = 0` inference is used.  The conclusion is eventual, not an assertion
on all small radii.  Translation invariance gives the second exact triangle
from the first without repeating its analytic estimate.
-/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false
set_option linter.hashCommand false

@[expose] public section

open scoped ENNReal BigOperators Topology

open Filter

namespace PercLib.CriticalLRP.Orchestration.SourceModelData

open PercLib.CriticalLRP Orchestration

variable (M : SourceModelData)

/-- The standalone predicate is literally the second disjunct of `HD`. -/
theorem case2HD_iff_hd_second :
    M.Case2HD ↔
      (6 < M.d ∧ ∃ C : ℝ, 0 < C ∧ ∀ x y : M.V, x ≠ y →
        M.twoPoint M.betaCrit x y ≤
          C * (M.S.ρ (toVec (x - y))) ^ (-(M.d : ℝ) + 2)) :=
  Iff.rfl

/-- The source's second `(HD)` alternative implies the full disjunction. -/
theorem hd_of_case2HD (h : M.Case2HD) : HD M :=
  Or.inr (Or.inl h)

/-- Enlarge a positive source HD constant to the accepted `1 ≤ C` interface.
No nonnegativity of the norm power is inferred from its exponent: the source
norm itself is proved nonnegative by cases at zero. -/
theorem exists_one_le_twoPoint_bound_of_case2HD (h : M.Case2HD) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x y : M.V, x ≠ y →
      M.twoPoint M.betaCrit x y ≤
        C * (M.S.ρ (toVec (x - y))) ^ (-(M.d : ℝ) + 2) := by
  obtain ⟨C, hC, hHD⟩ := h.2
  refine ⟨C + 1, by linarith, ?_⟩
  intro x y hxy
  have hρ : 0 ≤ M.S.ρ (toVec (x - y)) := by
    by_cases hzero : toVec (x - y) = 0
    · rw [hzero, M.S.ρ_zero]
    · exact (M.S.ρ_pos _ hzero).le
  refine (hHD x y hxy).trans ?_
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hρ _)

end PercLib.CriticalLRP.Orchestration.SourceModelData

namespace PercLib.CriticalLRP.Orchestration.I512

open PercLib.CriticalLRP Orchestration CriticalLRPConv

/-- Nonnegativity of the explicit optimized multiplier. -/
theorem case2SevenOptimizedConst_nonneg (M : SourceModelData) (hd : 6 < M.d)
    {C C₁ : ℝ} (hC : 1 ≤ C) (hC₁ : 0 < C₁) :
    0 ≤ case2SevenOptimizedConst M C C₁ := by
  have hN : 0 ≤ case2NearConst M C := case2NearConst_nonneg M hd hC
  have hK₂ : 0 ≤ case2TwoConst M C := case2TwoConst_nonneg M hd hC
  have hB : 0 ≤ CriticalLRPConv.ballShellConst 7 1 0 :=
    CriticalLRPConv.ballShellConst_nonneg (by norm_num) (by norm_num) (by norm_num)
  have hc : 0 < srcLowerUnit M.S := srcLowerUnit_pos M.S M.hd
  unfold case2SevenOptimizedConst
  positivity

/-- **Conditional dimension-seven assembly for both exact triangles.**  The
constant in the conclusion is independent of the radius and of `z`.  The
explicit `2 ≤ M.α` premise is the remaining radius-compatibility restriction;
it is not claimed to follow from `Case2HD`. -/
theorem eventually_weightedTriangleX_pair_le_seven_optimized_of_case2HD
    (M : SourceModelData) (hd : M.d = 7) (hcase : M.Case2HD)
    (hα : 2 ≤ M.α) (hβ : (0 : ℝ) < M.betaCrit)
    (hP : Tendsto (fun r : ℝ => (M.cutMoment 1 r).toReal /
      ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℝ in atTop, ∀ z : M.V, z ∈ M.ball r →
      weightedTriangleX M r z ≤ ENNReal.ofReal
          (case2SevenOptimizedConst M C (2 * (M.α / (M.betaCrit : ℝ))) *
            r ^ (M.α / 2)) ∧
        shiftedWeightedTriangleX M r z ≤ ENNReal.ofReal
          (case2SevenOptimizedConst M C (2 * (M.α / (M.betaCrit : ℝ))) *
            r ^ (M.α / 2)) := by
  obtain ⟨C, hC, hHD⟩ :=
    SourceModelData.exists_one_le_twoPoint_bound_of_case2HD M hcase
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hκ : 0 < M.α / (M.betaCrit : ℝ) := div_pos M.hα hβ
  have hm := eventually_cutMoment_le_ofReal_two_mul_of_tendsto M hκ hP
  refine ⟨C, hCpos, ?_⟩
  filter_upwards [hm, eventually_ge_atTop (2 : ℝ)] with r hmr hr
  intro z hz
  have hw : weightedTriangleX M r z ≤ ENNReal.ofReal
      (case2SevenOptimizedConst M C (2 * (M.α / (M.betaCrit : ℝ))) *
        r ^ (M.α / 2)) := by
    simpa only [case2SevenOptimizedConst] using
      (weightedTriangleX_le_seven_optimized_sourceBall M hd hC
        (show 0 < 2 * (M.α / (M.betaCrit : ℝ)) by positivity) hHD hα
        r z hr hz hmr)
  refine ⟨hw, ?_⟩
  rw [shiftedWeightedTriangleX_eq_weightedTriangleX]
  exact hw

/-- The first exact weighted triangle, projected from the paired assembly. -/
theorem eventually_weightedTriangleX_le_seven_optimized_of_case2HD
    (M : SourceModelData) (hd : M.d = 7) (hcase : M.Case2HD)
    (hα : 2 ≤ M.α) (hβ : (0 : ℝ) < M.betaCrit)
    (hP : Tendsto (fun r : ℝ => (M.cutMoment 1 r).toReal /
      ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℝ in atTop, ∀ z : M.V, z ∈ M.ball r →
      weightedTriangleX M r z ≤ ENNReal.ofReal
        (case2SevenOptimizedConst M C (2 * (M.α / (M.betaCrit : ℝ))) *
          r ^ (M.α / 2)) := by
  obtain ⟨C, hC, hbound⟩ :=
    eventually_weightedTriangleX_pair_le_seven_optimized_of_case2HD
      M hd hcase hα hβ hP
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbound] with r hr
  intro z hz
  exact (hr z hz).1

/-- The literal `‖y-x‖₂²` triangle inherits the same normalized bound. -/
theorem eventually_shiftedWeightedTriangleX_le_seven_optimized_of_case2HD
    (M : SourceModelData) (hd : M.d = 7) (hcase : M.Case2HD)
    (hα : 2 ≤ M.α) (hβ : (0 : ℝ) < M.betaCrit)
    (hP : Tendsto (fun r : ℝ => (M.cutMoment 1 r).toReal /
      ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℝ in atTop, ∀ z : M.V, z ∈ M.ball r →
      shiftedWeightedTriangleX M r z ≤ ENNReal.ofReal
        (case2SevenOptimizedConst M C (2 * (M.α / (M.betaCrit : ℝ))) *
          r ^ (M.α / 2)) := by
  obtain ⟨C, hC, hbound⟩ :=
    eventually_weightedTriangleX_pair_le_seven_optimized_of_case2HD
      M hd hcase hα hβ hP
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbound] with r hr
  intro z hz
  exact (hr z hz).2

end PercLib.CriticalLRP.Orchestration.I512

namespace PercLib.CriticalLRP.Orchestration.SourceModelData

#print axioms case2HD_iff_hd_second
#print axioms hd_of_case2HD
#print axioms exists_one_le_twoPoint_bound_of_case2HD

end PercLib.CriticalLRP.Orchestration.SourceModelData

namespace PercLib.CriticalLRP.Orchestration.I512

#print axioms case2SevenOptimizedConst_nonneg
#print axioms eventually_weightedTriangleX_pair_le_seven_optimized_of_case2HD
#print axioms eventually_weightedTriangleX_le_seven_optimized_of_case2HD
#print axioms eventually_shiftedWeightedTriangleX_le_seven_optimized_of_case2HD

end PercLib.CriticalLRP.Orchestration.I512
