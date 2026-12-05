module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.WeightedTriangle.Case2Seven.Main
public import PercLib.CriticalLRP.Analysis.GyrationMoments.WeightedTriangle.I512.SevenAllAlpha
public import PercLib.CriticalLRP.Analysis.GyrationMoments.WeightedTriangle.I512.FirstMomentHD
public import PercLib.CriticalLRP.Analysis.GyrationMoments.WeightedTriangle.EightCompatible.Main
public import PercLib.CriticalLRP.Analysis.GyrationMoments.WeightedTriangle.Case3.Unification.Main
public import PercLib.CriticalLRP.Analysis.GyrationMoments.WeightedTriangle.GtEightLimit

/-!
# Global radius assembly for Lemma I.5.12

The normalized first-moment limit and monotonicity give a comparison on the
whole printed range `2 ≤ r`.  Dimension seven is proved for every positive
alpha by the new centred-radius repair, with no `2 ≤ α` exception.
-/

set_option autoImplicit false
set_option linter.hashCommand false

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal BigOperators Topology

namespace PercLib.CriticalLRP.Orchestration.I512

open PercLib.CriticalLRP Orchestration CriticalLRPConv

/-- Monotonicity extends an eventual first-moment comparison to all radii at
least two.  The single endpoint is finite, so no `toReal ⊤ = 0` inference is
used on the initial interval. -/
theorem exists_cutMoment_one_le_ofReal_of_eventually
    (M : SourceModelData) {a R : ℝ}
    (hfin : M.cutMoment 1 R ≠ ⊤)
    (hm : ∀ r : ℝ, R ≤ r →
      M.cutMoment 1 r ≤ ENNReal.ofReal (a * r ^ M.α)) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 2 ≤ r →
      M.cutMoment 1 r ≤ ENNReal.ofReal (C * r ^ M.α) := by
  let A : ℝ := max 0 a
  let D : ℝ := (M.cutMoment 1 R).toReal / (2 : ℝ) ^ M.α
  let C : ℝ := A + D + 1
  have htwo : (0 : ℝ) < 2 := by norm_num
  have hpow : (0 : ℝ) < (2 : ℝ) ^ M.α := Real.rpow_pos_of_pos htwo _
  have hA : 0 ≤ A := le_max_left _ _
  have haA : a ≤ A := le_max_right _ _
  have hD : 0 ≤ D := div_nonneg (ENNReal.toReal_nonneg) hpow.le
  have hC : 0 < C := by dsimp [C]; linarith
  refine ⟨C, hC, fun r hr => ?_⟩
  have hr0 : 0 < r := by linarith
  have hrpow : 0 ≤ r ^ M.α := (Real.rpow_pos_of_pos hr0 _).le
  by_cases hrR : R ≤ r
  · refine (hm r hrR).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hrpow
  · have hrle : r ≤ R := le_of_not_ge hrR
    have hmono : M.cutMoment 1 r ≤ M.cutMoment 1 R :=
      M.cutMoment_monotone 1 hrle
    have htwole : (2 : ℝ) ^ M.α ≤ r ^ M.α :=
      Real.rpow_le_rpow (by norm_num) hr M.hα.le
    have hDR : D * (2 : ℝ) ^ M.α = (M.cutMoment 1 R).toReal := by
      dsimp [D]
      field_simp
    have hreal : (M.cutMoment 1 R).toReal ≤ C * r ^ M.α := by
      calc
        (M.cutMoment 1 R).toReal = D * (2 : ℝ) ^ M.α := hDR.symm
        _ ≤ D * r ^ M.α := mul_le_mul_of_nonneg_left htwole hD
        _ ≤ C * r ^ M.α := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hrpow
    calc
      M.cutMoment 1 r ≤ M.cutMoment 1 R := hmono
      _ = ENNReal.ofReal (M.cutMoment 1 R).toReal :=
        (ENNReal.ofReal_toReal hfin).symm
      _ ≤ ENNReal.ofReal (C * r ^ M.α) := ENNReal.ofReal_le_ofReal hreal

/-- The standard normalized first-moment limit supplies the global comparison
used by every printed dimension regime. -/
theorem exists_cutMoment_one_le_ofReal_of_asymptotic
    (M : SourceModelData)
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal
      / ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 2 ≤ r →
      M.cutMoment 1 r ≤ ENNReal.ofReal (C * r ^ M.α) := by
  have h1 : ∀ r : ℝ, M.cutMoment 1 r ≠ ⊤ :=
    M.cutMoment_one_ne_top_of_asymptotic hP
  have h2 : ∀ᶠ r : ℝ in atTop, M.cutMoment 2 r ≠ ⊤ :=
    Filter.Eventually.of_forall fun r => cutMoment_ne_top_of_one M r (h1 r) 2
  obtain ⟨R, hm⟩ := eventually_atTop.1
    (eventually_cutMoment_one_le_ofReal_of_asymptotic M hP h2)
  let R' : ℝ := max 2 R
  exact exists_cutMoment_one_le_ofReal_of_eventually M (h1 R')
    (fun r hr => hm r (le_trans (le_max_right _ _) hr))

#print axioms exists_cutMoment_one_le_ofReal_of_eventually
#print axioms exists_cutMoment_one_le_ofReal_of_asymptotic

end PercLib.CriticalLRP.Orchestration.I512

namespace PercLib.CriticalLRP.Orchestration.I512

open PercLib.CriticalLRP Orchestration CriticalLRPConv

/-- Literal Case 2 in dimension greater than eight, on the whole printed
radius range and for both spatial weights. -/
theorem weightedTriangles_gt_eight_global_of_asymptotic
    (M : SourceModelData) (hd : 8 < M.d) (hcase : M.Case2HD)
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal
      / ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1)) :
    ∃ K : ℝ, 0 < K ∧ ∀ r : ℝ, 2 ≤ r → ∀ z : M.V, z ∈ M.ball r →
      (weightedTriangleX M r z ≤ ENNReal.ofReal K) ∧
      (shiftedWeightedTriangleX M r z ≤ ENNReal.ofReal K) := by
  obtain ⟨C, hC, hHD⟩ := M.exists_one_le_twoPoint_bound_of_case2HD hcase
  let K₀ : ℝ := case2NearConst M C * convConst M.d 4 4 0 0
  have hN : 0 ≤ case2NearConst M C := case2NearConst_nonneg M (by omega) hC
  have hconv : 0 ≤ convConst M.d 4 4 0 0 :=
    SrcNormConv.convConst_nonneg (show 1 ≤ M.d by omega) (by norm_num) (by norm_num)
      (by exact_mod_cast hd) (by norm_num) (by norm_num)
  let K : ℝ := K₀ + 1
  have hK : 0 < K := by dsimp [K, K₀]; positivity
  refine ⟨K, hK, fun r hr z hz => ?_⟩
  have hpair := weightedTriangles_le_gt_eight_sourceBall_of_asymptotic
    M hd hC hHD hP r z hr hz
  have hmul : ENNReal.ofReal (case2NearConst M C) *
      ENNReal.ofReal (convConst M.d 4 4 0 0) = ENNReal.ofReal K₀ := by
    dsimp [K₀]
    exact (ENNReal.ofReal_mul hN).symm
  rw [hmul] at hpair
  have hKK : ENNReal.ofReal K₀ ≤ ENNReal.ofReal K :=
    ENNReal.ofReal_le_ofReal (by dsimp [K]; linarith)
  exact ⟨hpair.1.trans hKK, hpair.2.trans hKK⟩

/-- Literal Case 2 in dimension seven, for every positive `α`, every printed
radius, and both spatial weights.  The centred-radius repair is uniform in
`z`; the source-ball hypothesis is needed only by the final source statement. -/
theorem weightedTriangles_seven_global_of_asymptotic
    (M : SourceModelData) (hd : M.d = 7) (hcase : M.Case2HD)
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal
      / ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1)) :
    ∃ K : ℝ, 0 < K ∧ ∀ r : ℝ, 2 ≤ r → ∀ z : M.V, z ∈ M.ball r →
      (weightedTriangleX M r z ≤ ENNReal.ofReal (K * r ^ (M.α / 2))) ∧
      (shiftedWeightedTriangleX M r z ≤ ENNReal.ofReal (K * r ^ (M.α / 2))) := by
  obtain ⟨C, hC, hHD⟩ := M.exists_one_le_twoPoint_bound_of_case2HD hcase
  obtain ⟨a, ha, hm⟩ := exists_cutMoment_one_le_ofReal_of_asymptotic M hP
  let K₀ : ℝ := case2NearConst M C *
      (5 * CriticalLRPConv.ballShellConst 7 1 0 +
        5000 * CriticalLRPConv.ballShellConst 7 4 0) +
    1800 * case2TwoConst M C * a + 1
  let K : ℝ := K₀ + 1
  have hN : 0 ≤ case2NearConst M C := case2NearConst_nonneg M (by omega) hC
  have hK₂ : 0 ≤ case2TwoConst M C := case2TwoConst_nonneg M (by omega) hC
  have hB₁ : 0 ≤ CriticalLRPConv.ballShellConst 7 1 0 :=
    CriticalLRPConv.ballShellConst_nonneg (by norm_num) (by norm_num) (by norm_num)
  have hB₄ : 0 ≤ CriticalLRPConv.ballShellConst 7 4 0 :=
    CriticalLRPConv.ballShellConst_nonneg (by norm_num) (by norm_num) (by norm_num)
  have hK₀ : 0 ≤ K₀ := by dsimp [K₀]; positivity
  have hK : 0 < K := by dsimp [K]; linarith
  refine ⟨K, hK, fun r hr z hz => ?_⟩
  have hr0 : 0 < r := by linarith
  have hrpow : 0 ≤ r ^ (M.α / 2) := (Real.rpow_pos_of_pos hr0 _).le
  have hT : 1 ≤ r ^ (M.α / 2) := Real.one_le_rpow (by linarith) (by linarith [M.hα])
  have hTsq : (r ^ (M.α / 2)) ^ 2 = r ^ M.α := by
    rw [← Real.rpow_two, ← Real.rpow_mul hr0.le]
    congr 1
    ring
  have hw := weightedTriangles_seven_all_alpha_of_moment_upper
    M hd hC ha hT hHD r z (by simpa only [hTsq] using hm r hr)
  have hle : ENNReal.ofReal (K₀ * r ^ (M.α / 2)) ≤
      ENNReal.ofReal (K * r ^ (M.α / 2)) := ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) hrpow)
  exact ⟨hw.1.trans hle, hw.2.trans hle⟩

#print axioms weightedTriangles_gt_eight_global_of_asymptotic
#print axioms weightedTriangles_seven_global_of_asymptotic

end PercLib.CriticalLRP.Orchestration.I512

namespace PercLib.CriticalLRP.Orchestration.I512

open PercLib.CriticalLRP Orchestration CriticalLRPConv

/-- Literal Case 2 in dimension eight, for every positive `α` and every
printed radius.  The two compatible-radius branches share one enlarged
constant only after both have been proved. -/
theorem weightedTriangles_eight_global_of_asymptotic
    (M : SourceModelData) (hd : M.d = 8) (hcase : M.Case2HD)
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal
      / ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1)) :
    ∃ K : ℝ, 0 < K ∧ ∀ r : ℝ, 2 ≤ r → ∀ z : M.V, z ∈ M.ball r →
      (weightedTriangleX M r z ≤ ENNReal.ofReal (K * Real.log r)) ∧
      (shiftedWeightedTriangleX M r z ≤ ENNReal.ofReal (K * Real.log r)) := by
  obtain ⟨C, hC, hHD⟩ := M.exists_one_le_twoPoint_bound_of_case2HD hcase
  obtain ⟨a, ha, hm⟩ := exists_cutMoment_one_le_ofReal_of_asymptotic M hP
  let A : ℝ := 1 + 2 * (2 * (8 : ℝ) * 3 ^ (8 - 1)) *
    (1 + 1 / (2 * srcLowerUnit M.S))
  let F : ℝ := 8 * case2TwoConst M C *
    (1 + 1 / (2 * srcLowerUnit M.S)) ^ 2 * a * 2 ^ (-2 : ℝ)
  let Knew : ℝ := 4 * case2NearConst M C * A + 2 * F
  let Kold : ℝ := 3 * case2NearConst M C * A * (2 + M.α / 2) + 2 * F
  let K : ℝ := max Knew Kold + 1
  have hN : 0 ≤ case2NearConst M C := case2NearConst_nonneg M (by omega) hC
  have hK₂ : 0 ≤ case2TwoConst M C := case2TwoConst_nonneg M (by omega) hC
  have hsrc : 0 < srcLowerUnit M.S := srcLowerUnit_pos M.S M.hd
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hKnew : 0 ≤ Knew := by dsimp [Knew]; positivity
  have hKold : 0 ≤ Kold := by
    have hα : 0 ≤ 2 + M.α / 2 := by linarith [M.hα]
    dsimp [Kold]
    positivity
  have hK : 0 < K := by
    dsimp [K]
    have := le_max_left Knew Kold
    linarith
  have hKn : Knew ≤ K := by
    dsimp [K]
    have := le_max_left Knew Kold
    linarith
  have hKo : Kold ≤ K := by
    dsimp [K]
    have := le_max_right Knew Kold
    linarith
  refine ⟨K, hK, fun r hr z hz => ?_⟩
  have hlog : 0 ≤ Real.log r := Real.log_nonneg (by linarith)
  rcases le_total M.α 2 with hα | hα
  · have hW : weightedTriangleX M r z ≤ ENNReal.ofReal (Knew * Real.log r) := by
      dsimp only [Knew, F, A]
      exact weightedTriangleX_le_eight_two_mul_radius_of_alpha_le_two
        M hd hC ha hHD hα r z hr hz (hm r hr)
    have hW' := hW.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hKn hlog))
    refine ⟨hW', ?_⟩
    rw [shiftedWeightedTriangleX_eq_weightedTriangleX]
    exact hW'
  · have hW : weightedTriangleX M r z ≤ ENNReal.ofReal (Kold * Real.log r) := by
      dsimp only [Kold, F, A]
      exact weightedTriangleX_le_eight_optimized_sourceBall
        M hd hC ha hHD hα r z hr hz (hm r hr)
    have hW' := hW.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hKo hlog))
    refine ⟨hW', ?_⟩
    rw [shiftedWeightedTriangleX_eq_weightedTriangleX]
    exact hW'

#print axioms weightedTriangles_eight_global_of_asymptotic

end PercLib.CriticalLRP.Orchestration.I512

namespace PercLib.CriticalLRP.Orchestration.I512

open PercLib.CriticalLRP Orchestration CriticalLRPConv

/-- Literal Case 3 with the source window, its explicit annulus, the repaired
compatible radius, and both exact triangles.  The factor nine needed for a
bound on every `r ≥ 2` is retained. -/
theorem weightedTriangles_case3_global_of_asymptotic
    (M : SourceModelData) (h : M.Case3HD)
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal
      / ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1)) :
    ∃ K : ℝ, 0 < K ∧ ∀ r : ℝ, 2 ≤ r → ∀ z : M.V, z ∈ M.ball r →
      (weightedTriangleX M r z ≤ ENNReal.ofReal
        (K * (r ^ M.α * (Real.log r) ^ (-2 : ℝ)))) ∧
      (shiftedWeightedTriangleX M r z ≤ ENNReal.ofReal
        (K * (r ^ M.α * (Real.log r) ^ (-2 : ℝ)))) := by
  obtain ⟨C, hC, hHD⟩ := h.2.2
  obtain ⟨a, ha, hm⟩ := exists_cutMoment_one_le_ofReal_of_asymptotic M hP
  let S : ℝ := case3SourceWindowNearConst M (case3SrcConst M.d C M.S)
  let F : ℝ := case3OptimizedFarConst M (case3SrcConst M.d C M.S)
  let K₀ : ℝ := 9 * S + a * F
  let K : ℝ := K₀ + 1
  have hS : 0 ≤ S := case3SourceWindowNearConst_nonneg M
    (case3SrcConst_pos M.d C M.S).le
  have hF : 0 ≤ F := case3OptimizedFarConst_nonneg M
    (case3SrcConst_pos M.d C M.S).le
  have hK₀ : 0 ≤ K₀ := by dsimp [K₀]; positivity
  have hK : 0 < K := by dsimp [K]; linarith
  refine ⟨K, hK, fun r hr z hz => ?_⟩
  have hr0 : 0 < r := by linarith
  have hshape : 0 ≤ r ^ M.α * (Real.log r) ^ (-2 : ℝ) :=
    mul_nonneg (Real.rpow_nonneg hr0.le _)
      (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _)
  have hw : weightedTriangleX M r z ≤ ENNReal.ofReal
      (K₀ * (r ^ M.α * (Real.log r) ^ (-2 : ℝ))) := by
    dsimp only [K₀, S, F]
    exact weightedTriangleX_le_case3SourceWindowCompatible_of_moment_upper
      M h.1 h.2.1 hC hHD ha.le hr (hm r hr) z hz
  have hle : ENNReal.ofReal (K₀ * (r ^ M.α * (Real.log r) ^ (-2 : ℝ))) ≤
      ENNReal.ofReal (K * (r ^ M.α * (Real.log r) ^ (-2 : ℝ))) :=
    ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) hshape)
  refine ⟨hw.trans hle, ?_⟩
  rw [shiftedWeightedTriangleX_eq_weightedTriangleX]
  exact hw.trans hle

#print axioms weightedTriangles_case3_global_of_asymptotic

end PercLib.CriticalLRP.Orchestration.I512

namespace PercLib.CriticalLRP.Orchestration.I512

open PercLib.CriticalLRP Orchestration CriticalLRPConv

/-- Complete analytic assembly of every printed dimension regime.  The only
retained model input is the normalized first-moment asymptotic supplied by
Proposition I.4.2 in the paper. -/
theorem lemma_I_5_12_of_asymptotic
    (M : SourceModelData) (hreg : M.Case2HD ∨ M.Case3HD)
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal
      / ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1)) :
    ∃ K : ℝ, 0 < K ∧ ∀ r : ℝ, 2 ≤ r → ∀ z : M.V, z ∈ M.ball r →
      (weightedTriangleX M r z ≤ ENNReal.ofReal (K *
        (if 8 < M.d then 1 else if M.d = 8 then Real.log r else
          if M.d = 7 then r ^ (M.α / 2) else
            r ^ M.α * (Real.log r) ^ (-2 : ℝ)))) ∧
      (shiftedWeightedTriangleX M r z ≤ ENNReal.ofReal (K *
        (if 8 < M.d then 1 else if M.d = 8 then Real.log r else
          if M.d = 7 then r ^ (M.α / 2) else
            r ^ M.α * (Real.log r) ^ (-2 : ℝ)))) := by
  rcases hreg with h2 | h3
  · have hd6 : 6 < M.d := h2.1
    have hd : M.d = 7 ∨ M.d = 8 ∨ 8 < M.d := by omega
    rcases hd with hd7 | hd8 | hdgt
    · obtain ⟨K, hK, hw⟩ := weightedTriangles_seven_global_of_asymptotic
        M hd7 h2 hP
      refine ⟨K, hK, fun r hr z hz => ?_⟩
      simpa only [hd7, Nat.cast_ofNat, Nat.reduceLT, Nat.reduceEqDiff,
        ite_false, ite_true] using hw r hr z hz
    · obtain ⟨K, hK, hw⟩ := weightedTriangles_eight_global_of_asymptotic
        M hd8 h2 hP
      refine ⟨K, hK, fun r hr z hz => ?_⟩
      have h7 : ¬M.d = 7 := by omega
      have hgt : ¬8 < M.d := by omega
      simpa only [hd8, h7, hgt, Nat.cast_ofNat, Nat.reduceLT,
        ite_false, ite_true] using hw r hr z hz
    · obtain ⟨K, hK, hw⟩ := weightedTriangles_gt_eight_global_of_asymptotic
        M hdgt h2 hP
      refine ⟨K, hK, fun r hr z hz => ?_⟩
      have h8 : M.d ≠ 8 := by omega
      have h7 : M.d ≠ 7 := by omega
      simpa only [hdgt, h8, h7, ite_true, ite_false, mul_one] using hw r hr z hz
  · obtain ⟨K, hK, hw⟩ := weightedTriangles_case3_global_of_asymptotic M h3 hP
    refine ⟨K, hK, fun r hr z hz => ?_⟩
    have hd6 : M.d = 6 := h3.1
    have hgt : ¬8 < M.d := by omega
    have h8 : M.d ≠ 8 := by omega
    have h7 : M.d ≠ 7 := by omega
    simpa only [hgt, h8, h7, ite_false] using hw r hr z hz

#print axioms lemma_I_5_12_of_asymptotic

/-- **Lemma I.5.12 at an arbitrary normalized source model.**  The two
high-dimensional HD alternatives supply the normalized first-moment limit
through their actual open-triangle bounds.  Only the named subcritical
finite-mean and uncut critical-divergence phase-transition inputs remain. -/
theorem lemma_I_5_12 (M : SourceModelData) (hreg : M.Case2HD ∨ M.Case3HD)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤) :
    ∃ K : ℝ, 0 < K ∧ ∀ r : ℝ, 2 ≤ r → ∀ z : M.V, z ∈ M.ball r →
      (weightedTriangleX M r z ≤ ENNReal.ofReal (K *
        (if 8 < M.d then 1 else if M.d = 8 then Real.log r else
          if M.d = 7 then r ^ (M.α / 2) else
            r ^ M.α * (Real.log r) ^ (-2 : ℝ)))) ∧
      (shiftedWeightedTriangleX M r z ≤ ENNReal.ofReal (K *
        (if 8 < M.d then 1 else if M.d = 8 then Real.log r else
          if M.d = 7 then r ^ (M.α / 2) else
            r ^ M.α * (Real.log r) ^ (-2 : ℝ)))) := by
  apply lemma_I_5_12_of_asymptotic M hreg
  simpa only [SourceModelData.cutMassReal] using
    tendsto_cutMassReal_ratio_of_HD23 M hreg hsub htop

#print axioms lemma_I_5_12

end PercLib.CriticalLRP.Orchestration.I512

namespace PercLib.CriticalLRP.Orchestration.I512

/-- For `1 < r` and `α < 2`, the paper's unscaled Case-2 radius is strictly
smaller than `r`, hence cannot satisfy its separate `2*r ≤ R` hypothesis. -/
theorem rpow_div_two_lt_self_of_alpha_lt_two {r α : ℝ}
    (hr : 1 < r) (hα : α < 2) : r ^ (α / 2) < r := by
  have hlt : α / 2 < (1 : ℝ) := by linarith
  have h := (Real.rpow_lt_rpow_left_iff hr).2 hlt
  simpa using h

/-- Exact incompatibility of the printed unscaled radius with its near/far
side condition throughout `α < 2`. -/
theorem not_two_mul_le_rpow_div_two_of_alpha_lt_two {r α : ℝ}
    (hr : 1 < r) (hα : α < 2) : ¬ 2 * r ≤ r ^ (α / 2) := by
  have h := rpow_div_two_lt_self_of_alpha_lt_two hr hα
  linarith

#print axioms rpow_div_two_lt_self_of_alpha_lt_two
#print axioms not_two_mul_le_rpow_div_two_of_alpha_lt_two

end PercLib.CriticalLRP.Orchestration.I512
