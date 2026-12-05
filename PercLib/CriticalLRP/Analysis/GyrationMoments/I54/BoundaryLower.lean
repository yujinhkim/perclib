/-
Integrated from member packet `smx9hs04l/m2` after coordinator source review
and independent strict compilation. Detailed source mappings are retained in
the batch documentation. This is PARTIAL support, not a FULL promotion.
-/
module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I54.BoundaryODE

/-! # Source-normalized I.5.4 lower bound at the hydrodynamic boundary

This module transports the radial gyration limit to the actual uncut critical
source law.  It uses the proof-consistent `r^d` ball normalization and leaves
Theorem I.2.13's separate upper estimate untouched.  The final capstone depends
only on coordinate-basis pairwise-distinct second-window inputs left by Hydro
reduction; it does not assume I.5.7, I.5.2, or any moment asymptotic beyond the
already proved Case-2 first moment.
-/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public section

noncomputable section

open Filter MeasureTheory Topology Set
open scoped ENNReal NNReal BigOperators

namespace PercLib.CriticalLRP.I54Boundary

open PercLib.CriticalLRP Orchestration
open PercLib.CriticalLRP.Orchestration.M2
open PercLib.CriticalLRP.I54

/-- The cutoff first-moment asymptotic and the actual radial gyration limit
imply fixed-radius mass concentration, with the source-norm comparison retained. -/
theorem exists_cutSourceBallMass_ge_half_of_xi (M : SourceModelData)
    (hP : Tendsto (fun r : ℝ => M.cutMassReal r /
      (M.α / (M.betaCrit : ℝ) * r ^ M.α)) atTop (𝓝 1))
    (hxi : Tendsto (fun r => (M2.xi2sq M r).toReal / r ^ (2 : ℝ)) atTop
      (𝓝 (M.α / (2 - M.α) * M2.DirectionalCovariance.sourceBallRadialMoment M.S)))
    (hα2 : M.α < 2) :
    ∃ C R₀ : ℝ, 0 < C ∧ 1 ≤ R₀ ∧ ∀ r : ℝ, R₀ ≤ r →
      (M.cutMoment 1 r).toReal / 2 ≤
        cutSourceBallMass M r (2 * (CriticalLRPConv.srcUpperConst M.S * (C * r))) := by
  classical
  let A : ℝ := M.α / (2 - M.α) *
    M2.DirectionalCovariance.sourceBallRadialMoment M.S
  have hd : 0 < M.d := by have := M.hd; omega
  have hA : 0 < A := by
    dsimp [A]
    exact mul_pos (div_pos M.hα (by linarith))
      (M2.DirectionalCovariance.sourceBallRadialMoment_pos M.S hd)
  let C : ℝ := 2 * A + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hAC : A < C ^ 2 / 2 := by
    dsimp [C]
    nlinarith [sq_nonneg A]
  have hxilt : ∀ᶠ r : ℝ in atTop,
      (M2.xi2sq M r).toReal / r ^ (2 : ℝ) < C ^ 2 / 2 :=
    (tendsto_order.1 hxi).2 _ hAC
  have hxifin : ∀ᶠ r : ℝ in atTop, M2.xi2sq M r ≠ ⊤ := by
    simpa only [Real.rpow_two] using
      M2.DirectionalCovariance.eventually_ne_top_of_tendsto_toReal_div_pos hA
        (by simpa only [A, Real.rpow_two] using hxi)
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1
    ((eventually_ge_atTop (1 : ℝ)).and (hxilt.and hxifin))
  refine ⟨C, max 1 R₀, hC, le_max_left _ _, fun r hr => ?_⟩
  have hr₁ : 1 ≤ r := (le_max_left _ _).trans hr
  have hrR : R₀ ≤ r := (le_max_right _ _).trans hr
  have hrbound := hR₀ r hrR
  have hr : 0 < r := by linarith
  have hχfin : M.cutMoment 1 r ≠ ⊤ := M.cutMoment_one_ne_top_of_asymptotic hP r
  have hχpos : 0 < (M.cutMoment 1 r).toReal :=
    zero_lt_one.trans_le (M.one_le_cutMoment_one_toReal r hχfin)
  have hGfin : gyrationMoment M r ≠ ⊤ := by
    intro hG
    apply hrbound.2.2
    rw [M2.xi2sq, hG]
    exact ENNReal.top_div_of_ne_top hχfin
  have hχs : Summable (fun y : M.V => M.cutTwoPoint r 0 y) := by
    have htop' : ∑' y : M.V, cutTwoPointE M r y ≠ ⊤ := by
      rw [← cutMoment_one_eq_tsum M r]
      exact hχfin
    change Summable (fun y : M.V => cutTwoPoint M r y)
    simpa only [cutTwoPoint] using
      (ENNReal.summable_toReal (f := fun y : M.V => cutTwoPointE M r y) htop')
  have hGs : Summable (fun y : M.V =>
      dot (toVec y) (toVec y) * M.cutTwoPoint r 0 y) := by
    have htop' : ∑' y : M.V,
        ENNReal.ofReal (dot (toVec y) (toVec y)) * cutTwoPointE M r y ≠ ⊤ := by
      rw [← gyrationMoment_eq_tsum M r]
      exact hGfin
    have hs := ENNReal.summable_toReal htop'
    change Summable (fun y : M.V => dot (toVec y) (toVec y) * cutTwoPoint M r y)
    simpa only [cutTwoPoint, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (dot_self_nonneg (toVec _))] using hs
  have hsmall : 2 * (gyrationMoment M r).toReal ≤
      (C * r) ^ 2 * (M.cutMoment 1 r).toReal := by
    have hlt := hrbound.2.1
    rw [Real.rpow_two, M2.xi2sq, ENNReal.toReal_div] at hlt
    have hlt₁ := (div_lt_iff₀ (sq_pos_of_pos hr)).1 hlt
    have hlt₂ := (div_lt_iff₀ hχpos).1 hlt₁
    nlinarith
  have hnear := half_tsum_le_euclideanNear_of_weighted
    (fun y : M.V => M.cutTwoPoint r 0 y) (fun y => dot (toVec y) (toVec y))
    ((M.cutMoment 1 r).toReal) ((gyrationMoment M r).toReal) (C * r)
    (fun y => M.cutTwoPoint_nonneg r 0 y) (fun y => dot_self_nonneg (toVec y))
    hχs hGs (tsum_cutTwoPoint_eq_cutMoment_toReal M r)
    (tsum_radial_cutTwoPoint_eq_gyrationMoment_toReal M r) (mul_pos hC hr) hsmall
  let N : M.V → ℝ := fun y => if dot (toVec y) (toVec y) ≤ (C * r) ^ 2 then
    M.cutTwoPoint r 0 y else 0
  let S : M.V → ℝ := fun y => if y ∈ M.ball
      (2 * (CriticalLRPConv.srcUpperConst M.S * (C * r))) then
    M.cutTwoPoint r 0 y else 0
  have hNs : Summable N := by
    change Summable ({y | dot (toVec y) (toVec y) ≤ (C * r) ^ 2}.indicator
      (fun y => M.cutTwoPoint r 0 y))
    exact hχs.indicator _
  have hSs : Summable S := by
    change Summable ((M.ball (2 * (CriticalLRPConv.srcUpperConst M.S * (C * r)))).indicator
      (fun y => M.cutTwoPoint r 0 y))
    exact hχs.indicator _
  have hNS : ∀ y, N y ≤ S y := by
    intro y
    by_cases hy : dot (toVec y) (toVec y) ≤ (C * r) ^ 2
    · have hyb := I511.euclideanBall_subset_scaled_sourceBall M
        (mul_nonneg hC.le hr.le) y hy
      simp [N, S, hy, hyb]
    · simp only [N, hy, ite_false, S]
      split_ifs with hyb
      · exact M.cutTwoPoint_nonneg r 0 y
      · exact le_rfl
  have hsumle : (∑' y, N y) ≤ ∑' y, S y := hNs.tsum_le_tsum hNS hSs
  have hSfin : (∑' y, S y) = cutSourceBallMass M r
      (2 * (CriticalLRPConv.srcUpperConst M.S * (C * r))) := by
    rw [tsum_eq_sum (s := (M.finite_ball
      (2 * (CriticalLRPConv.srcUpperConst M.S * (C * r)))).toFinset)]
    · simp only [cutSourceBallMass]
      apply Finset.sum_congr rfl
      intro y hy
      have hyb := (M.finite_ball _).mem_toFinset.mp hy
      simp [S, hyb]
    · intro y hy
      have hyb : y ∉ M.ball (2 * (CriticalLRPConv.srcUpperConst M.S * (C * r))) := by
        intro hmem
        exact hy ((M.finite_ball _).mem_toFinset.mpr hmem)
      simp [S, hyb]
  exact hnear.trans (hsumle.trans_eq hSfin)



/-- Eventual cutoff first-moment lower bounds and radial concentration give a
power lower bound at a fixed dilation of every source ball. -/
theorem exists_scaled_sourceBallMass_lower_of_xi (M : SourceModelData)
    (hP : Tendsto (fun r : ℝ => M.cutMassReal r /
      (M.α / (M.betaCrit : ℝ) * r ^ M.α)) atTop (𝓝 1))
    (hxi : Tendsto (fun r => (M2.xi2sq M r).toReal / r ^ (2 : ℝ)) atTop
      (𝓝 (M.α / (2 - M.α) * M2.DirectionalCovariance.sourceBallRadialMoment M.S)))
    (hα2 : M.α < 2) :
    ∃ a D R₀ : ℝ, 0 < a ∧ 0 < D ∧ 1 ≤ R₀ ∧ ∀ r : ℝ, R₀ ≤ r →
      a * r ^ M.α ≤ sourceBallMass M (D * r) := by
  obtain ⟨a, rχ, ha, hrχ, hχ⟩ :=
    I511.exists_cutMoment_one_lower_data_of_tendsto M hP
  obtain ⟨C, r₀, hC, hr₀, hnear⟩ :=
    exists_cutSourceBallMass_ge_half_of_xi M hP hxi hα2
  let D : ℝ := 2 * (CriticalLRPConv.srcUpperConst M.S * C)
  have hU : 0 < CriticalLRPConv.srcUpperConst M.S :=
    CriticalLRPConv.srcUpperConst_pos M.S
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨a / 2, D, max rχ r₀, by positivity, hD, hrχ.trans (le_max_left _ _), fun r hr => ?_⟩
  have hrχr : rχ ≤ r := (le_max_left _ _).trans hr
  have hr₀r : r₀ ≤ r := (le_max_right _ _).trans hr
  have hr1 : 1 ≤ r := hrχ.trans hrχr
  have hr0 : 0 < r := by linarith
  have hfin : M.cutMoment 1 r ≠ ⊤ := M.cutMoment_one_ne_top_of_asymptotic hP r
  have hlowE := hχ r hrχr
  have hlow : a * r ^ M.α ≤ (M.cutMoment 1 r).toReal := by
    have ht := ENNReal.toReal_mono hfin hlowE
    rwa [ENNReal.toReal_ofReal
      (mul_nonneg ha.le (Real.rpow_nonneg hr0.le _))] at ht
  have hnear' := hnear r hr₀r
  calc
    (a / 2) * r ^ M.α ≤ (M.cutMoment 1 r).toReal / 2 := by linarith
    _ ≤ cutSourceBallMass M r
        (2 * (CriticalLRPConv.srcUpperConst M.S * (C * r))) := hnear'
    _ = cutSourceBallMass M r (D * r) := by
      rw [show D * r = 2 * (CriticalLRPConv.srcUpperConst M.S * (C * r)) by
        dsimp [D]
        ring]
    _ ≤ sourceBallMass M (D * r) := cutSourceBallMass_le_sourceBallMass M r (D * r)


/-- The undilated lower bound at the actual uncut critical source law. -/
theorem exists_sourceBallMass_lower_of_xi (M : SourceModelData)
    (hP : Tendsto (fun r : ℝ => M.cutMassReal r /
      (M.α / (M.betaCrit : ℝ) * r ^ M.α)) atTop (𝓝 1))
    (hxi : Tendsto (fun r => (M2.xi2sq M r).toReal / r ^ (2 : ℝ)) atTop
      (𝓝 (M.α / (2 - M.α) * M2.DirectionalCovariance.sourceBallRadialMoment M.S)))
    (hα2 : M.α < 2) :
    ∃ a : ℝ, 0 < a ∧ ∀ r : ℝ, 1 ≤ r → a * r ^ M.α ≤ sourceBallMass M r := by
  classical
  obtain ⟨a, D, R₀, ha, hD, hR₀, hlarge⟩ :=
    exists_scaled_sourceBallMass_lower_of_xi M hP hxi hα2
  let A : ℝ := min (a * (D ^ M.α)⁻¹) (((D * R₀) ^ M.α)⁻¹)
  have hDpow : 0 < D ^ M.α := Real.rpow_pos_of_pos hD _
  have hA : 0 < A := by
    dsimp [A]
    positivity
  refine ⟨A, hA, fun r hr => ?_⟩
  have hr0 : 0 < r := by linarith
  by_cases hrD : D * R₀ ≤ r
  · have hDr : D ≤ r := by
      calc
        D = D * 1 := by ring
        _ ≤ D * R₀ := mul_le_mul_of_nonneg_left hR₀ hD.le
        _ ≤ r := hrD
    let s : ℝ := r / D
    have hs1 : 1 ≤ s := by
      dsimp [s]
      exact (one_le_div hD).2 hDr
    have hsR : R₀ ≤ s := by
      exact (le_div_iff₀ hD).2 (by rwa [mul_comm R₀ D])
    have hbase := hlarge s hsR
    have hDs : D * s = r := by dsimp [s]; field_simp
    have hscale : a * (D ^ M.α)⁻¹ * r ^ M.α = a * s ^ M.α := by
      dsimp [s]
      rw [Real.div_rpow hr0.le hD.le]
      field_simp [hDpow.ne']
    calc
      A * r ^ M.α ≤ (a * (D ^ M.α)⁻¹) * r ^ M.α :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hr0.le _)
      _ = a * s ^ M.α := hscale
      _ ≤ sourceBallMass M (D * s) := hbase
      _ = sourceBallMass M r := by rw [hDs]
  · have hrle : r ≤ D * R₀ := le_of_not_ge hrD
    have hTpos : 0 < D * R₀ := mul_pos hD (by linarith)
    have hrpow : r ^ M.α ≤ (D * R₀) ^ M.α :=
      Real.rpow_le_rpow hr0.le hrle M.hα.le
    have hsmall : A * r ^ M.α ≤ 1 := by
      calc
        A * r ^ M.α ≤ ((D * R₀) ^ M.α)⁻¹ * r ^ M.α :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hr0.le _)
        _ ≤ ((D * R₀) ^ M.α)⁻¹ * (D * R₀) ^ M.α :=
          mul_le_mul_of_nonneg_left hrpow
            (inv_nonneg.mpr (Real.rpow_nonneg hTpos.le _))
        _ = 1 := inv_mul_cancel₀ (Real.rpow_pos_of_pos hTpos _).ne'
    exact hsmall.trans (one_le_sourceBallMass M hr0.le)



/-- The proof-consistent `r^{-d}` normalization of the lower bound. -/
theorem exists_normalizedSourceBallAverage_lower_of_xi (M : SourceModelData)
    (hP : Tendsto (fun r : ℝ => M.cutMassReal r /
      (M.α / (M.betaCrit : ℝ) * r ^ M.α)) atTop (𝓝 1))
    (hxi : Tendsto (fun r => (M2.xi2sq M r).toReal / r ^ (2 : ℝ)) atTop
      (𝓝 (M.α / (2 - M.α) * M2.DirectionalCovariance.sourceBallRadialMoment M.S)))
    (hα2 : M.α < 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ r : ℝ, 1 ≤ r →
      c * r ^ (-(M.d : ℝ) + M.α) ≤ normalizedSourceBallAverage M r := by
  obtain ⟨c, hc, hlow⟩ := exists_sourceBallMass_lower_of_xi M hP hxi hα2
  refine ⟨c, hc, fun r hr => ?_⟩
  have hr0 : 0 < r := by linarith
  change c * r ^ (-(M.d : ℝ) + M.α) ≤ (r ^ (M.d : ℝ))⁻¹ * sourceBallMass M r
  calc
    c * r ^ (-(M.d : ℝ) + M.α) = (r ^ (M.d : ℝ))⁻¹ * (c * r ^ M.α) := by
      rw [← Real.rpow_neg hr0.le (M.d : ℝ), Real.rpow_add hr0]
      ring
    _ ≤ (r ^ (M.d : ℝ))⁻¹ * sourceBallMass M r :=
      mul_le_mul_of_nonneg_left (hlow r hr) (inv_nonneg.mpr (Real.rpow_nonneg hr0.le _))


/-- **Hydrodynamic boundary capstone.**  The only remaining spatial inputs
are the coordinate-basis pairwise-distinct second-window limits.  The conclusion is a genuine
uncut two-point lower bound with the source-proof's `r^{-d}` normalization. -/
theorem exists_boundary_normalizedSourceBallAverage_lower_of_distinct
    (M : SourceModelData) (hsub : M.SubcriticalFiniteMean)
    (htop : M.uncutMean M.betaCrit = ⊤)
    (hd : (M.d : ℝ) = 3 * M.α) (hd6 : 3 * M.α < 6) (hH : Hydro M)
    (hα2 : M.α < 2)
    (hDistinct : ∀ i : Fin M.d, DistinctSecondWindowLimit M (Pi.single i (1 : ℝ))) :
    ∃ c : ℝ, 0 < c ∧ ∀ r : ℝ, 1 ≤ r →
      c * r ^ (-(M.d : ℝ) + M.α) ≤ normalizedSourceBallAverage M r := by
  obtain ⟨_, _, hP⟩ := PropositionI42Source.caseTwo M hsub htop hd hH
  have hxi := boundary_xi2sq_of_basisDistinctWindows M hsub htop hd hH hα2 hDistinct
  exact exists_normalizedSourceBallAverage_lower_of_xi M hP hxi hα2

set_option linter.hashCommand false

#print axioms PercLib.CriticalLRP.I54Boundary.exists_boundary_normalizedSourceBallAverage_lower_of_distinct
#print axioms PercLib.CriticalLRP.I54Boundary.boundary_xi2sq_of_distinctWindows
#print axioms PercLib.CriticalLRP.I54Boundary.boundary_directional_lt_of_secondWindow

end PercLib.CriticalLRP.I54Boundary
