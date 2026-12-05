module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I52Uniform.Directional

/-! # Conditional all-regime assembly for Proposition I.5.2

The three covariance/radius capstones use the actual normalized cutoff covariance.
The short-range and critical limits are the normalized source-ball matrix; the
long-range limit is obtained by polarization and is positive definite with unit
trace.  The source's printed `α > 2` display `ξ₂² ~ A r^(2α)` is inconsistent with
its own radius statement and is retained only as an erratum: the proved display
is `ξ₂² / r^α → B β_c / α`, hence `ξ₂` is RV(`α/2`).  The zero direction is exactly
zero and is not incorrectly asserted to be regularly varying.
-/

/-! Covariance and radius-of-gyration assembly for Case 1 of Proposition I.5.2. -/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public section

noncomputable section

open Filter Set MeasureTheory Real
open scoped Topology ENNReal NNReal BigOperators Matrix MatrixOrder

namespace PercLib.CriticalLRP.I52Uniform

open PercLib.CriticalLRP Orchestration
open Analysis Analysis.Gyration Analysis.AE

/-- The zero direction is exactly zero at every cutoff. -/
theorem displacementMoment_one_zero (M : SourceModelData) (r : ℝ) :
    M2.displacementMoment M 1 r (0 : Fin M.d → ℝ) = 0 := by
  rw [M2.displacementMoment_eq_tsum]
  simp [M2.dot]

/-- The zero directional source-ball integral is zero. -/
theorem sourceBallMoment_zero {d : ℕ} (S : SourceNormData d) :
    M2.DirectionalCovariance.sourceBallMoment S (0 : Fin d → ℝ) = 0 := by
  simp [M2.DirectionalCovariance.sourceBallMoment, M2.dot]

open I513.CoefficientAssembly I57CaseOneODE

namespace SourceModelData

variable (M : SourceModelData)

/-- The zero direction has every displayed asymptotic equal to zero, with no
positivity or finiteness input.  Regular variation is not asserted here. -/
theorem uniform_zero_direction_asymptotics (M : SourceModelData) :
    Tendsto (fun r => (M2.displacementMoment M 1 r (0 : Fin M.d → ℝ)).toReal /
      r ^ (2 + M.α)) atTop (𝓝 0) ∧
    Tendsto (fun r => (M2.displacementMoment M 1 r (0 : Fin M.d → ℝ)).toReal /
      (r ^ (4 : ℝ) * Real.log r)) atTop (𝓝 0) ∧
    Tendsto (fun r => (M2.displacementMoment M 1 r (0 : Fin M.d → ℝ)).toReal /
      r ^ (2 * M.α)) atTop (𝓝 0) ∧
    Tendsto (fun r => (M2.displacementMoment M 1 r (0 : Fin M.d → ℝ)).toReal /
      (r ^ (2 : ℝ) * (M.cutMoment 1 r).toReal)) atTop (𝓝 0) ∧
    Tendsto (fun r => (M2.displacementMoment M 1 r (0 : Fin M.d → ℝ)).toReal /
      (r ^ (2 : ℝ) * Real.log r * (M.cutMoment 1 r).toReal)) atTop (𝓝 0) ∧
    Tendsto (fun r => (M2.displacementMoment M 1 r (0 : Fin M.d → ℝ)).toReal /
      (r ^ M.α * (M.cutMoment 1 r).toReal)) atTop (𝓝 0) := by
  simp only [displacementMoment_one_zero, ENNReal.toReal_zero, zero_div]
  exact ⟨tendsto_const_nhds, tendsto_const_nhds, tendsto_const_nhds,
    tendsto_const_nhds, tendsto_const_nhds, tendsto_const_nhds⟩

/-- In `α < 2`, HD+ gives the canonical source-ball covariance, the actual
squared-gyration law, and regular variation of the radius itself. -/
theorem uniform_lt_covariance_and_xi (hreg : HDplus M)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    (hLower : ∀ {u : Fin M.d → ℝ}, u ≠ 0 → (M.Case2HD ∨ M.Case3HD) →
      I57Uniform.DirectionalGyrationLower M u)
    (hDistinct : ∀ {u : Fin M.d → ℝ}, u ≠ 0 →
      ((M.d : ℝ) = 3 * M.α ∧ (M.d : ℝ) < 6 ∧ Hydro M) →
        I54Boundary.DistinctSecondWindowLimit M u)
    (hα2 : M.α < 2) :
    Tendsto (M2.normalizedCutoffCovariance M) atTop
        (𝓝 (M2.DirectionalCovariance.normalizedSourceBallMatrix M.S)) ∧
      (M2.DirectionalCovariance.normalizedSourceBallMatrix M.S).PosDef ∧
      (M2.DirectionalCovariance.normalizedSourceBallMatrix M.S).trace = 1 ∧
      Tendsto (fun r => (M2.xi2sq M r).toReal / r ^ (2 : ℝ)) atTop
        (𝓝 (M.α / (2 - M.α) * M2.DirectionalCovariance.sourceBallRadialMoment M.S)) ∧
      Analysis.RegularlyVaryingAtTop (fun r => (M2.xi2sq M r).toReal) 2 ∧
      Analysis.RegularlyVaryingAtTop (fun r => Real.sqrt (M2.xi2sq M r).toReal) 1 := by
  classical
  have hβR : 0 < (M.betaCrit : ℝ) := PowerLawI42.betaCrit_pos_of_uncutMean_eq_top M htop
  have hF : ∀ u : Fin M.d → ℝ, Tendsto
      (fun r => (M2.displacementMoment M 1 r u).toReal / r ^ (2 + M.α)) atTop
      (𝓝 ((M.α ^ 2 / (M.betaCrit : ℝ)) *
        M2.DirectionalCovariance.sourceBallMoment M.S u / (2 - M.α))) := by
    intro u
    by_cases hu : u = 0
    · subst u
      simp only [displacementMoment_one_zero, ENNReal.toReal_zero, sourceBallMoment_zero, mul_zero,
        zero_div]
      exact (tendsto_const_nhds (x := (0 : ℝ)))
    · exact (directional_lt_of_HDplus M hreg hsub htop hu (hLower hu) (hDistinct hu) hα2).2.1
  have hmat := M2.DirectionalCovariance.tendsto_normalizedCutoffCovariance_of_directional_asymptotic_lt
    M (div_pos (sq_pos_of_pos M.hα) hβR) hα2 hF
  have hd : 0 < M.d := by have hd' := M.hd; omega
  have hxi := M2.DirectionalCovariance.tendsto_xi2sq_of_directional_asymptotic_lt
    M hβR M.hα hα2 hF (firstMoment_of_HDplus M hreg hsub htop)
  have hA : 0 < M.α / (2 - M.α) * M2.DirectionalCovariance.sourceBallRadialMoment M.S := by
    exact mul_pos (div_pos M.hα (by linarith))
      (M2.DirectionalCovariance.sourceBallRadialMoment_pos M.S hd)
  have hrvxi := Analysis.regularlyVaryingAtTop_of_tendsto_div_rpow hA hxi
  have hpos : ∀ᶠ r : ℝ in atTop, 0 < (M2.xi2sq M r).toReal := by
    have hne := hxi.eventually (eventually_ne_nhds hA.ne')
    filter_upwards [hne] with r hr
    have hz : (M2.xi2sq M r).toReal ≠ 0 := by
      intro hz
      apply hr
      rw [hz, zero_div]
    exact lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hz)
  have hsqrt := hrvxi.rpow hpos (a := (2 : ℝ)⁻¹)
  norm_num at hsqrt
  refine ⟨hmat, M2.DirectionalCovariance.normalizedSourceBallMatrix_posDef M.S hd,
    M2.DirectionalCovariance.normalizedSourceBallMatrix_trace M.S hd, hxi, hrvxi, ?_⟩
  simpa only [Real.sqrt_eq_rpow] using hsqrt

/-- In `α = 2`, HD gives the same canonical covariance, the logarithmic
squared-gyration law, and regular variation of the radius itself. -/
theorem uniform_two_covariance_and_xi (hreg : HD M)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    (hLower : ∀ {u : Fin M.d → ℝ}, u ≠ 0 → (M.Case2HD ∨ M.Case3HD) →
      I57Uniform.DirectionalGyrationLower M u)
    (hαeq : M.α = 2) :
    Tendsto (M2.normalizedCutoffCovariance M) atTop
        (𝓝 (M2.DirectionalCovariance.normalizedSourceBallMatrix M.S)) ∧
      (M2.DirectionalCovariance.normalizedSourceBallMatrix M.S).PosDef ∧
      (M2.DirectionalCovariance.normalizedSourceBallMatrix M.S).trace = 1 ∧
      Tendsto (fun r => (M2.xi2sq M r).toReal / (r ^ (2 : ℝ) * Real.log r)) atTop
        (𝓝 (M.α * M2.DirectionalCovariance.sourceBallRadialMoment M.S)) ∧
      Analysis.RegularlyVaryingAtTop (fun r => (M2.xi2sq M r).toReal) 2 ∧
      Analysis.RegularlyVaryingAtTop (fun r => Real.sqrt (M2.xi2sq M r).toReal) 1 := by
  classical
  have hβR : 0 < (M.betaCrit : ℝ) := PowerLawI42.betaCrit_pos_of_uncutMean_eq_top M htop
  have hF : ∀ u : Fin M.d → ℝ, Tendsto
      (fun r => (M2.displacementMoment M 1 r u).toReal / (r ^ (4 : ℝ) * Real.log r)) atTop
      (𝓝 ((4 / (M.betaCrit : ℝ)) * M2.DirectionalCovariance.sourceBallMoment M.S u)) := by
    intro u
    by_cases hu : u = 0
    · subst u
      simp only [displacementMoment_one_zero, ENNReal.toReal_zero, sourceBallMoment_zero, mul_zero,
        zero_div]
      exact (tendsto_const_nhds (x := (0 : ℝ)))
    · exact (directional_two_of_HD M hreg hsub htop hu (hLower hu) hαeq).2.1
  have hmat := M2.DirectionalCovariance.tendsto_normalizedCutoffCovariance_of_directional_asymptotic_two
    M (div_pos (by norm_num) hβR) hF
  have hd : 0 < M.d := by have hd' := M.hd; omega
  have hxi := M2.DirectionalCovariance.tendsto_xi2sq_of_directional_asymptotic_two
    M hβR hαeq hF (firstMoment_of_HD M hreg hsub htop)
  have hA : 0 < M.α * M2.DirectionalCovariance.sourceBallRadialMoment M.S :=
    mul_pos M.hα (M2.DirectionalCovariance.sourceBallRadialMoment_pos M.S hd)
  have hbase : RegularlyVaryingAtTop
      (fun r : ℝ => (M.α * M2.DirectionalCovariance.sourceBallRadialMoment M.S) *
        r ^ (2 : ℝ) * Real.log r) 2 := by
    have hleft := Gyration.regularlyVarying_const_mul_rpow
      (A := M.α * M2.DirectionalCovariance.sourceBallRadialMoment M.S) (p := (2 : ℝ)) hA.ne'
    simpa using hleft.mul I52CaseOne.Analysis.regularlyVaryingAtTop_log
  have hunit : Tendsto (fun r => (M2.xi2sq M r).toReal /
      ((M.α * M2.DirectionalCovariance.sourceBallRadialMoment M.S) *
        r ^ (2 : ℝ) * Real.log r)) atTop (𝓝 1) := by
    have hdiv := hxi.div_const (M.α * M2.DirectionalCovariance.sourceBallRadialMoment M.S)
    rw [div_self hA.ne'] at hdiv
    apply hdiv.congr'
    filter_upwards with r
    field_simp [hA.ne']
  have hrvxi := RegularlyVaryingAtTop.of_tendsto_div hbase hunit
  have hpos : ∀ᶠ r : ℝ in atTop, 0 < (M2.xi2sq M r).toReal := by
    have hne := hxi.eventually (eventually_ne_nhds hA.ne')
    filter_upwards [hne] with r hr
    have hz : (M2.xi2sq M r).toReal ≠ 0 := by
      intro hz
      apply hr
      rw [hz, zero_div]
    exact lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hz)
  have hsqrt := hrvxi.rpow hpos (a := (2 : ℝ)⁻¹)
  norm_num at hsqrt
  refine ⟨hmat, M2.DirectionalCovariance.normalizedSourceBallMatrix_posDef M.S hd,
    M2.DirectionalCovariance.normalizedSourceBallMatrix_trace M.S hd, hxi, hrvxi, ?_⟩
  simpa only [Real.sqrt_eq_rpow] using hsqrt


/-- In `α > 2`, directional power limits polarize to a genuine positive-definite
unit-trace limiting covariance.  The radial limit and the radius are included. -/
theorem uniform_gt_covariance_and_xi (hreg : HD M)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    (hLower : ∀ {u : Fin M.d → ℝ}, u ≠ 0 → (M.Case2HD ∨ M.Case3HD) →
      I57Uniform.DirectionalGyrationLower M u)
    (hα2 : 2 < M.α) :
    ∃ (A : (Fin M.d → ℝ) → ℝ) (S : Matrix (Fin M.d) (Fin M.d) ℝ) (B : ℝ),
      (∀ u : Fin M.d → ℝ, Tendsto
        (fun r => (M2.displacementMoment M 1 r u).toReal / r ^ (2 * M.α)) atTop (𝓝 (A u))) ∧
      (∀ u : Fin M.d → ℝ, Tendsto (fun r =>
        (M2.gyrationMoment M r).toReal⁻¹ * (M2.displacementMoment M 1 r u).toReal)
        atTop (𝓝 (A u / B))) ∧
      (∀ u : Fin M.d → ℝ, u ≠ 0 → 0 < A u) ∧ 0 < B ∧
      Tendsto (M2.normalizedCutoffCovariance M) atTop (𝓝 S) ∧ S.PosDef ∧ S.trace = 1 ∧
      Tendsto (fun r => (M2.xi2sq M r).toReal / r ^ M.α) atTop
        (𝓝 (B * (M.betaCrit : ℝ) / M.α)) ∧
      Analysis.RegularlyVaryingAtTop (fun r => (M2.xi2sq M r).toReal) M.α ∧
      Analysis.RegularlyVaryingAtTop (fun r => Real.sqrt (M2.xi2sq M r).toReal) (M.α / 2) := by
  classical
  have hβR : 0 < (M.betaCrit : ℝ) := PowerLawI42.betaCrit_pos_of_uncutMean_eq_top M htop
  let A : (Fin M.d → ℝ) → ℝ := fun u =>
    if hu : u = 0 then 0 else Classical.choose
      (directional_gt_of_HD M hreg hsub htop hu (hLower hu) hα2)
  have hApos : ∀ u : Fin M.d → ℝ, u ≠ 0 → 0 < A u := by
    intro u hu
    dsimp only [A]
    rw [dite_eq_right hu]
    exact (Classical.choose_spec
      (directional_gt_of_HD M hreg hsub htop hu (hLower hu) hα2)).1
  have hAlim : ∀ u : Fin M.d → ℝ, Tendsto
      (fun r => (M2.displacementMoment M 1 r u).toReal / r ^ (2 * M.α)) atTop (𝓝 (A u)) := by
    intro u
    by_cases hu : u = 0
    · subst u
      simp only [A, dite_eq_left rfl, displacementMoment_one_zero, ENNReal.toReal_zero, zero_div]
      exact (tendsto_const_nhds (x := (0 : ℝ)))
    · dsimp only [A]
      rw [dite_eq_right hu]
      exact (Classical.choose_spec
        (directional_gt_of_HD M hreg hsub htop hu (hLower hu) hα2)).2.2.1
  have hcoordne (i : Fin M.d) : (Pi.single i (1 : ℝ) : Fin M.d → ℝ) ≠ 0 := by
    intro hzero
    have hi := congrFun hzero i
    simp at hi
  have hfin : ∀ᶠ r : ℝ in atTop, ∀ i : Fin M.d,
      M2.displacementMoment M 1 r (Pi.single i 1) ≠ ⊤ := by
    apply Filter.eventually_all.mpr
    intro i
    exact M2.DirectionalCovariance.eventually_ne_top_of_tendsto_toReal_div_pos
      (hApos _ (hcoordne i)) (hAlim _)
  have hsum := tendsto_finsetSum Finset.univ (fun i _ => hAlim (Pi.single i 1))
  let B : ℝ := ∑ i : Fin M.d, A (Pi.single i 1)
  have hG : Tendsto (fun r => (M2.gyrationMoment M r).toReal / r ^ (2 * M.α)) atTop
      (𝓝 B) := by
    apply hsum.congr'
    filter_upwards [hfin] with r hr
    rw [← Finset.sum_div, ← M2.DirectionalCovariance.gyrationMoment_toReal_eq_sum_coordinate_displacementMoment M r hr]
  let i0 : Fin M.d := ⟨0, M.hd⟩
  have hB : 0 < B := by
    dsimp [B]
    exact Finset.sum_pos (fun i _ => hApos _ (hcoordne i)) ⟨i0, Finset.mem_univ i0⟩
  have hfinG : ∀ᶠ r : ℝ in atTop, M2.gyrationMoment M r ≠ ⊤ :=
    M2.DirectionalCovariance.eventually_ne_top_of_tendsto_toReal_div_pos hB hG
  have hposG : ∀ᶠ r : ℝ in atTop, (M2.gyrationMoment M r).toReal ≠ 0 :=
    M2.DirectionalCovariance.eventually_toReal_ne_zero_of_tendsto_div_pos hB hG
  have hQ : ∀ u : Fin M.d → ℝ, Tendsto (fun r =>
      (M2.gyrationMoment M r).toReal⁻¹ * (M2.displacementMoment M 1 r u).toReal)
      atTop (𝓝 (A u / B)) := by
    intro u
    exact M2.DirectionalCovariance.tendsto_inv_mul_of_div_rpow (hAlim u) hG hB.ne'
  have hquad : ∀ u : Fin M.d → ℝ, Tendsto (fun r =>
      u ⬝ᵥ (M2.normalizedCutoffCovariance M r) *ᵥ u) atTop (𝓝 (A u / B)) := by
    intro u
    exact M2.DirectionalCovariance.tendsto_dotProduct_normalizedCutoffCovariance_of_moment
      (Q := fun u => A u / B) M u hfinG (hQ u)
  let S : Matrix (Fin M.d) (Fin M.d) ℝ :=
    M2.DirectionalCovariance.polarizedMatrix (fun u => A u / B)
  have hmat : Tendsto (M2.normalizedCutoffCovariance M) atTop (𝓝 S) := by
    exact M2.DirectionalCovariance.tendsto_polarizedMatrix_of_tendsto_quadratic
      (M2.normalizedCutoffCovariance M) (fun u => A u / B)
      (fun r => M2.DirectionalCovariance.normalizedCutoffCovariance_isSymm M r) hquad
  have hdef : S.PosDef := by
    exact M2.posDef_of_tendsto_normalizedCutoffCovariance M hmat hfinG hQ
      (fun u hu => div_pos (hApos u hu) hB)
  have htrace : S.trace = 1 :=
    M2.trace_eq_one_of_tendsto_normalizedCutoffCovariance M hmat hfinG hposG
  have hnormrad := Gyration.tendsto_xi2sq_of_gt hβR M.hα hG
    (firstMoment_of_HD M hreg hsub htop)
  have hxi : Tendsto (fun r => (M2.xi2sq M r).toReal / r ^ M.α) atTop
      (𝓝 (B * (M.betaCrit : ℝ) / M.α)) := by
    have hfun : (fun r => (M2.xi2sq M r).toReal / r ^ M.α) =
        (fun r => (M2.gyrationMoment M r).toReal /
          (r ^ M.α * (M.cutMoment 1 r).toReal)) := by
      funext r
      simp only [M2.xi2sq, ENNReal.toReal_div]
      ring
    rw [hfun]
    exact hnormrad
  have hAxi : 0 < B * (M.betaCrit : ℝ) / M.α :=
    div_pos (mul_pos hB hβR) M.hα
  have hrvxi := Analysis.regularlyVaryingAtTop_of_tendsto_div_rpow hAxi hxi
  have hpos : ∀ᶠ r : ℝ in atTop, 0 < (M2.xi2sq M r).toReal := by
    have hne := hxi.eventually (eventually_ne_nhds hAxi.ne')
    filter_upwards [hne] with r hr
    have hz : (M2.xi2sq M r).toReal ≠ 0 := by
      intro hz
      apply hr
      rw [hz, zero_div]
    exact lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hz)
  have hsqrt := hrvxi.rpow hpos (a := (1 / 2 : ℝ))
  have hind : M.α * (1 / 2 : ℝ) = M.α / 2 := by ring
  rw [hind] at hsqrt
  exact ⟨A, S, B, hAlim, hQ, hApos, hB, hmat, hdef, htrace, hxi, hrvxi,
    by simpa only [Real.sqrt_eq_rpow] using hsqrt⟩


/-- HD+ wrapper for the critical case; the fourth alternative is impossible by dimension. -/
theorem uniform_two_covariance_and_xi_of_HDplus (hreg : HDplus M)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    (hLower : ∀ {u : Fin M.d → ℝ}, u ≠ 0 → (M.Case2HD ∨ M.Case3HD) →
      I57Uniform.DirectionalGyrationLower M u)
    (hαeq : M.α = 2) :
    Tendsto (M2.normalizedCutoffCovariance M) atTop
        (𝓝 (M2.DirectionalCovariance.normalizedSourceBallMatrix M.S)) ∧
      (M2.DirectionalCovariance.normalizedSourceBallMatrix M.S).PosDef ∧
      (M2.DirectionalCovariance.normalizedSourceBallMatrix M.S).trace = 1 ∧
      Tendsto (fun r => (M2.xi2sq M r).toReal / (r ^ (2 : ℝ) * Real.log r)) atTop
        (𝓝 (M.α * M2.DirectionalCovariance.sourceBallRadialMoment M.S)) ∧
      Analysis.RegularlyVaryingAtTop (fun r => (M2.xi2sq M r).toReal) 2 ∧
      Analysis.RegularlyVaryingAtTop (fun r => Real.sqrt (M2.xi2sq M r).toReal) 1 :=
  uniform_two_covariance_and_xi M
    (hd_of_HDplus_of_two_le M hreg (by linarith [hαeq])) hsub htop hLower hαeq

/-- HD+ wrapper for the long-range case; again the fourth alternative is impossible. -/
theorem uniform_gt_covariance_and_xi_of_HDplus (hreg : HDplus M)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    (hLower : ∀ {u : Fin M.d → ℝ}, u ≠ 0 → (M.Case2HD ∨ M.Case3HD) →
      I57Uniform.DirectionalGyrationLower M u)
    (hα2 : 2 < M.α) :
    ∃ (A : (Fin M.d → ℝ) → ℝ) (S : Matrix (Fin M.d) (Fin M.d) ℝ) (B : ℝ),
      (∀ u : Fin M.d → ℝ, Tendsto
        (fun r => (M2.displacementMoment M 1 r u).toReal / r ^ (2 * M.α)) atTop (𝓝 (A u))) ∧
      (∀ u : Fin M.d → ℝ, Tendsto (fun r =>
        (M2.gyrationMoment M r).toReal⁻¹ * (M2.displacementMoment M 1 r u).toReal)
        atTop (𝓝 (A u / B))) ∧
      (∀ u : Fin M.d → ℝ, u ≠ 0 → 0 < A u) ∧ 0 < B ∧
      Tendsto (M2.normalizedCutoffCovariance M) atTop (𝓝 S) ∧ S.PosDef ∧ S.trace = 1 ∧
      Tendsto (fun r => (M2.xi2sq M r).toReal / r ^ M.α) atTop
        (𝓝 (B * (M.betaCrit : ℝ) / M.α)) ∧
      Analysis.RegularlyVaryingAtTop (fun r => (M2.xi2sq M r).toReal) M.α ∧
      Analysis.RegularlyVaryingAtTop (fun r => Real.sqrt (M2.xi2sq M r).toReal) (M.α / 2) :=
  uniform_gt_covariance_and_xi M
    (hd_of_HDplus_of_two_le M hreg hα2.le) hsub htop hLower hα2

end SourceModelData
end PercLib.CriticalLRP.I52Uniform
