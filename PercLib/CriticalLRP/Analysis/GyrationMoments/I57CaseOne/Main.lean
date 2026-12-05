module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I57CaseOne.Basic
public import PercLib.CriticalLRP.Analysis.Cutoff.I42.Cases12
public import PercLib.CriticalLRP.Analysis.SecondMomentCase1.Source.Main
public import PercLib.CriticalLRP.Analysis.Cutoff.OffCorner.RadiusMeasurability.Statistics

/-!
# Case 1 of Lemma I.5.7: the first volume-window error

For `d > 3α`, the production third-moment tree-graph estimate
`E|K|³ ≤ 3χ⁵` and `|K ∩ B_r| ≤ |K|` give the pointwise estimate

```
  E[|K|² |K ∩ B_r|] ≤ 3χ⁵.
```

After exact cancellation of the positive factors in the printed denominator this
bounds the first I.5.7 error by `3χ³/r^d`.  The Case-1 first-moment asymptotic then
gives an explicit `O(r^(3α-d))` upper bound, hence both convergence to zero and
logarithmic integrability.  The second mixed spatial remainder and the full ODE are
outside this module.
-/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.hashCommand false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Topology

namespace PercLib.CriticalLRP.Orchestration.SourceModelData

open PercLib.CriticalLRP

/-- The defined ratio uses the literal cutoff expectation, not a proxy moment. -/
theorem i57FirstVolumeWindowError_eq_lintegral (M : SourceModelData) (r : ℝ) :
    M.i57FirstVolumeWindowError r =
      r ^ 2 * (∫⁻ ω, clusterVol ω (0 : M.V) ^ 2 * clusterVolIn ω (0 : M.V) (M.ball r)
        ∂(M.cutLaw r)).toReal /
        (r ^ ((M.d : ℝ) + 2) * (M.cutMoment 1 r).toReal ^ 2) := by
  unfold i57FirstVolumeWindowError
  rw [LemmaI410Model.connMass_eq_jointMoment_one]
  rfl

/-- The real third-moment majorant for the first I.5.7 numerator. -/
theorem connMass_toReal_le_three_mul_cutMoment_one_pow_five (M : SourceModelData)
    {r : ℝ} (h1 : M.cutMoment 1 r ≠ ⊤) :
    (E1Sign.connMass M r).toReal ≤ 3 * (M.cutMoment 1 r).toReal ^ 5 := by
  have hthird : M.cutMoment 3 r ≤ 3 * M.cutMoment 1 r ^ 5 :=
    M.cutMoment_three_le_three_mul_pow_five r
  have h3rhs : (3 : ℝ≥0∞) * M.cutMoment 1 r ^ 5 ≠ ⊤ :=
    ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top h1)
  have h3 : M.cutMoment 3 r ≠ ⊤ := ne_top_of_le_ne_top h3rhs hthird
  calc
    (E1Sign.connMass M r).toReal ≤ (M.cutMoment 3 r).toReal :=
      ENNReal.toReal_mono h3 (M.connMass_le_cutMoment_three r)
    _ ≤ (3 * M.cutMoment 1 r ^ 5).toReal := ENNReal.toReal_mono h3rhs hthird
    _ = 3 * (M.cutMoment 1 r).toReal ^ 5 := by
      simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat]

/-- Pointwise cancellation in the literal first I.5.7 ratio.  Only positive-radius
subcritical first-moment finiteness is used; no asymptotic or ball estimate occurs. -/
theorem i57FirstVolumeWindowError_le_three_mul_chi_cube_div (M : SourceModelData)
    (hβ : 0 < M.betaCrit) (hsub : M.SubcriticalFiniteMean) {r : ℝ} (hr : 0 < r) :
    M.i57FirstVolumeWindowError r ≤
      3 * (M.cutMoment 1 r).toReal ^ 3 / r ^ (M.d : ℝ) := by
  have h1 : M.cutMoment 1 r ≠ ⊤ :=
    M.cutMoment_ne_top_of_subcritical_first hβ hsub (p := 1) (by norm_num) hr
  have hχ1 : (1 : ℝ) ≤ (M.cutMoment 1 r).toReal :=
    SourceModelData.one_le_cutMoment_one_toReal M r h1
  have hχpos : 0 < (M.cutMoment 1 r).toReal := zero_lt_one.trans_le hχ1
  have hnum := M.connMass_toReal_le_three_mul_cutMoment_one_pow_five h1
  have hden : 0 < r ^ ((M.d : ℝ) + 2) * (M.cutMoment 1 r).toReal ^ 2 :=
    mul_pos (Real.rpow_pos_of_pos hr _) (sq_pos_of_pos hχpos)
  have hsplit : r ^ ((M.d : ℝ) + 2) = r ^ (M.d : ℝ) * r ^ 2 := by
    rw [Real.rpow_add hr]
    norm_num [Real.rpow_natCast]
  calc
    M.i57FirstVolumeWindowError r =
        r ^ 2 * (E1Sign.connMass M r).toReal /
          (r ^ ((M.d : ℝ) + 2) * (M.cutMoment 1 r).toReal ^ 2) := rfl
    _ ≤ r ^ 2 * (3 * (M.cutMoment 1 r).toReal ^ 5) /
          (r ^ ((M.d : ℝ) + 2) * (M.cutMoment 1 r).toReal ^ 2) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hnum (sq_nonneg r)) hden.le
    _ = 3 * (M.cutMoment 1 r).toReal ^ 3 / r ^ (M.d : ℝ) := by
      rw [hsplit]
      have hrd : r ^ (M.d : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
      have hr2 : r ^ 2 ≠ 0 := pow_ne_zero _ hr.ne'
      have hχ2 : (M.cutMoment 1 r).toReal ^ 2 ≠ 0 := pow_ne_zero _ hχpos.ne'
      field_simp

/-- The Case-1 polynomial bound from any eventual first-moment upper bound. -/
theorem eventually_i57FirstVolumeWindowError_le_rpow (M : SourceModelData)
    (hβ : 0 < M.betaCrit) (hsub : M.SubcriticalFiniteMean) {C : ℝ} (hC : 0 ≤ C)
    (hup : M.FirstMomentUpperAt C) :
    ∀ᶠ r : ℝ in atTop, M.i57FirstVolumeWindowError r ≤
      3 * C ^ 3 * r ^ (3 * M.α - (M.d : ℝ)) := by
  filter_upwards [hup, eventually_gt_atTop (0 : ℝ)] with r hupr hr
  have hbase := M.i57FirstVolumeWindowError_le_three_mul_chi_cube_div hβ hsub hr
  have hcube : (M.cutMoment 1 r).toReal ^ 3 ≤ (C * r ^ M.α) ^ 3 :=
    pow_le_pow_left₀ ENNReal.toReal_nonneg hupr 3
  have hstep : 3 * (M.cutMoment 1 r).toReal ^ 3 / r ^ (M.d : ℝ) ≤
      3 * (C * r ^ M.α) ^ 3 / r ^ (M.d : ℝ) := by
    exact div_le_div_of_nonneg_right (by linarith) (Real.rpow_pos_of_pos hr _).le
  have hrpow3 : (r ^ M.α) ^ 3 = r ^ (3 * M.α) := by
    rw [← Real.rpow_natCast (r ^ M.α) 3, ← Real.rpow_mul hr.le]
    push_cast
    ring_nf
  calc
    M.i57FirstVolumeWindowError r ≤
        3 * (M.cutMoment 1 r).toReal ^ 3 / r ^ (M.d : ℝ) := hbase
    _ ≤ 3 * (C * r ^ M.α) ^ 3 / r ^ (M.d : ℝ) := hstep
    _ = 3 * C ^ 3 * r ^ (3 * M.α - (M.d : ℝ)) := by
      rw [mul_pow, hrpow3]
      rw [show 3 * (C ^ 3 * r ^ (3 * M.α)) / r ^ (M.d : ℝ) =
        3 * C ^ 3 * (r ^ (3 * M.α) / r ^ (M.d : ℝ)) by ring]
      rw [← Real.rpow_sub hr]

/-- The literal first I.5.7 error is globally measurable in the radius. -/
theorem measurable_i57FirstVolumeWindowError (M : SourceModelData) :
    Measurable M.i57FirstVolumeWindowError := by
  have hconn : Measurable (fun r : ℝ => (E1Sign.connMass M r).toReal) :=
    E1Sign.measurable_connMassReal M
  have hχ : Measurable (fun r : ℝ => (M.cutMoment 1 r).toReal) :=
    ENNReal.measurable_toReal.comp (M.cutMoment_monotone 1).measurable
  unfold i57FirstVolumeWindowError
  fun_prop

/-- In Case 1 the literal first I.5.7 error tends to zero. -/
theorem i57FirstVolumeWindowError_tendsto_zero (M : SourceModelData)
    (h3α : 3 * M.α < (M.d : ℝ)) (hβ : 0 < M.betaCrit)
    (hsub : M.SubcriticalFiniteMean) {C : ℝ} (hC : 0 ≤ C)
    (hup : M.FirstMomentUpperAt C) :
    Tendsto M.i57FirstVolumeWindowError atTop (𝓝 0) := by
  have hg : Tendsto (fun r : ℝ => 3 * C ^ 3 * r ^ (3 * M.α - (M.d : ℝ)))
      atTop (𝓝 0) := by
    have h := (TriangleAverage.tendsto_rpow_neg_atTop_zero
      (a := 3 * M.α - (M.d : ℝ)) (by linarith)).const_mul (3 * C ^ 3)
    simpa only [mul_zero] using h
  refine squeeze_zero' ?_ (M.eventually_i57FirstVolumeWindowError_le_rpow hβ hsub hC hup) hg
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  exact div_nonneg (mul_nonneg (sq_nonneg r) ENNReal.toReal_nonneg)
    (mul_nonneg (Real.rpow_pos_of_pos hr _).le (sq_nonneg _))

/-- In Case 1 the literal first I.5.7 error is a logarithmic error function. -/
theorem i57FirstVolumeWindowError_isLogErrorFunction (M : SourceModelData)
    (h3α : 3 * M.α < (M.d : ℝ)) (hβ : 0 < M.betaCrit)
    (hsub : M.SubcriticalFiniteMean) {C : ℝ} (hC : 0 ≤ C)
    (hup : M.FirstMomentUpperAt C) :
    Analysis.IsLogErrorFunction M.i57FirstVolumeWindowError := by
  have hmeas := M.measurable_i57FirstVolumeWindowError
  have hnn : ∀ᶠ r : ℝ in atTop, 0 ≤ M.i57FirstVolumeWindowError r := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact div_nonneg (mul_nonneg (sq_nonneg r) ENNReal.toReal_nonneg)
      (mul_nonneg (Real.rpow_pos_of_pos hr _).le (sq_nonneg _))
  have hb : ∀ᶠ r : ℝ in atTop, M.i57FirstVolumeWindowError r ≤
      3 * C ^ 3 * r ^ (-((M.d : ℝ) - 3 * M.α)) := by
    filter_upwards [M.eventually_i57FirstVolumeWindowError_le_rpow hβ hsub hC hup] with r hr
    simpa only [neg_sub] using hr
  refine ⟨⟨hmeas, Analysis.integrableOn_abs_div_of_eventually_le_rpow_neg hmeas
    (by linarith) hnn hb⟩, ?_⟩
  exact M.i57FirstVolumeWindowError_tendsto_zero h3α hβ hsub hC hup

/-- Full Case-1 capstone for the first error of Lemma I.5.7.  The only named phase
inputs are strict subcritical finite mean and divergence of the uncut critical mean,
exactly as in the completed arbitrary-source Proposition-I.4.2 Case-1 interface. -/
theorem caseOne_i57FirstVolumeWindowError (M : SourceModelData)
    (h3α : 3 * M.α < (M.d : ℝ)) (hsub : M.SubcriticalFiniteMean)
    (htop : M.uncutMean M.betaCrit = ⊤) :
    (∀ᶠ r : ℝ in atTop, M.i57FirstVolumeWindowError r ≤
      3 * (2 * (M.α / (M.betaCrit : ℝ))) ^ 3 * r ^ (3 * M.α - (M.d : ℝ))) ∧
    Tendsto M.i57FirstVolumeWindowError atTop (𝓝 0) ∧
    Analysis.IsLogErrorFunction M.i57FirstVolumeWindowError := by
  obtain ⟨_, hP, _⟩ := PropositionI42Source.caseOne M h3α hsub htop
  have hβR : 0 < (M.betaCrit : ℝ) := PowerLawI42.betaCrit_pos_of_uncutMean_eq_top M htop
  have hβ : 0 < M.betaCrit := by exact_mod_cast hβR
  have hup := CaseOne.firstMomentUpperAt_of_hP M M.hα hP
  have hC : 0 ≤ 2 * (M.α / (M.betaCrit : ℝ)) :=
    mul_nonneg (by norm_num) (div_nonneg M.hα.le hβR.le)
  exact ⟨M.eventually_i57FirstVolumeWindowError_le_rpow hβ hsub hC hup,
    M.i57FirstVolumeWindowError_tendsto_zero h3α hβ hsub hC hup,
    M.i57FirstVolumeWindowError_isLogErrorFunction h3α hβ hsub hC hup⟩

end PercLib.CriticalLRP.Orchestration.SourceModelData
