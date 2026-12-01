/-
New work in Ultramath `smx58k2i8`, member `m4`, direction `d5` (F).
Read-only production base: commit `371f2ac671d4397ff3dc6f47be97d824a3a6fe57`.
Source: Hutchcroft, arXiv:2508.18807v1, Proposition I.4.2 and Lemma I.4.3.
-/

module

public import PercLib.CriticalLRP.Analysis.Cutoff.PowerLawCase2.Main
public import PercLib.CriticalLRP.Analysis.Cutoff.CutoffDefect.LogIntegrable
public import PercLib.CriticalLRP.Analysis.Cutoff.OffCorner.RadiusMeasurability.Statistics
public import PercLib.CriticalLRP.Analysis.SecondMomentCase1

/-!
# Logarithmic first-moment errors in the canonical Case-2 regime

The pointwise Case-2 open-triangle bound is converted to the radial interface consumed by
the cutoff-defect estimate.  The remaining composite-error and Hardy-transform steps use
only the genuine cutoff ODE and the standardization error.  No normalized asymptotic is
used as evidence of logarithmic integrability.
-/

set_option autoImplicit false
set_option linter.hashCommand false

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Topology

namespace PercLib.CriticalLRP.PowerLawI42

open Orchestration BallAverage PivotFlux CutoffDefect

/-- Closure of log-error functions under `1 - (1 - E₀)(1 - E₁)`, with only an eventual
bound on the first factor. -/
theorem isLogErrorFunction_one_sub_mul_of_eventually {E0 E1 : ℝ → ℝ}
    (h0 : Analysis.IsLogErrorFunction E0) (h1 : Analysis.IsLogErrorFunction E1)
    {B r₀ : ℝ} (hB : ∀ r : ℝ, r₀ ≤ r → |E0 r| ≤ B) :
    Analysis.IsLogErrorFunction (fun r : ℝ => 1 - (1 - E0 r) * (1 - E1 r)) := by
  have h0m : Measurable E0 := h0.1.1
  have h1m : Measurable E1 := h1.1.1
  have hsum : Analysis.IsLogErrorFunction (fun r : ℝ => E0 r + E1 r) :=
    Analysis.isLogErrorFunction_add h0 h1
  have hprod : Analysis.IsLogErrorFunction (fun r : ℝ => E0 r * E1 r) :=
    CornerSafe.isLogErrorFunction_mul_right_bounded h1 h0m hB
  have hneg : Analysis.IsLogErrorFunction (fun r : ℝ => -(E0 r * E1 r)) :=
    Analysis.isLogErrorFunction_neg hprod
  have hall : Analysis.IsLogErrorFunction (fun r : ℝ => E0 r + E1 r + -(E0 r * E1 r)) :=
    Analysis.isLogErrorFunction_add hsum hneg
  refine Analysis.isLogErrorFunction_congr hall ?_
    (measurable_const.sub ((measurable_const.sub h0m).mul (measurable_const.sub h1m)))
  filter_upwards with r
  ring

namespace Orchestration.SourceModelData

open PercLib.CriticalLRP CriticalLRPConv

/-- The actual Case-2 two-point hypothesis gives a logarithmically integrable cutoff
covariance defect.  The finite first cutoff moment remains an explicit input. -/
theorem isLogErrorFunction_cutE1_of_case2HD (M : SourceModelData)
    (hcase : M.Case2HD) (h1 : ∀ᶠ r : ℝ in atTop, M.cutMoment 1 r ≠ ⊤) :
    Analysis.IsLogErrorFunction (PivotFlux.cutE1 M) := by
  obtain ⟨C, hC, hHD⟩ := M.exists_one_le_twoPoint_bound_of_case2HD hcase
  let A : ℝ := Orchestration.HD.srcCase2Const M.d C M.S
  let a : ℝ := (M.d : ℝ) - 6
  have ha : 0 < a := by
    have hd : (6 : ℝ) < (M.d : ℝ) := by exact_mod_cast hcase.1
    dsimp [a]
    linarith
  have hd2 : 2 < M.d := by
    have hd6 : 6 < M.d := hcase.1
    omega
  have hC' : 1 ≤ C * srcLowerUnit M.S ^ (-((M.d : ℝ) - 2)) := by
    have hpow := M.one_le_srcLowerUnit_rpow hd2
    nlinarith
  have hA : 0 ≤ A := by
    have h1' : 0 ≤ Orchestration.HD.case2Const M.d
        (C * srcLowerUnit M.S ^ (-((M.d : ℝ) - 2))) :=
      Orchestration.HD.case2Const_nonneg hcase.1 hC'
    have h2' : 0 ≤ srcUpperConst M.S ^ a := Real.rpow_nonneg (srcUpperConst_pos M.S).le _
    exact mul_nonneg h1' h2'
  have hfin : ∀ y : M.V,
      TriTail.openTriangle M.kernel M.kernel_nonneg M.betaCrit 0 y ≠ ⊤ := by
    intro y
    exact Orchestration.HD.openTriangle_ne_top M.kernel_shift hcase.1 hC'
      (M.HD_to_supNorm hcase.1 hC hHD) y
  have hpoint := M.openTriangle_toReal_le_powMajorant_case2 hcase.1 hC hHD
  have hFdist : Analysis.PowRadialBound (fun y : M.V => M.S.dist 0 y)
      (fun y : M.V => TriTail.openTriangle M.kernel M.kernel_nonneg M.betaCrit 0 y) A a := by
    intro y hy
    have hy0 : y ≠ 0 :=
      PercLib.CriticalLRP.Orchestration.SourceModelData.ne_zero_of_sdist_pos M hy
    change TriTail.openTriangle M.kernel M.kernel_nonneg M.betaCrit 0 y ≤
      ENNReal.ofReal (Analysis.powMajorant A a (M.S.dist 0 y))
    rw [← ENNReal.ofReal_toReal (hfin y)]
    exact ENNReal.ofReal_le_ofReal (hpoint y hy0)
  have hF : Analysis.PowRadialBound (fun x : M.V => M.S.ρ (toVec x))
      (openTriangleNabla M) A a := by
    intro y hy
    rw [openTriangleNabla_eq_openTriangle]
    have hy' : 0 < M.S.dist 0 y := by
      rwa [PercLib.CriticalLRP.Orchestration.SourceModelData.dist_zero_eq]
    simpa only [PercLib.CriticalLRP.Orchestration.SourceModelData.dist_zero_eq] using hFdist y hy'
  have hTri := M.openTriangleSelf_lt_top_of_case2HD hcase
  have hT : nablaSup M (openTriangleNabla M) 0 ≠ ⊤ :=
    ne_top_of_le_ne_top hTri.ne (nablaSup_le_openTriangleSelf M)
  exact CutoffDefect.isLogErrorFunction_cutE1_of_powRadialBound M hT h1 hA ha hF
    (CutoffDefect.measurable_cutE1 M)

end Orchestration.SourceModelData

/-- **Proposition I.4.2, Case-2 logarithmic error, on the canonical power-law model.**

The normalized error is exactly `H_r = (β_c/α) r^(-α) E_{β_c,r}|K| - 1`.
The same subcritical finite-mean and critical-mean divergence inputs as the accepted
first-moment asymptotic remain explicit; neither is inferred from zero percolation or
from the real-valued shadow of an infinite moment. -/
theorem sourceModelWitness_first_moment_error_isLogErrorFunction_of_case2HD_sharpness
    (d : ℕ) (hd : 1 ≤ d) (α : ℝ) (hα : 0 < α) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hsub : (Witness.sourceModelWitness d hd α hα).SubcriticalFiniteMean)
    (htop : (Witness.sourceModelWitness d hd α hα).uncutMean
      (Witness.sourceModelWitness d hd α hα).betaCrit = ⊤)
    (hcase : (Witness.sourceModelWitness d hd α hα).Case2HD) :
    let M := Witness.sourceModelWitness d hd α hα
    Analysis.IsLogErrorFunction (fun r : ℝ =>
      (M.betaCrit : ℝ) / M.α * r ^ (-M.α) * M.cutMassReal r - 1) := by
  let M := Witness.sourceModelWitness d hd α hα
  change Analysis.IsLogErrorFunction (fun r : ℝ =>
    (M.betaCrit : ℝ) / M.α * r ^ (-M.α) * M.cutMassReal r - 1)
  have hβ : 0 < (M.betaCrit : ℝ) := betaCrit_pos_of_uncutMean_eq_top M htop
  have hP : Tendsto (fun r : ℝ => M.cutMassReal r /
      (M.α / (M.betaCrit : ℝ) * r ^ M.α)) atTop (𝓝 1) := by
    have h := sourceModelWitness_first_moment_asymptotic_of_case2HD_sharpness
      d hd α hα hr₀ hsub htop hcase
    change Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal /
      (M.α / (M.betaCrit : ℝ) * r ^ M.α)) atTop (𝓝 1) at h
    exact h
  have h1glob : ∀ r : ℝ, M.cutMoment 1 r ≠ ⊤ := by
    intro r
    apply M.cutMoment_one_ne_top_of_asymptotic
      (c := M.α / (M.betaCrit : ℝ)) ?_ r
    simpa only [SourceModelData.cutMassReal] using hP
  have hmass : Measurable M.cutMassReal := by
    have h := M.measurable_cutMoment_toReal 1 h1glob
    have hfun : M.cutMassReal = fun r : ℝ => (M.cutMoment 1 r).toReal := by
      funext r
      rw [show M.cutMassReal r = (M.cutMassAt r 0).toReal from rfl,
        SourceModelData.cutMassAt_zero_eq_cutMoment]
    rw [hfun]
    exact h
  have h1 : ∀ t : ℝ, 0 < t → M.cutMoment 1 t ≠ ⊤ := by
    intro t ht
    exact M.cutMoment_ne_top_of_subcritical_first hβ hsub (p := 1) (by norm_num) ht
  have h1event : ∀ᶠ r : ℝ in atTop, M.cutMoment 1 r ≠ ⊤ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact h1 r hr
  have hE0 : Analysis.IsLogErrorFunction (PivotFlux.cutE0 M) :=
    ⟨CaseOne.logIntegrable_cutE0 M, PivotFlux.tendsto_cutE0 M⟩
  have hE1 : Analysis.IsLogErrorFunction (PivotFlux.cutE1 M) :=
    Orchestration.SourceModelData.isLogErrorFunction_cutE1_of_case2HD M hcase h1event
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.1 hE0.2) 1 zero_lt_one
  have hE0b : ∀ r : ℝ, N₀ ≤ r → |PivotFlux.cutE0 M r| ≤ 1 := by
    intro r hr
    have h := hN₀ r hr
    rw [Real.dist_eq, sub_zero] at h
    exact h.le
  have herr : Analysis.IsLogErrorFunction (I420Case3.cutError M) := by
    have h := isLogErrorFunction_one_sub_mul_of_eventually hE0 hE1 hE0b
    refine Analysis.isLogErrorFunction_congr h ?_ (E1Sign.measurable_cutError M)
    filter_upwards with r
    simp [I420Case3.cutError]
  have h0 : Tendsto (I420Case3.cutError M) atTop (𝓝 0) := herr.2
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 h0) 1 zero_lt_one
  let r₁ := max (r₀ + 1) (N + 1)
  have hr₁ : r₀ < r₁ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hr₁0 : 0 < r₁ := hr₀.trans hr₁
  have hC : ∀ t : ℝ, r₁ ≤ t → |I420Case3.cutError M t| ≤ 1 := by
    intro t ht
    have htN : N ≤ t := by
      have hle : N + 1 ≤ r₁ := le_max_right _ _
      linarith
    have h := hN t htN
    rw [Real.dist_eq, sub_zero] at h
    exact h.le
  have h1' : ∀ t : ℝ, r₁ ≤ t → M.cutMoment 1 t ≠ ⊤ := by
    intro t ht
    exact h1 t (hr₁0.trans_le ht)
  have hinf : Tendsto M.cutMassReal atTop atTop := by
    apply I42C.tendsto_cutMassAt_toReal_atTop M
      (I42C.tendsto_cutMassAt_atTop_nhds_top M htop)
    filter_upwards [eventually_ge_atTop r₁] with t ht
    rw [M.cutMassAt_zero_eq_cutMoment]
    exact h1' t ht
  have hpos : ∀ t : ℝ, r₁ ≤ t → 0 < M.cutMassReal t := by
    intro t ht
    have hfin : M.cutMassAt t 0 ≠ ⊤ := by
      rw [M.cutMassAt_zero_eq_cutMoment]
      exact h1' t ht
    have hone : (1 : ℝ) ≤ M.cutMassReal t := by
      have h := ENNReal.toReal_mono hfin (E1Sign.one_le_cutMassAt M t)
      simpa [SourceModelData.cutMassReal] using h
    linarith
  have hac : ∀ R : ℝ, r₁ ≤ R → AbsolutelyContinuousOnInterval M.cutMassReal r₁ R :=
    sourceModelWitness_cutMassReal_ac_tail d hd α hα hr₁0 h1'
  have hae : ∀ᵐ t ∂(volume.restrict (Set.Ici r₁)),
      HasDerivAt M.cutMassReal
        ((M.betaCrit : ℝ) * (1 - I420Case3.cutError M t) * t ^ (-M.α - 1) *
          (M.cutMassReal t) ^ 2) t :=
    sourceModelWitness_ae_cutMassReal_ode d hd α hα hr₁0 h1'
  have hHmeas : Measurable (fun r : ℝ =>
      (M.betaCrit : ℝ) / M.α * r ^ (-M.α) * M.cutMassReal r - 1) := by
    fun_prop
  have hlog : Analysis.LogarithmicallyIntegrable (fun r : ℝ =>
      (M.betaCrit : ℝ) / M.α * r ^ (-M.α) * M.cutMassReal r - 1) :=
    CornerSafe.first_moment_error_logIntegrable_ae hβ M.hα hr₁0 hac hpos hinf hae
      (E1Sign.measurable_cutError M) hC h0 herr.1 hHmeas
  have hlim : Tendsto (fun r : ℝ =>
      (M.betaCrit : ℝ) / M.α * r ^ (-M.α) * M.cutMassReal r - 1) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun r : ℝ => M.cutMassReal r /
        (M.α / (M.betaCrit : ℝ) * r ^ M.α) - 1) atTop (𝓝 0) := by
      simpa using hP.sub_const 1
    refine hdiv.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hβne : (M.betaCrit : ℝ) ≠ 0 := ne_of_gt hβ
    have hαne : M.α ≠ 0 := ne_of_gt M.hα
    have hpow : r ^ (-M.α) = (r ^ M.α)⁻¹ := Real.rpow_neg hr.le M.α
    have hden : M.α / (M.betaCrit : ℝ) * r ^ M.α ≠ 0 :=
      mul_ne_zero (div_ne_zero hαne hβne) (Real.rpow_pos_of_pos hr M.α).ne'
    rw [hpow]
    field_simp
  exact ⟨hlog, hlim⟩

/-- The same Case-2 conclusion in the existing second-moment interface's `p2H` spelling. -/
theorem sourceModelWitness_p2H_isLogErrorFunction_of_case2HD_sharpness
    (d : ℕ) (hd : 1 ≤ d) (α : ℝ) (hα : 0 < α) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hsub : (Witness.sourceModelWitness d hd α hα).SubcriticalFiniteMean)
    (htop : (Witness.sourceModelWitness d hd α hα).uncutMean
      (Witness.sourceModelWitness d hd α hα).betaCrit = ⊤)
    (hcase : (Witness.sourceModelWitness d hd α hα).Case2HD) :
    let M := Witness.sourceModelWitness d hd α hα
    Analysis.IsLogErrorFunction M.p2H := by
  let M := Witness.sourceModelWitness d hd α hα
  change Analysis.IsLogErrorFunction M.p2H
  have hmain := sourceModelWitness_first_moment_error_isLogErrorFunction_of_case2HD_sharpness
    d hd α hα hr₀ hsub htop hcase
  change Analysis.IsLogErrorFunction (fun r : ℝ =>
    (M.betaCrit : ℝ) / M.α * r ^ (-M.α) * M.cutMassReal r - 1) at hmain
  have hβ : 0 < (M.betaCrit : ℝ) := betaCrit_pos_of_uncutMean_eq_top M htop
  have hP : Tendsto (fun r : ℝ => M.cutMassReal r /
      (M.α / (M.betaCrit : ℝ) * r ^ M.α)) atTop (𝓝 1) := by
    have h := sourceModelWitness_first_moment_asymptotic_of_case2HD_sharpness
      d hd α hα hr₀ hsub htop hcase
    change Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal /
      (M.α / (M.betaCrit : ℝ) * r ^ M.α)) atTop (𝓝 1) at h
    exact h
  have h1glob : ∀ r : ℝ, M.cutMoment 1 r ≠ ⊤ := by
    intro r
    apply M.cutMoment_one_ne_top_of_asymptotic
      (c := M.α / (M.betaCrit : ℝ)) ?_ r
    simpa only [SourceModelData.cutMassReal] using hP
  have hmeas : Measurable M.p2H := by
    have hm := M.measurable_cutMoment_toReal 1 h1glob
    unfold SourceModelData.p2H
    fun_prop
  refine Analysis.isLogErrorFunction_congr hmain ?_ hmeas
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hβne : (M.betaCrit : ℝ) ≠ 0 := ne_of_gt hβ
  have hαne : M.α ≠ 0 := ne_of_gt M.hα
  have hpow : r ^ (-M.α) = (r ^ M.α)⁻¹ := Real.rpow_neg hr.le M.α
  have hden : M.α / (M.betaCrit : ℝ) * r ^ M.α ≠ 0 :=
    mul_ne_zero (div_ne_zero hαne hβne) (Real.rpow_pos_of_pos hr M.α).ne'
  simp only [SourceModelData.p2H, ← M.cutMassAt_zero_eq_cutMoment]
  change (M.betaCrit : ℝ) / M.α * r ^ (-M.α) * M.cutMassReal r - 1 =
    M.cutMassReal r / (M.α / (M.betaCrit : ℝ) * r ^ M.α) - 1
  rw [hpow]
  field_simp

#print axioms isLogErrorFunction_one_sub_mul_of_eventually
#print axioms Orchestration.SourceModelData.isLogErrorFunction_cutE1_of_case2HD
#print axioms sourceModelWitness_first_moment_error_isLogErrorFunction_of_case2HD_sharpness
#print axioms sourceModelWitness_p2H_isLogErrorFunction_of_case2HD_sharpness

end PercLib.CriticalLRP.PowerLawI42
