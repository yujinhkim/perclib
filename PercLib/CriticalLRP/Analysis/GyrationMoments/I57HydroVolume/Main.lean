module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I57CaseOne.Main
public import PercLib.CriticalLRP.Analysis.Cutoff.I42.Cases12

/-!
# The first I.5.7 remainder in the marginal Hydro alternative

This module uses the direct fourth-moment/tightness bound.  It deliberately does
not use Proposition I.4.20 at the fourth moment: that proposition's general
proof consumes the same joint-moment decorrelation estimate.
-/

set_option autoImplicit false
set_option linter.style.longLine false

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Topology BigOperators Asymptotics

namespace PercLib.CriticalLRP.I57HydroVolume

open PercLib.CriticalLRP Orchestration

/-- In the marginal `d = 3α` Hydro alternative, the literal first
volume-window ratio of Lemma I.5.7 tends to zero.

The proof uses only the fourth tree moment, Cauchy--Schwarz, universal
tightness, the normalized first-moment limit, and `sqrt(M_r) / r^α → 0`.
No logarithmic-integrability or power-saving rate is asserted. -/
theorem i57FirstVolumeWindowError_tendsto_zero_of_hydro
    (M : SourceModelData) (hsub : M.SubcriticalFiniteMean)
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal /
      ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1))
    (hd : (M.d : ℝ) = 3 * M.α) (hH : Hydro M) :
    Tendsto M.i57FirstVolumeWindowError atTop (𝓝 0) := by
  let κ : ℝ := M.α / (M.betaCrit : ℝ)
  let K : ℝ := Real.sqrt (15 * Tightness.momentConst 1 1)
  have hβ : 0 < (M.betaCrit : ℝ) := M.betaCrit_pos_of_firstMoment_asymptotic hP
  have hκ : 0 < κ := div_pos M.hα hβ
  have hK : 0 ≤ K := Real.sqrt_nonneg _
  have hPχ : Tendsto (fun r : ℝ => (M.cutMoment 1 r).toReal /
      (κ * r ^ M.α)) atTop (𝓝 1) := by
    dsimp [κ]
    simpa only [← M.cutMassAt_zero_eq_cutMoment] using hP
  have hexp : ((M.d : ℝ) + M.α) / 2 = 2 * M.α := by rw [hd]; ring
  rw [Hydro, hexp] at hH
  have hsqrt0 := Real.continuous_sqrt.continuousAt.tendsto.comp hH
  rw [Real.sqrt_zero] at hsqrt0
  have hsqrt : Tendsto (fun r : ℝ =>
      Real.sqrt ((M.Mr r : ℝ) / r ^ (2 * M.α))) atTop (𝓝 0) :=
    hsqrt0.congr' (Eventually.of_forall fun r => rfl)
  have heq : (fun r : ℝ => Real.sqrt ((M.Mr r : ℝ) / r ^ (2 * M.α))) =ᶠ[atTop]
      fun r => Real.sqrt (M.Mr r : ℝ) / r ^ M.α := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    rw [Real.sqrt_div (by positivity)]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hr.le]
    congr 1
    ring
  have hmr : Tendsto (fun r : ℝ => Real.sqrt (M.Mr r : ℝ) / r ^ M.α)
      atTop (𝓝 0) := hsqrt.congr' heq
  have hmajor : Tendsto (fun r : ℝ => K * κ ^ 2 *
      (((M.cutMoment 1 r).toReal / (κ * r ^ M.α)) ^ 2 *
        (Real.sqrt (M.Mr r : ℝ) / r ^ M.α))) atTop (𝓝 0) := by
    simpa only [mul_zero] using ((hPχ.pow 2).mul hmr).const_mul (K * κ ^ 2)
  apply squeeze_zero' ?_ ?_ hmajor
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact div_nonneg (mul_nonneg (sq_nonneg r) ENNReal.toReal_nonneg)
      (mul_nonneg (Real.rpow_pos_of_pos hr _).le (sq_nonneg _))
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have h1 : M.cutMoment 1 r ≠ ⊤ := M.cutMoment_one_ne_top_of_asymptotic hP r
    have hχ : 0 < (M.cutMoment 1 r).toReal :=
      lt_of_lt_of_le one_pos (M.one_le_cutMoment_one_toReal r h1)
    have hconn := LemmaI410Model.connMass_toReal_le M hβ hsub hr
    change (E1Sign.connMass M r).toReal ≤
      K * (M.cutMoment 1 r).toReal ^ 4 * Real.sqrt (M.Mr r : ℝ) at hconn
    have hrα : 0 < r ^ M.α := Real.rpow_pos_of_pos hr _
    have hrd : 0 < r ^ (M.d : ℝ) := Real.rpow_pos_of_pos hr _
    calc
      M.i57FirstVolumeWindowError r =
          (E1Sign.connMass M r).toReal /
            (r ^ (M.d : ℝ) * (M.cutMoment 1 r).toReal ^ 2) := by
        rw [SourceModelData.i57FirstVolumeWindowError, Real.rpow_add hr]
        norm_num [Real.rpow_natCast]
        field_simp [hχ.ne', hrd.ne', pow_ne_zero 2 hr.ne']
      _ ≤ (K * (M.cutMoment 1 r).toReal ^ 4 * Real.sqrt (M.Mr r : ℝ)) /
            (r ^ (M.d : ℝ) * (M.cutMoment 1 r).toReal ^ 2) :=
        div_le_div_of_nonneg_right hconn (by positivity)
      _ = K * (M.cutMoment 1 r).toReal ^ 2 * Real.sqrt (M.Mr r : ℝ) /
            r ^ (M.d : ℝ) := by
        field_simp [hχ.ne']
      _ = K * κ ^ 2 *
          (((M.cutMoment 1 r).toReal / (κ * r ^ M.α)) ^ 2 *
            (Real.sqrt (M.Mr r : ℝ) / r ^ M.α)) := by
        rw [hd, show 3 * M.α = M.α + M.α + M.α by ring,
          Real.rpow_add hr, Real.rpow_add hr]
        field_simp [hκ.ne', hrα.ne']

/-- The same conclusion with the normalized first-moment limit supplied by the
actual Proposition-I.4.2 Case-2/Hydro proof.  The two named phase inputs remain
explicit; no HD alternative or logarithmic rate is added. -/
theorem i57FirstVolumeWindowError_tendsto_zero_of_sharpness
    (M : SourceModelData) (hsub : M.SubcriticalFiniteMean)
    (htop : M.uncutMean M.betaCrit = ⊤)
    (hd : (M.d : ℝ) = 3 * M.α) (hH : Hydro M) :
    Tendsto M.i57FirstVolumeWindowError atTop (𝓝 0) := by
  obtain ⟨_, _, hP⟩ := PropositionI42Source.caseTwo M hsub htop hd hH
  exact i57FirstVolumeWindowError_tendsto_zero_of_hydro M hsub hP hd hH

end PercLib.CriticalLRP.I57HydroVolume
