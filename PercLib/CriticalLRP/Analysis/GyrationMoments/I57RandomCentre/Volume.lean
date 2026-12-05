module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I57HydroVolume.Main
public import PercLib.CriticalLRP.Analysis.GyrationMoments.I57HydroMixed.Conditional

/-! # The volume part of a random-centre mixed-window decomposition

This is a partial result. It does not prove the spatially shifted four-point term,
`hSecond`, or Lemma I.5.7. Everything is evaluated at the actual `M.cutLaw`.
-/

/-! # The random-centre volume half of the Hydro mixed-window reduction -/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.hashCommand false

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Topology BigOperators Asymptotics

namespace PercLib.CriticalLRP.I57RandomCentre

open PercLib.CriticalLRP Orchestration

/-- The `connMass` bound with first-moment finiteness supplied directly rather
than through the named sharpness input. This is the proof of the existing
fourth-moment/Cauchy--Schwarz/tightness estimate with that one input changed. -/
theorem connMass_toReal_le_of_ne_top (M : SourceModelData)
    {r : ℝ} (hr : 0 < r) (h1 : M.cutMoment 1 r ≠ ⊤) :
    (E1Sign.connMass M r).toReal ≤
      Real.sqrt (15 * Tightness.momentConst 1 1) * (M.cutMoment 1 r).toReal ^ 4
        * Real.sqrt (M.Mr r : ℝ) := by
  have hC : 0 < Tightness.momentConst 1 1 := by
    rw [Tightness.momentConst]
    positivity
  have h4rhs : 15 * (M.cutMoment 1 r) ^ 7 ≠ ⊤ :=
    ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top h1)
  have h4 : M.cutMoment 4 r ≠ ⊤ :=
    ne_top_of_le_ne_top h4rhs (LemmaI410Model.cutMoment_four_le M r)
  have h4real : (M.cutMoment 4 r).toReal ≤ 15 * (M.cutMoment 1 r).toReal ^ 7 := by
    have h := ENNReal.toReal_mono h4rhs (LemmaI410Model.cutMoment_four_le M r)
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat] using h
  have hI := CaseTwo.interSecond_le_edian M r hr.le
  rw [← CaseTwo.Mr_eq_edianMaxVol] at hI
  have hIrhs : ENNReal.ofReal (Tightness.momentConst 1 1)
      * ENNReal.ofReal (M.Mr r : ℝ) * M.cutMoment 1 r ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) h1
  have hIreal : (Analysis.I420Case2.interSecond M r).toReal ≤
      Tightness.momentConst 1 1 * (M.Mr r : ℝ) * (M.cutMoment 1 r).toReal := by
    have h := ENNReal.toReal_mono hIrhs hI
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal,
      ENNReal.toReal_ofReal] at h
    · exact h
    · positivity
    · rw [Tightness.momentConst]
      positivity
  have hIfin : Analysis.I420Case2.interSecond M r ≠ ⊤ :=
    ne_top_of_le_ne_top hIrhs hI
  have hcsrhs : (M.cutMoment 4 r) ^ (1 / 2 : ℝ)
      * (Analysis.I420Case2.interSecond M r) ^ (1 / 2 : ℝ) ≠ ⊤ :=
    ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) h4)
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hIfin)
  have hcs := ENNReal.toReal_mono hcsrhs (LemmaI410Model.connMass_le_cs M r)
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow] at hcs
  have hmono : (M.cutMoment 4 r).toReal ^ (1 / 2 : ℝ)
      * (Analysis.I420Case2.interSecond M r).toReal ^ (1 / 2 : ℝ) ≤
        (15 * (M.cutMoment 1 r).toReal ^ 7) ^ (1 / 2 : ℝ) *
          (Tightness.momentConst 1 1 * (M.Mr r : ℝ) *
            (M.cutMoment 1 r).toReal) ^ (1 / 2 : ℝ) := by
    apply mul_le_mul
    · exact Real.rpow_le_rpow (by positivity) h4real (by norm_num)
    · exact Real.rpow_le_rpow (by positivity) hIreal (by norm_num)
    · positivity
    · positivity
  have hbound := hcs.trans hmono
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hbound
  refine hbound.trans (le_of_eq ?_)
  rw [← Real.sqrt_mul (by positivity : 0 ≤ 15 * (M.cutMoment 1 r).toReal ^ 7)]
  have hfactor : 15 * (M.cutMoment 1 r).toReal ^ 7 *
      (Tightness.momentConst 1 1 * (M.Mr r : ℝ) * (M.cutMoment 1 r).toReal) =
        (15 * Tightness.momentConst 1 1) * ((M.cutMoment 1 r).toReal ^ 4) ^ 2
          * (M.Mr r : ℝ) := by ring
  rw [hfactor, Real.sqrt_mul (by positivity : 0 ≤
      (15 * Tightness.momentConst 1 1) * ((M.cutMoment 1 r).toReal ^ 4) ^ 2),
    Real.sqrt_mul (by positivity : 0 ≤ 15 * Tightness.momentConst 1 1),
    Real.sqrt_sq (by positivity : 0 ≤ (M.cutMoment 1 r).toReal ^ 4)]

/-- The full cluster volume times the square of its window intersection is
bounded by `connMass`; no spatial weighted factor occurs in this theorem. -/
theorem windowSq_mul_cluster_le_connMass (M : SourceModelData) (r : ℝ) :
    (∫⁻ ω, clusterVolIn ω (0 : M.V) (M.ball r) ^ 2 * clusterVol ω (0 : M.V)
      ∂(M.cutLaw r)) ≤ E1Sign.connMass M r := by
  rw [LemmaI410Model.connMass_eq_jointMoment_one]
  apply lintegral_mono
  intro ω
  have hle : clusterVolIn ω (0 : M.V) (M.ball r) ≤ clusterVol ω (0 : M.V) :=
    Percolation.clusterVolIn_le_clusterVol ω 0 (M.ball r)
  have hprod : clusterVolIn ω (0 : M.V) (M.ball r) * clusterVol ω (0 : M.V) ≤
      clusterVol ω (0 : M.V) * clusterVol ω (0 : M.V) :=
    mul_le_mul_of_nonneg_right hle bot_le
  change clusterVolIn ω (0 : M.V) (M.ball r) ^ 2 * clusterVol ω (0 : M.V) ≤
    clusterVol ω (0 : M.V) ^ (1 + 1) * clusterVolIn ω (0 : M.V) (M.ball r)
  calc
    clusterVolIn ω (0 : M.V) (M.ball r) ^ 2 * clusterVol ω (0 : M.V) =
        (clusterVolIn ω (0 : M.V) (M.ball r) * clusterVol ω (0 : M.V)) *
          clusterVolIn ω (0 : M.V) (M.ball r) := by ring
    _ ≤ (clusterVol ω (0 : M.V) * clusterVol ω (0 : M.V)) *
          clusterVolIn ω (0 : M.V) (M.ball r) :=
      mul_le_mul_of_nonneg_right hprod bot_le
    _ = clusterVol ω (0 : M.V) ^ (1 + 1) *
          clusterVolIn ω (0 : M.V) (M.ball r) := by ring

/-- The exact stronger volume scale needed after random-centre recentering.
This is not the original I.5.7 first volume-window ratio: the denominator here
is `r^(4α) * χ`, without the additional `r² * χ` factor. -/
theorem connMass_div_fourAlpha_chi_tendsto_zero (M : SourceModelData)
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal /
      ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1))
    (hd : (M.d : ℝ) = 3 * M.α) (hH : Hydro M) :
    Tendsto (fun r : ℝ => (E1Sign.connMass M r).toReal /
      (r ^ (4 * M.α) * (M.cutMoment 1 r).toReal)) atTop (𝓝 0) := by
  let κ : ℝ := M.α / (M.betaCrit : ℝ)
  let K : ℝ := Real.sqrt (15 * Tightness.momentConst 1 1)
  have hβ : 0 < (M.betaCrit : ℝ) := M.betaCrit_pos_of_firstMoment_asymptotic hP
  have hκ : 0 < κ := div_pos M.hα hβ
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
  have hmajor : Tendsto (fun r : ℝ => K * κ ^ 3 *
      (((M.cutMoment 1 r).toReal / (κ * r ^ M.α)) ^ 3 *
        (Real.sqrt (M.Mr r : ℝ) / r ^ M.α))) atTop (𝓝 0) := by
    simpa only [mul_zero] using ((hPχ.pow 3).mul hmr).const_mul (K * κ ^ 3)
  apply squeeze_zero' ?_ ?_ hmajor
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact div_nonneg ENNReal.toReal_nonneg
      (mul_nonneg (Real.rpow_pos_of_pos hr _).le ENNReal.toReal_nonneg)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have h1 : M.cutMoment 1 r ≠ ⊤ := M.cutMoment_one_ne_top_of_asymptotic hP r
    have hχ : 0 < (M.cutMoment 1 r).toReal :=
      lt_of_lt_of_le one_pos (M.one_le_cutMoment_one_toReal r h1)
    have hconn := connMass_toReal_le_of_ne_top M hr h1
    change (E1Sign.connMass M r).toReal ≤
      K * (M.cutMoment 1 r).toReal ^ 4 * Real.sqrt (M.Mr r : ℝ) at hconn
    have hrα : 0 < r ^ M.α := Real.rpow_pos_of_pos hr _
    calc
      (E1Sign.connMass M r).toReal /
          (r ^ (4 * M.α) * (M.cutMoment 1 r).toReal) ≤
        (K * (M.cutMoment 1 r).toReal ^ 4 * Real.sqrt (M.Mr r : ℝ)) /
          (r ^ (4 * M.α) * (M.cutMoment 1 r).toReal) :=
        div_le_div_of_nonneg_right hconn (by positivity)
      _ = K * κ ^ 3 *
          (((M.cutMoment 1 r).toReal / (κ * r ^ M.α)) ^ 3 *
            (Real.sqrt (M.Mr r : ℝ) / r ^ M.α)) := by
        rw [show 4 * M.α = M.α + M.α + M.α + M.α by ring,
          Real.rpow_add hr, Real.rpow_add hr, Real.rpow_add hr]
        field_simp [hκ.ne', hχ.ne', hrα.ne']

end PercLib.CriticalLRP.I57RandomCentre

#print axioms PercLib.CriticalLRP.I57RandomCentre.connMass_toReal_le_of_ne_top
#print axioms PercLib.CriticalLRP.I57RandomCentre.windowSq_mul_cluster_le_connMass
#print axioms PercLib.CriticalLRP.I57RandomCentre.connMass_div_fourAlpha_chi_tendsto_zero


namespace PercLib.CriticalLRP.I57RandomCentre

open PercLib.CriticalLRP Orchestration

/-- Finiteness of `connMass` from first-moment finiteness. -/
theorem connMass_ne_top_of_ne_top (M : SourceModelData)
    {r : ℝ} (hr : 0 < r) (h1 : M.cutMoment 1 r ≠ ⊤) :
    E1Sign.connMass M r ≠ ⊤ := by
  have h4rhs : 15 * (M.cutMoment 1 r) ^ 7 ≠ ⊤ :=
    ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top h1)
  have h4 : M.cutMoment 4 r ≠ ⊤ :=
    ne_top_of_le_ne_top h4rhs (LemmaI410Model.cutMoment_four_le M r)
  have hI := CaseTwo.interSecond_le_edian M r hr.le
  rw [← CaseTwo.Mr_eq_edianMaxVol] at hI
  have hIrhs : ENNReal.ofReal (Tightness.momentConst 1 1)
      * ENNReal.ofReal (M.Mr r : ℝ) * M.cutMoment 1 r ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) h1
  have hIfin : Analysis.I420Case2.interSecond M r ≠ ⊤ :=
    ne_top_of_le_ne_top hIrhs hI
  have hcsrhs : (M.cutMoment 4 r) ^ (1 / 2 : ℝ)
      * (Analysis.I420Case2.interSecond M r) ^ (1 / 2 : ℝ) ≠ ⊤ :=
    ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) h4)
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hIfin)
  exact ne_top_of_le_ne_top hcsrhs (LemmaI410Model.connMass_le_cs M r)

/-- The volume integral in the exact random-centre decomposition has the
required stronger normalized limit. -/
theorem windowSq_mul_cluster_div_fourAlpha_chi_tendsto_zero
    (M : SourceModelData)
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal /
      ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1))
    (hd : (M.d : ℝ) = 3 * M.α) (hH : Hydro M) :
    Tendsto (fun r : ℝ =>
      (∫⁻ ω, clusterVolIn ω (0 : M.V) (M.ball r) ^ 2 * clusterVol ω (0 : M.V)
        ∂(M.cutLaw r)).toReal /
      (r ^ (4 * M.α) * (M.cutMoment 1 r).toReal)) atTop (𝓝 0) := by
  have hconn := connMass_div_fourAlpha_chi_tendsto_zero M hP hd hH
  apply squeeze_zero' ?_ ?_ hconn
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact div_nonneg ENNReal.toReal_nonneg
      (mul_nonneg (Real.rpow_pos_of_pos hr _).le ENNReal.toReal_nonneg)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have h1 : M.cutMoment 1 r ≠ ⊤ := M.cutMoment_one_ne_top_of_asymptotic hP r
    have hfin := connMass_ne_top_of_ne_top M hr h1
    have hle := ENNReal.toReal_mono hfin (windowSq_mul_cluster_le_connMass M r)
    exact div_le_div_of_nonneg_right hle
      (mul_nonneg (Real.rpow_pos_of_pos hr _).le ENNReal.toReal_nonneg)

/-- The same volume summand after multiplication by `r²` and insertion of the
literal mixed denominator `r^(4α) * max(F_u,r²χ)`. -/
theorem rpow_two_mul_windowSq_mul_cluster_div_mixedDenom_tendsto_zero
    (M : SourceModelData) (u : Fin M.d → ℝ)
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal /
      ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1))
    (hd : (M.d : ℝ) = 3 * M.α) (hH : Hydro M) :
    Tendsto (fun r : ℝ => r ^ (2 : ℕ) *
      (∫⁻ ω, clusterVolIn ω (0 : M.V) (M.ball r) ^ 2 * clusterVol ω (0 : M.V)
        ∂(M.cutLaw r)).toReal /
      (r ^ (4 * M.α) * max (M2.displacementMoment M 1 r u).toReal
        (r ^ (2 : ℕ) * (M.cutMoment 1 r).toReal))) atTop (𝓝 0) := by
  have hbase := windowSq_mul_cluster_div_fourAlpha_chi_tendsto_zero M hP hd hH
  apply squeeze_zero' ?_ ?_ hbase
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact div_nonneg (mul_nonneg (sq_nonneg r) ENNReal.toReal_nonneg)
      (mul_nonneg (Real.rpow_pos_of_pos hr _).le
        (le_max_right _ _ |>.trans' (mul_nonneg (sq_nonneg r) ENNReal.toReal_nonneg)))
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have h1 : M.cutMoment 1 r ≠ ⊤ := M.cutMoment_one_ne_top_of_asymptotic hP r
    have hχ : 0 < (M.cutMoment 1 r).toReal :=
      lt_of_lt_of_le one_pos (M.one_le_cutMoment_one_toReal r h1)
    have hr2 : 0 < r ^ (2 : ℕ) := sq_pos_of_pos hr
    have hsecond : 0 < r ^ (2 : ℕ) * (M.cutMoment 1 r).toReal := mul_pos hr2 hχ
    have hmax : 0 < max (M2.displacementMoment M 1 r u).toReal
        (r ^ (2 : ℕ) * (M.cutMoment 1 r).toReal) := lt_of_lt_of_le hsecond (le_max_right _ _)
    have hden : 0 < r ^ (4 * M.α) * max (M2.displacementMoment M 1 r u).toReal
        (r ^ (2 : ℕ) * (M.cutMoment 1 r).toReal) :=
      mul_pos (Real.rpow_pos_of_pos hr _) hmax
    calc
      r ^ (2 : ℕ) *
          (∫⁻ ω, clusterVolIn ω (0 : M.V) (M.ball r) ^ 2 * clusterVol ω (0 : M.V)
            ∂(M.cutLaw r)).toReal /
          (r ^ (4 * M.α) * max (M2.displacementMoment M 1 r u).toReal
            (r ^ (2 : ℕ) * (M.cutMoment 1 r).toReal)) ≤
        r ^ (2 : ℕ) *
          (∫⁻ ω, clusterVolIn ω (0 : M.V) (M.ball r) ^ 2 * clusterVol ω (0 : M.V)
            ∂(M.cutLaw r)).toReal /
          (r ^ (4 * M.α) * (r ^ (2 : ℕ) * (M.cutMoment 1 r).toReal)) := by
        apply div_le_div_of_nonneg_left
        · exact mul_nonneg (sq_nonneg r) ENNReal.toReal_nonneg
        · positivity
        · exact mul_le_mul_of_nonneg_left (le_max_right _ _)
            (Real.rpow_pos_of_pos hr _).le
      _ = (∫⁻ ω, clusterVolIn ω (0 : M.V) (M.ball r) ^ 2 * clusterVol ω (0 : M.V)
            ∂(M.cutLaw r)).toReal /
          (r ^ (4 * M.α) * (M.cutMoment 1 r).toReal) := by
        field_simp [hr2.ne', hχ.ne', hden.ne']

end PercLib.CriticalLRP.I57RandomCentre

#print axioms PercLib.CriticalLRP.I57RandomCentre.connMass_ne_top_of_ne_top
#print axioms PercLib.CriticalLRP.I57RandomCentre.windowSq_mul_cluster_div_fourAlpha_chi_tendsto_zero
#print axioms PercLib.CriticalLRP.I57RandomCentre.rpow_two_mul_windowSq_mul_cluster_div_mixedDenom_tendsto_zero


namespace PercLib.CriticalLRP.I57RandomCentre

open PercLib.CriticalLRP Orchestration

/-- Exact configuration-level random-centre decomposition. The globally
summed spatial vertex is not assumed to belong to the finite window, and the
proof does not divide by the window volume. -/
theorem windowSecond_le_shifted_add_volume (M : SourceModelData)
    (r : ℝ) (u : Fin M.d → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hCle : ∀ v : Fin M.d → ℝ, M2.dot v u ^ 2 ≤ C * M.S.ρ v ^ 2)
    (ω : Config M.V) :
    clusterVolIn ω (0 : M.V) (M.ball r) ^ 2 *
        spatialMomentENN (fun x => M2.dot (toVec x) u ^ 2) (0 : M.V) ω ≤
      2 * clusterVolIn ω (0 : M.V) (M.ball r) *
        (∑ y ∈ (M.finite_ball r).toFinset,
          ((cluster ω (0 : M.V) ∩ M.ball r).indicator
            (fun _ => (1 : ℝ≥0∞)) y) *
          spatialMomentENN (fun x => M2.dot (toVec (x - y)) u ^ 2) (0 : M.V) ω) +
      ENNReal.ofReal (2 * C * r ^ 2) *
        clusterVolIn ω (0 : M.V) (M.ball r) ^ 2 * clusterVol ω (0 : M.V) := by
  let B : Finset M.V := (M.finite_ball r).toFinset
  let I : M.V → ℝ≥0∞ := fun y =>
    (cluster ω (0 : M.V) ∩ (B : Set M.V)).indicator (fun _ => (1 : ℝ≥0∞)) y
  let S : ℝ≥0∞ := spatialMomentENN (fun x => M2.dot (toVec x) u ^ 2) (0 : M.V) ω
  let Sy : M.V → ℝ≥0∞ := fun y =>
    spatialMomentENN (fun x => M2.dot (toVec (x - y)) u ^ 2) (0 : M.V) ω
  let N : ℝ≥0∞ := clusterVolIn ω (0 : M.V) (M.ball r)
  let K : ℝ≥0∞ := clusterVol ω (0 : M.V)
  let c : ℝ≥0∞ := ENNReal.ofReal (2 * C * r ^ 2)
  have hB : (B : Set M.V) = M.ball r := (M.finite_ball r).coe_toFinset
  have hvol : N = ∑ y ∈ B, I y := by
    dsimp [N, I]
    rw [clusterVolIn_eq_tsum, ← hB]
    change (∑' y : M.V, I y) = ∑ y ∈ B, I y
    apply tsum_eq_sum (s := B)
    intro y hy
    simp [I, hy]
  have hreal (x y : M.V) (hy : y ∈ B) : M2.dot (toVec x) u ^ 2 ≤
      2 * M2.dot (toVec (x - y)) u ^ 2 + 2 * C * r ^ 2 := by
    have hadd : M2.dot (toVec x) u =
        M2.dot (toVec (x - y)) u + M2.dot (toVec y) u := by
      unfold M2.dot toVec
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      simp only [Pi.sub_apply, Int.cast_sub]
      ring
    have hy' : y ∈ M.ball r := by
      rw [← hB]
      exact hy
    have hyρ : M.S.ρ (toVec y) ≤ r := hy'
    have hy2 : M.S.ρ (toVec y) ^ 2 ≤ r ^ 2 :=
      pow_le_pow_left₀ (CriticalLRPConv.src_nonneg M.S _) hyρ 2
    have hqy : M2.dot (toVec y) u ^ 2 ≤ C * r ^ 2 :=
      (hCle (toVec y)).trans (mul_le_mul_of_nonneg_left hy2 hC)
    rw [hadd]
    nlinarith [sq_nonneg (M2.dot (toVec (x - y)) u - M2.dot (toVec y) u)]
  have hshift (y : M.V) (hy : y ∈ B) : S ≤ 2 * Sy y + c * K := by
    dsimp [S, Sy, c, K]
    rw [spatialMomentENN, spatialMomentENN, clusterVol_eq_tsum]
    calc
      (∑' x : M.V, (cluster ω (0 : M.V)).indicator
          (fun x => ENNReal.ofReal (M2.dot (toVec x) u ^ 2)) x) ≤
        ∑' x : M.V, ((2 : ℝ≥0∞) *
          ((cluster ω (0 : M.V)).indicator
            (fun x => ENNReal.ofReal (M2.dot (toVec (x - y)) u ^ 2)) x) +
          ENNReal.ofReal (2 * C * r ^ 2) *
            (cluster ω (0 : M.V)).indicator (fun _ => (1 : ℝ≥0∞)) x) := by
        apply ENNReal.tsum_le_tsum
        intro x
        by_cases hx : x ∈ cluster ω (0 : M.V)
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Set.indicator_of_mem hx]
          have h := ENNReal.ofReal_le_ofReal (hreal x y hy)
          rw [ENNReal.ofReal_add (by positivity : 0 ≤
              2 * M2.dot (toVec (x - y)) u ^ 2) (by positivity : 0 ≤ 2 * C * r ^ 2),
            ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)] at h
          simpa using h
        · simp only [Set.indicator_of_notMem hx, mul_zero, add_zero, zero_le]
      _ = 2 * (∑' x : M.V, (cluster ω (0 : M.V)).indicator
            (fun x => ENNReal.ofReal (M2.dot (toVec (x - y)) u ^ 2)) x) +
          ENNReal.ofReal (2 * C * r ^ 2) *
            ∑' x : M.V, (cluster ω (0 : M.V)).indicator (fun _ => (1 : ℝ≥0∞)) x := by
        rw [ENNReal.tsum_add, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  have hNS : N * S ≤ 2 * (∑ y ∈ B, I y * Sy y) + c * N * K := by
    calc
      N * S = (∑ y ∈ B, I y) * S := by rw [← hvol]
      _ = ∑ y ∈ B, I y * S := by rw [Finset.sum_mul]
      _ ≤ ∑ y ∈ B, I y * (2 * Sy y + c * K) := by
        apply Finset.sum_le_sum
        intro y hy
        exact mul_le_mul_of_nonneg_left (hshift y hy) bot_le
      _ = 2 * (∑ y ∈ B, I y * Sy y) + c * N * K := by
        calc
          (∑ y ∈ B, I y * (2 * Sy y + c * K)) =
              ∑ y ∈ B, (2 * (I y * Sy y) + (c * K) * I y) := by
            apply Finset.sum_congr rfl
            intro y hy
            ring
          _ = 2 * (∑ y ∈ B, I y * Sy y) + (c * K) * (∑ y ∈ B, I y) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          _ = 2 * (∑ y ∈ B, I y * Sy y) + c * N * K := by rw [← hvol]; ring
  have hfinal : N ^ 2 * S ≤ 2 * N * (∑ y ∈ B, I y * Sy y) + c * N ^ 2 * K := by
    calc
      N ^ 2 * S = N * (N * S) := by ring
      _ ≤ N * (2 * (∑ y ∈ B, I y * Sy y) + c * N * K) :=
        mul_le_mul_of_nonneg_left hNS bot_le
      _ = 2 * N * (∑ y ∈ B, I y * Sy y) + c * N ^ 2 * K := by ring
  simpa only [N, S, Sy, I, K, c, B, hB] using hfinal

end PercLib.CriticalLRP.I57RandomCentre

#print axioms PercLib.CriticalLRP.I57RandomCentre.windowSecond_le_shifted_add_volume
