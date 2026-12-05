module

public import PercLib.CriticalLRP.Analysis.Cutoff.PowerLawI42
public import PercLib.CriticalLRP.Analysis.Cutoff.OffCorner.AeDerivativeHandoff
public import PercLib.CriticalLRP.Analysis.Cutoff.OffCorner.RightExcludedMass.Corner
public import PercLib.CriticalLRP.Analysis.Cutoff.OffCorner.RightExcludedMass.Bridge
public import PercLib.CriticalLRP.Analysis.Cutoff.OffCorner.LeftExcludedMass.Scalar
public import PercLib.CriticalLRP.Analysis.Cutoff.OffCorner.SubcriticalAllMoments
public import PercLib.CriticalLRP.Analysis.Cutoff.OffCorner.TwoPoint.Capstone
public import PercLib.CriticalLRP.Analysis.Cutoff.OffCorner.PivotalWeight.Interchange
public import PercLib.CriticalLRP.Analysis.SecondMomentMeasurability.Main
public import PercLib.CriticalLRP.Analysis.SecondMomentPrimitiveConsistency
public import PercLib.CriticalLRP.Analysis.SecondMomentTail
public import PercLib.CriticalLRP.VolumeMoments.FirstMoment.CorollaryI48

/-!
# Corollary I.4.8 at the arbitrary normalized source model

Finite-edge Russo integration and monotone convergence supply a compactly
absolutely continuous primitive and an almost-everywhere cutoff ODE. The
resulting EReal lower liminf retains the named sharpness and uncut critical-mean
divergence inputs without asserting differentiability at attained radii.
-/

set_option autoImplicit false
set_option linter.hashCommand false

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Topology

namespace PercLib.CriticalLRP.I48Completion

open Orchestration

/-- Eventual lower bounds at every real constant below `a` give the literal
extended-real `liminf` lower bound.  Working in `EReal` is essential: the printed
liminf remains valid when its value is `+∞`, whereas the totalized real `liminf`
uses a junk value in the unbounded case. -/
theorem coe_le_liminf_atTop_of_forall_lt_eventually {u : ℝ → EReal} {a : ℝ}
    (h : ∀ c : ℝ, c < a → ∀ᶠ r : ℝ in atTop, (c : EReal) ≤ u r) :
    (a : EReal) ≤ liminf u atTop := by
  apply le_of_forall_lt_imp_le_of_dense
  intro z hz
  obtain ⟨y, hzy, hya⟩ := EReal.exists_between_coe_real hz
  have hya' : y < a := EReal.coe_lt_coe_iff.1 hya
  have hle : (y : EReal) ≤ liminf u atTop :=
    le_liminf_of_le (by isBoundedDefault) (h y hya')
  exact hzy.le.trans hle

/-- The literal extended-real `Filter.liminf` form of the analytic I.4.8 comparison. -/
theorem first_moment_liminf_rpow_lower_bound_critical
    {F F' J b E1 : ℝ → ℝ} {α βc r₀ : ℝ}
    (hα : 0 < α) (hβc : 0 < βc) (hr₀ : 0 < r₀)
    (hderiv : ∀ t, r₀ ≤ t → HasDerivAt F (F' t) t)
    (hpos : ∀ t, r₀ ≤ t → 0 < F t)
    (hinf : Tendsto F atTop atTop)
    (hODE : ∀ t, r₀ ≤ t →
      F' t = VolumeMoments.oneSubEbar1 (E1 t) (J t) (b t) t α * βc *
        t ^ (-α - 1) * (F t) ^ 2)
    (hJ : ∀ t, r₀ ≤ t → 0 < J t)
    (hb : ∀ t, r₀ ≤ t → 0 < b t)
    (hE0 : Tendsto (fun t => VolumeMoments.oneSubE0 (J t) (b t) t α)
      atTop (𝓝 1))
    (hE1 : ∀ t, r₀ ≤ t → 0 ≤ E1 t) :
    ((α / βc : ℝ) : EReal) ≤
      liminf (fun r : ℝ => ((r ^ (-α) * F r : ℝ) : EReal)) atTop := by
  apply coe_le_liminf_atTop_of_forall_lt_eventually
  intro c hc
  filter_upwards [
    VolumeMoments.FirstMoment.first_moment_liminf_rpow_lower_bound_critical
      hα hβc hr₀ hderiv hpos hinf hODE hJ hb hE0 hE1 c hc] with r hr
  exact EReal.coe_le_coe hr

/-- A tail version of `CornerSafe.abs_one_sub_mul_le`, specialized to
`E₁ ∈ [0,1]` and `|E₀| ≤ 1/8`. -/
theorem abs_defect_le_five_div_four_of_tail {E0 E1 : ℝ → ℝ} {r₀ : ℝ}
    (h0b : ∀ t, r₀ ≤ t → |E0 t| ≤ 1 / 8)
    (h1nn : ∀ t, r₀ ≤ t → 0 ≤ E1 t)
    (h1le : ∀ t, r₀ ≤ t → E1 t ≤ 1) :
    ∀ t, r₀ ≤ t → |1 - (1 - E0 t) * (1 - E1 t)| ≤ 5 / 4 := by
  intro t ht
  let e0 : ℝ → ℝ := fun r => if r₀ ≤ r then E0 r else 0
  let e1 : ℝ → ℝ := fun r => if r₀ ≤ r then E1 r else 0
  have he0 : ∀ r, |e0 r| ≤ 1 / 8 := by
    intro r
    by_cases hr : r₀ ≤ r
    · simpa [e0, hr] using h0b r hr
    · simp [e0, hr]
  have he1nn : ∀ r, 0 ≤ e1 r := by
    intro r
    by_cases hr : r₀ ≤ r
    · simpa [e1, hr] using h1nn r hr
    · simp [e1, hr]
  have he1le : ∀ r, e1 r ≤ 1 := by
    intro r
    by_cases hr : r₀ ≤ r
    · simpa [e1, hr] using h1le r hr
    · simp [e1, hr]
  have h := CornerSafe.abs_one_sub_mul_le (E0 := e0) (E1 := e1) (B := 1)
    he0 he1nn he1le t
  simp only [e0, e1, ht, ite_true] at h
  convert h using 1
  norm_num

/-- Convert eventual lower comparisons with `c * r^α` to the literal EReal
liminf of `r^(-α) * f r`. -/
theorem coe_le_liminf_rpow_of_forall_lt_eventually {f : ℝ → ℝ} {a α : ℝ}
    (h : ∀ c < a, ∀ᶠ r : ℝ in atTop, c * r ^ α ≤ f r) :
    (a : EReal) ≤ liminf (fun r : ℝ => ((r ^ (-α) * f r : ℝ) : EReal)) atTop := by
  apply coe_le_liminf_atTop_of_forall_lt_eventually
  intro c hc
  filter_upwards [h c hc, eventually_ge_atTop (1 : ℝ)] with r hr hr1
  have hrpos : 0 < r := lt_of_lt_of_le zero_lt_one hr1
  have hnonneg : 0 ≤ r ^ (-α) := Real.rpow_nonneg hrpos.le _
  have hmul := mul_le_mul_of_nonneg_right hr hnonneg
  have hpow : r ^ α * r ^ (-α) = 1 := by
    rw [← Real.rpow_add hrpos]
    simp
  rw [show c * r ^ α * r ^ (-α) = c by rw [mul_assoc, hpow, mul_one]] at hmul
  exact EReal.coe_le_coe (by simpa [mul_comm] using hmul)

/-- **Corollary I.4.8, corner-safe analytic form.**  The cutoff mass need only
be absolutely continuous on compact intervals and satisfy the ODE almost
everywhere.  Nonnegativity of `E₁` and `E₀ → 0` give the sharp liminf constant;
neither `E₁ → 0` nor a triangle hypothesis is used. -/
theorem first_moment_liminf_lower_bound_ae {f E0 E1 : ℝ → ℝ} {A α r₀ : ℝ}
    (hA : 0 < A) (hα : 0 < α) (hr₀ : 0 < r₀)
    (hac : ∀ R, r₀ ≤ R → AbsolutelyContinuousOnInterval f r₀ R)
    (hpos : ∀ t, r₀ ≤ t → 0 < f t)
    (hinf : Tendsto f atTop atTop)
    (hae : ∀ᵐ t ∂(volume.restrict (Ici r₀)),
      HasDerivAt f (A * (1 - (1 - (1 - E0 t) * (1 - E1 t))) *
        t ^ (-α - 1) * (f t) ^ 2) t)
    (hmeas : Measurable (fun t => 1 - (1 - E0 t) * (1 - E1 t)))
    (h0b : ∀ t, r₀ ≤ t → |E0 t| ≤ 1 / 8)
    (h1nn : ∀ t, r₀ ≤ t → 0 ≤ E1 t)
    (h1le : ∀ t, r₀ ≤ t → E1 t ≤ 1)
    (h0 : Tendsto E0 atTop (𝓝 0)) :
    ((α / A : ℝ) : EReal) ≤
      liminf (fun r : ℝ => ((r ^ (-α) * f r : ℝ) : EReal)) atTop := by
  apply coe_le_liminf_rpow_of_forall_lt_eventually
  intro c hc
  rcases le_or_gt c 0 with hc0 | hc0
  · filter_upwards [eventually_ge_atTop (max r₀ 1)] with r hr
    have hr0 : r₀ ≤ r := le_trans (le_max_left _ _) hr
    have hr1 : 1 ≤ r := le_trans (le_max_right _ _) hr
    have hrpos : 0 < r := lt_of_lt_of_le zero_lt_one hr1
    have hpow : 0 ≤ r ^ α := Real.rpow_nonneg hrpos.le _
    have hf : 0 < f r := hpos r hr0
    nlinarith
  · set ε : ℝ := (α / (A * c) - 1) / 2 with hεdef
    have hAc : 0 < A * c := mul_pos hA hc0
    have hlt : 1 < α / (A * c) := by
      have hcA : c * A < α := (lt_div_iff₀ hA).1 hc
      rw [lt_div_iff₀ hAc]
      linarith
    have hεpos : 0 < ε := by
      rw [hεdef]
      linarith
    have hεc : (1 + ε) * c ≤ α / A := by
      have h1 : (1 + ε) * c = (c + α / A) / 2 := by
        rw [hεdef]
        field_simp
        ring
      rw [h1]
      linarith
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 h0) (min ε 1)
      (lt_min hεpos zero_lt_one)
    set R : ℝ := max r₀ N with hRdef
    have hRpos : 0 < R := lt_of_lt_of_le hr₀ (le_max_left _ _)
    have hbelow : ∀ t, R ≤ t →
        -ε ≤ 1 - (1 - E0 t) * (1 - E1 t) := by
      intro t ht
      have ht0 : r₀ ≤ t := le_trans (le_max_left _ _) ht
      have htN : N ≤ t := le_trans (le_max_right _ _) ht
      have hsmall := hN t htN
      rw [Real.dist_eq, sub_zero] at hsmall
      have he0lt : |E0 t| < 1 := lt_of_lt_of_le hsmall (min_le_right _ _)
      have he0ε : -ε ≤ E0 t := by
        have hltε : |E0 t| < ε := lt_of_lt_of_le hsmall (min_le_left _ _)
        have hleft := (abs_lt.1 hltε).1
        linarith
      have hfactor : 0 < 1 - E0 t := by
        have : E0 t < 1 := (le_abs_self (E0 t)).trans_lt he0lt
        linarith
      have hstep : (1 - E0 t) * (1 - E1 t) ≤ 1 - E0 t := by
        have hmul := mul_le_mul_of_nonneg_left
          (show 1 - E1 t ≤ 1 by linarith [h1nn t ht0]) hfactor.le
        simpa using hmul
      linarith
    let q : ℝ → ℝ := fun t =>
      ((1 - (1 - E0 t) * (1 - E1 t)) + ε) / (1 + ε)
    have hqnn : ∀ t, R ≤ t → 0 ≤ q t := by
      intro t ht
      have hnum : 0 ≤ (1 - (1 - E0 t) * (1 - E1 t)) + ε := by
        linarith [hbelow t ht]
      exact div_nonneg hnum (by positivity)
    have hqmeas : Measurable q := by
      exact (hmeas.add_const ε).div_const (1 + ε)
    have hqbound : ∀ t, R ≤ t → |q t| ≤ (5 / 4 + |ε|) / (1 + ε) := by
      intro t ht
      have ht0 : r₀ ≤ t := le_trans (le_max_left _ _) ht
      have hh := abs_defect_le_five_div_four_of_tail h0b h1nn h1le t ht0
      have hnum : |(1 - (1 - E0 t) * (1 - E1 t)) + ε| ≤ 5 / 4 + |ε| := by
        calc
          |(1 - (1 - E0 t) * (1 - E1 t)) + ε|
              ≤ |1 - (1 - E0 t) * (1 - E1 t)| + |ε| := abs_add_le _ _
          _ ≤ 5 / 4 + |ε| := add_le_add hh le_rfl
      dsimp [q]
      rw [abs_div, abs_of_pos (by positivity : 0 < 1 + ε)]
      exact div_le_div_of_nonneg_right hnum (by positivity)
    have hacR : ∀ R', R ≤ R' → AbsolutelyContinuousOnInterval f R R' := by
      intro R' hRR'
      refine (hac R' (le_trans (le_max_left _ _) hRR')).mono ?_
      rw [uIcc_of_le hRR', uIcc_of_le (le_trans (le_max_left _ _) hRR')]
      exact Icc_subset_Icc (le_max_left _ _) le_rfl
    have hposR : ∀ t, R ≤ t → 0 < f t := by
      intro t ht
      exact hpos t (le_trans (le_max_left _ _) ht)
    have haeq : ∀ᵐ t ∂(volume.restrict (Ici R)),
        HasDerivAt f ((A * (1 + ε)) * (1 - q t) *
          t ^ (-α - 1) * (f t) ^ 2) t := by
      have hae' := (ae_restrict_iff' measurableSet_Ici).1 hae
      apply (ae_restrict_iff' measurableSet_Ici).2
      filter_upwards [hae'] with t ht htR
      have ht0 : r₀ ≤ t := le_trans (le_max_left _ _) htR
      have hbase := ht ht0
      have hcoef : A * (1 + ε) * (1 - q t) =
          A * (1 - (1 - (1 - E0 t) * (1 - E1 t))) := by
        dsimp [q]
        field_simp
        ring
      rw [hcoef]
      exact hbase
    have hlb := CornerSafe.lemma_I_4_5_two_ae (f := f) (h := q)
      (A := A * (1 + ε)) (α := α) (r₀ := R) (C := (5 / 4 + |ε|) / (1 + ε))
      (mul_pos hA (by positivity)) hα hRpos hacR hposR hinf haeq hqmeas hqbound hqnn
    have hcle : c ≤ α / (A * (1 + ε)) := by
      have hA1 : 0 < A * (1 + ε) := by positivity
      rw [le_div_iff₀ hA1]
      calc
        c * (A * (1 + ε)) = ((1 + ε) * c) * A := by ring
        _ ≤ (α / A) * A := mul_le_mul_of_nonneg_right hεc hA.le
        _ = α := by field_simp
    filter_upwards [eventually_ge_atTop R] with r hr
    have hrpos : 0 < r := lt_of_lt_of_le hRpos hr
    have hpow : 0 ≤ r ^ α := Real.rpow_nonneg hrpos.le _
    exact le_trans (mul_le_mul_of_nonneg_right hcle hpow) (hlb r hr)

/-- The model defect is at most one whenever the second cutoff moment is
finite.  This is the algebraic upper half `T ≤ S` in the source decomposition;
no triangle bound is needed. -/
theorem cutE1_le_one_of_secondMoment (M : SourceModelData) (r : ℝ)
    (hr : 0 ≤ r) (h2 : M.cutMoment 2 r ≠ ⊤) : PivotFlux.cutE1 M r ≤ 1 := by
  have hA : M.cutMassAt r 0 ≠ ⊤ :=
    ne_top_of_le_ne_top h2 (E1Sign.cutMassAt_le_cutMoment_two M r)
  have hA1 : (1 : ℝ) ≤ (M.cutMassAt r 0).toReal := by
    have h := ENNReal.toReal_mono hA (E1Sign.one_le_cutMassAt M r)
    simpa using h
  have hzero : (0 : M.V) ∈ M.ball r := by
    change M.S.ρ (toVec (0 : M.V)) ≤ r
    have h0 : toVec (0 : M.V) = 0 := by
      funext i
      simp [toVec]
    rw [h0, M.S.ρ_zero]
    exact hr
  have hbpos : 0 < (M.ball r).ncard :=
    (Set.ncard_pos (M.finite_ball r)).mpr ⟨0, hzero⟩
  have hbR : (0 : ℝ) < ((M.ball r).ncard : ℝ) := by exact_mod_cast hbpos
  have hden : 0 < ((M.ball r).ncard : ℝ) * (M.cutMassAt r 0).toReal ^ 2 := by
    have hApos : (0 : ℝ) < (M.cutMassAt r 0).toReal := by linarith
    positivity
  have hex := PivotFlux.exclMass_toReal_eq M r hr h2
  have hprod : 0 ≤ ((M.ball r).ncard : ℝ) * (M.cutMassAt r 0).toReal ^ 2 *
      (1 - PivotFlux.cutE1 M r) := by
    rw [← hex]
    exact ENNReal.toReal_nonneg
  have hone : 0 ≤ 1 - PivotFlux.cutE1 M r := by
    apply nonneg_of_mul_nonneg_right hprod hden
  linarith

/-- **Arbitrary-source-model reduction of Corollary I.4.8.**  Sharpness and
critical uncut-mean divergence discharge every moment, sign, positivity and
normalization input.  Only compact absolute continuity and the a.e. cutoff ODE
remain hypotheses.  Thus these are exactly the two analytic obligations between
this reduction and FULL status for the general source domain. -/
theorem liminf_cutMassAt_of_sharpness_of_ac_ae (M : SourceModelData)
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hsub : M.SubcriticalFiniteMean)
    (htop : M.uncutMean M.betaCrit = ⊤)
    (hac : ∀ R, r₀ ≤ R → AbsolutelyContinuousOnInterval M.cutMassReal r₀ R)
    (hae : ∀ᵐ t ∂(volume.restrict (Ici r₀)),
      HasDerivAt M.cutMassReal ((M.betaCrit : ℝ) * (1 - I420Case3.cutError M t) *
        t ^ (-M.α - 1) * (M.cutMassReal t) ^ 2) t) :
    ((M.α / (M.betaCrit : ℝ) : ℝ) : EReal) ≤
      liminf (fun r : ℝ => ((r ^ (-M.α) * (M.cutMassAt r 0).toReal : ℝ) : EReal)) atTop := by
  have hβ : 0 < (M.betaCrit : ℝ) := PowerLawI42.betaCrit_pos_of_uncutMean_eq_top M htop
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 (PivotFlux.tendsto_cutE0 M)) (1 / 8)
    (by norm_num : (0 : ℝ) < 1 / 8)
  let R₀ : ℝ := max r₀ (max 1 N)
  have hR₀ : 0 < R₀ := lt_of_lt_of_le hr₀ (le_max_left _ _)
  have h1 : ∀ t : ℝ, R₀ ≤ t → M.cutMoment 1 t ≠ ⊤ := by
    intro t ht
    have ht1 : 1 ≤ t := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) ht)
    exact M.cutMoment_ne_top_of_subcritical_first hβ hsub (p := 1) (by norm_num)
      (lt_of_lt_of_le zero_lt_one ht1)
  have h2 : ∀ t : ℝ, R₀ ≤ t → M.cutMoment 2 t ≠ ⊤ := by
    intro t ht
    have ht1 : 1 ≤ t := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) ht)
    exact M.cutMoment_ne_top_of_subcritical_first hβ hsub (p := 2) (by norm_num)
      (lt_of_lt_of_le zero_lt_one ht1)
  have hacR : ∀ R, R₀ ≤ R → AbsolutelyContinuousOnInterval M.cutMassReal R₀ R := by
    intro R hR
    have hr₀R : r₀ ≤ R := le_trans (le_max_left _ _) hR
    refine (hac R hr₀R).mono ?_
    rw [uIcc_of_le hR, uIcc_of_le hr₀R]
    exact Icc_subset_Icc (le_max_left _ _) le_rfl
  have haeR : ∀ᵐ t ∂(volume.restrict (Ici R₀)),
      HasDerivAt M.cutMassReal ((M.betaCrit : ℝ) * (1 - I420Case3.cutError M t) *
        t ^ (-M.α - 1) * (M.cutMassReal t) ^ 2) t := by
    have hae' := (ae_restrict_iff' measurableSet_Ici).1 hae
    apply (ae_restrict_iff' measurableSet_Ici).2
    filter_upwards [hae'] with t ht htR
    exact ht (le_trans (le_max_left _ _) htR)
  have hpos : ∀ t, R₀ ≤ t → 0 < M.cutMassReal t := by
    intro t ht
    have hfin : M.cutMassAt t 0 ≠ ⊤ := by
      rw [M.cutMassAt_zero_eq_cutMoment]
      exact h1 t ht
    have hone : (1 : ℝ) ≤ M.cutMassReal t := by
      have h := ENNReal.toReal_mono hfin (E1Sign.one_le_cutMassAt M t)
      simpa [SourceModelData.cutMassReal] using h
    linarith
  have hinf : Tendsto M.cutMassReal atTop atTop := by
    apply I42C.tendsto_cutMassAt_toReal_atTop M
      (I42C.tendsto_cutMassAt_atTop_nhds_top M htop)
    filter_upwards [eventually_ge_atTop R₀] with t ht
    rw [M.cutMassAt_zero_eq_cutMoment]
    exact h1 t ht
  have h0b : ∀ t, R₀ ≤ t → |PivotFlux.cutE0 M t| ≤ 1 / 8 := by
    intro t ht
    have htN : N ≤ t := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) ht)
    have hsmall := hN t htN
    rw [Real.dist_eq, sub_zero] at hsmall
    exact hsmall.le
  have h1nn : ∀ t, R₀ ≤ t → 0 ≤ PivotFlux.cutE1 M t := by
    intro t ht
    exact E1Sign.cE1_nonneg M t (h2 t ht)
  have h1le : ∀ t, R₀ ≤ t → PivotFlux.cutE1 M t ≤ 1 := by
    intro t ht
    exact cutE1_le_one_of_secondMoment M t (hR₀.le.trans ht) (h2 t ht)
  have hmain := first_moment_liminf_lower_bound_ae (f := M.cutMassReal)
    (E0 := PivotFlux.cutE0 M) (E1 := PivotFlux.cutE1 M)
    (A := (M.betaCrit : ℝ)) (α := M.α) (r₀ := R₀) hβ M.hα hR₀ hacR hpos hinf haeR
    (E1Sign.measurable_cutError M) h0b h1nn h1le (PivotFlux.tendsto_cutE0 M)
  simpa only [SourceModelData.cutMassReal] using hmain

/-- **Corollary I.4.8 at the canonical exact power-law lattice model.**
Sharpness supplies finite cutoff moments at every finite radius and critical
uncut-mean divergence supplies `χ_r → ∞`.  The conclusion is the literal
extended-real liminf, not an eventual halved-constant comparison. -/
theorem sourceModelWitness_liminf_cutMassAt_of_sharpness
    (d : ℕ) (hd : 1 ≤ d) (α : ℝ) (hα : 0 < α)
    (hsub : (Witness.sourceModelWitness d hd α hα).SubcriticalFiniteMean)
    (htop : (Witness.sourceModelWitness d hd α hα).uncutMean
      (Witness.sourceModelWitness d hd α hα).betaCrit = ⊤) :
    ((α / ((Witness.sourceModelWitness d hd α hα).betaCrit : ℝ) : ℝ) : EReal) ≤
      liminf (fun r : ℝ => ((r ^ (-α) *
        ((Witness.sourceModelWitness d hd α hα).cutMassAt r 0).toReal : ℝ) : EReal)) atTop := by
  let M := Witness.sourceModelWitness d hd α hα
  change ((α / (M.betaCrit : ℝ) : ℝ) : EReal) ≤
    liminf (fun r : ℝ => ((r ^ (-α) * (M.cutMassAt r 0).toReal : ℝ) : EReal)) atTop
  have hβ : 0 < (M.betaCrit : ℝ) := PowerLawI42.betaCrit_pos_of_uncutMean_eq_top M htop
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 (PivotFlux.tendsto_cutE0 M)) (1 / 8)
    (by norm_num : (0 : ℝ) < 1 / 8)
  let r₀ : ℝ := max 1 N
  have hr₀ : 0 < r₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have h1 : ∀ t : ℝ, r₀ ≤ t → M.cutMoment 1 t ≠ ⊤ := by
    intro t ht
    have ht1 : 1 ≤ t := le_trans (le_max_left _ _) ht
    exact M.cutMoment_ne_top_of_subcritical_first hβ hsub (p := 1) (by norm_num)
      (lt_of_lt_of_le zero_lt_one ht1)
  have h2 : ∀ t : ℝ, r₀ ≤ t → M.cutMoment 2 t ≠ ⊤ := by
    intro t ht
    have ht1 : 1 ≤ t := le_trans (le_max_left _ _) ht
    exact M.cutMoment_ne_top_of_subcritical_first hβ hsub (p := 2) (by norm_num)
      (lt_of_lt_of_le zero_lt_one ht1)
  have hac : ∀ R, r₀ ≤ R → AbsolutelyContinuousOnInterval M.cutMassReal r₀ R :=
    PowerLawI42.sourceModelWitness_cutMassReal_ac_tail d hd α hα hr₀ h1
  have hpos : ∀ t, r₀ ≤ t → 0 < M.cutMassReal t := by
    intro t ht
    have hfin : M.cutMassAt t 0 ≠ ⊤ := by
      rw [M.cutMassAt_zero_eq_cutMoment]
      exact h1 t ht
    have hone : (1 : ℝ) ≤ M.cutMassReal t := by
      have h := ENNReal.toReal_mono hfin (E1Sign.one_le_cutMassAt M t)
      simpa [SourceModelData.cutMassReal] using h
    linarith
  have hinf : Tendsto M.cutMassReal atTop atTop := by
    apply I42C.tendsto_cutMassAt_toReal_atTop M
      (I42C.tendsto_cutMassAt_atTop_nhds_top M htop)
    filter_upwards [eventually_ge_atTop r₀] with t ht
    rw [M.cutMassAt_zero_eq_cutMoment]
    exact h1 t ht
  have h0b : ∀ t, r₀ ≤ t → |PivotFlux.cutE0 M t| ≤ 1 / 8 := by
    intro t ht
    have htN : N ≤ t := le_trans (le_max_right _ _) ht
    have hsmall := hN t htN
    rw [Real.dist_eq, sub_zero] at hsmall
    exact hsmall.le
  have h1nn : ∀ t, r₀ ≤ t → 0 ≤ PivotFlux.cutE1 M t := by
    intro t ht
    exact E1Sign.cE1_nonneg M t (h2 t ht)
  have h1le : ∀ t, r₀ ≤ t → PivotFlux.cutE1 M t ≤ 1 := by
    intro t ht
    exact cutE1_le_one_of_secondMoment M t (hr₀.le.trans ht) (h2 t ht)
  have hmain := first_moment_liminf_lower_bound_ae (f := M.cutMassReal)
    (E0 := PivotFlux.cutE0 M) (E1 := PivotFlux.cutE1 M)
    (A := (M.betaCrit : ℝ)) (α := α) (r₀ := r₀) hβ hα hr₀ hac hpos hinf
    (PowerLawI42.sourceModelWitness_ae_cutMassReal_ode d hd α hα hr₀ h1)
    (E1Sign.measurable_cutError M) h0b h1nn h1le (PivotFlux.tendsto_cutE0 M)
  simpa only [SourceModelData.cutMassReal] using hmain

end PercLib.CriticalLRP.I48Completion

#print axioms PercLib.CriticalLRP.I48Completion.coe_le_liminf_atTop_of_forall_lt_eventually
#print axioms PercLib.CriticalLRP.I48Completion.first_moment_liminf_rpow_lower_bound_critical
#print axioms PercLib.CriticalLRP.I48Completion.abs_defect_le_five_div_four_of_tail
#print axioms PercLib.CriticalLRP.I48Completion.coe_le_liminf_rpow_of_forall_lt_eventually
#print axioms PercLib.CriticalLRP.I48Completion.first_moment_liminf_lower_bound_ae
#print axioms PercLib.CriticalLRP.I48Completion.cutE1_le_one_of_secondMoment
#print axioms PercLib.CriticalLRP.I48Completion.sourceModelWitness_liminf_cutMassAt_of_sharpness
#print axioms PercLib.CriticalLRP.I48Completion.liminf_cutMassAt_of_sharpness_of_ac_ae


/-! ## Arbitrary normalized source models with a continuously differentiable profile -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Topology

namespace PercLib.CriticalLRP.I48General

open Orchestration

/-- The actual cutoff first-moment derivative at an off attained radius.  Sharpness
provides every moment used by the mixed-moment Russo theorem.  The only kernel
regularity beyond `SourceModelData` is continuity of its derivative on the tail. -/
theorem hasDerivAt_cutMassReal_rhsScalar_of_offCorner_of_subcritical
    (M : SourceModelData) {R t : ℝ} (hR : 0 < R) (hRt : R < t)
    (hlow : ∀ s : ℝ, R < s →
      (1 / 2) * s ^ (-(M.d : ℝ) - M.α - 1) ≤ |deriv M.K s|)
    (hupp : ∀ s : ℝ, R < s →
      |deriv M.K s| ≤ 2 * s ^ (-(M.d : ℝ) - M.α - 1))
    (hβ : 0 < M.betaCrit) (hsub : M.SubcriticalFiniteMean)
    (hK : ∀ s : ℝ, R < s → ContinuousAt (fun u => deriv M.K u) s)
    (htoff : t ∉ M.attainedRadii) :
    HasDerivAt M.cutMassReal (M.rhsScalar t) t := by
  classical
  obtain ⟨ε, hε, hεr⟩ := M.exists_nhds_notMem_attainedRadii htoff
  let δ : ℝ := min ε ((t - R) / 2)
  let a : ℝ := t - δ
  let b : ℝ := t + δ
  have hδ : 0 < δ := lt_min hε (half_pos (by linarith))
  have hRa : R < a := by
    have hle : δ ≤ (t - R) / 2 := min_le_right _ _
    dsimp [a]
    linarith
  have ha0 : 0 < a := hR.trans hRa
  have hat : a < t := by dsimp [a]; linarith
  have htb : t < b := by dsimp [b]; linarith
  have hoff : ∀ r ∈ Ioo a b, r ∉ M.cornerRadii := by
    intro r hr
    rw [← M.attainedRadii_eq_cornerRadii]
    apply hεr r
    have hδε : δ ≤ ε := min_le_left _ _
    rw [abs_lt]
    dsimp [a, b] at hr
    constructor <;> linarith [hr.1, hr.2]
  have hb0 : 0 < b := ha0.trans (hat.trans htb)
  have h2b : M.cutMoment 2 b ≠ ⊤ :=
    M.cutMoment_ne_top_of_subcritical_first hβ hsub (p := 2) (by norm_num) hb0
  have h3b : M.cutMoment 3 b ≠ ⊤ :=
    M.cutMoment_ne_top_of_subcritical_first hβ hsub (p := 3) (by norm_num) hb0
  have hcontinf : ∀ y : M.V, ∀ r ∈ Ioo a b, ContinuousAt
      (sMomentInfFlux (0 : M.V) ({y} : Finset M.V) (fun _ => (1 : ℝ))
        M.cutProb M.cutEdgeDeriv) r := by
    intro y r hr
    have hrR : R < r := hRa.trans hr.1
    have hr0 : 0 < r := hR.trans hrR
    have hratt : r ∉ M.attainedRadii := by
      rw [M.attainedRadii_eq_cornerRadii]
      exact hoff r hr
    have h2out : M.cutMoment 2 (b + 1) ≠ ⊤ :=
      M.cutMoment_ne_top_of_subcritical_first hβ hsub (p := 2) (by norm_num)
        (by linarith)
    have hB := M.continuousAt_normalizedPivotMass_of_moment_two
      (y := y) (R := b + 1) hr0 (by linarith [hr.2]) hratt h2out
    exact M.continuousAt_sMomentInfFlux_of_continuousAt_deriv hr0 (hK r hrR) hB
  have hd := M.hasDerivAt_cutMassReal_rhsScalar_of_endpoint_of_tail_of_moments
    M.vertexExhaustion M.monotone_vertexExhaustion M.exists_mem_vertexExhaustion
    M.edgeExhaustion M.monotone_edgeExhaustion M.exists_mem_edgeExhaustion
    hR hRa hlow hupp hat htb hoff h2b h3b hcontinf
    (fun r hr => hK r (hRa.trans hr.1))
  exact hd

/-- Almost everywhere on a tail, the actual arbitrary-source cutoff mass satisfies
the standardized equation (I.4.6). -/
theorem ae_cutMassReal_ode_tail_of_subcritical
    (M : SourceModelData) {R r₀ : ℝ} (hR : 0 < R) (hRr₀ : R < r₀)
    (hlow : ∀ s : ℝ, R < s →
      (1 / 2) * s ^ (-(M.d : ℝ) - M.α - 1) ≤ |deriv M.K s|)
    (hupp : ∀ s : ℝ, R < s →
      |deriv M.K s| ≤ 2 * s ^ (-(M.d : ℝ) - M.α - 1))
    (hβ : 0 < M.betaCrit) (hsub : M.SubcriticalFiniteMean)
    (hK : ∀ s : ℝ, R < s → ContinuousAt (fun u => deriv M.K u) s) :
    ∀ᵐ t ∂(volume.restrict (Ici r₀)),
      HasDerivAt M.cutMassReal ((M.betaCrit : ℝ) * (1 - I420Case3.cutError M t) *
        t ^ (-M.α - 1) * (M.cutMassReal t) ^ 2) t := by
  filter_upwards [M.ae_notMem_attainedRadii_Ici r₀,
    ae_restrict_mem measurableSet_Ici] with t htoff ht
  have hd := hasDerivAt_cutMassReal_rhsScalar_of_offCorner_of_subcritical M
    hR (hRr₀.trans_le ht) hlow hupp hβ hsub hK htoff
  have hr₀ : 0 < r₀ := hR.trans hRr₀
  have h2tail : ∀ s : ℝ, r₀ ≤ s → M.cutMoment 2 s ≠ ⊤ := by
    intro s hs
    exact M.cutMoment_ne_top_of_subcritical_first hβ hsub (p := 2) (by norm_num)
      (hr₀.trans_le hs)
  rw [M.rhsScalar_eq_ode_at hr₀ h2tail ht] at hd
  exact hd

/-- Compact absolute continuity of the arbitrary-source cutoff mass.  Attained radii
are handled by the proved continuity of the mass and their local finiteness, not by
asserting two-sided differentiability there. -/
theorem cutMassReal_ac_tail_of_subcritical
    (M : SourceModelData) {R r₀ : ℝ} (hR : 0 < R) (hRr₀ : R < r₀)
    (hlow : ∀ s : ℝ, R < s →
      (1 / 2) * s ^ (-(M.d : ℝ) - M.α - 1) ≤ |deriv M.K s|)
    (hupp : ∀ s : ℝ, R < s →
      |deriv M.K s| ≤ 2 * s ^ (-(M.d : ℝ) - M.α - 1))
    (hβ : 0 < M.betaCrit) (hsub : M.SubcriticalFiniteMean)
    (hK : ∀ s : ℝ, R < s → ContinuousAt (fun u => deriv M.K u) s) :
    ∀ R' : ℝ, r₀ ≤ R' → AbsolutelyContinuousOnInterval M.cutMassReal r₀ R' := by
  intro R' hR'
  have hr₀ : 0 < r₀ := hR.trans hRr₀
  have hRr₀' : R < r₀ := hRr₀
  have hKbound : ∀ r ∈ Icc r₀ R',
      |deriv M.K r| ≤ 2 * r₀ ^ (-(M.d : ℝ) - M.α - 1) := by
    intro r hr
    have hle := hupp r (hRr₀'.trans_le hr.1)
    have hmono := Real.rpow_le_rpow_of_nonpos hr₀ hr.1 M.tail_rpow_exponent_nonpos
    linarith
  have hC₀ : 0 ≤ 2 * r₀ ^ (-(M.d : ℝ) - M.α - 1) := by
    positivity
  have hmoment : ∀ s : ℝ, r₀ ≤ s → M.cutMoment 2 s ≠ ⊤ := by
    intro s hs
    exact M.cutMoment_ne_top_of_subcritical_first hβ hsub (p := 2) (by norm_num)
      (hr₀.trans_le hs)
  have h2R' : M.cutMoment 2 R' ≠ ⊤ := hmoment R' hR'
  have h2out : M.cutMoment 2 (R' + 1) ≠ ⊤ :=
    hmoment (R' + 1) (by linarith)
  have hfin : M.cutMassAt (R' + 1) 0 ≠ ⊤ :=
    ne_top_of_le_ne_top h2out (E1Sign.cutMassAt_le_cutMoment_two M (R' + 1))
  have hcont : ContinuousOn M.cutMassReal (Icc r₀ R') := by
    intro r hr
    have hr0 : 0 < r := hr₀.trans_le hr.1
    exact (M.continuousAt_cutMassReal r hr0 (by linarith [hr.2]) hfin).continuousWithinAt
  have hgood : ∀ u ∈ Ioo r₀ R', u ∉ M.cornerRadii →
      DifferentiableAt ℝ M.cutMassReal u ∧ |deriv M.cutMassReal u| ≤
        (M.betaCrit : ℝ) * (2 * r₀ ^ (-(M.d : ℝ) - M.α - 1)) *
          (((M.ball R').ncard : ℝ) * (M.cutMoment 2 R').toReal ^ 2) := by
    intro u hu huoff
    have huatt : u ∉ M.attainedRadii := by
      rw [M.attainedRadii_eq_cornerRadii]
      exact huoff
    have hd := hasDerivAt_cutMassReal_rhsScalar_of_offCorner_of_subcritical M
      hR (hRr₀'.trans hu.1) hlow hupp hβ hsub hK huatt
    refine ⟨hd.differentiableAt, ?_⟩
    rw [hd.deriv]
    exact M.abs_rhsScalar_le_of_window hr₀.le hKbound hC₀ h2R'
      (Nat.cast_nonneg _) u ⟨hu.1.le, hu.2.le⟩
  exact M.cutMassReal_absolutelyContinuousOn_of_continuousOn_interior hR' hcont
    intervalIntegrable_const continuous_const.continuousOn
    (M.finite_cornerRadii_inter_Ioo r₀ R') hgood

/-- Corollary I.4.8 for an arbitrary normalized source model whose profile derivative
is continuous on the positive ray.  This is a component, not the mere-`K_diff` row:
`SourceModelData` itself does not assert this `C¹` condition. -/
theorem liminf_cutMassAt_of_sharpness_of_deriv_continuous
    (M : SourceModelData) (hsub : M.SubcriticalFiniteMean)
    (htop : M.uncutMean M.betaCrit = ⊤)
    (hK : ∀ s : ℝ, 0 < s → ContinuousAt (fun u => deriv M.K u) s) :
    ((M.α / (M.betaCrit : ℝ) : ℝ) : EReal) ≤
      liminf (fun r : ℝ => ((r ^ (-M.α) * (M.cutMassAt r 0).toReal : ℝ) : EReal)) atTop := by
  have hβ : 0 < (M.betaCrit : ℝ) := PowerLawI42.betaCrit_pos_of_uncutMean_eq_top M htop
  obtain ⟨R, hR, -, hlow, hupp⟩ := M.exists_deriv_bounds
  let r₀ : ℝ := R + 1
  have hr₀ : 0 < r₀ := by dsimp [r₀]; linarith
  have hRr₀ : R < r₀ := by dsimp [r₀]; linarith
  have hK' : ∀ s : ℝ, R < s → ContinuousAt (fun u => deriv M.K u) s :=
    fun s hs => hK s (hR.trans hs)
  have hac := cutMassReal_ac_tail_of_subcritical M hR hRr₀ hlow hupp hβ hsub hK'
  have hae := ae_cutMassReal_ode_tail_of_subcritical M hR hRr₀ hlow hupp hβ hsub hK'
  exact I48Completion.liminf_cutMassAt_of_sharpness_of_ac_ae M hr₀ hsub htop hac hae

end PercLib.CriticalLRP.I48General

#print axioms
  PercLib.CriticalLRP.I48General.hasDerivAt_cutMassReal_rhsScalar_of_offCorner_of_subcritical
#print axioms PercLib.CriticalLRP.I48General.ae_cutMassReal_ode_tail_of_subcritical
#print axioms PercLib.CriticalLRP.I48General.cutMassReal_ac_tail_of_subcritical
#print axioms PercLib.CriticalLRP.I48General.liminf_cutMassAt_of_sharpness_of_deriv_continuous


@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Topology

namespace PercLib.CriticalLRP.I48General

open Orchestration

/-- At an attained radius past the source tail threshold, the arbitrary-model cutoff
mass has distinct strict-left and closed-right derivatives.  In particular, no proof of
Corollary I.4.8 may insert a two-sided attained-radius derivative. -/
theorem oneSided_cutMassReal_of_attained_of_subcritical
    (M : SourceModelData) {R r₀ : ℝ} (hR : 0 < R) (hRr₀ : R < r₀)
    (hlow : ∀ s : ℝ, R < s →
      (1 / 2) * s ^ (-(M.d : ℝ) - M.α - 1) ≤ |deriv M.K s|)
    (hupp : ∀ s : ℝ, R < s →
      |deriv M.K s| ≤ 2 * s ^ (-(M.d : ℝ) - M.α - 1))
    (hβ : 0 < M.betaCrit) (hsub : M.SubcriticalFiniteMean)
    (hK : ∀ s : ℝ, R < s → ContinuousAt (fun u => deriv M.K u) s)
    (hratt : r₀ ∈ M.attainedRadii) :
    HasDerivWithinAt M.cutMassReal (M.rhsScalarLt r₀) (Iic r₀) r₀ ∧
      HasDerivWithinAt M.cutMassReal (M.rhsScalar r₀) (Ici r₀) r₀ ∧
      M.rhsScalarLt r₀ < M.rhsScalar r₀ := by
  classical
  have hr₀ : 0 < r₀ := hR.trans hRr₀
  obtain ⟨ε, hε, hiso⟩ := M.exists_gap_at_attainedRadii r₀
  let δ : ℝ := min (min ε r₀) (r₀ - R)
  let a : ℝ := r₀ - δ
  let r₁ : ℝ := r₀ + δ
  have hδ : 0 < δ := lt_min (lt_min hε hr₀) (by linarith)
  have ha : a < r₀ := by dsimp [a]; linarith
  have hr₁ : r₀ < r₁ := by dsimp [r₁]; linarith
  have ha0 : 0 ≤ a := by
    have hle : δ ≤ r₀ := le_trans (min_le_left _ _) (min_le_right _ _)
    dsimp [a]
    linarith
  have hRa : R ≤ a := by
    have hle : δ ≤ r₀ - R := min_le_right _ _
    dsimp [a]
    linarith
  have hoffLeft : ∀ r ∈ Ioo a r₀, r ∉ M.attainedRadii := by
    intro r hr hr'
    have hbound := hiso r hr' (ne_of_lt hr.2)
    have hδε : δ ≤ ε := le_trans (min_le_left _ _) (min_le_left _ _)
    have hlt : |r - r₀| < ε := by
      rw [abs_of_neg (by linarith [hr.2])]
      have hr' := hr.1
      dsimp [a] at hr'
      linarith
    exact (not_le_of_gt hlt) hbound
  have hoffRight : ∀ r ∈ Ioo r₀ r₁, r ∉ M.attainedRadii := by
    intro r hr hr'
    have hbound := hiso r hr' (ne_of_gt hr.1)
    have hδε : δ ≤ ε := le_trans (min_le_left _ _) (min_le_left _ _)
    have hlt : |r - r₀| < ε := by
      rw [abs_of_pos (by linarith [hr.1])]
      have hr' := hr.2
      dsimp [r₁] at hr'
      linarith
    exact (not_le_of_gt hlt) hbound
  have hdiffLeft : ∀ r ∈ Ioo a r₀, HasDerivAt M.cutMassReal (M.rhsScalar r) r := by
    intro r hr
    exact hasDerivAt_cutMassReal_rhsScalar_of_offCorner_of_subcritical M hR
      (hRa.trans_lt hr.1) hlow hupp hβ hsub hK (hoffLeft r hr)
  have hdiffRight : ∀ r ∈ Ioo r₀ r₁, HasDerivAt M.cutMassReal (M.rhsScalar r) r := by
    intro r hr
    exact hasDerivAt_cutMassReal_rhsScalar_of_offCorner_of_subcritical M hR
      (hRr₀.trans hr.1) hlow hupp hβ hsub hK (hoffRight r hr)
  have hr₁0 : 0 < r₁ := hr₀.trans hr₁
  have h2 : M.cutMoment 2 r₁ ≠ ⊤ :=
    M.cutMoment_ne_top_of_subcritical_first hβ hsub (p := 2) (by norm_num) hr₁0
  have h3 : M.cutMoment 3 r₁ ≠ ⊤ :=
    M.cutMoment_ne_top_of_subcritical_first hβ hsub (p := 3) (by norm_num) hr₁0
  have h2r₀ : M.cutMoment 2 r₀ ≠ ⊤ := M.cutMoment_ne_top_of_le hr₁.le 2 h2
  have hfin : M.cutMassAt r₁ 0 ≠ ⊤ :=
    ne_top_of_le_ne_top h2 (E1Sign.cutMassAt_le_cutMoment_two M r₁)
  have hleft := M.hasDerivWithinAt_cutMassReal_Iic_strict_of_interval_deriv
    ha hr₀ hr₁ h2 h3 (hK r₀ hRr₀) hdiffLeft
  have hright := M.hasDerivWithinAt_cutMassReal_rhsScalar_Ici
    hr₀ hr₁ h2 h3 (hK r₀ hRr₀) hdiffRight hfin
  have hderivneg : deriv M.K r₀ < 0 := by
    have hl := hlow r₀ hRr₀
    have habs : |deriv M.K r₀| = -deriv M.K r₀ :=
      abs_of_nonpos (M.deriv_K_nonpos hr₀)
    rw [habs] at hl
    have hp : 0 < (1 / 2 : ℝ) * r₀ ^ (-(M.d : ℝ) - M.α - 1) := by
      positivity
    linarith
  have hcoeff : 0 < M.coeffRHS r₀ := by
    change 0 < (M.betaCrit : ℝ) * (-(deriv M.K r₀))
    have hβ' : 0 < (M.betaCrit : ℝ) := by exact_mod_cast hβ
    exact mul_pos hβ' (by linarith)
  have hshell : M.exclMassShell r₀ ≠ 0 := M.exclMassShell_ne_zero_of_attained hratt
  have hclosed : E1Sign.exclMass M r₀ ≠ ⊤ := M.exclMass_ne_top_of_le le_rfl h2r₀
  have hshelltop : M.exclMassShell r₀ ≠ ⊤ := by
    rw [M.exclMassShell_eq_exclMass_sub_strict r₀ h2r₀]
    exact ENNReal.sub_ne_top hclosed
  have hpos : 0 < (M.exclMassShell r₀).toReal := ENNReal.toReal_pos hshell hshelltop
  have hgap := M.rhsScalar_sub_coeffRHS_mul_exclScalarStrict r₀ h2r₀
  have hmul : 0 < M.coeffRHS r₀ * (M.exclMassShell r₀).toReal := mul_pos hcoeff hpos
  refine ⟨hleft, hright, ?_⟩
  rw [M.rhsScalarLt_eq_coeffRHS_mul_exclScalarStrict]
  linarith

end PercLib.CriticalLRP.I48General

#print axioms PercLib.CriticalLRP.I48General.oneSided_cutMassReal_of_attained_of_subcritical


@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Topology

namespace PercLib.CriticalLRP.I48General

open Orchestration

/-- Integrated off-corner Russo identity for one vertex, using only differentiability
of the source profile.  Unlike the pointwise route, no continuity of the limiting
flux or of `deriv M.K` is required. -/
theorem intervalIntegral_sMomentInfFlux_singleton_eq_cutTwoPoint_sub_of_kdiff
    (M : SourceModelData) (y : M.V)
    (S : ℕ → Finset (Sym2 M.V)) (hSmono : Monotone S)
    (hS : ∀ e : Sym2 M.V, ∃ n, e ∈ S n)
    {I : Set ℝ} {a b : ℝ} (hsubI : Set.uIcc a b ⊆ I)
    (hoff : ∀ r ∈ I, r ∉ M.cornerRadii)
    (hKd : ∀ r ∈ I, DifferentiableAt ℝ M.K r)
    (hdom : ∀ r ∈ I, Summable fun e : Sym2 M.V =>
      |M.cutEdgeDeriv r e| * (2 * (M.cutLaw r).real
        {ω : Config M.V | e ∈ touchSet ω (0 : M.V)}))
    (hboundint : IntervalIntegrable
      (sMomentWeight (0 : M.V) ({y} : Finset M.V) (fun _ => (1 : ℝ))
        M.cutProb M.cutEdgeDeriv) volume a b)
    (hmeasK : ∀ k : ℕ, AEStronglyMeasurable (windowFluxOf (0 : M.V)
      (sMomentTrunc (fun _ => (1 : ℝ)) (0 : M.V) ({y} : Finset M.V))
        S M.cutProb M.cutEdgeDeriv k) volume) :
    ∫ r in a..b, sMomentInfFlux (0 : M.V) ({y} : Finset M.V) (fun _ => (1 : ℝ))
        M.cutProb M.cutEdgeDeriv r
      = M.cutTwoPoint b (0 : M.V) y - M.cutTwoPoint a (0 : M.V) y := by
  classical
  let m : ℝ := ∑ x ∈ ({y} : Finset M.V), |(1 : ℝ)|
  have hm : 0 ≤ m := by dsimp [m]; positivity
  have hbound : ∀ ω : Config M.V,
      |sMomentTrunc (fun _ => (1 : ℝ)) (0 : M.V) ({y} : Finset M.V) ω| ≤ m := by
    intro ω
    exact abs_sMomentTrunc_le (fun _ => (1 : ℝ)) (0 : M.V) ({y} : Finset M.V) ω
  have hbint : IntervalIntegrable (pivotalWeightOf (0 : M.V) m
      M.cutProb M.cutEdgeDeriv) volume a b := by
    exact hboundint
  have hmain := intervalIntegral_infFluxOf_eq_sub (V := M.V) (o := (0 : M.V))
    S hSmono hS M.cutProb M.cutEdgeDeriv
    (g := sMomentTrunc (fun _ => (1 : ℝ)) (0 : M.V) ({y} : Finset M.V))
    (m := m) hm hbound (measurable_sMomentTrunc _ _ _) (sMomentTrunc_dep _ _ _)
    (fun ω => by
      simpa only [cutFun] using tendsto_sMomentTrunc_cutConfig S hSmono hS
        (fun _ => (1 : ℝ)) (0 : M.V) ({y} : Finset M.V) ω)
    hsubI
    (fun e r hr => M.hasDerivAt_cutProb_off (hoff r hr) (hKd r hr) e)
    (fun r hr => by
      simpa [m, ← M.cutLaw_eq_edgeMeasure] using hdom r hr)
    hbint hmeasK
  simpa only [sMomentInfFlux, ← M.cutLaw_eq_edgeMeasure,
    M.integral_sMomentTrunc_singleton] using hmain

end PercLib.CriticalLRP.I48General

set_option linter.style.longLine false in
#print axioms
  PercLib.CriticalLRP.I48General.intervalIntegral_sMomentInfFlux_singleton_eq_cutTwoPoint_sub_of_kdiff


@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Topology

namespace PercLib.CriticalLRP.I48General

open Orchestration

namespace SourceModelData

variable (M : SourceModelData)

theorem lintegral_tsum_sMomentInfFlux_eq_ofReal_sub_of_kdiff
    (T : ℕ → Finset M.V) (hTmono : Monotone T) (hT : ∀ y : M.V, ∃ n, y ∈ T n)
    (S : ℕ → Finset (Sym2 M.V)) (hSmono : Monotone S) (hS : ∀ e : Sym2 M.V, ∃ n, e ∈ S n)
    {I : Set ℝ} {a b : ℝ} (hab : a ≤ b) (hsub : Set.uIcc a b ⊆ I)
    (hoff : ∀ r ∈ I, r ∉ M.cornerRadii)
    (hKd : ∀ r ∈ I, DifferentiableAt ℝ M.K r)
    (hdom : ∀ r ∈ I, Summable fun e : Sym2 M.V =>
      |M.cutEdgeDeriv r e| * (2 * (M.cutLaw r).real {ω : Config M.V | e ∈ touchSet ω (0 : M.V)}))
    (hboundint : ∀ y : M.V, IntervalIntegrable
      (sMomentWeight (0 : M.V) {y} (fun _ => (1 : ℝ)) M.cutProb M.cutEdgeDeriv) volume a b)
    (hmeasK : ∀ y : M.V, ∀ k : ℕ, AEStronglyMeasurable (windowFluxOf (0 : M.V)
      (sMomentTrunc (fun _ => (1 : ℝ)) (0 : M.V) {y}) S M.cutProb M.cutEdgeDeriv k) volume)
    (hfin : ∀ r ∈ Set.uIcc a b, M.cutMassAt r 0 ≠ ⊤)
    (hfluxint : ∀ y : M.V, IntervalIntegrable (fun r =>
      sMomentInfFlux (0 : M.V) {y} (fun _ => (1 : ℝ)) M.cutProb M.cutEdgeDeriv r) volume a b)
    (hfluxnn : ∀ y : M.V, ∀ r ∈ Set.Ioc a b, 0 ≤
      sMomentInfFlux (0 : M.V) {y} (fun _ => (1 : ℝ)) M.cutProb M.cutEdgeDeriv r) :
    ∫⁻ r in Set.Ioc a b, (∑' y : M.V, ENNReal.ofReal
        (sMomentInfFlux (0 : M.V) {y} (fun _ => (1 : ℝ)) M.cutProb M.cutEdgeDeriv r))
      = ENNReal.ofReal (M.cutMassReal b - M.cutMassReal a) := by
  classical
  -- the exhaustion is cofinal for finite vertex sets
  have hTfin : ∀ s : Finset M.V, ∃ n, s ⊆ T n := by
    intro s
    induction s using Finset.induction with
    | empty => exact ⟨0, Finset.empty_subset _⟩
    | insert y s _ ih =>
      obtain ⟨n₁, h₁⟩ := hT y
      obtain ⟨n₂, h₂⟩ := ih
      refine ⟨max n₁ n₂, ?_⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hTmono (le_max_left _ _) h₁
      · exact hTmono (le_max_right _ _) (h₂ hx)
  have htendT : Tendsto T atTop atTop := tendsto_atTop_atTop.mpr fun s => by
    obtain ⟨n, hn⟩ := hTfin s
    exact ⟨n, fun m hm => hn.trans (hTmono hm)⟩
  have hsum_int : ∀ A : Finset M.V, IntervalIntegrable (fun r => ∑ y ∈ A,
      sMomentInfFlux (0 : M.V) {y} (fun _ => (1 : ℝ)) M.cutProb M.cutEdgeDeriv r) volume a b := by
    intro A
    have h := IntervalIntegrable.sum A (f := fun y r =>
      sMomentInfFlux (0 : M.V) {y} (fun _ => (1 : ℝ)) M.cutProb M.cutEdgeDeriv r)
      (fun y _ => hfluxint y)
    have hfun : (∑ i ∈ A, (fun r =>
        sMomentInfFlux (0 : M.V) {i} (fun _ => (1 : ℝ)) M.cutProb M.cutEdgeDeriv r))
        = fun r => ∑ i ∈ A,
            sMomentInfFlux (0 : M.V) {i} (fun _ => (1 : ℝ)) M.cutProb M.cutEdgeDeriv r := by
      funext r
      rw [Finset.sum_apply]
    rw [hfun] at h
    exact h
  -- finite vertex sums of the integrated per-vertex identities
  have hIdN : ∀ N : ℕ, ∫ r in a..b,
      (∑ y ∈ T N, sMomentInfFlux (0 : M.V) {y} (fun _ => (1 : ℝ)) M.cutProb M.cutEdgeDeriv r)
      = (∑ y ∈ T N, M.cutTwoPoint b 0 y) - (∑ y ∈ T N, M.cutTwoPoint a 0 y) := by
    intro N
    calc
      (∫ r in a..b, ∑ y ∈ T N,
          sMomentInfFlux (0 : M.V) {y} (fun _ => (1 : ℝ)) M.cutProb M.cutEdgeDeriv r)
          = ∑ y ∈ T N, ∫ r in a..b,
            sMomentInfFlux (0 : M.V) {y} (fun _ => (1 : ℝ)) M.cutProb M.cutEdgeDeriv r := by
              apply intervalIntegral.integral_finsetSum
              intro y _
              exact hfluxint y
      _ = ∑ y ∈ T N, (M.cutTwoPoint b (0 : M.V) y - M.cutTwoPoint a (0 : M.V) y) := by
            apply Finset.sum_congr rfl
            intro y _
            exact intervalIntegral_sMomentInfFlux_singleton_eq_cutTwoPoint_sub_of_kdiff M y
              S hSmono hS hsub hoff hKd hdom
              (hboundint y) (hmeasK y)
      _ = (∑ y ∈ T N, M.cutTwoPoint b 0 y) - (∑ y ∈ T N, M.cutTwoPoint a 0 y) := by
            rw [Finset.sum_sub_distrib]
  -- the two endpoint limits
  have hlim : ∀ r : ℝ, r ∈ Set.uIcc a b →
      Tendsto (fun N => ∑ y ∈ T N, M.cutTwoPoint r 0 y) atTop (𝓝 (M.cutMassReal r)) := by
    intro r hr
    have hsumm := M.summable_cutTwoPoint_of_finite (hfin r hr)
    have h := hsumm.hasSum.comp htendT
    rw [← M.cutMassReal_eq_tsum_cutTwoPoint (hfin r hr)] at h
    exact h
  have hconv : Tendsto (fun N => ∫ r in a..b,
      (∑ y ∈ T N, sMomentInfFlux (0 : M.V) {y} (fun _ => (1 : ℝ)) M.cutProb M.cutEdgeDeriv r))
      atTop (𝓝 (M.cutMassReal b - M.cutMassReal a)) := by
    have hsub' : Tendsto (fun N => (∑ y ∈ T N, M.cutTwoPoint b 0 y) -
        (∑ y ∈ T N, M.cutTwoPoint a 0 y)) atTop (𝓝 (M.cutMassReal b - M.cutMassReal a)) :=
      (hlim b Set.right_mem_uIcc).sub (hlim a Set.left_mem_uIcc)
    simpa only [hIdN] using hsub'
  -- monotone convergence
  have hmain := lintegral_iSup_ofReal_eq_ofReal_of_tendsto_intervalIntegral (f' := fun N r =>
      ∑ y ∈ T N, sMomentInfFlux (0 : M.V) {y} (fun _ => (1 : ℝ)) M.cutProb M.cutEdgeDeriv r)
    hab (fun N => hsum_int (T N))
    (fun N x hx => Finset.sum_nonneg fun y _ => hfluxnn y x hx)
    (fun x hx => monotone_nat_of_le_succ fun N => by
      refine Finset.sum_le_sum_of_subset_of_nonneg (hTmono (Nat.le_succ N)) ?_
      intro y _ _
      exact hfluxnn y x hx)
    hconv
  -- identify the supremum with the `y`-series
  have hstep : ∀ r ∈ Set.Ioc a b, (⨆ N, ENNReal.ofReal (∑ y ∈ T N,
      sMomentInfFlux (0 : M.V) {y} (fun _ => (1 : ℝ)) M.cutProb M.cutEdgeDeriv r))
      = ∑' y : M.V, ENNReal.ofReal
          (sMomentInfFlux (0 : M.V) {y} (fun _ => (1 : ℝ)) M.cutProb M.cutEdgeDeriv r) := by
    intro r hr
    have h1 : ∀ N, ENNReal.ofReal (∑ y ∈ T N,
        sMomentInfFlux (0 : M.V) {y} (fun _ => (1 : ℝ)) M.cutProb M.cutEdgeDeriv r)
        = ∑ y ∈ T N, ENNReal.ofReal
            (sMomentInfFlux (0 : M.V) {y} (fun _ => (1 : ℝ)) M.cutProb M.cutEdgeDeriv r) :=
      fun N => ENNReal.ofReal_sum_of_nonneg (fun y _ => hfluxnn y r hr)
    simp only [h1]
    rw [ENNReal.tsum_eq_iSup_sum]
    refine le_antisymm (iSup_le fun N => le_iSup (fun s : Finset M.V => ∑ y ∈ s,
      ENNReal.ofReal (sMomentInfFlux (0 : M.V) {y} (fun _ => (1 : ℝ)) M.cutProb M.cutEdgeDeriv r))
      (T N)) (iSup_le fun s => ?_)
    obtain ⟨N, hNs⟩ := hTfin s
    exact le_iSup_of_le N (Finset.sum_le_sum_of_subset_of_nonneg hNs fun y _ _ => zero_le)
  have hfin' : ∫⁻ r in Set.Ioc a b, (⨆ N, ENNReal.ofReal (∑ y ∈ T N,
      sMomentInfFlux (0 : M.V) {y} (fun _ => (1 : ℝ)) M.cutProb M.cutEdgeDeriv r))
      = ∫⁻ r in Set.Ioc a b, (∑' y : M.V, ENNReal.ofReal
          (sMomentInfFlux (0 : M.V) {y} (fun _ => (1 : ℝ)) M.cutProb M.cutEdgeDeriv r)) := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact hstep r hr
  rw [← hfin']
  exact hmain


/-- **The infinite pivotal flux is dominated by the total pivotal weight**, pointwise in the
parameter.

This is the per-vertex domination `|sMomentInfFlux o A q π c r| ≤ sMomentWeight o A q π c r`: it
turns interval integrability of the pivotal weight (`hboundint`) into interval integrability of each
single-vertex flux (the hypothesis `hfluxint`/`hfluxintW` of the theorems below), and it is *also*
the precise reason why the dominant of the per-`y` flux cannot be summable in `y`: at `A = {y}`,
`q = 1` the right-hand side is `2 D_r E_r|K_o|`, independent of `y`. -/
theorem intervalIntegral_tsum_sMomentInfFlux_eq_sub_of_kdiff
    (T : ℕ → Finset M.V) (hTmono : Monotone T) (hT : ∀ y : M.V, ∃ n, y ∈ T n)
    (S : ℕ → Finset (Sym2 M.V)) (hSmono : Monotone S) (hS : ∀ e : Sym2 M.V, ∃ n, e ∈ S n)
    {I : Set ℝ} {a b : ℝ} (hab : a ≤ b) (hsub : Set.uIcc a b ⊆ I)
    (ha0 : 0 < a)
    (hoff : ∀ r ∈ I, r ∉ M.cornerRadii)
    (hKd : ∀ r ∈ I, DifferentiableAt ℝ M.K r)
    (hdom : ∀ r ∈ I, Summable fun e : Sym2 M.V =>
      |M.cutEdgeDeriv r e| * (2 * (M.cutLaw r).real {ω : Config M.V | e ∈ touchSet ω (0 : M.V)}))
    (hboundint : ∀ y : M.V, IntervalIntegrable
      (sMomentWeight (0 : M.V) {y} (fun _ => (1 : ℝ)) M.cutProb M.cutEdgeDeriv) volume a b)
    (hmeasK : ∀ y : M.V, ∀ k : ℕ, AEStronglyMeasurable (windowFluxOf (0 : M.V)
      (sMomentTrunc (fun _ => (1 : ℝ)) (0 : M.V) {y}) S M.cutProb M.cutEdgeDeriv k) volume)
    (hfin : ∀ r ∈ Set.uIcc a b, M.cutMassAt r 0 ≠ ⊤)
    (hfluxint : ∀ y : M.V, IntervalIntegrable (fun r =>
      sMomentInfFlux (0 : M.V) {y} (fun _ => (1 : ℝ)) M.cutProb M.cutEdgeDeriv r) volume a b)
    (hfluxnn : ∀ y : M.V, ∀ r ∈ Set.Ioc a b, 0 ≤
      sMomentInfFlux (0 : M.V) {y} (fun _ => (1 : ℝ)) M.cutProb M.cutEdgeDeriv r)
    (hsummable : ∀ r ∈ Set.Ioc a b, Summable fun y : M.V =>
      sMomentInfFlux (0 : M.V) {y} (fun _ => (1 : ℝ)) M.cutProb M.cutEdgeDeriv r) :
    ∫ r in a..b, (∑' y : M.V,
        sMomentInfFlux (0 : M.V) {y} (fun _ => (1 : ℝ)) M.cutProb M.cutEdgeDeriv r)
      = M.cutMassReal b - M.cutMassReal a := by
  classical
  have hLin := lintegral_tsum_sMomentInfFlux_eq_ofReal_sub_of_kdiff M T hTmono hT
    S hSmono hS hab hsub hoff hKd hdom hboundint hmeasK hfin hfluxint hfluxnn
  have hstep : ∀ r ∈ Set.Ioc a b, ENNReal.ofReal (∑' y : M.V,
        sMomentInfFlux (0 : M.V) {y} (fun _ => (1 : ℝ)) M.cutProb M.cutEdgeDeriv r)
      = ∑' y : M.V, ENNReal.ofReal
        (sMomentInfFlux (0 : M.V) {y} (fun _ => (1 : ℝ)) M.cutProb M.cutEdgeDeriv r) :=
    fun r hr => ENNReal.ofReal_tsum_of_nonneg (fun y => hfluxnn y r hr) (hsummable r hr)
  have hcongr : ∫⁻ r in Set.Ioc a b, ENNReal.ofReal ((∑' y : M.V,
        sMomentInfFlux (0 : M.V) {y} (fun _ => (1 : ℝ)) M.cutProb M.cutEdgeDeriv r))
      = ENNReal.ofReal (M.cutMassReal b - M.cutMassReal a) := by
    rw [← hLin]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact hstep r hr
  have hnonneg : ∀ᵐ r ∂(volume.restrict (Set.Ioc a b)), 0 ≤ (∑' y : M.V,
      sMomentInfFlux (0 : M.V) {y} (fun _ => (1 : ℝ)) M.cutProb M.cutEdgeDeriv r) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact tsum_nonneg fun y => hfluxnn y r hr
  have hmeas : AEStronglyMeasurable (fun r => ∑' y : M.V,
      sMomentInfFlux (0 : M.V) {y} (fun _ => (1 : ℝ)) M.cutProb M.cutEdgeDeriv r)
      (volume.restrict (Set.Ioc a b)) := by
    refine AEStronglyMeasurable.tsum fun y => ?_
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (fun k => (hmeasK y k).mono_measure Measure.restrict_le_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hrI : r ∈ I := hsub (Set.Icc_subset_uIcc (Set.Ioc_subset_Icc_self hr))
    let m : ℝ := ∑ x ∈ ({y} : Finset M.V), |(1 : ℝ)|
    have hm : 0 ≤ m := by dsimp [m]; positivity
    have hbound : ∀ ω : Config M.V,
        |sMomentTrunc (fun _ => (1 : ℝ)) (0 : M.V) ({y} : Finset M.V) ω| ≤ m := by
      intro ω
      exact abs_sMomentTrunc_le (fun _ => (1 : ℝ)) (0 : M.V) ({y} : Finset M.V) ω
    simpa only [windowFluxOf, sMomentInfFlux, infFluxOf, ← M.cutLaw_eq_edgeMeasure] using
      tendsto_windowFlux (M.cutLaw r) S hm hbound
        (measurable_sMomentTrunc _ _ _) (sMomentTrunc_dep _ _ _)
        (fun ω => by
          simpa only [cutFun] using tendsto_sMomentTrunc_cutConfig S hSmono hS
            (fun _ => (1 : ℝ)) (0 : M.V) ({y} : Finset M.V) ω)
        (M.cutEdgeDeriv r) (by
          simpa [m, ← M.cutLaw_eq_edgeMeasure] using hdom r hrI)
  have hmono : M.cutMassReal a ≤ M.cutMassReal b :=
    M.cutMassReal_le_of_le ha0 hab (hfin b Set.right_mem_uIcc)
  calc ∫ r in a..b, (∑' y : M.V,
        sMomentInfFlux (0 : M.V) {y} (fun _ => (1 : ℝ)) M.cutProb M.cutEdgeDeriv r)
      = ∫ r, (∑' y : M.V,
          sMomentInfFlux (0 : M.V) {y} (fun _ => (1 : ℝ)) M.cutProb M.cutEdgeDeriv r)
          ∂(volume.restrict (Set.Ioc a b)) := by
        rw [intervalIntegral.integral_of_le hab]
    _ = (∫⁻ r in Set.Ioc a b, ENNReal.ofReal ((∑' y : M.V,
          sMomentInfFlux (0 : M.V) {y} (fun _ => (1 : ℝ)) M.cutProb M.cutEdgeDeriv r))).toReal := by
        rw [integral_eq_lintegral_of_nonneg_ae hnonneg hmeas]
    _ = (ENNReal.ofReal (M.cutMassReal b - M.cutMassReal a)).toReal := by rw [hcongr]
    _ = M.cutMassReal b - M.cutMassReal a := ENNReal.toReal_ofReal (sub_nonneg.mpr hmono)

/-! **Pointwise off-corner derivative of the cut mass from continuity of the summed flux.**

The hypotheses are those of `intervalIntegral_tsum_sMomentInfFlux_eq_sub_of_kdiff`,
taken on an explicit open window `Ioo α β` containing `r0`
(so that `0 < α` gives positivity and the window is
interval-convex), together with

* `hsummable` — pointwise-in-`r` summability of the per-vertex fluxes on the window,
* `hGcont` — **continuity on the window of the summed flux** `G r = ∑'_y flux_y r`,
* `hfluxintW` — interval integrability of each single-vertex flux on every subinterval.

Note what is *not* assumed: no majorant `u : V → ℝ` with `|flux_y r| ≤ u y` uniform in `r` and
`∑_y u y < ∞`, no differentiability of `χ` at any radius, and no growth bound on `χ'`.  This is
exactly the residual shape that replaces the radius-uniform per-vertex majorant: a statement about
the *sum*, locally in `r`, at one radius at a time.

The proof composes the integrated identity with the fundamental theorem of calculus for the
integral function `r ↦ ∫_{r0}^r G`: on `Ioo α β` we have `χ r - χ r0 = ∫_{r0}^r G r' dr'`, and the
integral function has derivative `G r0` at `r0` because `G` is continuous there. -/


end SourceModelData

end PercLib.CriticalLRP.I48General

set_option linter.style.longLine false in
#print axioms PercLib.CriticalLRP.I48General.SourceModelData.lintegral_tsum_sMomentInfFlux_eq_ofReal_sub_of_kdiff
set_option linter.style.longLine false in
#print axioms PercLib.CriticalLRP.I48General.SourceModelData.intervalIntegral_tsum_sMomentInfFlux_eq_sub_of_kdiff


@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Topology

namespace PercLib.CriticalLRP.I48General

open Orchestration

/-- The excluded mass vanishes on a nonpositive cutoff window. -/
theorem exclScalar_eq_zero_of_nonpos (M : SourceModelData) {r : ℝ} (hr : r ≤ 0) :
    M.exclScalar r = 0 := by
  have hsum : ∀ ω : Config M.V, ∑ y ∈ E1Sign.ballF M r,
      ((cluster ω (0 : M.V))ᶜ).indicator (fun _ => (1 : ℝ≥0∞)) y * clusterVol ω y = 0 := by
    intro ω
    apply Finset.sum_eq_zero
    intro y hy
    have hy0 : y = 0 := by
      by_contra hy0
      have hvec : toVec y ≠ 0 := by
        intro hv
        apply hy0
        funext i
        have hi := congrFun hv i
        change y i = (0 : ℤ)
        have hi' : (y i : ℝ) = 0 := by simpa [toVec] using hi
        exact_mod_cast hi'
      have hp := M.S.ρ_pos (toVec y) hvec
      have hle : M.S.ρ (toVec y) ≤ r := (E1Sign.mem_ballF M).mp hy
      have hnn : 0 ≤ M.S.ρ (toVec y) := BallAverage.rho_nonneg M.S y
      linarith
    subst y
    simp [PercLib.Percolation.Bond.mem_cluster_self]
  simp [SourceModelData.exclScalar, E1Sign.exclMass, hsum]

/-- Right-continuity of the excluded mass and its nonpositive off-support value give global
Borel measurability.  No continuity of the kernel derivative is used. -/
theorem measurable_exclScalar_of_subcritical (M : SourceModelData)
    (hβ : 0 < M.betaCrit) (hsub : M.SubcriticalFiniteMean) : Measurable M.exclScalar := by
  apply Orchestration.measurable_of_tendsto_nhdsGT (s := Set.Ioi 0) measurableSet_Ioi
  · intro x hx
    have hx0 : 0 < x := by simpa only [Set.mem_Ioi] using hx
    have hx1 : 0 < x + 1 := by linarith
    have h2 : M.cutMoment 2 (x + 1) ≠ ⊤ :=
      M.cutMoment_ne_top_of_subcritical_first hβ hsub (p := 2) (by norm_num) hx1
    have h3 : M.cutMoment 3 (x + 1) ≠ ⊤ :=
      M.cutMoment_ne_top_of_subcritical_first hβ hsub (p := 3) (by norm_num) hx1
    exact M.tendsto_exclScalar_nhdsGT x hx (by linarith) h2 h3
  · intro x hx
    exact exclScalar_eq_zero_of_nonpos M (le_of_not_gt hx)

/-- The complete first-moment derivative value is Borel measurable. -/
theorem measurable_rhsScalar_of_subcritical (M : SourceModelData)
    (hβ : 0 < M.betaCrit) (hsub : M.SubcriticalFiniteMean) : Measurable M.rhsScalar := by
  have h := M.measurable_coeffRHS.mul (measurable_exclScalar_of_subcritical M hβ hsub)
  change Measurable (M.coeffRHS * M.exclScalar)
  exact h

/-- The integrated first-moment identity on an off-corner window, from finite-edge Russo
followed by dominated convergence of the integrated window fluxes. -/
theorem intervalIntegral_rhsScalar_eq_sub_of_offCornerWindow_of_subcritical
    (M : SourceModelData) {R a b : ℝ} (hR : 0 < R) (hRa : R < a)
    (hlow : ∀ s : ℝ, R < s →
      (1 / 2) * s ^ (-(M.d : ℝ) - M.α - 1) ≤ |deriv M.K s|)
    (hupp : ∀ s : ℝ, R < s →
      |deriv M.K s| ≤ 2 * s ^ (-(M.d : ℝ) - M.α - 1))
    (hwin : M.IsOffCornerWindow a b)
    (hβ : 0 < M.betaCrit) (hsub : M.SubcriticalFiniteMean) :
    ∀ x ∈ Set.Icc a b, ∫ t in a..x, M.rhsScalar t = M.cutMassReal x - M.cutMassReal a := by
  obtain ⟨ha, hab, hoff⟩ := hwin
  have ha0 : 0 < a := ha
  have hRb : R < b := hRa.trans_le hab
  have h2b : M.cutMoment 2 b ≠ ⊤ :=
    M.cutMoment_ne_top_of_subcritical_first hβ hsub (p := 2) (by norm_num) (hR.trans hRb)
  have h1b : M.cutMoment 1 b ≠ ⊤ :=
    M.cutMoment_ne_top_of_subcritical_first hβ hsub (p := 1) (by norm_num) (hR.trans hRb)
  have hCb : ∀ r ∈ Set.Icc a b, -(deriv M.K r) ≤ 2 * a ^ (-(M.d : ℝ) - M.α - 1) := by
    intro r hr
    exact M.neg_deriv_K_le_of_tail hR hRa hr.1 hupp
  have hC0 : 0 ≤ 2 * a ^ (-(M.d : ℝ) - M.α - 1) := by positivity
  have hKb : deriv M.K b < 0 := M.deriv_K_neg_of_tail hR hRb hlow
  have hoff' : ∀ r ∈ Set.uIcc a b, r ∉ M.cornerRadii := by
    intro r hr
    rw [Set.uIcc_of_le hab] at hr
    exact hoff r hr
  have hKd : ∀ r ∈ Set.uIcc a b, DifferentiableAt ℝ M.K r := by
    intro r hr
    exact M.K_diff.differentiableAt (isOpen_Ioi.mem_nhds (ha0.trans_le (by
      rw [Set.uIcc_of_le hab] at hr
      exact hr.1)))
  have hdom : ∀ r ∈ Set.uIcc a b, Summable fun e : Sym2 M.V =>
      |M.cutEdgeDeriv r e| * (2 * (M.cutLaw r).real
        {ω : Config M.V | e ∈ touchSet ω (0 : M.V)}) := by
    intro r hr
    have hr0 : 0 < r := ha0.trans_le (by
      rw [Set.uIcc_of_le hab] at hr
      exact hr.1)
    have h1r : M.cutMoment 1 r ≠ ⊤ :=
      M.cutMoment_ne_top_of_subcritical_first hβ hsub (p := 1) (by norm_num) hr0
    exact M.summable_hdom_of_cutMoment hr0 h1r
  have hboundint : ∀ y : M.V, IntervalIntegrable
      (sMomentWeight (0 : M.V) ({y} : Finset M.V) (fun _ => (1 : ℝ))
        M.cutProb M.cutEdgeDeriv) volume a b := by
    intro y
    exact M.intervalIntegrable_pivotalWeight_of_tail hR hRa hab le_rfl hlow hupp
      (hR.trans hRb) h1b y
  have hfin : ∀ r ∈ Set.uIcc a b, M.cutMassAt r 0 ≠ ⊤ := by
    intro r hr
    have hr0 : 0 < r := ha0.trans_le (by
      rw [Set.uIcc_of_le hab] at hr
      exact hr.1)
    rw [M.cutMassAt_zero_eq_cutMoment]
    exact M.cutMoment_ne_top_of_subcritical_first hβ hsub (p := 1) (by norm_num) hr0
  have hfluxint : ∀ y : M.V, IntervalIntegrable (fun r =>
      sMomentInfFlux (0 : M.V) ({y} : Finset M.V) (fun _ => (1 : ℝ))
        M.cutProb M.cutEdgeDeriv r) volume a b := by
    intro y
    exact M.intervalIntegrable_sMomentInfFlux_of_envelope ha0 hab le_rfl hCb hC0 hKb
      (hR.trans hRb) h1b y
  have hfluxnn : ∀ y : M.V, ∀ r ∈ Set.Ioc a b, 0 ≤
      sMomentInfFlux (0 : M.V) ({y} : Finset M.V) (fun _ => (1 : ℝ))
        M.cutProb M.cutEdgeDeriv r := by
    intro y r hr
    exact M.nonneg_sMomentInfFlux r (ha0.trans hr.1) y
  have hsummable : ∀ r ∈ Set.Ioc a b, Summable fun y : M.V =>
      sMomentInfFlux (0 : M.V) ({y} : Finset M.V) (fun _ => (1 : ℝ))
        M.cutProb M.cutEdgeDeriv r := by
    intro r hr
    have hoffr : r ∉ M.attainedRadii := by
      rw [M.attainedRadii_eq_cornerRadii]
      exact hoff r (Set.Ioc_subset_Icc_self hr)
    exact M.summable_sMomentInfFlux_of_cutMoment_two (ha0.trans hr.1) hoffr
      (M.cutMoment_ne_top_of_le hr.2 2 h2b)
  intro x hx
  have hax : a ≤ x := hx.1
  have hxb : x ≤ b := hx.2
  have hI : Set.uIcc a x ⊆ Set.uIcc a b := by
    rw [Set.uIcc_of_le hax, Set.uIcc_of_le hab]
    exact Set.Icc_subset_Icc le_rfl hxb
  have hboundint' : ∀ y : M.V, IntervalIntegrable
      (sMomentWeight (0 : M.V) ({y} : Finset M.V) (fun _ => (1 : ℝ))
        M.cutProb M.cutEdgeDeriv) volume a x := by
    intro y
    exact (hboundint y).mono_set hI
  have hfluxint' : ∀ y : M.V, IntervalIntegrable (fun r =>
      sMomentInfFlux (0 : M.V) ({y} : Finset M.V) (fun _ => (1 : ℝ))
        M.cutProb M.cutEdgeDeriv r) volume a x := by
    intro y
    exact (hfluxint y).mono_set hI
  have hoff'' : ∀ r ∈ Set.uIcc a x, r ∉ M.cornerRadii := fun r hr => hoff' r (hI hr)
  have hKd'' : ∀ r ∈ Set.uIcc a x, DifferentiableAt ℝ M.K r := fun r hr => hKd r (hI hr)
  have hdom'' : ∀ r ∈ Set.uIcc a x, Summable fun e : Sym2 M.V =>
      |M.cutEdgeDeriv r e| * (2 * (M.cutLaw r).real
        {ω : Config M.V | e ∈ touchSet ω (0 : M.V)}) := fun r hr => hdom r (hI hr)
  have hfin'' : ∀ r ∈ Set.uIcc a x, M.cutMassAt r 0 ≠ ⊤ := fun r hr => hfin r (hI hr)
  have hmain := SourceModelData.intervalIntegral_tsum_sMomentInfFlux_eq_sub_of_kdiff M
    M.vertexExhaustion M.monotone_vertexExhaustion M.exists_mem_vertexExhaustion
    M.edgeExhaustion M.monotone_edgeExhaustion M.exists_mem_edgeExhaustion
    (I := Set.uIcc a x) hax Set.Subset.rfl ha0 hoff'' hKd'' hdom'' hboundint'
      (fun y k => M.aeStronglyMeasurable_windowFluxOf_singleton y M.edgeExhaustion k)
      hfin'' hfluxint'
      (fun y r hr => hfluxnn y r (Set.Ioc_subset_Ioc le_rfl hxb hr))
      (fun r hr => hsummable r (Set.Ioc_subset_Ioc le_rfl hxb hr))
  have hcongr : ∀ t ∈ Set.uIcc a x,
      (∑' y : M.V, sMomentInfFlux (0 : M.V) ({y} : Finset M.V) (fun _ => (1 : ℝ))
        M.cutProb M.cutEdgeDeriv t) = M.rhsScalar t := by
    intro t ht
    have htI : t ∈ Set.uIcc a b := hI ht
    have htIcc : t ∈ Set.Icc a b := by rwa [Set.uIcc_of_le hab] at htI
    have htatt : t ∉ M.attainedRadii := by
      rw [M.attainedRadii_eq_cornerRadii]
      exact hoff' t htI
    exact M.tsum_sMomentInfFlux_eq_rhsScalar (ha0.trans_le htIcc.1) htatt
      (M.cutMoment_ne_top_of_le htIcc.2 2 h2b)
  rw [intervalIntegral.integral_congr hcongr] at hmain
  exact hmain

end PercLib.CriticalLRP.I48General

set_option linter.style.longLine false in
#print axioms PercLib.CriticalLRP.I48General.exclScalar_eq_zero_of_nonpos
set_option linter.style.longLine false in
#print axioms PercLib.CriticalLRP.I48General.measurable_exclScalar_of_subcritical
set_option linter.style.longLine false in
#print axioms PercLib.CriticalLRP.I48General.measurable_rhsScalar_of_subcritical
set_option linter.style.longLine false in
#print axioms
  PercLib.CriticalLRP.I48General.intervalIntegral_rhsScalar_eq_sub_of_offCornerWindow_of_subcritical


@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Topology

namespace PercLib.CriticalLRP.I48General

open Orchestration

/-- The attained radii in a compact closed window are finite. -/
theorem finite_cornerRadii_inter_Icc_i48 (M : SourceModelData) (a b : ℝ) :
    (M.cornerRadii ∩ Icc a b).Finite := by
  have hsub : M.cornerRadii ∩ Icc a b ⊆
      (M.cornerRadii ∩ Ioo a b) ∪ ({a, b} : Set ℝ) := by
    rintro x ⟨hxc, hxI⟩
    rcases lt_or_eq_of_le hxI.1 with h | h
    · rcases lt_or_eq_of_le hxI.2 with h' | h'
      · exact Or.inl ⟨hxc, h, h'⟩
      · exact Or.inr (by simp [h'])
    · exact Or.inr (by simp [h])
  exact ((M.finite_cornerRadii_inter_Ioo a b).union (by simp)).subset hsub

/-- Compact interval integrability of the actual first-moment derivative value. -/
theorem intervalIntegrable_rhsScalar_of_subcritical
    (M : SourceModelData) {R a b : ℝ} (hR : 0 < R) (hRa : R < a)
    (hupp : ∀ s : ℝ, R < s →
      |deriv M.K s| ≤ 2 * s ^ (-(M.d : ℝ) - M.α - 1))
    (hab : a ≤ b) (hβ : 0 < M.betaCrit) (hsub : M.SubcriticalFiniteMean) :
    IntervalIntegrable M.rhsScalar volume a b := by
  have ha : 0 < a := hR.trans hRa
  have hb : 0 < b := ha.trans_le hab
  have h2b : M.cutMoment 2 b ≠ ⊤ :=
    M.cutMoment_ne_top_of_subcritical_first hβ hsub (p := 2) (by norm_num) hb
  have hCb : ∀ r ∈ Set.Icc a b, |deriv M.K r| ≤ 2 * a ^ (-(M.d : ℝ) - M.α - 1) := by
    intro r hr
    have hle := hupp r (hRa.trans_le hr.1)
    have hmono := Real.rpow_le_rpow_of_nonpos ha hr.1 M.tail_rpow_exponent_nonpos
    linarith
  have hC0 : 0 ≤ 2 * a ^ (-(M.d : ℝ) - M.α - 1) := by positivity
  have hmeas := measurable_rhsScalar_of_subcritical M hβ hsub
  refine IntervalIntegrable.mono_fun' (f := M.rhsScalar)
    (g := fun _ : ℝ => (M.betaCrit : ℝ) * (2 * a ^ (-(M.d : ℝ) - M.α - 1)) *
      (((M.ball b).ncard : ℝ) * (M.cutMoment 2 b).toReal ^ 2))
    intervalIntegrable_const hmeas.aestronglyMeasurable ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc] with r hr
  rw [Set.uIoc_of_le hab] at hr
  exact M.abs_rhsScalar_le_of_window ha.le hCb hC0 h2b (Nat.cast_nonneg _)
    r ⟨hr.1.le, hr.2⟩

/-- The first-moment identity across an entire closed window, including its attained radii. -/
theorem integral_rhsScalar_eq_sub_of_cornerRadii_of_subcritical
    (M : SourceModelData) {R a b : ℝ} (hR : 0 < R) (hRa : R < a)
    (hlow : ∀ s : ℝ, R < s →
      (1 / 2) * s ^ (-(M.d : ℝ) - M.α - 1) ≤ |deriv M.K s|)
    (hupp : ∀ s : ℝ, R < s →
      |deriv M.K s| ≤ 2 * s ^ (-(M.d : ℝ) - M.α - 1))
    (hab : a ≤ b) (hβ : 0 < M.betaCrit) (hsub : M.SubcriticalFiniteMean) :
    ∀ x ∈ Icc a b, ∫ t in a..x, M.rhsScalar t = M.cutMassReal x - M.cutMassReal a := by
  have ha : 0 < a := hR.trans hRa
  have hb : 0 < b := ha.trans_le hab
  have h2out : M.cutMoment 2 (b + 1) ≠ ⊤ :=
    M.cutMoment_ne_top_of_subcritical_first hβ hsub (p := 2) (by norm_num) (by linarith)
  have hfin : M.cutMassAt (b + 1) 0 ≠ ⊤ :=
    ne_top_of_le_ne_top h2out (E1Sign.cutMassAt_le_cutMoment_two M (b + 1))
  have hcont : ContinuousOn M.cutMassReal (Icc a b) := by
    intro r hr
    exact (M.continuousAt_cutMassReal r (ha.trans_le hr.1) (by linarith [hr.2])
      hfin).continuousWithinAt
  refine Orchestration.SmwywszgoM5.integral_eq_sub_of_offCorner
    (C := M.cornerRadii ∩ Icc a b) hab (finite_cornerRadii_inter_Icc_i48 M a b)
    (intervalIntegrable_rhsScalar_of_subcritical M hR hRa hupp hab hβ hsub) hcont ?_
  intro u v hau huv hvb hdisj x hx
  have hoff : M.IsOffCornerWindow u v :=
    ⟨ha.trans_le hau, huv.le, fun r hr hrc => by
      have hmem : r ∈ Icc u v ∩ (M.cornerRadii ∩ Icc a b) :=
        ⟨hr, hrc, hau.trans hr.1, hr.2.trans hvb⟩
      rw [hdisj] at hmem
      exact hmem⟩
  exact intervalIntegral_rhsScalar_eq_sub_of_offCornerWindow_of_subcritical M hR
    (hRa.trans_le hau) hlow hupp hoff hβ hsub x hx

/-- Compact AC and the a.e. standardized ODE on the same tail, with no differentiability
assumption beyond the `SourceModelData` fields. -/
theorem ac_ae_cutMassReal_ode_tail_of_subcritical
    (M : SourceModelData) {R r₀ : ℝ} (hR : 0 < R) (hRr₀ : R < r₀)
    (hlow : ∀ s : ℝ, R < s →
      (1 / 2) * s ^ (-(M.d : ℝ) - M.α - 1) ≤ |deriv M.K s|)
    (hupp : ∀ s : ℝ, R < s →
      |deriv M.K s| ≤ 2 * s ^ (-(M.d : ℝ) - M.α - 1))
    (hβ : 0 < M.betaCrit) (hsub : M.SubcriticalFiniteMean) :
    (∀ R' : ℝ, r₀ ≤ R' → AbsolutelyContinuousOnInterval M.cutMassReal r₀ R') ∧
      (∀ᵐ t ∂(volume.restrict (Ici r₀)),
        HasDerivAt M.cutMassReal ((M.betaCrit : ℝ) * (1 - I420Case3.cutError M t) *
          t ^ (-M.α - 1) * (M.cutMassReal t) ^ 2) t) := by
  have hr₀ : 0 < r₀ := hR.trans hRr₀
  have hint : ∀ R' : ℝ, r₀ ≤ R' → IntervalIntegrable M.rhsScalar volume r₀ R' := by
    intro R' hR'
    exact intervalIntegrable_rhsScalar_of_subcritical M hR hRr₀ hupp hR' hβ hsub
  have hid : ∀ R' : ℝ, r₀ ≤ R' → ∀ x ∈ Icc r₀ R',
      ∫ t in r₀..x, M.rhsScalar t = M.cutMassReal x - M.cutMassReal r₀ := by
    intro R' hR'
    exact integral_rhsScalar_eq_sub_of_cornerRadii_of_subcritical M hR hRr₀ hlow hupp hR' hβ hsub
  have hac : ∀ R' : ℝ, r₀ ≤ R' → AbsolutelyContinuousOnInterval M.cutMassReal r₀ R' := by
    intro R' hR'
    apply Orchestration.Smwyvlg99M1.absolutelyContinuousOnInterval_of_eq_add_integral
      (hint R' hR')
    intro x hx
    rw [Set.uIcc_of_le hR'] at hx
    have h := hid R' hR' x hx
    linarith
  have hae : ∀ᵐ t ∂(volume.restrict (Ici r₀)), HasDerivAt M.cutMassReal (M.rhsScalar t) t := by
    have hall : ∀ n : ℕ, ∀ᵐ t ∂volume,
        t ∈ Set.Ioo r₀ (r₀ + n) → HasDerivAt M.cutMassReal (M.rhsScalar t) t := by
      intro n
      have hn : r₀ ≤ r₀ + (n : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg n)
      apply Orchestration.Smwyvlg99M1.ae_hasDerivAt_of_eq_add_integral (hint _ hn)
      intro x hx
      rw [Set.uIcc_of_le hn] at hx
      have h := hid _ hn x hx
      linarith
    have hu : ∀ᵐ t ∂volume, ∀ n : ℕ,
        t ∈ Set.Ioo r₀ (r₀ + n) → HasDerivAt M.cutMassReal (M.rhsScalar t) t :=
      MeasureTheory.ae_all_iff.mpr hall
    rw [ae_restrict_iff' measurableSet_Ici]
    have hne : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ r₀ := by
      rw [ae_iff]
      simp
    filter_upwards [hu, hne] with t ht htr hmem
    have hlt : r₀ < t := lt_of_le_of_ne hmem (Ne.symm htr)
    obtain ⟨n, hn⟩ := exists_nat_gt (t - r₀)
    exact ht n ⟨hlt, by linarith⟩
  refine ⟨hac, ?_⟩
  have h2tail : ∀ s : ℝ, r₀ ≤ s → M.cutMoment 2 s ≠ ⊤ := by
    intro s hs
    exact M.cutMoment_ne_top_of_subcritical_first hβ hsub (p := 2) (by norm_num)
      (hr₀.trans_le hs)
  filter_upwards [hae, ae_restrict_mem measurableSet_Ici] with t ht hmem
  rw [M.rhsScalar_eq_ode_at hr₀ h2tail hmem] at ht
  exact ht

/-- **Corollary I.4.8 at an arbitrary normalized `SourceModelData`.**  The only inputs
beyond the source model are the named subcritical finite-mean input and uncut critical
mean divergence.  Compact AC and the a.e. ODE are proved, not assumed. -/
theorem liminf_cutMassAt_of_sharpness (M : SourceModelData)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤) :
    ((M.α / (M.betaCrit : ℝ) : ℝ) : EReal) ≤
      liminf (fun r : ℝ => ((r ^ (-M.α) * (M.cutMassAt r 0).toReal : ℝ) : EReal)) atTop := by
  have hβ : 0 < (M.betaCrit : ℝ) := PowerLawI42.betaCrit_pos_of_uncutMean_eq_top M htop
  obtain ⟨R, hR, -, hlow, hupp⟩ := M.exists_deriv_bounds
  let r₀ : ℝ := R + 1
  have hr₀ : 0 < r₀ := by dsimp [r₀]; linarith
  have hRr₀ : R < r₀ := by dsimp [r₀]; linarith
  have hboth := ac_ae_cutMassReal_ode_tail_of_subcritical M hR hRr₀ hlow hupp hβ hsub
  exact I48Completion.liminf_cutMassAt_of_sharpness_of_ac_ae M hr₀ hsub htop hboth.1 hboth.2

end PercLib.CriticalLRP.I48General

set_option linter.style.longLine false in
#print axioms PercLib.CriticalLRP.I48General.finite_cornerRadii_inter_Icc_i48
set_option linter.style.longLine false in
#print axioms PercLib.CriticalLRP.I48General.intervalIntegrable_rhsScalar_of_subcritical
set_option linter.style.longLine false in
#print axioms
  PercLib.CriticalLRP.I48General.integral_rhsScalar_eq_sub_of_cornerRadii_of_subcritical
set_option linter.style.longLine false in
#print axioms PercLib.CriticalLRP.I48General.ac_ae_cutMassReal_ode_tail_of_subcritical
#print axioms PercLib.CriticalLRP.I48General.liminf_cutMassAt_of_sharpness
