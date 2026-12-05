module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I58Normalized.Main
public import PercLib.CriticalLRP.Analysis.Cutoff.OffCorner.TwoPoint.TwoPoint
public import PercLib.CriticalLRP.Analysis.SecondMomentCase3.RadialRegularity.CornerContinuity.Defs
public import PercLib.CriticalLRP.Analysis.SecondMomentPrimitiveConsistency
public import PercLib.CriticalLRP.Analysis.SecondMomentCornerIdentity

/-!
# Global compact absolute continuity for the normalized I.5.8 moment

This file removes the fixed unit-window upper bound from the local Russo package and
uses finite-corner gluing on arbitrary compact intervals of a positive tail.
-/

set_option autoImplicit false
set_option linter.style.longLine false

open MeasureTheory Measure Finset Filter Topology Set
open scoped ENNReal NNReal Topology BigOperators

@[expose] public section

namespace PercLib.CriticalLRP.I58GlobalAC

open PercLib.CriticalLRP Orchestration I58FluxTransport I58Canonical
open I58Covariance I58Aggregation I58Factoring

attribute [local instance] Classical.propDecidable

namespace Orchestration.SourceModelData

variable (M : SourceModelData)

/-- The source pivotal-rate estimate with an arbitrary right endpoint.  The proof is
literally the unit-window estimate with `R + 1` replaced by the actual right endpoint. -/
theorem exists_pivotalRate_bound_of_rightBound :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ c r : ℝ, R ≤ r → r ≤ c →
      ((M.betaCrit : ℝ) * (-(deriv M.K r))) * ((M.ball r).ncard : ℝ)
        ≤ (M.betaCrit : ℝ) * 2 * ((M.ball c).ncard : ℝ) := by
  obtain ⟨δ, hδeq, hδlog⟩ := M.exists_error
  have hδ0 : Tendsto δ atTop (𝓝 0) := hδlog.2
  obtain ⟨R₀, hR₀⟩ := Metric.tendsto_atTop.1 hδ0 1 one_pos
  refine ⟨max R₀ 1, le_max_right _ _, ?_⟩
  intro c r hr hrc
  have hrR₀ : R₀ ≤ r := le_trans (le_max_left _ _) hr
  have h1r : 1 ≤ r := le_trans (le_max_right _ _) hr
  have hrpos : 0 < r := lt_of_lt_of_le one_pos h1r
  have hδr : |δ r| < 1 := by
    have h := hR₀ r hrR₀
    rwa [Real.dist_eq, sub_zero] at h
  have hderiv_nonpos : deriv M.K r ≤ 0 := by
    linarith [M.neg_deriv_K_nonneg hrpos]
  have habs : |deriv M.K r| = -(deriv M.K r) := abs_of_nonpos hderiv_nonpos
  have hval : -(deriv M.K r) = (1 + δ r) * r ^ (-(M.d : ℝ) - M.α - 1) := by
    rw [← habs, hδeq r hrpos]
  have h1δ : 1 + δ r ≤ 2 := by linarith [le_abs_self (δ r), hδr.le]
  have h1δ0 : 0 ≤ 1 + δ r := by linarith [neg_abs_le (δ r), hδr.le]
  have hpow_nonpos : (-(M.d : ℝ) - M.α - 1) ≤ 0 := by
    have hd : (1 : ℝ) ≤ (M.d : ℝ) := by exact_mod_cast M.hd
    linarith [M.hα]
  have hrpow : r ^ (-(M.d : ℝ) - M.α - 1) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos h1r hpow_nonpos
  have hB : ((M.ball r).ncard : ℝ) ≤ ((M.ball c).ncard : ℝ) := by
    have hsub : M.ball r ⊆ M.ball c := BallAverage.ball_mono M hrc
    exact_mod_cast Set.ncard_le_ncard hsub (BallAverage.ball_finite M c)
  have hβ : (0 : ℝ) ≤ (M.betaCrit : ℝ) := M.betaCrit.coe_nonneg
  calc ((M.betaCrit : ℝ) * (-(deriv M.K r))) * ((M.ball r).ncard : ℝ)
      = (M.betaCrit : ℝ) * ((1 + δ r) * r ^ (-(M.d : ℝ) - M.α - 1)) *
          ((M.ball r).ncard : ℝ) := by rw [hval]
    _ ≤ (M.betaCrit : ℝ) * (2 * 1) * ((M.ball c).ncard : ℝ) := by
        have h := mul_le_mul (mul_le_mul_of_nonneg_left
          (show (1 + δ r) * r ^ (-(M.d : ℝ) - M.α - 1) ≤ 2 * 1 from
            mul_le_mul h1δ hrpow (by positivity) (by linarith)) hβ) hB (by positivity)
          (mul_nonneg hβ (by linarith) : 0 ≤ (M.betaCrit : ℝ) * (2 * 1))
        simpa only [mul_one] using h
    _ ≤ (M.betaCrit : ℝ) * 2 * ((M.ball c).ncard : ℝ) := by simp

/-- Two-sided continuity of the actual second displacement moment at every positive
radius.  The two-point summands are continuous, and their values at a strictly larger
radius form a summable local dominator.  No off-corner hypothesis is needed. -/
theorem continuousAt_secondDisplacementMoment_of_subcritical_first
    (hβ : 0 < M.betaCrit)
    (hsub : ∀ β : ℝ≥0, β < M.betaCrit →
      (∫⁻ ω, clusterVol ω (0 : M.V) ∂(M.law β)) ≠ ⊤)
    (u : Fin M.d → ℝ) {r₀ r₁ : ℝ} (hr₀ : 0 < r₀) (hr₁ : r₀ < r₁) :
    ContinuousAt (fun r => (M2.displacementMoment M 1 r u).toReal) r₀ := by
  have hr₁pos : 0 < r₁ := hr₀.trans hr₁
  have h1 : M.cutMoment 1 r₁ ≠ ⊤ :=
    cutMoment_ne_top_of_subcritical_first M hβ hsub hr₁pos 1
  have hmass : M.cutMassAt r₁ (0 : M.V) ≠ ⊤ := by
    rwa [M.cutMassAt_zero_eq_cutMoment]
  have hdisp : M2.displacementMoment M 1 r₁ u ≠ ⊤ :=
    M.displacementMoment_one_ne_top_of_subcritical_first hβ hsub hr₁pos u
  rw [M2.displacementMoment_eq_tsum] at hdisp
  have hu : Summable (fun y : M.V =>
      M2.dot (toVec y) u ^ (2 * 1) * M2.cutTwoPoint M r₁ y) := by
    have h := ENNReal.summable_toReal hdisp
    convert h using 1
    ext y
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (M2.pow_two_mul_nonneg 1)]
    rfl
  rw [show (fun r => (M2.displacementMoment M 1 r u).toReal) =
      (fun r => ∑' y : M.V,
        M2.dot (toVec y) u ^ (2 * 1) * M2.cutTwoPoint M r y) from by
    funext r
    exact M2.displacementMoment_toReal_eq_tsum M 1 r u]
  refine m8_continuousAt_tsum_of_locally_dominated hu ?_ ?_
  · filter_upwards [Iio_mem_nhds hr₁] with r hr
    intro y
    have hle : M2.cutTwoPoint M r y ≤ M2.cutTwoPoint M r₁ y :=
      ENNReal.toReal_mono (M2.cutTwoPointE_ne_top M r₁ y)
        (M2.cutTwoPointE_mono M hr.le y)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (M2.pow_two_mul_nonneg 1)
      (M2.cutTwoPoint_nonneg M r y))]
    exact mul_le_mul_of_nonneg_left hle (M2.pow_two_mul_nonneg 1)
  · intro y
    have hc := M.continuousAt_cutLaw_conn hr₀ hr₁ hmass y
    exact continuousAt_const.mul (by
      simpa only [M2.cutTwoPoint_eq_production, SourceModelData.cutTwoPoint_eq_real] using hc)

/-- Compact-set continuity used by the finite-exception FTC glue. -/
theorem continuousOn_secondDisplacementMoment_of_subcritical_first
    (hβ : 0 < M.betaCrit)
    (hsub : ∀ β : ℝ≥0, β < M.betaCrit →
      (∫⁻ ω, clusterVol ω (0 : M.V) ∂(M.law β)) ≠ ⊤)
    (u : Fin M.d → ℝ) {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (fun r => (M2.displacementMoment M 1 r u).toReal) (Set.Icc a b) := by
  intro x hx
  exact (continuousAt_secondDisplacementMoment_of_subcritical_first M hβ hsub u
    (ha.trans_le hx.1) (lt_of_le_of_lt hx.2 (lt_add_one b))).continuousWithinAt

/-- A finite truncated spatial expectation is its finite weighted two-point sum. -/
theorem integral_sMomentTrunc_eq_sum_cutTwoPoint (q : M.V → ℝ) (A : Finset M.V) (r : ℝ) :
    (∫ ω, sMomentTrunc q 0 A ω ∂(M.cutLaw r)) =
      ∑ x ∈ A, q x * M.cutTwoPoint r 0 x := by
  classical
  unfold sMomentTrunc
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun x _ => ?_
    have hpt : ∀ ω : Config M.V, (cluster ω (0 : M.V)).indicator q x =
        q x * {ω' : Config M.V | x ∈ cluster ω' (0 : M.V)}.indicator
          (fun _ => (1 : ℝ)) ω := by
      intro ω
      by_cases h : x ∈ cluster ω (0 : M.V)
      · have h' : ω ∈ {ω' : Config M.V | x ∈ cluster ω' (0 : M.V)} := h
        rw [Set.indicator_of_mem h, Set.indicator_of_mem h', mul_one]
      · have h' : ω ∉ {ω' : Config M.V | x ∈ cluster ω' (0 : M.V)} := h
        rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h', mul_zero]
    rw [show (fun ω => (cluster ω (0 : M.V)).indicator q x) =
        (fun ω => q x * {ω' : Config M.V | x ∈ cluster ω' (0 : M.V)}.indicator
          (fun _ => (1 : ℝ)) ω) from funext hpt]
    rw [integral_const_mul, integral_indicator_const (1 : ℝ) (measurableSet_cluster_mem 0 x),
      smul_eq_mul, mul_one]
    have hset : {ω : Config M.V | x ∈ cluster ω (0 : M.V)} =
        {ω : Config M.V | Connects ω (0 : M.V) x} := by
      ext ω
      exact mem_cluster_iff
    rw [hset]
    rfl
  · intro x _
    refine Integrable.of_bound
      (Measurable.indicator measurable_const (measurableSet_cluster_mem 0 x)).aestronglyMeasurable
      |q x| ?_
    filter_upwards with ω
    by_cases h : x ∈ cluster ω (0 : M.V) <;> simp [h]

/-- Every finite truncation is continuous on positive compact radius intervals, with
finiteness required only at the common larger endpoint. -/
theorem continuousOn_integral_sMomentTrunc_cutLaw (q : M.V → ℝ) (A : Finset M.V)
    {a b c : ℝ} (ha : 0 < a) (hbc : b < c) (htop : M.cutMoment 1 c ≠ ⊤) :
    ContinuousOn (fun r => ∫ ω, sMomentTrunc q 0 A ω ∂(M.cutLaw r)) (Set.Icc a b) := by
  have hmass : M.cutMassAt c (0 : M.V) ≠ ⊤ := by
    rwa [M.cutMassAt_zero_eq_cutMoment]
  intro x hx
  have hcont : ContinuousAt (fun r => ∫ ω, sMomentTrunc q 0 A ω ∂(M.cutLaw r)) x := by
    rw [show (fun r => ∫ ω, sMomentTrunc q 0 A ω ∂(M.cutLaw r)) =
        (fun r => ∑ z ∈ A, q z * M.cutTwoPoint r 0 z) from by
      funext r
      exact integral_sMomentTrunc_eq_sum_cutTwoPoint M q A r]
    induction A using Finset.induction_on with
    | empty => simpa using (continuousAt_const : ContinuousAt (fun _ : ℝ => (0 : ℝ)) x)
    | @insert z T hz ih =>
      simp only [Finset.sum_insert hz]
      exact (continuousAt_const.mul (M.continuousAt_cutLaw_conn (ha.trans_le hx.1)
        (hx.2.trans_lt hbc) hmass z)).add ih
  exact hcont.continuousWithinAt

/-- The untruncated spatial Russo package on a set with an arbitrary common right
bound.  The corner set is handled inside the proof; it is not an input hypothesis. -/
theorem exists_spatialFluxLimitENN_package_of_rightBound :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ {I : Set ℝ} {a b c : ℝ}, (∀ r ∈ I, R ≤ r) →
      (∀ r ∈ I, r ≤ c) → Set.uIcc a b ⊆ I →
      ∀ (A : ℕ → Finset M.V), Monotone A → (∀ x : M.V, ∃ n, x ∈ A n) →
      ∀ (q : M.V → ℝ), (∀ x, 0 ≤ q x) →
      ∀ (S : ℕ → Finset (Sym2 M.V)), Monotone S → (∀ e : Sym2 M.V, ∃ n, e ∈ S n) →
      M.cutMoment 1 c ≠ ⊤ →
      (∫⁻ ω, spatialMomentENN q 0 ω ∂(M.cutLaw c)) ≠ ⊤ → a ≤ b → b < c →
      IntervalIntegrable (fun r => (spatialFluxLimitENN A q 0 M.cutProb M.cutEdgeDeriv r).toReal)
        volume a b ∧
      ((∫ r in a..b, (spatialFluxLimitENN A q 0 M.cutProb M.cutEdgeDeriv r).toReal)
        = (∫⁻ ω, spatialMomentENN q 0 ω ∂(M.cutLaw b)).toReal
          - (∫⁻ ω, spatialMomentENN q 0 ω ∂(M.cutLaw a)).toReal) ∧
      ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Set.Ioo a b →
        HasDerivAt (fun r => (∫⁻ ω, spatialMomentENN q 0 ω ∂(M.cutLaw r)).toReal)
          (spatialFluxLimitENN A q 0 M.cutProb M.cutEdgeDeriv x).toReal x := by
  obtain ⟨R, hR1, hR⟩ := exists_pivotalRate_bound_of_rightBound M
  refine ⟨R, hR1, ?_⟩
  intro I a b c hRI hIc hsub A hAmono hA q hq S hSmono hS htop hfull hab hbc
  have haI : a ∈ I := hsub Set.left_mem_uIcc
  have hcpos : 0 < c := by linarith [hRI a haI, hIc a haI]
  have hDc : (0 : ℝ) ≤ (M.betaCrit : ℝ) * 2 * ((M.ball c).ncard : ℝ) := by positivity
  have hDwin : ∀ r ∈ I, ((M.betaCrit : ℝ) * (-(deriv M.K r))) * ((M.ball r).ncard : ℝ)
      ≤ (M.betaCrit : ℝ) * 2 * ((M.ball c).ncard : ℝ) :=
    fun r hr => hR c r (hRI r hr) (hIc r hr)
  have hposI : ∀ r ∈ I, 0 < r := fun r hr => by linarith [hRI r hr]
  have hbint : ∀ n, IntervalIntegrable
      (pivotalWeightOf (V := M.V) 0 (∑ x ∈ A n, |q x|) M.cutProb M.cutEdgeDeriv) volume a b :=
    fun n => M.intervalIntegrable_pivotalWeightOf_of_rightBound hsub hposI hIc hcpos
      hDc hDwin htop (A n) q
  have hvol : ∀ r ∈ I, (∫⁻ ω, clusterVol ω (0 : M.V) ∂(M.cutLaw r)) ≠ ⊤ :=
    M.cutVolume_ne_top_of_rightBound (I := I) (c := c) hIc hposI hcpos htop
  have hvol' : ∀ r ∈ I, (∫⁻ ω, clusterVol ω (0 : M.V) ∂(edgeMeasure (M.cutProb r))) ≠ ⊤ := by
    intro r hr
    rw [← M.cutLaw_eq_edgeMeasure r]
    exact hvol r hr
  have hdeg : ∀ r ∈ I, ∀ x : M.V, ∀ u : Finset (Sym2 M.V),
      ∑ e ∈ u, |M.cutEdgeDeriv r e| *
        (@ite ℝ (x ∈ e)
          (@Sym2.Mem.decidable M.V (fun a b => Classical.propDecidable (a = b)) x e)
          (1 : ℝ) 0) ≤
        (M.betaCrit : ℝ) * 2 * ((M.ball c).ncard : ℝ) := by
    intro r hr x u
    rw [show (∑ e ∈ u, |M.cutEdgeDeriv r e| *
          (@ite ℝ (x ∈ e)
            (@Sym2.Mem.decidable M.V (fun a b => Classical.propDecidable (a = b)) x e)
            (1 : ℝ) 0))
        = ∑ e ∈ u, |M.cutEdgeDeriv r e| *
          (@ite ℝ (x ∈ e)
            (@Sym2.Mem.decidable M.V (fun a b => Fintype.decidablePiFintype a b) x e)
            (1 : ℝ) 0) from by
      refine Finset.sum_congr rfl fun e _ => ?_
      exact congrArg (fun t => |M.cutEdgeDeriv r e| * t)
        (CutoffFlux.ite_inst_irrel _ _ (1 : ℝ) 0)]
    exact (M.weight_incident_le (hposI r hr) x u).trans (hDwin r hr)
  have hdom : ∀ n, ∀ r ∈ I, Summable fun e : Sym2 M.V =>
      |M.cutEdgeDeriv r e| * (2 * max (∑ x ∈ A n, |q x|) 0 *
        (edgeMeasure (M.cutProb r)).real {ω : Config M.V | e ∈ touchSet ω 0}) := by
    intro n r hr
    have hbase := summable_abs_weight_touch (o := (0 : M.V))
      (edgeMeasure (M.cutProb r)) (M.cutEdgeDeriv r)
      (D := (M.betaCrit : ℝ) * 2 * ((M.ball c).ncard : ℝ)) hDc (hdeg r hr) (hvol' r hr)
    refine (hbase.mul_left (2 * max (∑ x ∈ A n, |q x|) 0)).congr fun e => ?_
    ring
  have hconv : ∀ n, ∀ r ∈ I, Tendsto (fun k => windowFluxOf (0 : M.V)
      (sMomentTrunc q 0 (A n)) S M.cutProb M.cutEdgeDeriv k r) atTop
      (𝓝 (infFluxOf (sMomentTrunc q 0 (A n)) M.cutProb M.cutEdgeDeriv r)) := by
    intro n r hr
    have hbound' : ∀ ω, |sMomentTrunc (V := M.V) q 0 (A n) ω|
        ≤ max (∑ x ∈ A n, |q x|) 0 :=
      fun ω => (abs_sMomentTrunc_le q 0 (A n) ω).trans (le_max_left _ _)
    simpa only [windowFluxOf, infFluxOf] using
      tendsto_windowFlux (edgeMeasure (M.cutProb r)) S (le_max_right _ 0) hbound'
        (measurable_sMomentTrunc q 0 (A n)) (sMomentTrunc_dep q 0 (A n))
        (fun ω => tendsto_sMomentTrunc_cutConfig S hSmono hS q 0 (A n) ω)
        (M.cutEdgeDeriv r) (hdom n r hr)
  have hmeas : ∀ n, ∀ k, AEStronglyMeasurable (windowFluxOf (0 : M.V) (sMomentTrunc q 0 (A n))
      S M.cutProb M.cutEdgeDeriv k) volume :=
    fun n k => M.aeStronglyMeasurable_windowFluxOf_cutFun 0 (sMomentTrunc q 0 (A n)) S k
  have hint : ∀ n, IntervalIntegrable (fun r =>
      infFluxOf (sMomentTrunc q 0 (A n)) M.cutProb M.cutEdgeDeriv r) volume a b := by
    intro n
    exact I58Source.intervalIntegrable_infFluxOf M.cutProb M.cutEdgeDeriv S
      (Finset.sum_nonneg fun x _ => abs_nonneg (q x)) (abs_sMomentTrunc_le q 0 (A n))
      (measurable_sMomentTrunc q 0 (A n)) (sMomentTrunc_dep q 0 (A n)) hsub (hconv n) (hmeas n)
      (hdom n) (hbint n)
  have hsum : ∀ n, ∀ r ∈ I, Summable fun e : Sym2 M.V => M.cutEdgeDeriv r e *
      pivotalFlux (edgeMeasure (M.cutProb r)) (sMomentTrunc q 0 (A n)) e := by
    intro n r hr
    have hm : (0 : ℝ) ≤ ∑ x ∈ A n, |q x| := Finset.sum_nonneg fun x _ => abs_nonneg (q x)
    have hterm : ∀ e : Sym2 M.V, |M.cutEdgeDeriv r e *
        pivotalFlux (edgeMeasure (M.cutProb r)) (sMomentTrunc q 0 (A n)) e| ≤
        |M.cutEdgeDeriv r e| * (2 * max (∑ x ∈ A n, |q x|) 0 *
          (edgeMeasure (M.cutProb r)).real {ω : Config M.V | e ∈ touchSet ω 0}) := by
      intro e
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      simpa only [max_eq_left hm] using
        (I58Source.abs_pivotalFlux_le (μ := edgeMeasure (M.cutProb r)) hm
          (abs_sMomentTrunc_le q 0 (A n)) (measurable_sMomentTrunc q 0 (A n))
          (sMomentTrunc_dep q 0 (A n)) e)
    exact (Summable.of_nonneg_of_le (fun e => abs_nonneg (M.cutEdgeDeriv r e *
      pivotalFlux (edgeMeasure (M.cutProb r)) (sMomentTrunc q 0 (A n)) e)) hterm (hdom n r hr)).of_abs
  have hnn : ∀ n, ∀ r ∈ Set.Icc a b, 0 ≤
      infFluxOf (sMomentTrunc q 0 (A n)) M.cutProb M.cutEdgeDeriv r := by
    intro n r hr
    have hrI : r ∈ I := hsub (Set.Icc_subset_uIcc hr)
    exact infFluxOf_sMomentTrunc_nonneg hq 0 M.cutProb M.cutEdgeDeriv r
      (fun e => M.cutEdgeDeriv_nonneg (M.neg_deriv_K_nonneg (hposI r hrI)) e) (A n)
  have hmono : ∀ r ∈ Set.Icc a b, Monotone fun n =>
      infFluxOf (sMomentTrunc q 0 (A n)) M.cutProb M.cutEdgeDeriv r := by
    intro r hr m n hmn
    have hrI : r ∈ I := hsub (Set.Icc_subset_uIcc hr)
    exact infFluxOf_sMomentTrunc_mono hq 0 M.cutProb M.cutEdgeDeriv r
      (fun e => M.cutEdgeDeriv_nonneg (M.neg_deriv_K_nonneg (hposI r hrI)) e)
      (hAmono hmn) (hsum m r hrI) (hsum n r hrI)
  have hpq : ∀ r ∈ Set.Icc a b, ∀ e, M.cutProb r e ≤ M.cutProb c e := by
    intro r hr e
    have hrI : r ∈ I := hsub (Set.Icc_subset_uIcc hr)
    exact M.cutProb_mono (hposI r hrI) hcpos (hIc r hrI) e
  have hfull' : (∫⁻ ω, spatialMomentENN q 0 ω ∂(edgeMeasure (M.cutProb c))) ≠ ⊤ := by
    simpa only [M.cutLaw_eq_edgeMeasure] using hfull
  have hId : ∀ x ∈ Set.Icc a b, ∀ n,
      (∫ r in a..x, infFluxOf (sMomentTrunc q 0 (A n)) M.cutProb M.cutEdgeDeriv r)
      = (∫ ω, sMomentTrunc q 0 (A n) ω ∂(edgeMeasure (M.cutProb x)))
        - (∫ ω, sMomentTrunc q 0 (A n) ω ∂(edgeMeasure (M.cutProb a))) := by
    intro x hx n
    let C : Set ℝ := M.cornerRadii ∩ Set.Icc a b
    have hC : C.Finite := by
      simpa only [C] using Orchestration.SmwywszgoM5.finite_cornerRadii_inter_Icc M a b
    have hapos : 0 < a := by linarith [hRI a haI]
    have hcont : ContinuousOn
        (fun r => ∫ ω, sMomentTrunc q 0 (A n) ω ∂(edgeMeasure (M.cutProb r)))
        (Set.Icc a b) := by
      simpa only [M.cutLaw_eq_edgeMeasure] using
        continuousOn_integral_sMomentTrunc_cutLaw M q (A n) hapos hbc htop
    apply Orchestration.SmwywszgoM5.integral_eq_sub_of_offCorner hab hC (hint n) hcont ?_ x hx
    intro u v hau huv hvb hOff y hy
    have huvle : u ≤ v := huv.le
    have hsubUV : Set.uIcc u v ⊆ I := by
      rw [Set.uIcc_of_le huvle]
      intro r hr
      apply hsub
      exact Set.Icc_subset_uIcc ⟨hau.trans hr.1, hr.2.trans hvb⟩
    have hsubUY : Set.uIcc u y ⊆ Set.Icc u v := by
      rw [Set.uIcc_of_le hy.1]
      exact Set.Icc_subset_Icc le_rfl hy.2
    have hposUV : ∀ r ∈ Set.Icc u v, 0 < r := by
      intro r hr
      exact hposI r (hsubUV (Set.Icc_subset_uIcc hr))
    have hIcUV : ∀ r ∈ Set.Icc u v, r ≤ c := by
      intro r hr
      exact hIc r (hsubUV (Set.Icc_subset_uIcc hr))
    have hcornerUV : ∀ r ∈ Set.Icc u v, r ∉ M.cornerRadii := by
      intro r hr hrcorner
      have hmem : r ∈ Set.Icc u v ∩ C :=
        ⟨hr, hrcorner, hau.trans hr.1, hr.2.trans hvb⟩
      rw [hOff] at hmem
      exact hmem
    have hDwinUV : ∀ r ∈ Set.Icc u v,
        ((M.betaCrit : ℝ) * (-(deriv M.K r))) * ((M.ball r).ncard : ℝ)
          ≤ (M.betaCrit : ℝ) * 2 * ((M.ball c).ncard : ℝ) := by
      intro r hr
      exact hDwin r (hsubUV (Set.Icc_subset_uIcc hr))
    have hintUY : IntervalIntegrable
        (pivotalWeightOf (V := M.V) 0 (∑ x ∈ A n, |q x|) M.cutProb M.cutEdgeDeriv)
        volume u y := by
      refine (hbint n).mono_set ?_
      rw [Set.uIcc_of_le hy.1, Set.uIcc_of_le hab]
      exact Set.Icc_subset_Icc hau (hy.2.trans hvb)
    have hIdx := M.intervalIntegral_infFlux_sMomentTrunc_of_topMoment (A n) q S hSmono hS
      hsubUY hposUV hcornerUV hIcUV hcpos hDc hDwinUV htop hintUY (hmeas n)
    simpa only [M.cutLaw_eq_edgeMeasure] using hIdx
  have hder := ae_hasDerivAt_toReal_spatialMomentENN_of_monotone_flux hAmono hA hq 0
    M.cutProb M.cutEdgeDeriv hab (M.cutProb c) hpq hfull' hint hId hnn hmono
  simpa only [M.cutLaw_eq_edgeMeasure] using hder

/-- Compact AC/FTC for the actual second displacement moment on arbitrary intervals
of a positive tail.  Both moment inputs are discharged by subcritical first-moment
sharpness. -/
theorem exists_secondDisplacementMoment_ac_flux_of_subcritical_first
    (hβ : 0 < M.betaCrit)
    (hsub : ∀ β : ℝ≥0, β < M.betaCrit →
      (∫⁻ ω, clusterVol ω (0 : M.V) ∂(M.law β)) ≠ ⊤) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ {I : Set ℝ} {a b c : ℝ}, (∀ r ∈ I, R ≤ r) →
      (∀ r ∈ I, r ≤ c) → Set.uIcc a b ⊆ I →
      ∀ (A : ℕ → Finset M.V), Monotone A → (∀ x : M.V, ∃ n, x ∈ A n) →
      ∀ (S : ℕ → Finset (Sym2 M.V)), Monotone S → (∀ e : Sym2 M.V, ∃ n, e ∈ S n) →
      ∀ (u : Fin M.d → ℝ), a ≤ b → b < c →
      AbsolutelyContinuousOnInterval (fun r => (M2.displacementMoment M 1 r u).toReal) a b ∧
      IntervalIntegrable (fun r => (spatialFluxLimitENN A
        (fun z : M.V => M2.dot (toVec z) u ^ 2) 0 M.cutProb M.cutEdgeDeriv r).toReal)
        volume a b ∧
      ((∫ r in a..b, (spatialFluxLimitENN A (fun z : M.V => M2.dot (toVec z) u ^ 2)
          0 M.cutProb M.cutEdgeDeriv r).toReal)
        = (M2.displacementMoment M 1 b u).toReal
          - (M2.displacementMoment M 1 a u).toReal) ∧
      ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Set.Ioo a b →
        HasDerivAt (fun r => (M2.displacementMoment M 1 r u).toReal)
          (spatialFluxLimitENN A (fun z : M.V => M2.dot (toVec z) u ^ 2)
            0 M.cutProb M.cutEdgeDeriv x).toReal x := by
  obtain ⟨R, hR1, hR⟩ := exists_spatialFluxLimitENN_package_of_rightBound M
  refine ⟨R, hR1, ?_⟩
  intro I a b c hRI hIc hsubI A hAmono hA S hSmono hS u hab hbc
  have haI : a ∈ I := hsubI Set.left_mem_uIcc
  have hcpos : 0 < c := by linarith [hRI a haI, hIc a haI]
  have htop : M.cutMoment 1 c ≠ ⊤ :=
    cutMoment_ne_top_of_subcritical_first M hβ hsub hcpos 1
  have hfull : (∫⁻ ω, spatialMomentENN (fun z : M.V => M2.dot (toVec z) u ^ 2)
      0 ω ∂(M.cutLaw c)) ≠ ⊤ := by
    have hdisp := M.displacementMoment_one_ne_top_of_subcritical_first hβ hsub hcpos u
    rw [M2.displacementMoment_eq_spatialMomentENN] at hdisp
    simpa only [Nat.mul_one] using hdisp
  have hmain := hR hRI hIc hsubI A hAmono hA
    (fun z : M.V => M2.dot (toVec z) u ^ 2) (fun z => sq_nonneg (M2.dot (toVec z) u))
    S hSmono hS htop hfull hab hbc
  have hprim : ∀ x ∈ Set.uIcc a b, (M2.displacementMoment M 1 x u).toReal =
      (M2.displacementMoment M 1 a u).toReal +
        ∫ r in a..x, (spatialFluxLimitENN A (fun z : M.V => M2.dot (toVec z) u ^ 2)
          0 M.cutProb M.cutEdgeDeriv r).toReal := by
    intro x hx
    have hxU : x ∈ Set.uIcc a b := hx
    rw [Set.uIcc_of_le hab] at hx
    have hsubx : Set.uIcc a x ⊆ I := (Set.uIcc_subset_uIcc_left hxU).trans hsubI
    have hxmain := hR hRI hIc hsubx A hAmono hA
      (fun z : M.V => M2.dot (toVec z) u ^ 2) (fun z => sq_nonneg (M2.dot (toVec z) u))
      S hSmono hS htop hfull hx.1 (hx.2.trans_lt hbc)
    have hid := hxmain.2.1
    change (∫ r in a..x, (spatialFluxLimitENN A (fun z : M.V => M2.dot (toVec z) u ^ 2)
        0 M.cutProb M.cutEdgeDeriv r).toReal) =
      (M2.displacementMoment M 1 x u).toReal - (M2.displacementMoment M 1 a u).toReal at hid
    linarith
  exact ⟨Orchestration.Smwyvlg99M1.absolutelyContinuousOnInterval_of_eq_add_integral
    hmain.1 hprim, hmain⟩

/-- Source-faithful global I.5.8: compact AC and interval FTC on arbitrary tail
windows, with the literal normalized four-term derivative and sharp source bracket a.e. -/
theorem exists_ac_and_ae_hasDerivAt_secondDisplacementMoment_i58_of_subcritical_first
    (hβ : 0 < M.betaCrit)
    (hsub : ∀ β : ℝ≥0, β < M.betaCrit →
      (∫⁻ ω, clusterVol ω (0 : M.V) ∂(M.law β)) ≠ ⊤) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ {I : Set ℝ} {a b c : ℝ}, (∀ r ∈ I, R ≤ r) →
      (∀ r ∈ I, r ≤ c) → Set.uIcc a b ⊆ I →
      ∀ (A : ℕ → Finset M.V), Monotone A → (∀ x : M.V, ∃ n, x ∈ A n) →
      ∀ (S : ℕ → Finset (Sym2 M.V)), Monotone S → (∀ e : Sym2 M.V, ∃ n, e ∈ S n) →
      ∀ (u : Fin M.d → ℝ), a ≤ b → b < c →
      AbsolutelyContinuousOnInterval (fun r => (M2.displacementMoment M 1 r u).toReal) a b ∧
      IntervalIntegrable (fun r => (spatialFluxLimitENN A
        (fun z : M.V => M2.dot (toVec z) u ^ 2) 0 M.cutProb M.cutEdgeDeriv r).toReal)
        volume a b ∧
      ((∫ r in a..b, (spatialFluxLimitENN A (fun z : M.V => M2.dot (toVec z) u ^ 2)
          0 M.cutProb M.cutEdgeDeriv r).toReal)
        = (M2.displacementMoment M 1 b u).toReal
          - (M2.displacementMoment M 1 a u).toReal) ∧
      ∃ C : ℝ, 0 ≤ C ∧ (∀ v : Fin M.d → ℝ, M2.dot v u ^ 2 ≤ C * M.S.ρ v ^ 2) ∧
      ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Set.Ioo a b →
        HasDerivAt (fun r => (M2.displacementMoment M 1 r u).toReal)
          ((M.betaCrit : ℝ) * |deriv M.K x| *
            ((∑ y ∈ (M.finite_ball x).toFinset,
              ∫ ω, sixTermA (fun _ => 1) u y ω ∂(M.cutLaw x)) +
            2 * (∑ y ∈ (M.finite_ball x).toFinset,
              ∫ ω, sixTermC (fun _ => 1) u y ω ∂(M.cutLaw x)) -
            2 * (∑ y ∈ (M.finite_ball x).toFinset,
              I58Covariance.SourceModelData.crossT3 M x u y) -
            4 * (∑ y ∈ (M.finite_ball x).toFinset,
              I58Covariance.SourceModelData.crossT4 M x u y))) x ∧
        |((∑ y ∈ (M.finite_ball x).toFinset,
              ∫ ω, sixTermA (fun _ => 1) u y ω ∂(M.cutLaw x)) +
            2 * (∑ y ∈ (M.finite_ball x).toFinset,
              ∫ ω, sixTermC (fun _ => 1) u y ω ∂(M.cutLaw x)) -
            2 * (∑ y ∈ (M.finite_ball x).toFinset,
              I58Covariance.SourceModelData.crossT3 M x u y) -
            4 * (∑ y ∈ (M.finite_ball x).toFinset,
              I58Covariance.SourceModelData.crossT4 M x u y)) -
          (2 * ((M.ball x).ncard : ℝ) * (M.cutMoment 1 x).toReal *
              (M2.displacementMoment M 1 x u).toReal +
            (M.cutMoment 1 x).toReal ^ 2 *
              ∑ y ∈ (M.finite_ball x).toFinset, dotR u y ^ 2)| ≤
          3 * (C * x ^ 2) * (∫⁻ ω, clusterVol ω 0 ^ 2 * clusterVolIn ω 0 (M.ball x)
            ∂(M.cutLaw x)).toReal +
          6 * (∫⁻ ω, clusterVol ω 0 * clusterVolIn ω 0 (M.ball x) *
            spatialMomentENN (fun y => dotR u y ^ 2) 0 ω ∂(M.cutLaw x)).toReal := by
  obtain ⟨R, hR1, hR⟩ := exists_secondDisplacementMoment_ac_flux_of_subcritical_first M hβ hsub
  refine ⟨R, hR1, ?_⟩
  intro I a b c hRI hIc hsubI A hAmono hA S hSmono hS u hab hbc
  obtain ⟨C, hC, hCle⟩ := M.exists_directional_sq_le_srcNorm u
  rcases hR hRI hIc hsubI A hAmono hA S hSmono hS u hab hbc with
    ⟨hAC, hInt, hIntegrated, hDer⟩
  refine ⟨hAC, hInt, hIntegrated, C, hC, hCle, ?_⟩
  filter_upwards [hDer] with x hx
  intro hxab
  have hxI : x ∈ I := hsubI (Set.Icc_subset_uIcc (Set.Ioo_subset_Icc_self hxab))
  have hxpos : 0 < x := by linarith [hRI x hxI]
  have h1x : M.cutMoment 1 x ≠ ⊤ := cutMoment_ne_top_of_subcritical_first M hβ hsub hxpos 1
  have hcoef : 0 ≤ (M.betaCrit : ℝ) * (-(deriv M.K x)) :=
    mul_nonneg M.betaCrit.coe_nonneg (M.neg_deriv_K_nonneg hxpos)
  have hderiv := hx hxab
  have hraw : HasDerivAt (fun r => (M2.displacementMoment M 1 r u).toReal)
      ((M.betaCrit : ℝ) * (-(deriv M.K x)) *
        ((∑ y ∈ (M.finite_ball x).toFinset,
          ∫ ω, sixTermA (fun _ => 1) u y ω ∂(M.cutLaw x)) +
        2 * (∑ y ∈ (M.finite_ball x).toFinset,
          ∫ ω, sixTermC (fun _ => 1) u y ω ∂(M.cutLaw x)) -
        2 * (∑ y ∈ (M.finite_ball x).toFinset,
          I58Covariance.SourceModelData.crossT3 M x u y) -
        4 * (∑ y ∈ (M.finite_ball x).toFinset,
          I58Covariance.SourceModelData.crossT4 M x u y))) x := by
    convert hderiv using 1
    have heq := I58Canonical.Orchestration.SourceModelData.spatialFluxLimitENN_second_eq_fluxB_of_subcritical_first
      M hβ hsub A hAmono hA hxpos u
    rw [heq, ENNReal.toReal_mul,
      ← I58Aggregation.Orchestration.SourceModelData.integral_sourceBall_rawFluxTermB_eq_toReal_fluxB_of_one
        M hxpos.le h1x u,
      I58Aggregation.Orchestration.SourceModelData.integral_sourceBall_rawFluxTermB_eq_four_of_one
        M hxpos.le h1x u,
      ENNReal.toReal_ofReal hcoef]
  rw [← abs_of_nonpos (M.deriv_K_nonpos hxpos)] at hraw
  exact ⟨hraw, I58Normalized.Orchestration.SourceModelData.abs_sourceBall_four_sub_i58_leading_le_sourceErrors
    M u hxpos.le hC hCle h1x⟩

end Orchestration.SourceModelData
end PercLib.CriticalLRP.I58GlobalAC

end
