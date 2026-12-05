/- Compact-window bounds and off-corner integration for higher moments. -/
module

public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.Russo.Insertion
public import PercLib.CriticalLRP.Analysis.Cutoff.SecondMoment.Integrated.LocalFTC

/-!
# Higher-moment integrated Russo analysis: WindowMajorant.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Topology BigOperators

namespace PercLib.CriticalLRP.HigherMomentRusso

open Orchestration

variable (M : SourceModelData)

attribute [local instance] Classical.propDecidable

/-- The finite excluded-moment bound on the higher Russo mass. -/
theorem rhsMass_le_window (p : ℕ) (_hp : 1 ≤ p) (r : ℝ)
    (h1 : M.cutMassAt r (0 : M.V) ≠ ⊤) :
    rhsMass M p r ≤ (2 : ℝ≥0∞) ^ (p + 1) *
      (((M.ball r).ncard : ℝ≥0∞) * M.cutMoment (p + 1) r) := by
  rw [rhsMass_eq_excludedSum M p r h1]
  calc
    excludedSum M p r ≤ ∑ ℓ ∈ Finset.range p, (p.choose ℓ : ℝ≥0∞) *
        (((M.ball r).ncard : ℝ≥0∞) * (2 * M.cutMoment (p + 1) r)) := by
      apply Finset.sum_le_sum
      intro ℓ hℓ
      exact mul_le_mul_of_nonneg_left (excludedMoment_le M p r hℓ) (by positivity)
    _ = (∑ ℓ ∈ Finset.range p, (p.choose ℓ : ℝ≥0∞)) *
        (((M.ball r).ncard : ℝ≥0∞) * (2 * M.cutMoment (p + 1) r)) := by
      rw [Finset.sum_mul]
    _ ≤ (2 : ℝ≥0∞) ^ p * (((M.ball r).ncard : ℝ≥0∞) *
        (2 * M.cutMoment (p + 1) r)) := by
      have hnat : ∑ ℓ ∈ Finset.range p, p.choose ℓ ≤ 2 ^ p := by
        have h := Nat.sum_range_choose p
        rw [Finset.sum_range_succ] at h
        omega
      have hle : (∑ ℓ ∈ Finset.range p, (p.choose ℓ : ℝ≥0∞)) ≤ (2 : ℝ≥0∞) ^ p := by
        exact_mod_cast hnat
      exact mul_le_mul_of_nonneg_right hle (by positivity)
    _ = (2 : ℝ≥0∞) ^ (p + 1) * (((M.ball r).ncard : ℝ≥0∞) *
        M.cutMoment (p + 1) r) := by ring

/-- Restricted measurability of the higher Russo RHS on a radius window. -/
theorem aeStronglyMeasurable_rhsScalar_restrict (p : ℕ) {a b : ℝ}
    (S : ℕ → Finset (Sym2 M.V))
    (hconv : ∀ t ∈ Set.Ioc a b, Tendsto (fun n => windowFlux M p (S n) t) atTop
      (𝓝 (rhsScalar M p t))) :
    AEStronglyMeasurable (rhsScalar M p) (volume.restrict (Set.Ioc a b)) := by
  have hlim : rhsScalar M p =ᵐ[volume.restrict (Set.Ioc a b)]
      fun t => liminf (fun n => windowFlux M p (S n) t) atTop := by
    refine (ae_restrict_mem measurableSet_Ioc).mono fun t ht => ?_
    exact (hconv t ht).liminf_eq.symm
  exact (Measurable.liminf fun n =>
    measurable_windowFlux M p (S n)).aestronglyMeasurable.congr hlim.symm

/-- The higher Russo RHS is interval integrable on a compact positive window. -/
theorem intervalIntegrable_rhsScalar (p : ℕ) {a b C : ℝ} (hp : 1 ≤ p)
    (hab : a ≤ b) (_ha : 0 < a)
    (hmeas : AEStronglyMeasurable (rhsScalar M p) (volume.restrict (Set.uIoc a b)))
    (hC0 : 0 ≤ C) (hC : ∀ r ∈ Set.Icc a b, |M.coeffRHS r| ≤ C)
    (hfin : M.cutMoment (p + 2) b ≠ ⊤) :
    IntervalIntegrable (rhsScalar M p) volume a b := by
  let D : ℝ≥0∞ := (2 : ℝ≥0∞) ^ (p + 1) *
    (((M.ball b).ncard : ℝ≥0∞) * M.cutMoment (p + 1) b)
  have hmom : M.cutMoment (p + 1) b ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (cutMoment_mono_order M (p + 1) (p + 2) (by omega) b)
  have hDne : D ≠ ⊤ := by
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top (by norm_num))
      (ENNReal.mul_ne_top (by simp) hmom)
  have hDreal : D.toReal = (2 : ℝ) ^ (p + 1) *
      (((M.ball b).ncard : ℝ) * (M.cutMoment (p + 1) b).toReal) := by
    simp only [D, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
      ENNReal.toReal_natCast]
  have hbound : ∀ r ∈ Set.Icc a b, ‖rhsScalar M p r‖ ≤ C * D.toReal := by
    intro r hr
    have hfr : M.cutMoment (p + 2) r ≠ ⊤ :=
      ne_top_of_le_ne_top hfin (M.cutMoment_monotone (p + 2) hr.2)
    have h1 : M.cutMassAt r (0 : M.V) ≠ ⊤ := cutMassAt_ne_top_of_cutMoment_add_two M p r hfr
    have hcard : ((M.ball r).ncard : ℝ≥0∞) ≤ ((M.ball b).ncard : ℝ≥0∞) := by
      exact_mod_cast Set.ncard_le_ncard (fun y hy => le_trans hy hr.2)
        (PercLib.CriticalLRP.BallAverage.ball_finite M b)
    have hm : rhsMass M p r ≤ D := by
      calc
        rhsMass M p r ≤ (2 : ℝ≥0∞) ^ (p + 1) *
            (((M.ball r).ncard : ℝ≥0∞) * M.cutMoment (p + 1) r) := rhsMass_le_window M p hp r h1
        _ ≤ D := by
          dsimp only [D]
          gcongr
          exact M.cutMoment_monotone (p + 1) hr.2
    have hmul : |M.coeffRHS r| * (rhsMass M p r).toReal ≤ C * D.toReal := by
      exact mul_le_mul (hC r hr) (ENNReal.toReal_mono hDne hm)
        ENNReal.toReal_nonneg hC0
    calc
      ‖rhsScalar M p r‖ = |M.coeffRHS r| * (rhsMass M p r).toReal := by
        rw [rhsScalar, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ (rhsMass M p r).toReal)]
      _ ≤ _ := hmul
  refine IntervalIntegrable.mono_fun' (f := rhsScalar M p) (g := fun _ => C * D.toReal)
    intervalIntegrable_const hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with r hr
  rw [Set.uIoc_of_le hab] at hr
  exact hbound r ⟨le_of_lt hr.1, hr.2⟩

/-- A windowed pivotal flux is below its envelope mean. -/
theorem pivotalFlux_cutFun_volPow_le_integral_envelope (p : ℕ) (r : ℝ) (_hr : 0 < r)
    (hfin : M.cutMoment (p + 2) r ≠ ⊤) (S : Finset (Sym2 M.V)) (e : Sym2 M.V) :
    pivotalFlux (M.cutLaw r) (cutFun S (volPow M p)) e ≤
      ∫ ω, envelope M p r e ω ∂(M.cutLaw r) := by
  have h1 : M.cutMassAt r (0 : M.V) ≠ ⊤ := cutMassAt_ne_top_of_cutMoment_add_two M p r hfin
  apply integral_mono_ae (integrable_flipDiff_cutFun_volPow M p r h1 hfin S e)
    (integrable_envelope M p r h1 hfin e)
  filter_upwards [ae_abs_flipDiff_cutFun_volPow_le_envelope M p r h1 S e] with ω hω
  exact le_trans (le_abs_self _) hω

/-- Uniform majorant for all finite-window higher fluxes on a compact window. -/
theorem windowFlux_le_majorant (p : ℕ) {a b C : ℝ} (ha : 0 < a) (_hab : a ≤ b)
    (hfin : M.cutMoment (p + 2) b ≠ ⊤) (hC0 : 0 ≤ C)
    (hC : ∀ r ∈ Set.Icc a b, |M.coeffRHS r| ≤ C) (S : ℕ → Finset (Sym2 M.V)) :
    ∀ n, ∀ t ∈ Set.Ioc a b, windowFlux M p (S n) t ≤
      2 * (rhsScalar M p t + (2 : ℝ) ^ p * C * (M.cutMoment (p + 2) b).toReal) := by
  intro n t ht
  have ht0 : 0 < t := lt_trans ha ht.1
  have htI : t ∈ Set.Icc a b := ⟨le_of_lt ht.1, ht.2⟩
  have hft : M.cutMoment (p + 2) t ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (M.cutMoment_monotone (p + 2) ht.2)
  have h1 : M.cutMassAt t (0 : M.V) ≠ ⊤ := cutMassAt_ne_top_of_cutMoment_add_two M p t hft
  have hper : ∀ e : Sym2 M.V,
      M.cutEdgeDeriv t e * pivotalFlux (M.cutLaw t) (cutFun (S n) (volPow M p)) e ≤
        |M.cutEdgeDeriv t e| * ∫ ω, envelope M p t e ω ∂(M.cutLaw t) := by
    intro e
    have hcd : 0 ≤ M.cutEdgeDeriv t e := M.cutEdgeDeriv_nonneg (M.neg_deriv_K_nonneg ht0) e
    calc
      _ = |M.cutEdgeDeriv t e| * pivotalFlux (M.cutLaw t) (cutFun (S n) (volPow M p)) e := by
        rw [abs_of_nonneg hcd]
      _ ≤ |M.cutEdgeDeriv t e| * ∫ ω, envelope M p t e ω ∂(M.cutLaw t) :=
        mul_le_mul_of_nonneg_left (pivotalFlux_cutFun_volPow_le_integral_envelope M p t ht0 hft _ e)
          (abs_nonneg _)
  have hstep1 : windowFlux M p (S n) t ≤
      ∑' e : Sym2 M.V, |M.cutEdgeDeriv t e| * ∫ ω, envelope M p t e ω ∂(M.cutLaw t) := by
    rw [windowFlux]
    apply le_trans (Finset.sum_le_sum fun e _ => hper e)
    exact (summable_abs_cutEdgeDeriv_mul_integral_envelope M p t ht0 h1 hft).sum_le_tsum (S n)
      (fun e _ => mul_nonneg (abs_nonneg _) (integral_nonneg fun _ => envelope_nonneg M p t e _))
  have hstep2 := tsum_abs_cutEdgeDeriv_mul_integral_envelope_le M p t ht0 h1 hft
  have htoReal : (rhsMass M p t + (2 : ℝ≥0∞) ^ p * M.cutMoment (p + 2) t).toReal =
      (rhsMass M p t).toReal + (2 : ℝ) ^ p * (M.cutMoment (p + 2) t).toReal := by
    rw [ENNReal.toReal_add (rhsMass_ne_top M p t
      (ne_top_of_le_ne_top hft (cutMoment_mono_order M (p + 1) (p + 2) (by omega) t)))
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top (by norm_num)) hft), ENNReal.toReal_mul]
    simp only [ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  have hcoef : M.coeffRHS t ≤ C := le_trans (le_abs_self _) (hC t htI)
  have hcm : (M.cutMoment (p + 2) t).toReal ≤ (M.cutMoment (p + 2) b).toReal :=
    ENNReal.toReal_mono hfin (M.cutMoment_monotone (p + 2) ht.2)
  have hmul : M.coeffRHS t * (M.cutMoment (p + 2) t).toReal ≤
      C * (M.cutMoment (p + 2) b).toReal :=
    mul_le_mul hcoef hcm ENNReal.toReal_nonneg hC0
  have hstep3 : M.coeffRHS t * (rhsMass M p t + (2 : ℝ≥0∞) ^ p * M.cutMoment (p + 2) t).toReal ≤
      rhsScalar M p t + (2 : ℝ) ^ p * C * (M.cutMoment (p + 2) b).toReal := by
    rw [htoReal, rhsScalar]
    have hpow : M.coeffRHS t * ((2 : ℝ) ^ p * (M.cutMoment (p + 2) t).toReal) ≤
        (2 : ℝ) ^ p * (C * (M.cutMoment (p + 2) b).toReal) := by
      calc
        _ = (2 : ℝ) ^ p * (M.coeffRHS t * (M.cutMoment (p + 2) t).toReal) := by ring
        _ ≤ (2 : ℝ) ^ p * (C * (M.cutMoment (p + 2) b).toReal) := by
          exact mul_le_mul_of_nonneg_left hmul (by positivity)
    linarith
  have hnn : 0 ≤ rhsScalar M p t + (2 : ℝ) ^ p * C * (M.cutMoment (p + 2) b).toReal :=
    add_nonneg (rhsScalar_nonneg M p ht0)
      (mul_nonneg (mul_nonneg (by positivity) hC0) ENNReal.toReal_nonneg)
  calc
    _ ≤ ∑' e : Sym2 M.V, |M.cutEdgeDeriv t e| * ∫ ω, envelope M p t e ω ∂(M.cutLaw t) := hstep1
    _ ≤ M.coeffRHS t * (rhsMass M p t + (2 : ℝ≥0∞) ^ p * M.cutMoment (p + 2) t).toReal := hstep2
    _ ≤ rhsScalar M p t + (2 : ℝ) ^ p * C * (M.cutMoment (p + 2) b).toReal := hstep3
    _ ≤ 2 * (rhsScalar M p t + (2 : ℝ) ^ p * C * (M.cutMoment (p + 2) b).toReal) := by linarith

/-- Interval integrability of the finite-window fluxes and of their common majorant. -/
theorem intervalIntegrable_windowFlux_and_majorant (p : ℕ) {a b C : ℝ} (ha : 0 < a)
    (hab : a ≤ b) (hp : 1 ≤ p) (S : ℕ → Finset (Sym2 M.V)) (hSmono : Monotone S)
    (hSexh : ∀ e : Sym2 M.V, ∃ n, e ∈ S n)
    (hfin : M.cutMoment (p + 2) b ≠ ⊤) (hC0 : 0 ≤ C)
    (hC : ∀ r ∈ Set.Icc a b, |M.coeffRHS r| ≤ C) :
    IntervalIntegrable (fun t => 2 * (rhsScalar M p t +
        (2 : ℝ) ^ p * C * (M.cutMoment (p + 2) b).toReal)) volume a b ∧
      (∀ n, IntervalIntegrable (windowFlux M p (S n)) volume a b) := by
  have hconv : ∀ t ∈ Set.Ioc a b, Tendsto (fun n => windowFlux M p (S n) t) atTop
      (𝓝 (rhsScalar M p t)) := by
    intro t ht
    exact tendsto_windowFlux M p t (lt_trans ha ht.1) S hSmono hSexh
      (ne_top_of_le_ne_top hfin (M.cutMoment_monotone (p + 2) ht.2))
  have hm : AEStronglyMeasurable (rhsScalar M p)
      (volume.restrict (Set.uIoc a b)) := by
    rw [Set.uIoc_of_le hab]
    exact aeStronglyMeasurable_rhsScalar_restrict M p S hconv
  have hbase : IntervalIntegrable (rhsScalar M p) volume a b :=
    intervalIntegrable_rhsScalar M p hp hab ha hm hC0 hC hfin
  have hG : IntervalIntegrable (fun t => 2 * (rhsScalar M p t +
      (2 : ℝ) ^ p * C * (M.cutMoment (p + 2) b).toReal)) volume a b := by
    exact (hbase.add (intervalIntegrable_const
      (c := (2 : ℝ) ^ p * C * (M.cutMoment (p + 2) b).toReal))).const_mul 2
  refine ⟨hG, fun n => ?_⟩
  refine IntervalIntegrable.mono_fun' (f := windowFlux M p (S n))
    (g := fun t => 2 * (rhsScalar M p t + (2 : ℝ) ^ p * C * (M.cutMoment (p + 2) b).toReal))
    hG (measurable_windowFlux M p (S n)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
  rw [Set.uIoc_of_le hab] at ht
  rw [Real.norm_eq_abs, abs_of_nonneg (windowFlux_nonneg_of_pos M p (S n) (lt_trans ha ht.1))]
  exact windowFlux_le_majorant M p ha hab hfin hC0 hC S n t ht

/-- Every higher window flux is nonnegative, with the nonpositive branch zero. -/
theorem windowFlux_nonneg (p : ℕ) (S : Finset (Sym2 M.V)) (r : ℝ) :
    0 ≤ windowFlux M p S r := by
  by_cases hr : 0 < r
  · exact windowFlux_nonneg_of_pos M p S hr
  · have hz : M.cutEdgeDeriv r = fun _ => 0 := by
      funext e
      exact M.cutEdgeDeriv_eq_zero_of_nonpos (le_of_not_gt hr) e
    simp [windowFlux, hz]

/-- One finite-window FTC identity for the higher ordinary moment. -/
theorem integral_windowFlux_eq_sub (p : ℕ) {a b : ℝ} (hwin : M.IsOffCornerWindow a b)
    (S : Finset (Sym2 M.V)) (hint : IntervalIntegrable (windowFlux M p S) volume a b) :
    ∫ t in a..b, windowFlux M p S t = windowMoment M p S b - windowMoment M p S a := by
  obtain ⟨ha, hab, hoff⟩ := hwin
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab ?_ ?_ hint
  · exact continuousOn_of_forall_continuousAt fun x hx =>
      (hasDerivAt_windowMoment M p S (hoff x hx) (lt_of_lt_of_le ha hx.1)).continuousAt
  · intro x hx
    exact hasDerivAt_windowMoment M p S (hoff x (Ioo_subset_Icc_self hx)) (lt_trans ha hx.1)

/-- The integrated higher Russo identity on every off-corner window. -/
theorem integral_rhsScalar_eq_sub_offCorner (p : ℕ) {a b C : ℝ}
    (hwin : M.IsOffCornerWindow a b) (hp : 1 ≤ p)
    (S : ℕ → Finset (Sym2 M.V)) (hSmono : Monotone S)
    (hSexh : ∀ e : Sym2 M.V, ∃ n, e ∈ S n)
    (hfin : M.cutMoment (p + 2) b ≠ ⊤) (hC0 : 0 ≤ C)
    (hC : ∀ r ∈ Set.Icc a b, |M.coeffRHS r| ≤ C) :
    ∀ x ∈ Set.Icc a b, ∫ t in a..x, rhsScalar M p t =
      M.cutMomentReal p x - M.cutMomentReal p a := by
  obtain ⟨ha, hab, hoff⟩ := hwin
  obtain ⟨hG, hWint⟩ := intervalIntegrable_windowFlux_and_majorant M p ha hab hp S hSmono hSexh
    hfin hC0 hC
  have hconv : ∀ t ∈ Set.Ioc a b,Tendsto (fun n => windowFlux M p (S n) t) atTop
      (𝓝 (rhsScalar M p t)) := by
    intro t ht
    exact tendsto_windowFlux M p t (lt_trans ha ht.1) S hSmono hSexh
      (ne_top_of_le_ne_top hfin (M.cutMoment_monotone (p + 2) ht.2))
  have hpfin : ∀ x ∈ Set.Icc a b, M.cutMoment p x ≠ ⊤ := by
    intro x hx
    exact ne_top_of_le_ne_top (ne_top_of_le_ne_top hfin (M.cutMoment_monotone (p + 2) hx.2))
      (cutMoment_mono_order M p (p + 2) (by omega) x)
  intro x hx
  have hwin' : M.IsOffCornerWindow a x :=
    ⟨ha, hx.1, fun r hr => hoff r (Set.Icc_subset_Icc_right hx.2 hr)⟩
  have hGx : IntervalIntegrable (fun t => 2 * (rhsScalar M p t +
      (2 : ℝ) ^ p * C * (M.cutMoment (p + 2) b).toReal)) volume a x := by
    apply hG.mono_set
    rw [uIcc_of_le hx.1, uIcc_of_le hab]
    exact Set.Icc_subset_Icc le_rfl hx.2
  have hWintx : ∀ n, IntervalIntegrable (windowFlux M p (S n)) volume a x := by
    intro n
    exact (hWint n).mono_set (by
      rw [uIcc_of_le hx.1, uIcc_of_le hab]
      exact Set.Icc_subset_Icc le_rfl hx.2)
  refine Orchestration.SourceModelData.intervalIntegral_eq_of_majorant_window_pos
    (F := fun n => windowFlux M p (S n)) (Flim := rhsScalar M p)
    (p := fun n => windowMoment M p (S n) x - windowMoment M p (S n) a)
    (G := fun t => 2 * (rhsScalar M p t + (2 : ℝ) ^ p * C * (M.cutMoment (p + 2) b).toReal))
    (L := M.cutMomentReal p x - M.cutMomentReal p a) hx.1
    (fun n t => windowFlux_nonneg M p (S n) t)
    (fun n => (measurable_windowFlux M p (S n)).aestronglyMeasurable) ?_ hGx
    (fun t ht => hconv t (Set.Ioc_subset_Ioc le_rfl hx.2 ht))
    (fun n => integral_windowFlux_eq_sub M p hwin' (S n) (hWintx n))
    (tendsto_windowMoment_sub M p S hSmono hSexh (hpfin x hx)
      (hpfin a ⟨le_rfl, hab⟩))
  intro n t ht
  exact windowFlux_le_majorant M p ha hab hfin hC0 hC S n t
    (Set.Ioc_subset_Ioc le_rfl hx.2 ht)

end PercLib.CriticalLRP.HigherMomentRusso
