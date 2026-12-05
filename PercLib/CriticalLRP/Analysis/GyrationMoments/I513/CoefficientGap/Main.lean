/-
# Exact coefficient-normalization errors for Lemma I.5.13

The formulas below separate ratio convergence from quantitative replacement.  No
`O((log r)^(-2))` conclusion is drawn from logarithmic integrability alone.
-/
module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I513.CoefficientGap.Basic

/-! Exact error decompositions used to audit the coefficient-normalization step. -/

set_option autoImplicit false
set_option linter.style.longLine false

@[expose] public section

noncomputable section

open MeasureTheory Measure Finset Filter
open scoped ENNReal NNReal Topology BigOperators

namespace PercLib.CriticalLRP.Orchestration.I513.CoefficientGap

open PercLib.CriticalLRP Orchestration CriticalLRPConv
open PercLib.CriticalLRP.I58FluxTransport
open PercLib.CriticalLRP.I518
open PercLib.CriticalLRP.Orchestration.I513.NormalizedAssembly

/-- The exact coefficient error of a product of three normalization factors. -/
theorem normalized_three_mul_sub_one (δ N P : ℝ) :
    (1 + δ) * N * P - 1 = δ * (N * P) + (N - 1) * P + (P - 1) := by
  ring

/-- The exact coefficient error of a squared first-moment factor and a Riemann factor. -/
theorem normalized_second_sub_one (δ P R : ℝ) :
    (1 + δ) * P ^ 2 * R - 1 =
      δ * (P ^ 2 * R) + (P ^ 2 - 1) * R + (R - 1) := by
  ring

/-- Triangle-inequality form of the first exact normalization error. -/
theorem abs_normalized_three_mul_sub_one_le (δ N P : ℝ) :
    |(1 + δ) * N * P - 1| ≤
      |δ| * |N| * |P| + |N - 1| * |P| + |P - 1| := by
  rw [normalized_three_mul_sub_one]
  calc
    |δ * (N * P) + (N - 1) * P + (P - 1)| ≤
        |δ * (N * P) + (N - 1) * P| + |P - 1| := abs_add_le _ _
    _ ≤ |δ * (N * P)| + |(N - 1) * P| + |P - 1| :=
      add_le_add (abs_add_le _ _) le_rfl
    _ = |δ| * |N| * |P| + |N - 1| * |P| + |P - 1| := by
      simp only [abs_mul]
      ring

/-- Triangle-inequality form of the second exact normalization error. -/
theorem abs_normalized_second_sub_one_le (δ P R : ℝ) :
    |(1 + δ) * P ^ 2 * R - 1| ≤
      |δ| * P ^ 2 * |R| + |P ^ 2 - 1| * |R| + |R - 1| := by
  rw [normalized_second_sub_one]
  calc
    |δ * (P ^ 2 * R) + (P ^ 2 - 1) * R + (R - 1)| ≤
        |δ * (P ^ 2 * R) + (P ^ 2 - 1) * R| + |R - 1| := abs_add_le _ _
    _ ≤ |δ * (P ^ 2 * R)| + |(P ^ 2 - 1) * R| + |R - 1| :=
      add_le_add (abs_add_le _ _) le_rfl
    _ = |δ| * P ^ 2 * |R| + |P ^ 2 - 1| * |R| + |R - 1| := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg P)]
      ring

open scoped Asymptotics

/-- If each first-coefficient normalization factor has error `O(L)` and the
non-kernel factors are bounded, the full normalization error is `O(L)`. -/
theorem isBigO_normalized_three_mul_sub_one {δ N P L : ℝ → ℝ}
    (hδ : δ =O[atTop] L)
    (hN : (fun r => N r - 1) =O[atTop] L)
    (hP : (fun r => P r - 1) =O[atTop] L)
    (hNb : N =O[atTop] (fun _ => (1 : ℝ)))
    (hPb : P =O[atTop] (fun _ => (1 : ℝ))) :
    (fun r => (1 + δ r) * N r * P r - 1) =O[atTop] L := by
  have hδterm : (fun r => δ r * (N r * P r)) =O[atTop] L := by
    simpa using hδ.mul (hNb.mul hPb)
  have hNterm : (fun r => (N r - 1) * P r) =O[atTop] L := by
    simpa using hN.mul hPb
  exact ((hδterm.add hNterm).add hP).congr
    (fun r => by rw [← normalized_three_mul_sub_one]) (fun _ => rfl)

/-- If the kernel, squared first-moment, and Riemann errors are `O(L)`, with
bounded first-moment and Riemann factors, the full second error is `O(L)`. -/
theorem isBigO_normalized_second_sub_one {δ P R L : ℝ → ℝ}
    (hδ : δ =O[atTop] L)
    (hP : (fun r => P r - 1) =O[atTop] L)
    (hR : (fun r => R r - 1) =O[atTop] L)
    (hPb : P =O[atTop] (fun _ => (1 : ℝ)))
    (hRb : R =O[atTop] (fun _ => (1 : ℝ))) :
    (fun r => (1 + δ r) * P r ^ 2 * R r - 1) =O[atTop] L := by
  have hPsq : (fun r => P r ^ 2 - 1) =O[atTop] L := by
    have hPterm : (fun r => (P r - 1) * P r) =O[atTop] L := by
      simpa using hP.mul hPb
    have h := hPterm.add hP
    exact h.congr (fun r => by ring) (fun _ => rfl)
  have hδterm : (fun r => δ r * (P r ^ 2 * R r)) =O[atTop] L := by
    simpa using hδ.mul ((hPb.pow 2).mul hRb)
  have hPterm : (fun r => (P r ^ 2 - 1) * R r) =O[atTop] L := by
    simpa using hPsq.mul hRb
  exact ((hδterm.add hPterm).add hR).congr
    (fun r => by rw [← normalized_second_sub_one]) (fun _ => rfl)

/-- Polynomial error is dominated by the source's squared-logarithm error. -/
theorem inv_isBigO_log_rpow_neg_two :
    (fun r : ℝ => r⁻¹) =O[atTop] (fun r => (Real.log r) ^ (-2 : ℝ)) := by
  have hlog := (isLittleO_log_rpow_rpow_atTop (s := (1 : ℝ)) (2 : ℝ) zero_lt_one).bound
    (show 0 < (1 : ℝ) by norm_num)
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [hlog, eventually_gt_atTop (1 : ℝ)] with r hlog hr
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hlog1 : 0 ≤ Real.log r := (Real.log_pos hr).le
  have hlog2 : 0 < Real.log r ^ (2 : ℝ) := Real.rpow_pos_of_pos (Real.log_pos hr) _
  have hle : Real.log r ^ (2 : ℝ) ≤ r := by
    simpa only [Real.norm_eq_abs, abs_of_pos hr0, abs_of_nonneg (Real.rpow_nonneg hlog1 2),
      Real.rpow_one, one_mul] using hlog
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr0),
    abs_of_pos (Real.rpow_pos_of_pos (Real.log_pos hr) _), one_mul,
    Real.rpow_neg hlog1]
  simpa only [one_div] using one_div_le_one_div_of_le hlog2 hle

/-- Exact difference between the raw first leading coefficient and its source replacement. -/
theorem firstCoefficient_sub_source {α β J B χ r : ℝ}
    (hr : 0 < r) (hβ : 0 < β) (hα : 0 < α) :
    β * J * (2 * B * χ) - 2 * α / r =
      (2 * α / r) *
        ((J * B * r ^ (α + 1)) * (χ / ((α / β) * r ^ α)) - 1) := by
  have h := beta_mul_firstCoefficient_ratio (α := α) (β := β) (J := J)
    (B := B) (χ := χ) (r := r) hr hβ hα
  have hs : 2 * α / r ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) hα.ne') hr.ne'
  have hm := (div_eq_iff hs).mp h
  rw [hm]
  ring

/-- Exact difference between the raw second leading coefficient and its source replacement. -/
theorem secondCoefficient_sub_source {d : ℕ} {α β χ Q I δ r : ℝ}
    (hr : 0 < r) (hβ : 0 < β) (hα : α ≠ 0) (hI : I ≠ 0) :
    β * ((1 + δ) * r ^ (-(d : ℝ) - α - 1)) * χ ^ 2 * Q -
        (α ^ 2 / β) * r ^ (α + 1) * I =
      ((α ^ 2 / β) * r ^ (α + 1) * I) *
        ((1 + δ) * (χ / ((α / β) * r ^ α)) ^ 2 *
          (Q / (r ^ (d + 2) * I)) - 1) := by
  have h := beta_mul_secondCoefficient_ratio (d := d) (α := α) (β := β)
    (χ := χ) (Q := Q) (I := I) (δ := δ) (r := r) hr hβ hI
  have hs : (α ^ 2 / β) * r ^ (α + 1) * I ≠ 0 := by
    exact mul_ne_zero
      (mul_ne_zero (div_ne_zero (pow_ne_zero 2 hα) hβ.ne')
        (Real.rpow_pos_of_pos hr (α + 1)).ne') hI
  have hm := (div_eq_iff hs).mp h
  rw [hm]
  ring

namespace SourceModelData

variable (M : SourceModelData)

/-- The model's first raw coefficient differs from `2α/r` by the exact product
of the standardization factor and the normalized first moment. -/
theorem firstCoefficient_sub_source_exact (M : SourceModelData)
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal
      / ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1)) (r : ℝ) (hr : 0 < r) :
    (M.betaCrit : ℝ) * |deriv M.K r| *
          (2 * ((M.ball r).ncard : ℝ) * (M.cutMoment 1 r).toReal) - 2 * M.α / r =
      (2 * M.α / r) *
        (((|deriv M.K r| * ((M.ball r).ncard : ℝ) * r ^ (M.α + 1)) *
          ((M.cutMoment 1 r).toReal / ((M.α / (M.betaCrit : ℝ)) * r ^ M.α))) - 1) := by
  have hβ0 : (M.betaCrit : ℝ) ≠ 0 := M.betaCrit_coe_ne_zero_of_hP hP
  exact firstCoefficient_sub_source hr (M.betaCrit_coe_pos hβ0) M.hα

/-- The lattice-ball and kernel powers combine exactly into the product of the
kernel error and the normalized lattice-ball count. -/
theorem kernel_ball_standardizationFactor (M : SourceModelData) {δ : ℝ → ℝ}
    (hδ : ∀ r : ℝ, 0 < r → |deriv M.K r| =
      (1 + δ r) * r ^ (-(M.d : ℝ) - M.α - 1)) (r : ℝ) (hr : 0 < r) :
    |deriv M.K r| * ((M.ball r).ncard : ℝ) * r ^ (M.α + 1) =
      (1 + δ r) * (((M.ball r).ncard : ℝ) / r ^ M.d) := by
  have hp : r ^ (-(M.d : ℝ) - M.α - 1) * r ^ (M.α + 1) = r ^ (-(M.d : ℝ)) := by
    rw [← Real.rpow_add hr]
    congr 1
    ring
  have hinv : (r ^ M.d)⁻¹ = r ^ (-(M.d : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg hr.le]
  rw [hδ r hr, div_eq_mul_inv, hinv]
  calc
    (1 + δ r) * r ^ (-(M.d : ℝ) - M.α - 1) * ((M.ball r).ncard : ℝ) *
        r ^ (M.α + 1) =
      (1 + δ r) * ((M.ball r).ncard : ℝ) *
        (r ^ (-(M.d : ℝ) - M.α - 1) * r ^ (M.α + 1)) := by ring
    _ = (1 + δ r) * (((M.ball r).ncard : ℝ) * r ^ (-(M.d : ℝ))) := by
      rw [hp]
      ring

/-- First coefficient error with every scalar normalization factor displayed. -/
theorem firstCoefficient_sub_source_normalized (M : SourceModelData)
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal
      / ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1)) {δ : ℝ → ℝ}
    (hδ : ∀ r : ℝ, 0 < r → |deriv M.K r| =
      (1 + δ r) * r ^ (-(M.d : ℝ) - M.α - 1)) (r : ℝ) (hr : 0 < r) :
    (M.betaCrit : ℝ) * |deriv M.K r| *
          (2 * ((M.ball r).ncard : ℝ) * (M.cutMoment 1 r).toReal) - 2 * M.α / r =
      (2 * M.α / r) *
        (((1 + δ r) * (((M.ball r).ncard : ℝ) / r ^ M.d) *
          ((M.cutMoment 1 r).toReal / ((M.α / (M.betaCrit : ℝ)) * r ^ M.α))) - 1) := by
  rw [firstCoefficient_sub_source_exact M hP r hr,
    kernel_ball_standardizationFactor M hδ r hr]

/-- The model's second raw coefficient differs from the exact source coefficient
by the displayed kernel, squared-first-moment, and Riemann normalization product. -/
theorem secondCoefficient_sub_source_exact (M : SourceModelData)
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal
      / ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1))
    {u : Fin M.d → ℝ} (hu : u ≠ 0) {δ : ℝ → ℝ}
    (hδ : ∀ r : ℝ, 0 < r → |deriv M.K r| =
      (1 + δ r) * r ^ (-(M.d : ℝ) - M.α - 1)) (r : ℝ) (hr : 0 < r) :
    (M.betaCrit : ℝ) * |deriv M.K r| *
          ((M.cutMoment 1 r).toReal ^ 2 *
            ∑ y ∈ (M.finite_ball r).toFinset, dotR u y ^ 2) -
        (M.α ^ 2 / (M.betaCrit : ℝ)) * r ^ (M.α + 1) *
          M2.DirectionalCovariance.sourceBallMoment M.S u =
      ((M.α ^ 2 / (M.betaCrit : ℝ)) * r ^ (M.α + 1) *
          M2.DirectionalCovariance.sourceBallMoment M.S u) *
        ((1 + δ r) * ((M.cutMoment 1 r).toReal /
            ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) ^ 2 *
          ((∑ y ∈ (M.finite_ball r).toFinset, dotR u y ^ 2) /
            (r ^ (M.d + 2) * M2.DirectionalCovariance.sourceBallMoment M.S u)) - 1) := by
  have hβ0 : (M.betaCrit : ℝ) ≠ 0 := M.betaCrit_coe_ne_zero_of_hP hP
  have hI : M2.DirectionalCovariance.sourceBallMoment M.S u ≠ 0 :=
    (M2.DirectionalCovariance.sourceBallMoment_pos M.S
      (by have hd := M.hd; omega) hu).ne'
  rw [hδ r hr]
  simpa only [mul_assoc] using
    (secondCoefficient_sub_source (d := M.d) (δ := δ r)
      (χ := (M.cutMoment 1 r).toReal)
      (Q := ∑ y ∈ (M.finite_ball r).toFinset, dotR u y ^ 2)
      hr (M.betaCrit_coe_pos hβ0) M.hα.ne' hI)

/-- Quantitative, rather than merely asymptotic, relative Riemann normalization:
the squared-direction lattice sum has relative error `O(1/r)`. -/
theorem exists_riemann_relative_error_bound (M : SourceModelData)
    {u : Fin M.d → ℝ} (hu : u ≠ 0) :
    ∃ C R : ℝ, 0 ≤ C ∧ 0 < R ∧ ∀ r : ℝ, R ≤ r →
      |(∑ y ∈ (M.finite_ball r).toFinset, dotR u y ^ 2) /
          (r ^ (M.d + 2) * M2.DirectionalCovariance.sourceBallMoment M.S u) - 1| ≤
        C * r⁻¹ := by
  let N := M.S.toLatticeBallRiemann
  let Q : ℝ → ℝ := fun r =>
    ∑ y ∈ (M.finite_ball r).toFinset, dotR u y ^ 2
  let I : ℝ := M2.DirectionalCovariance.sourceBallMoment M.S u
  obtain ⟨K, hK, hbound⟩ := N.latticeBall_wmono_sub_scaledIntegral_isBigO
    (by have hd := M.hd; omega) u 1
  have hI : 0 < I := M2.DirectionalCovariance.sourceBallMoment_pos M.S
    (by have hd := M.hd; omega) hu
  refine ⟨K / I, max 1 N.cubeConst, div_nonneg hK hI.le,
    lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun r hr => ?_⟩
  have hRc : N.cubeConst ≤ r := (le_max_right 1 N.cubeConst).trans hr
  have hr1 : 1 ≤ r := (le_max_left 1 N.cubeConst).trans hr
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  have hset (s : ℝ) : N.ballFinset (by have hd := M.hd; omega) s =
      (M.finite_ball s).toFinset := by
    change M.S.toLatticeBallRiemann.ballFinset (by have hd := M.hd; omega) s = _
    ext y
    simp only [I518.SourceModelData.mem_riemannBallFinset_iff_mem_ball,
      Set.Finite.mem_toFinset]
  have hsum (s : ℝ) :
      (∑ y ∈ N.ballFinset (by have hd := M.hd; omega) s,
        LongRangePercolation.LatticeBallRiemann.SourceNormData.wmono u 1
          (LongRangePercolation.LatticeBallRiemann.toReal y)) = Q s := by
    rw [hset]
    apply Finset.sum_congr rfl
    intro y hy
    simp [LongRangePercolation.LatticeBallRiemann.SourceNormData.wmono, M2.dot,
      I58Covariance.SourceModelData.dotR_eq_M2_dot, toVec]
  have hIeq : PercLib.CriticalLRP.I518.SourceModelData.sourceBallPow M u 1 = I := rfl
  have hd : |Q r - r ^ (M.d + 2) * I| ≤ K * r ^ (M.d + 2 - 1) := by
    have hb := hbound r (max_le hr1 hRc)
    rw [hsum r,
      ← PercLib.CriticalLRP.I518.SourceModelData.sourceBallPow_eq_unitBallIntegral,
      hIeq] at hb
    simpa only [mul_one] using hb
  have hden : 0 < r ^ (M.d + 2) * I := mul_pos (pow_pos hr0 _) hI
  rw [div_sub_one hden.ne', abs_div, abs_of_pos hden]
  calc
    |Q r - r ^ (M.d + 2) * I| / (r ^ (M.d + 2) * I) ≤
        (K * r ^ (M.d + 2 - 1)) / (r ^ (M.d + 2) * I) :=
      div_le_div_of_nonneg_right hd hden.le
    _ = (K / I) * (r ^ (M.d + 2 - 1) / r ^ (M.d + 2)) := by
      field_simp
    _ = (K / I) * r⁻¹ := by
      have hq : 1 ≤ M.d + 2 := by omega
      have hsplit : r ^ (M.d + 2 - 1) / r ^ (M.d + 2) = 1 / r := by
        rw [div_eq_div_iff (by positivity) hr0.ne', ← pow_succ,
          Nat.sub_add_cancel hq]
        ring
      rw [hsplit]
      simp only [one_div]

/-- A sufficient quantitative first-coefficient replacement theorem.  For
`L(r) = (log r)^(-2)`, the three inputs are precisely the kernel rate, the
normalized first-moment rate, and the elementary comparison `1/r = O(L)`. -/
theorem firstCoefficient_sub_source_isBigO (M : SourceModelData)
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal
      / ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1))
    {δ L : ℝ → ℝ}
    (hδ : ∀ r : ℝ, 0 < r → |deriv M.K r| =
      (1 + δ r) * r ^ (-(M.d : ℝ) - M.α - 1))
    (hδO : δ =O[atTop] L)
    (hχO : (fun r => (M.cutMoment 1 r).toReal /
      ((M.α / (M.betaCrit : ℝ)) * r ^ M.α) - 1) =O[atTop] L)
    (hinvO : (fun r : ℝ => r⁻¹) =O[atTop] L) :
    (fun r : ℝ =>
      (M.betaCrit : ℝ) * |deriv M.K r| *
          (2 * ((M.ball r).ncard : ℝ) * (M.cutMoment 1 r).toReal) - 2 * M.α / r) =O[atTop]
      (fun r => (2 * M.α / r) * L r) := by
  obtain ⟨c, R, hc, hR, hNbound⟩ := M.ball_ratio_error_bound
  have hNinv : (fun r : ℝ => ((M.ball r).ncard : ℝ) / r ^ M.d - 1) =O[atTop]
      (fun r => r⁻¹) := by
    refine Asymptotics.IsBigO.of_bound c ?_
    filter_upwards [eventually_ge_atTop R] with r hr
    have hr0 : 0 < r := hR.trans_le hr
    simpa only [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr0)] using hNbound r hr
  have hN : (fun r : ℝ => ((M.ball r).ncard : ℝ) / r ^ M.d - 1) =O[atTop] L :=
    hNinv.trans hinvO
  have hne : ∀ᶠ r : ℝ in atTop, r ^ M.d ≠ 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact pow_ne_zero M.d hr.ne'
  have hNt : Tendsto (fun r : ℝ => ((M.ball r).ncard : ℝ) / r ^ M.d) atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one hne).mp M.ball_count
  have hPt : Tendsto (fun r : ℝ => (M.cutMoment 1 r).toReal /
      ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1) := by
    simpa only [SourceModelData.cutMassAt_zero_eq_cutMoment] using hP
  have hNb : (fun r : ℝ => ((M.ball r).ncard : ℝ) / r ^ M.d) =O[atTop]
      (fun _ : ℝ => (1 : ℝ)) := Filter.Tendsto.isBigO_one ℝ hNt
  have hPb : (fun r : ℝ => (M.cutMoment 1 r).toReal /
      ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) =O[atTop]
      (fun _ : ℝ => (1 : ℝ)) := Filter.Tendsto.isBigO_one ℝ hPt
  have hnorm := isBigO_normalized_three_mul_sub_one hδO hN hχO hNb hPb
  have hmul := (Asymptotics.isBigO_refl (fun r : ℝ => 2 * M.α / r) atTop).mul hnorm
  refine hmul.congr' ?_ (EventuallyEq.rfl)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  exact (firstCoefficient_sub_source_normalized M hP hδ r hr).symm

/-- The analogous sufficient second-coefficient replacement theorem.  No lower
gyration comparison is hidden here: absorbing its source-scale output into the
final I.5.13 remainder is a separate step. -/
theorem secondCoefficient_sub_source_isBigO (M : SourceModelData)
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal
      / ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1))
    {u : Fin M.d → ℝ} (hu : u ≠ 0) {δ L : ℝ → ℝ}
    (hδ : ∀ r : ℝ, 0 < r → |deriv M.K r| =
      (1 + δ r) * r ^ (-(M.d : ℝ) - M.α - 1))
    (hδO : δ =O[atTop] L)
    (hχO : (fun r => (M.cutMoment 1 r).toReal /
      ((M.α / (M.betaCrit : ℝ)) * r ^ M.α) - 1) =O[atTop] L)
    (hinvO : (fun r : ℝ => r⁻¹) =O[atTop] L) :
    (fun r : ℝ =>
      (M.betaCrit : ℝ) * |deriv M.K r| *
          ((M.cutMoment 1 r).toReal ^ 2 *
            ∑ y ∈ (M.finite_ball r).toFinset, dotR u y ^ 2) -
        (M.α ^ 2 / (M.betaCrit : ℝ)) * r ^ (M.α + 1) *
          M2.DirectionalCovariance.sourceBallMoment M.S u) =O[atTop]
      (fun r => ((M.α ^ 2 / (M.betaCrit : ℝ)) * r ^ (M.α + 1) *
        M2.DirectionalCovariance.sourceBallMoment M.S u) * L r) := by
  obtain ⟨c, R, hc, hR, hQbound⟩ := exists_riemann_relative_error_bound M hu
  have hQinv : (fun r : ℝ =>
      (∑ y ∈ (M.finite_ball r).toFinset, dotR u y ^ 2) /
        (r ^ (M.d + 2) * M2.DirectionalCovariance.sourceBallMoment M.S u) - 1) =O[atTop]
      (fun r => r⁻¹) := by
    refine Asymptotics.IsBigO.of_bound c ?_
    filter_upwards [eventually_ge_atTop R] with r hr
    have hr0 : 0 < r := hR.trans_le hr
    simpa only [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr0)] using hQbound r hr
  have hQ : (fun r : ℝ =>
      (∑ y ∈ (M.finite_ball r).toFinset, dotR u y ^ 2) /
        (r ^ (M.d + 2) * M2.DirectionalCovariance.sourceBallMoment M.S u) - 1) =O[atTop] L :=
    hQinv.trans hinvO
  have hPt : Tendsto (fun r : ℝ => (M.cutMoment 1 r).toReal /
      ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1) := by
    simpa only [SourceModelData.cutMassAt_zero_eq_cutMoment] using hP
  have hQt := NormalizedAssembly.SourceModelData.tendsto_finiteBall_dotR_div_pow_mul_sourceBallMoment
    M hu
  have hPb : (fun r : ℝ => (M.cutMoment 1 r).toReal /
      ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) =O[atTop]
      (fun _ : ℝ => (1 : ℝ)) := Filter.Tendsto.isBigO_one ℝ hPt
  have hQb : (fun r : ℝ =>
      (∑ y ∈ (M.finite_ball r).toFinset, dotR u y ^ 2) /
        (r ^ (M.d + 2) * M2.DirectionalCovariance.sourceBallMoment M.S u)) =O[atTop]
      (fun _ : ℝ => (1 : ℝ)) := Filter.Tendsto.isBigO_one ℝ hQt
  have hnorm := isBigO_normalized_second_sub_one hδO hχO hQ hPb hQb
  have hmul := (Asymptotics.isBigO_refl (fun r : ℝ =>
    (M.α ^ 2 / (M.betaCrit : ℝ)) * r ^ (M.α + 1) *
      M2.DirectionalCovariance.sourceBallMoment M.S u) atTop).mul hnorm
  refine hmul.congr' ?_ (EventuallyEq.rfl)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  exact (secondCoefficient_sub_source_exact M hP hu hδ r hr).symm

/-- Squared-logarithm specialization of the sufficient first-coefficient bound.
The hypotheses are additional rate inputs, not consequences of ratio convergence. -/
theorem firstCoefficient_sub_source_isBigO_log_sq_of_rates (M : SourceModelData)
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal
      / ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1))
    {δ : ℝ → ℝ}
    (hδ : ∀ r : ℝ, 0 < r → |deriv M.K r| =
      (1 + δ r) * r ^ (-(M.d : ℝ) - M.α - 1))
    (hδO : δ =O[atTop] (fun r => (Real.log r) ^ (-2 : ℝ)))
    (hχO : (fun r => (M.cutMoment 1 r).toReal /
      ((M.α / (M.betaCrit : ℝ)) * r ^ M.α) - 1) =O[atTop]
        (fun r => (Real.log r) ^ (-2 : ℝ))) :
    (fun r : ℝ =>
      (M.betaCrit : ℝ) * |deriv M.K r| *
          (2 * ((M.ball r).ncard : ℝ) * (M.cutMoment 1 r).toReal) - 2 * M.α / r) =O[atTop]
      (fun r => (2 * M.α / r) * (Real.log r) ^ (-2 : ℝ)) :=
  firstCoefficient_sub_source_isBigO M hP hδ hδO hχO inv_isBigO_log_rpow_neg_two

/-- Squared-logarithm specialization for the second coefficient.  This theorem
is conditional on exactly the two normalization rates displayed as hypotheses. -/
theorem secondCoefficient_sub_source_isBigO_log_sq_of_rates (M : SourceModelData)
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal
      / ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1))
    {u : Fin M.d → ℝ} (hu : u ≠ 0) {δ : ℝ → ℝ}
    (hδ : ∀ r : ℝ, 0 < r → |deriv M.K r| =
      (1 + δ r) * r ^ (-(M.d : ℝ) - M.α - 1))
    (hδO : δ =O[atTop] (fun r => (Real.log r) ^ (-2 : ℝ)))
    (hχO : (fun r => (M.cutMoment 1 r).toReal /
      ((M.α / (M.betaCrit : ℝ)) * r ^ M.α) - 1) =O[atTop]
        (fun r => (Real.log r) ^ (-2 : ℝ))) :
    (fun r : ℝ =>
      (M.betaCrit : ℝ) * |deriv M.K r| *
          ((M.cutMoment 1 r).toReal ^ 2 *
            ∑ y ∈ (M.finite_ball r).toFinset, dotR u y ^ 2) -
        (M.α ^ 2 / (M.betaCrit : ℝ)) * r ^ (M.α + 1) *
          M2.DirectionalCovariance.sourceBallMoment M.S u) =O[atTop]
      (fun r => ((M.α ^ 2 / (M.betaCrit : ℝ)) * r ^ (M.α + 1) *
        M2.DirectionalCovariance.sourceBallMoment M.S u) * (Real.log r) ^ (-2 : ℝ)) :=
  secondCoefficient_sub_source_isBigO M hP hu hδ hδO hχO inv_isBigO_log_rpow_neg_two

end SourceModelData
end PercLib.CriticalLRP.Orchestration.I513.CoefficientGap

end
