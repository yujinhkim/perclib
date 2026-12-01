/-
Accepted and independently rebuilt from Ultramath `smx54j170`, member `m3`.
Production review base `deb0ac22d0d6f02ea59b04ca385bde26cf2a619c`;
reviewed scratch source `.ultramath/smx54j170/m3/src/` in
`PercLib/CriticalLRP/LevyAnalysis/LevyTransition/Coercive/Basic.lean`.
-/

module

public import PercLib.CriticalLRP.LevyAnalysis.LevyTransition.AbsoluteContinuity

/-!
# Nondegeneracy of the actual `PiOne` characteristic exponent
-/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Metric Set Filter ProbabilityTheory
open Module Complex
open scoped ENNReal NNReal Topology Pointwise BigOperators

namespace PercLib.CriticalLRP.LevyAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- The explicit `PiOne` density is strictly positive on the punctured open unit ball. -/
theorem levyDensOne_pos_of_norm_lt_one {α : ℝ} (hα : 0 < α) {x : E}
    (hx0 : x ≠ 0) (hx1 : ‖x‖ < 1) : 0 < levyDensOne (E := E) α x := by
  have hd : (0 : ℝ) < (finrank ℝ E : ℝ) := by
    exact_mod_cast Module.finrank_pos (R := ℝ) (M := E)
  have hr : (0 : ℝ) < ‖x‖ := norm_pos_iff.mpr hx0
  have hp : (1 : ℝ) < ‖x‖ ^ (-(finrank ℝ E : ℝ) - α) := by
    simpa using Real.one_lt_rpow_of_pos_of_lt_one_of_neg hr hx1
      (show -(finrank ℝ E : ℝ) - α < 0 by linarith)
  rw [levyDensOne, levyDensLam, Real.one_rpow]
  exact ENNReal.ofReal_pos.mpr (mul_pos (by positivity) (by linarith))

/-- On the half-ball, the truncated `PiOne` density dominates the corresponding stable
power density with an explicit factor `1/2`. -/
theorem half_levyDensInf_le_levyDensOne {α : ℝ} (hα : 0 < α) {x : E}
    (hx0 : x ≠ 0) (hx : ‖x‖ < 1 / 2) :
    ENNReal.ofReal ((α / ((finrank ℝ E : ℝ) + α) / 2) *
      ‖x‖ ^ (-(finrank ℝ E : ℝ) - α)) ≤ levyDensOne (E := E) α x := by
  have hd : (0 : ℝ) < (finrank ℝ E : ℝ) := by
    exact_mod_cast Module.finrank_pos (R := ℝ) (M := E)
  have hd1 : (1 : ℝ) ≤ (finrank ℝ E : ℝ) := by
    exact_mod_cast Module.finrank_pos (R := ℝ) (M := E)
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hp : 2 ≤ ‖x‖ ^ (-(finrank ℝ E : ℝ) - α) := by
    have hle : (1 / 2 : ℝ) ^ (-(finrank ℝ E : ℝ) - α) ≤
        ‖x‖ ^ (-(finrank ℝ E : ℝ) - α) :=
      Real.rpow_le_rpow_of_nonpos hr hx.le (by linarith)
    have htwo : (2 : ℝ) ≤ (1 / 2 : ℝ) ^ (-(finrank ℝ E : ℝ) - α) := by
      rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.inv_rpow (by norm_num),
        ← Real.rpow_neg (by norm_num)]
      nth_rewrite 1 [← Real.rpow_one 2]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    exact htwo.trans hle
  have hc : 0 ≤ α / ((finrank ℝ E : ℝ) + α) := by positivity
  rw [levyDensOne_eq_ofReal_raw]
  apply ENNReal.ofReal_le_ofReal
  calc
    α / ((finrank ℝ E : ℝ) + α) / 2 * ‖x‖ ^ (-(finrank ℝ E : ℝ) - α)
        = α / ((finrank ℝ E : ℝ) + α) *
          (‖x‖ ^ (-(finrank ℝ E : ℝ) - α) / 2) := by ring
    _ ≤ α / ((finrank ℝ E : ℝ) + α) *
          (‖x‖ ^ (-(finrank ℝ E : ℝ) - α) - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hc

/-- The characteristic exponent of the source's actual `PiOne` law is nondegenerate:
`0 < levyPsi (PiOne α μ) u` for every `u ≠ 0`.  No radial-growth or Fourier-integrability
claim is included. -/
theorem levyPsi_PiOne_pos (μ : Measure E) [μ.IsAddHaarMeasure] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) {u : E} (hu : u ≠ 0) :
    0 < levyPsi (PiOne α μ) u := by
  let θ : ℝ := min (‖u‖ / 2) Real.pi
  let x : E := (θ / ‖u‖ ^ 2) • u
  let f : E → ℝ := fun y => 1 - Real.cos (inner ℝ y u)
  have hu_norm : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hθ : 0 < θ := lt_min (by positivity) Real.pi_pos
  have hθu : θ ≤ ‖u‖ / 2 := min_le_left _ _
  have hθpi : θ ≤ Real.pi := min_le_right _ _
  have hxinner : inner ℝ x u = θ := by
    rw [show inner ℝ x u = (θ / ‖u‖ ^ 2) * inner ℝ u u by
      simp [x, real_inner_smul_left]]
    rw [real_inner_self_eq_norm_sq]
    field_simp
  have hx0 : x ≠ 0 := by
    intro hx
    have : θ = 0 := by rw [← hxinner, hx]; simp
    exact hθ.ne' this
  have hxnorm : ‖x‖ ≤ 1 / 2 := by
    have hsq : 0 < ‖u‖ ^ 2 := sq_pos_of_pos hu_norm
    rw [show ‖x‖ = |θ / ‖u‖ ^ 2| * ‖u‖ by simp only [x, norm_smul, Real.norm_eq_abs]]
    rw [abs_div, abs_of_pos hθ, abs_of_pos hsq, div_mul_eq_mul_div, div_le_iff₀ hsq]
    have hθ' : θ * ‖u‖ ≤ (‖u‖ / 2) * ‖u‖ :=
      mul_le_mul_of_nonneg_right hθu hu_norm.le
    nlinarith
  have hx1 : ‖x‖ < 1 := by linarith
  have hcos : Real.cos θ ≠ 1 := by
    intro hc
    have hz : θ = 0 := (Real.cos_eq_one_iff_of_lt_of_lt
      (show -(2 * Real.pi) < θ by linarith [Real.pi_pos])
      (show θ < 2 * Real.pi by linarith [Real.pi_pos])).mp hc
    exact hθ.ne' hz
  have hfx : f x ≠ 0 := by
    dsimp [f]
    rw [hxinner]
    exact sub_ne_zero.mpr hcos.symm
  let V : Set E := (ball (0 : E) 1 \ {0}) ∩ Function.support f
  have hxV : x ∈ V := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simpa [mem_ball, dist_zero_right] using hx1
    · simpa using hx0
    · exact hfx
  have hVopen : IsOpen V :=
    (isOpen_ball.sdiff isClosed_singleton).inter
      (isOpen_ne_fun (by fun_prop) continuous_const)
  have hVsub : V ⊆ {x : E | levyDensOne (E := E) α x ≠ 0} ∩ Function.support f := by
    rintro y ⟨⟨hy1, hy0⟩, hyf⟩
    refine ⟨?_, hyf⟩
    have hy0' : y ≠ 0 := by simpa using hy0
    have hy1' : ‖y‖ < 1 := by simpa [mem_ball, dist_zero_right] using hy1
    exact (levyDensOne_pos_of_norm_lt_one hα hy0' hy1').ne'
  have hμV : 0 < μ V := hVopen.measure_pos μ ⟨x, hxV⟩
  have hμsupport : 0 < μ ({x : E | levyDensOne (E := E) α x ≠ 0} ∩ Function.support f) :=
    lt_of_lt_of_le hμV (measure_mono hVsub)
  have hpossupport : 0 < (PiOne α μ) (Function.support f) := by
    apply pos_iff_ne_zero.mpr
    intro hzero
    have hzero' : μ.withDensity (levyDensLam (E := E) α 1) (Function.support f) = 0 := by
      simpa only [PiOne, PiLam] using hzero
    have hz := (withDensity_apply_eq_zero (μ := μ) (s := Function.support f)
      (measurable_levyDensLam α 1)).mp hzero'
    exact hμsupport.ne' hz
  exact (integral_pos_iff_support_of_nonneg (fun y => one_sub_cos_nonneg _)
    (integrable_one_sub_cos_inner (PiOne α μ) (PiOne_levy_measure μ hα hα2) u)).mpr
      hpossupport

/-- Quantitative small-ball lower bound for the actual `PiOne` exponent.  On the ball where
`|⟪x,u⟫| ≤ 1`, the cosine deficit dominates the square, while the truncated Levy density
dominates half the stable power density.  The right-hand factor is the literal angular
quadratic integral, not an unexamined abstract constant. -/
theorem levyExp_PiOne_small_ball_lower (μ : Measure E) [μ.IsAddHaarMeasure] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (u : E) {R : ℝ} (hR : 0 < R)
    (hR2 : R ≤ 1 / 2) (hRu : R * ‖u‖ ≤ 1) :
    ENNReal.ofReal ((2 / Real.pi ^ 2) * (α / ((finrank ℝ E : ℝ) + α) / 2) *
      ((2 + (finrank ℝ E : ℝ)) / (2 - α)) * R ^ (2 - α)) *
      (∫⁻ x in ball (0 : E) 1, ENNReal.ofReal ((inner ℝ x u) ^ 2) ∂μ) ≤
        levyExp (PiOne α μ) u := by
  let q : ℝ := (2 / Real.pi ^ 2) * (α / ((finrank ℝ E : ℝ) + α) / 2)
  let A : ℝ := ((2 + (finrank ℝ E : ℝ)) / (2 - α)) * R ^ (2 - α)
  let P : E → ℝ := fun x => (inner ℝ x u) ^ 2
  let F : E → ℝ≥0∞ := fun x => ENNReal.ofReal (1 - Real.cos (inner ℝ x u))
  let G : E → ℝ≥0∞ := fun x => ENNReal.ofReal q *
    ENNReal.ofReal (P x * ‖x‖ ^ (-((finrank ℝ E : ℝ) + α)))
  have hd : (0 : ℝ) < (finrank ℝ E : ℝ) := by
    exact_mod_cast Module.finrank_pos (R := ℝ) (M := E)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hP : ∀ x, 0 ≤ P x := fun x => sq_nonneg _
  have hPm : Measurable P := by fun_prop
  have hhom : ∀ (c : ℝ), 0 < c → ∀ x, P (c • x) = c ^ (2 : ℝ) * P x := by
    intro c hc x
    dsimp [P]
    rw [real_inner_smul_left, mul_pow, ← Real.rpow_natCast]
    norm_num
  have hrad := lintegral_ball_hom_rpow μ hP hPm hhom
    (s := (finrank ℝ E : ℝ) + α) (by positivity) (by linarith) hR
  have hscale : (∫⁻ x in ball (0 : E) R, G x ∂μ) =
      ENNReal.ofReal (q * A) *
        (∫⁻ x in ball (0 : E) 1, ENNReal.ofReal (P x) ∂μ) := by
    dsimp [G]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hrad, ← mul_assoc,
      ← ENNReal.ofReal_mul hq]
    congr 1
    dsimp [A]
    ring
  have hpoint : ∀ᵐ x ∂(μ.restrict (ball (0 : E) R)),
      G x ≤ levyDensOne (E := E) α x * F x := by
    filter_upwards [ae_restrict_mem measurableSet_ball,
      ae_mono Measure.restrict_le_self (ae_ne_zero (E := E) μ)] with x hx hx0
    have hxR : ‖x‖ < R := by simpa [mem_ball, dist_zero_right] using hx
    have hxhalf : ‖x‖ < 1 / 2 := lt_of_lt_of_le hxR hR2
    have hdens := half_levyDensInf_le_levyDensOne hα hx0 hxhalf
    rw [show -(finrank ℝ E : ℝ) - α = -((finrank ℝ E : ℝ) + α) by ring] at hdens
    have hinner : |inner ℝ x u| ≤ Real.pi := by
      calc
        |inner ℝ x u| ≤ ‖x‖ * ‖u‖ := abs_real_inner_le_norm _ _
        _ ≤ R * ‖u‖ := mul_le_mul_of_nonneg_right hxR.le (norm_nonneg u)
        _ ≤ 1 := hRu
        _ ≤ Real.pi := by linarith [Real.one_le_pi_div_two]
    have htrig : (2 / Real.pi ^ 2) * P x ≤ 1 - Real.cos (inner ℝ x u) := by
      have hc := Real.cos_le_one_sub_mul_cos_sq hinner
      dsimp [P]
      linarith
    have hGrw : G x = ENNReal.ofReal ((2 / Real.pi ^ 2) * P x) *
        ENNReal.ofReal ((α / ((finrank ℝ E : ℝ) + α) / 2) *
          ‖x‖ ^ (-((finrank ℝ E : ℝ) + α))) := by
      have hleft : 0 ≤ q := hq
      have hright : 0 ≤ (2 / Real.pi ^ 2) * P x := mul_nonneg (by positivity) (hP x)
      dsimp [G]
      rw [← ENNReal.ofReal_mul hleft, ← ENNReal.ofReal_mul hright]
      congr 1
      dsimp [q]
      ring
    rw [hGrw]
    have hmul := mul_le_mul (ENNReal.ofReal_le_ofReal htrig) hdens bot_le bot_le
    simpa only [F, mul_comm] using hmul
  calc
    ENNReal.ofReal ((2 / Real.pi ^ 2) * (α / ((finrank ℝ E : ℝ) + α) / 2) *
        ((2 + (finrank ℝ E : ℝ)) / (2 - α)) * R ^ (2 - α)) *
        (∫⁻ x in ball (0 : E) 1, ENNReal.ofReal ((inner ℝ x u) ^ 2) ∂μ)
        = ∫⁻ x in ball (0 : E) R, G x ∂μ := by
            rw [hscale]
            congr 1
            dsimp [q, A]
            ring
    _ ≤ ∫⁻ x in ball (0 : E) R, levyDensOne (E := E) α x * F x ∂μ :=
      lintegral_mono_ae hpoint
    _ ≤ ∫⁻ x, levyDensOne (E := E) α x * F x ∂μ := by
      simpa only [Measure.restrict_univ] using
        (lintegral_mono_set (μ := μ) (s := ball (0 : E) R)
          (f := fun x => levyDensOne (E := E) α x * F x) (subset_univ _))
    _ = levyExp (PiOne α μ) u := by
      rw [levyExp, PiOne, PiLam]
      exact (lintegral_withDensity_eq_lintegral_mul μ (measurable_levyDensLam α 1)
        (by fun_prop)).symm

/-- Coercive high-frequency estimate for the actual cut-off Levy exponent.  For `‖u‖ ≥ 2`,
with `v = ‖u‖⁻¹ • u`, an explicit positive constant times `‖u‖ ^ α` times the positive
unit-direction angular integral is bounded by `levyExp (PiOne α μ) u`. -/
theorem levyExp_PiOne_coercive (μ : Measure E) [μ.IsAddHaarMeasure] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) {u : E} (hu : 2 ≤ ‖u‖) :
    ENNReal.ofReal ((2 / Real.pi ^ 2) * (α / ((finrank ℝ E : ℝ) + α) / 2) *
      ((2 + (finrank ℝ E : ℝ)) / (2 - α)) * ‖u‖ ^ α) *
      (∫⁻ x in ball (0 : E) 1,
        ENNReal.ofReal ((inner ℝ x (‖u‖⁻¹ • u)) ^ 2) ∂μ) ≤ levyExp (PiOne α μ) u := by
  let q : ℝ := (2 / Real.pi ^ 2) * (α / ((finrank ℝ E : ℝ) + α) / 2)
  let A : ℝ := (2 + (finrank ℝ E : ℝ)) / (2 - α)
  let R : ℝ := ‖u‖⁻¹
  let v : E := ‖u‖⁻¹ • u
  have hu0 : 0 < ‖u‖ := by linarith
  have hR : 0 < R := inv_pos.mpr hu0
  have hR2 : R ≤ 1 / 2 := by
    dsimp [R]
    rw [inv_le_iff_one_le_mul₀ hu0]
    nlinarith
  have hRu : R * ‖u‖ = 1 := by
    dsimp [R]
    exact inv_mul_cancel₀ hu0.ne'
  have hv : ‖v‖ = 1 := by
    dsimp [v]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hu0, inv_mul_cancel₀ hu0.ne']
  have hmain := levyExp_PiOne_small_ball_lower μ hα hα2 u hR hR2 hRu.le
  change ENNReal.ofReal (q * A * R ^ (2 - α)) *
    (∫⁻ x in ball (0 : E) 1, ENNReal.ofReal ((inner ℝ x u) ^ 2) ∂μ) ≤
      levyExp (PiOne α μ) u at hmain
  have hinner (x : E) : inner ℝ x u = ‖u‖ * inner ℝ x v := by
    dsimp [v]
    rw [real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hu0.ne', one_mul]
  have hJ : (∫⁻ x in ball (0 : E) 1, ENNReal.ofReal ((inner ℝ x u) ^ 2) ∂μ) =
      ENNReal.ofReal (‖u‖ ^ 2) *
        (∫⁻ x in ball (0 : E) 1, ENNReal.ofReal ((inner ℝ x v) ^ 2) ∂μ) := by
    calc
      (∫⁻ x in ball (0 : E) 1, ENNReal.ofReal ((inner ℝ x u) ^ 2) ∂μ)
          = ∫⁻ x in ball (0 : E) 1, ENNReal.ofReal (‖u‖ ^ 2) *
              ENNReal.ofReal ((inner ℝ x v) ^ 2) ∂μ := by
            apply lintegral_congr
            intro x
            rw [hinner, mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
      _ = ENNReal.ofReal (‖u‖ ^ 2) *
          (∫⁻ x in ball (0 : E) 1, ENNReal.ofReal ((inner ℝ x v) ^ 2) ∂μ) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [hJ] at hmain
  have hpow : R ^ (2 - α) * ‖u‖ ^ 2 = ‖u‖ ^ α := by
    dsimp [R]
    rw [Real.inv_rpow hu0.le, ← Real.rpow_neg hu0.le, ← Real.rpow_natCast,
      ← Real.rpow_add hu0]
    congr 1
    ring
  have hcoef : ENNReal.ofReal (q * A * ‖u‖ ^ α) =
      ENNReal.ofReal (q * A * R ^ (2 - α)) * ENNReal.ofReal (‖u‖ ^ 2) := by
    have hleft : 0 ≤ q * A * R ^ (2 - α) := by dsimp [q, A]; positivity
    rw [← ENNReal.ofReal_mul hleft]
    congr 1
    calc
      q * A * ‖u‖ ^ α = q * A * (R ^ (2 - α) * ‖u‖ ^ 2) := by rw [hpow]
      _ = q * A * R ^ (2 - α) * ‖u‖ ^ 2 := by ring
  change ENNReal.ofReal (q * A * ‖u‖ ^ α) *
    (∫⁻ x in ball (0 : E) 1, ENNReal.ofReal ((inner ℝ x v) ^ 2) ∂μ) ≤ _
  calc
    ENNReal.ofReal (q * A * ‖u‖ ^ α) *
        (∫⁻ x in ball (0 : E) 1, ENNReal.ofReal ((inner ℝ x v) ^ 2) ∂μ)
        = ENNReal.ofReal (q * A * R ^ (2 - α)) *
          (ENNReal.ofReal (‖u‖ ^ 2) *
            (∫⁻ x in ball (0 : E) 1, ENNReal.ofReal ((inner ℝ x v) ^ 2) ∂μ)) := by
          rw [hcoef, mul_assoc]
    _ ≤ levyExp (PiOne α μ) u := hmain

/-- The angular quadratic integral over the unit ball is strictly positive in every unit
direction.  This is the nonconstant coefficient in the coercive exponent estimate below. -/
theorem lintegral_ball_inner_sq_pos (μ : Measure E) [μ.IsAddHaarMeasure] {v : E}
    (hv : ‖v‖ = 1) :
    0 < ∫⁻ x in ball (0 : E) 1, ENNReal.ofReal ((inner ℝ x v) ^ 2) ∂μ := by
  have hPm : Measurable (fun x : E => (inner ℝ x v) ^ 2) := by fun_prop
  rw [setLIntegral_pos_iff hPm.ennreal_ofReal]
  have hcont : Continuous (fun x : E => ENNReal.ofReal ((inner ℝ x v) ^ 2)) :=
    ENNReal.continuous_ofReal.comp (by fun_prop)
  apply IsOpen.measure_pos μ ((isOpen_ne_fun hcont continuous_const).inter isOpen_ball)
  refine ⟨(1 / 2 : ℝ) • v, ?_, ?_⟩
  · change ENNReal.ofReal ((inner ℝ ((1 / 2 : ℝ) • v) v) ^ 2) ≠ 0
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hv]
    norm_num
  · simp [mem_ball, dist_zero_right, norm_smul, hv]
    norm_num

/-- The angular quadratic integral is finite by continuity on the compact closed unit ball. -/
theorem lintegral_ball_inner_sq_ne_top (μ : Measure E) [μ.IsAddHaarMeasure] (v : E) :
    (∫⁻ x in ball (0 : E) 1, ENNReal.ofReal ((inner ℝ x v) ^ 2) ∂μ) ≠ ⊤ := by
  have hcont : Continuous (fun x : E => (inner ℝ x v) ^ 2) := by fun_prop
  have hInt : IntegrableOn (fun x : E => (inner ℝ x v) ^ 2) (ball (0 : E) 1) μ :=
    (hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).mono_set
      ball_subset_closedBall
  exact hInt.setLIntegral_lt_top.ne

/-- Real-valued form of the coercive `PiOne` exponent estimate. -/
theorem levyPsi_PiOne_coercive (μ : Measure E) [μ.IsAddHaarMeasure] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) {u : E} (hu : 2 ≤ ‖u‖) :
    ((2 / Real.pi ^ 2) * (α / ((finrank ℝ E : ℝ) + α) / 2) *
      ((2 + (finrank ℝ E : ℝ)) / (2 - α)) * ‖u‖ ^ α) *
      (∫⁻ x in ball (0 : E) 1,
        ENNReal.ofReal ((inner ℝ x (‖u‖⁻¹ • u)) ^ 2) ∂μ).toReal ≤
          levyPsi (PiOne α μ) u := by
  let C : ℝ := (2 / Real.pi ^ 2) * (α / ((finrank ℝ E : ℝ) + α) / 2) *
    ((2 + (finrank ℝ E : ℝ)) / (2 - α)) * ‖u‖ ^ α
  let K : ℝ≥0∞ := ∫⁻ x in ball (0 : E) 1,
    ENNReal.ofReal ((inner ℝ x (‖u‖⁻¹ • u)) ^ 2) ∂μ
  have hu0 : 0 < ‖u‖ := by linarith
  have hC : 0 ≤ C := by
    dsimp [C]
    have hd : (0 : ℝ) < (finrank ℝ E : ℝ) := by
      exact_mod_cast Module.finrank_pos (R := ℝ) (M := E)
    positivity
  have hmain : ENNReal.ofReal C * K ≤ levyExp (PiOne α μ) u := by
    exact levyExp_PiOne_coercive μ hα hα2 hu
  have hto := ENNReal.toReal_mono (levyExp_ne_top (PiOne α μ)
    (PiOne_levy_measure μ hα hα2) u) hmain
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC,
    ← levyPsi_eq_levyExp_toReal (PiOne α μ) (PiOne_levy_measure μ hα hα2) u] at hto
  exact hto

/-- High-frequency characteristic-modulus bound for the actual positive-time `PiOne` law.
The coefficient is the explicit real angular integral from `levyPsi_PiOne_coercive`. -/
theorem norm_charFun_piOneTransition_coercive (μ : Measure E) [μ.IsAddHaarMeasure] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (t : ℝ≥0) {u : E} (hu : 2 ≤ ‖u‖) :
    ‖charFun (piOneTransition μ hα hα2 t : Measure E) u‖ ≤
      Real.exp (-(t : ℝ) * (((2 / Real.pi ^ 2) *
        (α / ((finrank ℝ E : ℝ) + α) / 2) *
        ((2 + (finrank ℝ E : ℝ)) / (2 - α)) * ‖u‖ ^ α) *
        (∫⁻ x in ball (0 : E) 1,
          ENNReal.ofReal ((inner ℝ x (‖u‖⁻¹ • u)) ^ 2) ∂μ).toReal)) := by
  have hnorm : ‖charFun (piOneTransition μ hα hα2 t : Measure E) u‖ =
      Real.exp (-(t : ℝ) * levyPsi (PiOne α μ) u) := by
    rw [charFun_piOneTransition, Complex.norm_exp]
    simp
  rw [hnorm]
  apply Real.exp_le_exp.mpr
  have hψ := levyPsi_PiOne_coercive μ hα hα2 hu
  have ht : (0 : ℝ) ≤ (t : ℝ) := t.coe_nonneg
  nlinarith [mul_le_mul_of_nonneg_left hψ ht]

/-- Exact real characteristic modulus of the actual positive-time `PiOne` marginal. -/
theorem norm_charFun_piOneTransition (μ : Measure E) [μ.IsAddHaarMeasure] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (t : ℝ≥0) (u : E) :
    ‖charFun (piOneTransition μ hα hα2 t : Measure E) u‖ =
      Real.exp (-(t : ℝ) * levyPsi (PiOne α μ) u) := by
  rw [charFun_piOneTransition, Complex.norm_exp]
  simp

/-- At every nonzero frequency the actual positive-time characteristic modulus is strictly
less than one.  This is a nondegeneracy statement, not a Fourier-integrability assertion. -/
theorem norm_charFun_piOneTransition_lt_one (μ : Measure E) [μ.IsAddHaarMeasure] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) {t : ℝ≥0} (ht : 0 < t) {u : E} (hu : u ≠ 0) :
    ‖charFun (piOneTransition μ hα hα2 t : Measure E) u‖ < 1 := by
  rw [norm_charFun_piOneTransition μ hα hα2, Real.exp_lt_one_iff]
  have ht' : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have hψ := levyPsi_PiOne_pos μ hα hα2 hu
  nlinarith [mul_pos ht' hψ]

/-- Any two unit vectors in a nonzero finite-dimensional real inner-product space are related
by a linear isometry.  The proof extends each vector to an orthonormal basis. -/
theorem exists_linearIsometryEquiv_map_unit {v w : E} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    ∃ f : E ≃ₗᵢ[ℝ] E, f v = w := by
  let ι := Fin (finrank ℝ E)
  let i0 : ι := ⟨0, Module.finrank_pos (R := ℝ) (M := E)⟩
  let s : Set ι := {i0}
  let vf : ι → E := fun _ => v
  let wf : ι → E := fun _ => w
  have hsv : Orthonormal ℝ (s.domRestrict vf) := by
    rw [orthonormal_subsingleton_iff]
    exact fun _ => hv
  have hsw : Orthonormal ℝ (s.domRestrict wf) := by
    rw [orthonormal_subsingleton_iff]
    exact fun _ => hw
  obtain ⟨bv, hbv⟩ := hsv.exists_orthonormalBasis_extension_of_card_eq (by simp [ι])
  obtain ⟨bw, hbw⟩ := hsw.exists_orthonormalBasis_extension_of_card_eq (by simp [ι])
  have hbv0 : bv i0 = v := by
    have h := hbv i0 (by simp [s])
    simpa [vf] using h
  have hbw0 : bw i0 = w := by
    have h := hbw i0 (by simp [s])
    simpa [wf] using h
  let f : E ≃ₗᵢ[ℝ] E := bv.equiv bw (Equiv.refl ι)
  refine ⟨f, ?_⟩
  change bv.equiv bw (Equiv.refl ι) v = w
  rw [← hbv0, OrthonormalBasis.equiv_apply_basis]
  simpa using hbw0

/-- A linear isometry preserves every additive Haar measure, not only the canonical volume.
The proof uses Haar uniqueness to write the given measure as a scalar multiple of volume. -/
theorem measurePreserving_addHaar_linearIsometryEquiv (μ : Measure E) [μ.IsAddHaarMeasure]
    (f : E ≃ₗᵢ[ℝ] E) : MeasurePreserving f μ μ := by
  let b := stdOrthonormalBasis ℝ E
  let K := b.toBasis.parallelepiped
  have hb : Measure.addHaarMeasure K = (volume : Measure E) := by
    dsimp [K]
    rw [← Basis.addHaar_def]
    exact b.addHaar_eq_volume
  have hμ := MeasureTheory.Measure.addHaarMeasure_unique μ K
  rw [hb] at hμ
  refine ⟨f.continuous.measurable, ?_⟩
  calc
    Measure.map f μ = Measure.map f (μ K • (volume : Measure E)) := by rw [← hμ]
    _ = μ K • Measure.map f (volume : Measure E) :=
      Measure.map_smul _ f.continuous.measurable.aemeasurable
    _ = μ K • (volume : Measure E) := by
      rw [(LinearIsometryEquiv.measurePreserving f).map_eq]
    _ = μ := hμ.symm

/-- The unit-ball quadratic angular integral is independent of the unit direction for every
additive Haar measure on the inner-product space. -/
theorem lintegral_ball_inner_sq_unit_invariant (μ : Measure E) [μ.IsAddHaarMeasure]
    {v w : E} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    (∫⁻ x in ball (0 : E) 1, ENNReal.ofReal ((inner ℝ x v) ^ 2) ∂μ) =
      ∫⁻ x in ball (0 : E) 1, ENNReal.ofReal ((inner ℝ x w) ^ 2) ∂μ := by
  obtain ⟨f, hf⟩ := exists_linearIsometryEquiv_map_unit hv hw
  have hmp := measurePreserving_addHaar_linearIsometryEquiv μ f
  have hgm : Measurable (fun y : E => ENNReal.ofReal ((inner ℝ y w) ^ 2)) := by fun_prop
  have hset := hmp.setLIntegral_comp_preimage (s := ball (0 : E) 1) measurableSet_ball hgm
  have hpre : f ⁻¹' ball (0 : E) 1 = ball (0 : E) 1 := by
    simp
  rw [hpre] at hset
  calc
    (∫⁻ x in ball (0 : E) 1, ENNReal.ofReal ((inner ℝ x v) ^ 2) ∂μ)
        = ∫⁻ x in ball (0 : E) 1, ENNReal.ofReal ((inner ℝ (f x) w) ^ 2) ∂μ := by
          apply lintegral_congr
          intro x
          rw [← hf, f.inner_map_map]
    _ = ∫⁻ x in ball (0 : E) 1, ENNReal.ofReal ((inner ℝ x w) ^ 2) ∂μ := hset

/-- A canonical unit vector, used only to name the common angular moment. -/
noncomputable def piOneCanonicalUnit : E :=
  stdOrthonormalBasis ℝ E ⟨0, Module.finrank_pos (R := ℝ) (M := E)⟩

@[simp] theorem norm_piOneCanonicalUnit : ‖(piOneCanonicalUnit : E)‖ = 1 := by
  exact OrthonormalBasis.norm_eq_one _ _

/-- The common unit-direction angular quadratic moment over the unit ball. -/
noncomputable def piOneAngularMoment (μ : Measure E) : ℝ≥0∞ :=
  ∫⁻ x in ball (0 : E) 1, ENNReal.ofReal ((inner ℝ x piOneCanonicalUnit) ^ 2) ∂μ

/-- Every unit-direction angular integral equals the canonical `piOneAngularMoment`. -/
theorem lintegral_ball_inner_sq_eq_piOneAngularMoment (μ : Measure E) [μ.IsAddHaarMeasure]
    {v : E} (hv : ‖v‖ = 1) :
    (∫⁻ x in ball (0 : E) 1, ENNReal.ofReal ((inner ℝ x v) ^ 2) ∂μ) =
      piOneAngularMoment μ := by
  exact lintegral_ball_inner_sq_unit_invariant μ hv norm_piOneCanonicalUnit

/-- The common angular coefficient is strictly positive. -/
theorem piOneAngularMoment_pos (μ : Measure E) [μ.IsAddHaarMeasure] :
    0 < piOneAngularMoment μ :=
  lintegral_ball_inner_sq_pos μ norm_piOneCanonicalUnit

/-- The common angular coefficient is finite. -/
theorem piOneAngularMoment_ne_top (μ : Measure E) [μ.IsAddHaarMeasure] :
    piOneAngularMoment μ ≠ ⊤ :=
  lintegral_ball_inner_sq_ne_top μ piOneCanonicalUnit

/-- Direction-independent form of `levyExp_PiOne_coercive`. -/
theorem levyExp_PiOne_coercive_uniform (μ : Measure E) [μ.IsAddHaarMeasure] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) {u : E} (hu : 2 ≤ ‖u‖) :
    ENNReal.ofReal ((2 / Real.pi ^ 2) * (α / ((finrank ℝ E : ℝ) + α) / 2) *
      ((2 + (finrank ℝ E : ℝ)) / (2 - α)) * ‖u‖ ^ α) * piOneAngularMoment μ ≤
        levyExp (PiOne α μ) u := by
  have hu0 : 0 < ‖u‖ := by linarith
  have hv : ‖‖u‖⁻¹ • u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hu0, inv_mul_cancel₀ hu0.ne']
  have h := levyExp_PiOne_coercive μ hα hα2 hu
  rwa [lintegral_ball_inner_sq_eq_piOneAngularMoment μ hv] at h

/-- Direction-independent real coercive exponent estimate. -/
theorem levyPsi_PiOne_coercive_uniform (μ : Measure E) [μ.IsAddHaarMeasure] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) {u : E} (hu : 2 ≤ ‖u‖) :
    ((2 / Real.pi ^ 2) * (α / ((finrank ℝ E : ℝ) + α) / 2) *
      ((2 + (finrank ℝ E : ℝ)) / (2 - α)) * ‖u‖ ^ α) *
        (piOneAngularMoment μ).toReal ≤ levyPsi (PiOne α μ) u := by
  have hu0 : 0 < ‖u‖ := by linarith
  have hv : ‖‖u‖⁻¹ • u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hu0, inv_mul_cancel₀ hu0.ne']
  have h := levyPsi_PiOne_coercive μ hα hα2 hu
  rwa [lintegral_ball_inner_sq_eq_piOneAngularMoment μ hv] at h

/-- Direction-independent high-frequency characteristic-modulus bound. -/
theorem norm_charFun_piOneTransition_coercive_uniform
    (μ : Measure E) [μ.IsAddHaarMeasure] {α : ℝ} (hα : 0 < α) (hα2 : α < 2)
    (t : ℝ≥0) {u : E} (hu : 2 ≤ ‖u‖) :
    ‖charFun (piOneTransition μ hα hα2 t : Measure E) u‖ ≤
      Real.exp (-(t : ℝ) * (((2 / Real.pi ^ 2) *
        (α / ((finrank ℝ E : ℝ) + α) / 2) *
        ((2 + (finrank ℝ E : ℝ)) / (2 - α)) * ‖u‖ ^ α) *
          (piOneAngularMoment μ).toReal)) := by
  have hu0 : 0 < ‖u‖ := by linarith
  have hv : ‖‖u‖⁻¹ • u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hu0, inv_mul_cancel₀ hu0.ne']
  have h := norm_charFun_piOneTransition_coercive μ hα hα2 t hu
  rwa [lintegral_ball_inner_sq_eq_piOneAngularMoment μ hv] at h

/-- Nonvacuity of the uniform high-frequency lower bound: the full real coefficient is
strictly positive. -/
theorem piOne_coercive_coefficient_pos (μ : Measure E) [μ.IsAddHaarMeasure] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) {u : E} (hu : 2 ≤ ‖u‖) :
    0 < ((2 / Real.pi ^ 2) * (α / ((finrank ℝ E : ℝ) + α) / 2) *
      ((2 + (finrank ℝ E : ℝ)) / (2 - α)) * ‖u‖ ^ α) *
        (piOneAngularMoment μ).toReal := by
  have hu0 : 0 < ‖u‖ := by linarith
  have hd : (0 : ℝ) < (finrank ℝ E : ℝ) := by
    exact_mod_cast Module.finrank_pos (R := ℝ) (M := E)
  have hJ : 0 < (piOneAngularMoment μ).toReal :=
    ENNReal.toReal_pos (piOneAngularMoment_pos μ).ne' (piOneAngularMoment_ne_top μ)
  positivity

#print axioms levyDensOne_pos_of_norm_lt_one
#print axioms half_levyDensInf_le_levyDensOne
#print axioms levyPsi_PiOne_pos
#print axioms levyExp_PiOne_small_ball_lower
#print axioms levyExp_PiOne_coercive
#print axioms lintegral_ball_inner_sq_pos
#print axioms lintegral_ball_inner_sq_ne_top
#print axioms levyPsi_PiOne_coercive
#print axioms norm_charFun_piOneTransition_coercive
#print axioms norm_charFun_piOneTransition
#print axioms norm_charFun_piOneTransition_lt_one
#print axioms exists_linearIsometryEquiv_map_unit
#print axioms measurePreserving_addHaar_linearIsometryEquiv
#print axioms lintegral_ball_inner_sq_unit_invariant
#print axioms lintegral_ball_inner_sq_eq_piOneAngularMoment
#print axioms piOneAngularMoment_pos
#print axioms piOneAngularMoment_ne_top
#print axioms levyExp_PiOne_coercive_uniform
#print axioms levyPsi_PiOne_coercive_uniform
#print axioms norm_charFun_piOneTransition_coercive_uniform
#print axioms piOne_coercive_coefficient_pos

end PercLib.CriticalLRP.LevyAnalysis
