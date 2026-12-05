module

public import PercLib.CriticalLRP.LevyAnalysis.I534.Primitive.Final

/-!
Integrated from `.ultramath/smx6stqzi/m5/RieszConv.lean` at source base
`02feb43807cc159ad3ae2fb37bae8b8dfab7a480`. Independently rebuilt and axiom-checked
before migration. This is a Riesz-model diagram estimate, not full Lemma I.5.34.
-/

/-!
# Direction A: the Riesz convolution-decay estimate (`hconv`)

Auxiliary lemmas: translation of a ball integral against `‖x - y‖`, and the
`R ^ d`-scaling of the tail of a polynomial weight.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

@[expose] public section

noncomputable section

open MeasureTheory Metric
open scoped ENNReal BigOperators Pointwise

namespace PercLib.CriticalLRP.Orchestration.I534

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ## Membership in balls, in terms of norms -/

theorem mem_ball_zero_iff_norm {R : ℝ} {y : E} : y ∈ ball (0 : E) R ↔ ‖y‖ < R := by
  rw [mem_ball, dist_eq_norm, sub_zero]

theorem mem_ball_iff_norm' {x y : E} {R : ℝ} : y ∈ ball x R ↔ ‖y - x‖ < R := by
  rw [mem_ball, dist_eq_norm]

/-! ## Translation of a ball integral against `‖x - y‖` -/

/-- Transport of a ball integral to the ball centred at `x`: substituting `z = x - y`
turns the ball of radius `R` around `0` into the ball of radius `R` around `x`. -/
theorem lintegral_ball_sub_left {f : E → ℝ≥0∞} (x : E) {R : ℝ} :
    ∫⁻ y in ball (0 : E) R, f (x - y) = ∫⁻ y in ball x R, f y := by
  have hmeas : MeasurableSet (ball (0 : E) R) := measurableSet_ball
  set φ : E → ℝ≥0∞ := (ball (0 : E) R).indicator fun y => f (x - y) with hφ
  have h1 : ∫⁻ y in ball (0 : E) R, f (x - y) = ∫⁻ y, φ y :=
    (lintegral_indicator hmeas (fun y => f (x - y))).symm
  have h2 : ∫⁻ y, φ y = ∫⁻ y, φ (x - y) := (lintegral_sub_left_eq_self φ x).symm
  have h3 : ∀ y : E, φ (x - y) = (ball x R).indicator f y := by
    intro y
    have hiff : (x - y ∈ ball (0 : E) R) ↔ (y ∈ ball x R) := by
      rw [mem_ball_zero_iff_norm, mem_ball_iff_norm', norm_sub_rev]
    rw [hφ]
    by_cases h : y ∈ ball x R
    · rw [Set.indicator_of_mem (hiff.mpr h), Set.indicator_of_mem h, sub_sub_cancel]
    · rw [Set.indicator_of_notMem (fun hc => h (hiff.mp hc)), Set.indicator_of_notMem h]
  rw [h1, h2]
  simp only [h3]
  exact lintegral_indicator measurableSet_ball f

/-- The Riesz ball integral transported to the ball centred at `x`. -/
theorem lintegral_ball_riesz_eq (s : ℝ) (x : E) (R : ℝ) :
    ∫⁻ y in ball (0 : E) R, ENNReal.ofReal (‖x - y‖ ^ (-s)) =
      ∫⁻ y in ball x R, ENNReal.ofReal (‖y‖ ^ (-s)) := by
  have h := lintegral_ball_sub_left (f := fun z : E => ENNReal.ofReal (‖z‖ ^ (-s))) x (R := R)
  simpa using h

/-- The `ℝ≥0∞` integral of the Riesz kernel over a ball centred at `x` is at most the
integral over the concentric ball of radius `‖x‖ + R`. -/
theorem lintegral_ball_riesz_le {s : ℝ} (x : E) {R : ℝ} :
    ∫⁻ y in ball (0 : E) R, ENNReal.ofReal (‖x - y‖ ^ (-s)) ≤
      ∫⁻ y in ball (0 : E) (‖x‖ + R), ENNReal.ofReal (‖y‖ ^ (-s)) := by
  rw [lintegral_ball_riesz_eq s x R]
  apply lintegral_mono_set
  intro y hy
  rw [mem_ball_iff_norm'] at hy
  rw [mem_ball_zero_iff_norm]
  have h : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by
    have := norm_le_norm_add_norm_sub x y
    rw [norm_sub_rev] at this
    linarith
  linarith

/-! ## Pointwise comparison of `‖y‖ ^ (-q)` and `(1 + ‖y‖) ^ (-q)` -/

theorem norm_rpow_le_one_add_rpow {q : ℝ} (hq : 0 < q) {R : ℝ} (hR : 0 < R) {y : E}
    (hy : y ∈ (ball (0 : E) R)ᶜ) :
    ‖y‖ ^ (-q) ≤ (1 + 1 / R) ^ q * (1 + ‖y‖) ^ (-q) := by
  have hyR : R ≤ ‖y‖ := by
    rw [Set.mem_compl_iff, mem_ball_zero_iff_norm, not_lt] at hy
    exact hy
  have hypos : (0 : ℝ) < ‖y‖ := lt_of_lt_of_le hR hyR
  have hbase : (0 : ℝ) < 1 + ‖y‖ := by positivity
  have hlin : 1 + ‖y‖ ≤ (1 + 1 / R) * ‖y‖ := by
    have hdiv : 1 ≤ ‖y‖ / R := by
      rw [le_div_iff₀ hR]
      linarith
    have h2 : (1 + 1 / R) * ‖y‖ = ‖y‖ + ‖y‖ / R := by
      field_simp
    nlinarith
  have h2 : (1 + ‖y‖) ^ q ≤ ((1 + 1 / R) * ‖y‖) ^ q :=
    Real.rpow_le_rpow (le_of_lt hbase) hlin (le_of_lt hq)
  rw [Real.mul_rpow (by positivity) (norm_nonneg y)] at h2
  have hb : (0 : ℝ) < ‖y‖ ^ q := Real.rpow_pos_of_pos hypos q
  have hc : (0 : ℝ) < (1 + ‖y‖) ^ q := Real.rpow_pos_of_pos hbase q
  have hA : (0 : ℝ) < (1 + 1 / R) ^ q := Real.rpow_pos_of_pos (by positivity) q
  rw [Real.rpow_neg (le_of_lt hypos), Real.rpow_neg (le_of_lt hbase)]
  rw [show (1 + 1 / R) ^ q * ((1 + ‖y‖) ^ q)⁻¹ = (1 + 1 / R) ^ q / (1 + ‖y‖) ^ q from by ring,
    show (‖y‖ ^ q)⁻¹ = 1 / ‖y‖ ^ q from by ring,
    div_le_div_iff₀ hb hc]
  simpa using h2

/-- The tail of the polynomial weight decays like `R ^ (d - q)`. -/
theorem integral_compl_ball_weight_le {q : ℝ} (hq : 0 < q)
    (hn : (Module.finrank ℝ E : ℝ) < q) {R : ℝ} (hR : 0 < R) :
    ∫ y in (ball (0 : E) R)ᶜ, (1 + ‖y‖) ^ (-q) ≤
      R ^ ((Module.finrank ℝ E : ℝ) - q) * ∫ z in (ball (0 : E) 1)ᶜ, ‖z‖ ^ (-q) := by
  -- integrability of the two tails
  have hint1 : IntegrableOn (fun y : E => (1 + ‖y‖) ^ (-q)) ((ball (0 : E) R)ᶜ) volume :=
    (integrable_one_add_norm (μ := volume) hn).integrableOn
  have hint2 : Integrable (fun y : E => ‖y‖ ^ (-q)) (volume.restrict ((ball (0 : E) R)ᶜ)) := by
    have h0 : Integrable (fun y : E => (1 + ‖y‖) ^ (-q)) volume :=
      integrable_one_add_norm (μ := volume) (E := E) hn
    have hmaj : Integrable (fun y : E => (1 + 1 / R) ^ q * (1 + ‖y‖) ^ (-q)) volume :=
      h0.const_mul ((1 + 1 / R) ^ q)
    have hmaj' : Integrable (fun y : E => (1 + 1 / R) ^ q * (1 + ‖y‖) ^ (-q))
        (volume.restrict ((ball (0 : E) R)ᶜ)) := hmaj.integrableOn
    refine hmaj'.mono' ?_ ?_
    · exact (by fun_prop : Measurable fun y : E => ‖y‖ ^ (-q)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem (measurableSet_ball.compl)] with y hy
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg y) _)]
      exact norm_rpow_le_one_add_rpow hq hR hy
  -- step 1: weight dominated by the norm power on the tail
  have hstep1 : ∫ y in (ball (0 : E) R)ᶜ, (1 + ‖y‖) ^ (-q) ≤
      ∫ y in (ball (0 : E) R)ᶜ, ‖y‖ ^ (-q) := by
    apply integral_mono_ae hint1 hint2
    filter_upwards [ae_restrict_mem (measurableSet_ball.compl)] with y hy
    have hyR : R ≤ ‖y‖ := by
      rw [Set.mem_compl_iff, mem_ball_zero_iff_norm, not_lt] at hy
      exact hy
    exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hR hyR)
      (by linarith [norm_nonneg y]) (by linarith)
  -- step 2: scaling of the tail
  have hscale := Measure.setIntegral_comp_smul_of_pos (μ := volume)
    (f := fun y : E => ‖y‖ ^ (-q)) (s := (ball (0 : E) 1)ᶜ) (R := R) hR
  have hsmul : R • (ball (0 : E) 1)ᶜ = (ball (0 : E) R)ᶜ := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [Set.mem_compl_iff, mem_ball_zero_iff_norm, not_lt] at hz ⊢
      rw [norm_smul, Real.norm_of_nonneg hR.le]
      nlinarith
    · intro hy
      rw [Set.mem_compl_iff, mem_ball_zero_iff_norm, not_lt] at hy
      refine ⟨R⁻¹ • y, ?_, ?_⟩
      · rw [Set.mem_compl_iff, mem_ball_zero_iff_norm, not_lt]
        rw [norm_smul, Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ R⁻¹)]
        have h1 : 1 ≤ R⁻¹ * ‖y‖ := by
          rw [← div_eq_inv_mul, le_div_iff₀ hR]
          linarith
        linarith
      · exact smul_inv_smul₀ (ne_of_gt hR) y
  rw [hsmul] at hscale
  -- `hscale : ∫ x in (ball 0 1)ᶜ, ‖R • x‖ ^ (-q) = (R ^ d)⁻¹ • ∫ x in (ball 0 R)ᶜ, ‖x‖ ^ (-q)`
  have hpoint : ∀ x : E, ‖R • x‖ ^ (-q) = R ^ (-q) * ‖x‖ ^ (-q) := by
    intro x
    rw [norm_smul, Real.norm_of_nonneg hR.le, Real.mul_rpow hR.le (norm_nonneg x)]
  simp only [hpoint, integral_const_mul, smul_eq_mul] at hscale
  -- multiply `hscale` by `R ^ d`
  have hRd : R ^ (Module.finrank ℝ E) * (R ^ (Module.finrank ℝ E))⁻¹ = (1 : ℝ) :=
    mul_inv_cancel₀ (ne_of_gt (pow_pos hR _))
  have hkey : ∫ x in (ball (0 : E) R)ᶜ, ‖x‖ ^ (-q) =
      R ^ (Module.finrank ℝ E) * (R ^ (-q) * ∫ z in (ball (0 : E) 1)ᶜ, ‖z‖ ^ (-q)) := by
    rw [hscale, ← mul_assoc, hRd, one_mul]
  calc ∫ y in (ball (0 : E) R)ᶜ, (1 + ‖y‖) ^ (-q)
      ≤ ∫ x in (ball (0 : E) R)ᶜ, ‖x‖ ^ (-q) := hstep1
    _ = R ^ (Module.finrank ℝ E) * (R ^ (-q) * ∫ z in (ball (0 : E) 1)ᶜ, ‖z‖ ^ (-q)) := hkey
    _ = R ^ ((Module.finrank ℝ E : ℝ) - q) * ∫ z in (ball (0 : E) 1)ᶜ, ‖z‖ ^ (-q) := by
        rw [← mul_assoc, ← Real.rpow_natCast R (Module.finrank ℝ E), ← Real.rpow_add hR,
          show (Module.finrank ℝ E : ℝ) + -q = (Module.finrank ℝ E : ℝ) - q by ring]


/-! ## The three constants of the convolution estimate -/

/-- The mass of the Riesz kernel `‖z‖ ^ (-s)` on the unit ball. -/
noncomputable def ballKernelMass (s : ℝ) : ℝ :=
  ∫ z in ball (0 : E) 1, ‖z‖ ^ (-s)

/-- The mass of the polynomial weight `(1 + ‖z‖) ^ (-q)`. -/
noncomputable def weightMass (q : ℝ) : ℝ :=
  ∫ z : E, (1 + ‖z‖) ^ (-q)

/-- The mass of `‖z‖ ^ (-q)` on the complement of the unit ball. -/
noncomputable def farMass (q : ℝ) : ℝ :=
  ∫ z in (ball (0 : E) 1)ᶜ, ‖z‖ ^ (-q)

/-- The constant of the convolution-decay estimate. -/
noncomputable def convK (s : ℝ) : ℝ :=
  4 ^ s * weightMass (E := E) (2 * s) +
    2 ^ (2 * s) * 3 ^ ((Module.finrank ℝ E : ℝ) - s) * ballKernelMass (E := E) s +
    4 ^ s * farMass (E := E) (3 * s) +
    2 ^ s * (3 ^ ((Module.finrank ℝ E : ℝ) - s) * ballKernelMass (E := E) s +
      4 ^ s * 2 ^ ((Module.finrank ℝ E : ℝ) - 3 * s) * farMass (E := E) (3 * s))

theorem ballKernelMass_nonneg (s : ℝ) : 0 ≤ ballKernelMass (E := E) s :=
  integral_nonneg fun z => Real.rpow_nonneg (norm_nonneg z) _

theorem weightMass_nonneg (q : ℝ) : 0 ≤ weightMass (E := E) q :=
  integral_nonneg fun z => Real.rpow_nonneg (by positivity) _

theorem farMass_nonneg (q : ℝ) : 0 ≤ farMass (E := E) q :=
  integral_nonneg fun z => Real.rpow_nonneg (norm_nonneg z) _

theorem convK_nonneg (s : ℝ) : 0 ≤ convK (E := E) s := by
  unfold convK
  have h1 := ballKernelMass_nonneg (E := E) s
  have h2 := weightMass_nonneg (E := E) (2 * s)
  have h3 := farMass_nonneg (E := E) (3 * s)
  positivity

/-! ## `ℝ≥0∞` forms of the constants -/

/-- The Riesz kernel as `ofReal` of a real power. -/
theorem rieszKernel_eq_ofReal_rpow {β : ℝ} (x y : E) :
    rieszKernel β x y = ENNReal.ofReal (‖x - y‖ ^ (-(((Module.finrank ℝ E : ℝ)) - β))) := by
  rw [rieszKernel]
  congr 1
  congr 1
  ring

theorem measurable_rieszKernel (β : ℝ) (x : E) : Measurable fun y : E => rieszKernel β x y := by
  simp only [rieszKernel]
  fun_prop

theorem lintegral_ofReal_weightMass {q : ℝ} (hq : (Module.finrank ℝ E : ℝ) < q) :
    ∫⁻ z : E, ENNReal.ofReal ((1 + ‖z‖) ^ (-q)) = ENNReal.ofReal (weightMass (E := E) q) := by
  have hint : Integrable (fun z : E => (1 + ‖z‖) ^ (-q)) volume :=
    integrable_one_add_norm (μ := volume) (E := E) hq
  have hnn : 0 ≤ᵐ[volume] fun z : E => (1 + ‖z‖) ^ (-q) :=
    Filter.Eventually.of_forall fun z => Real.rpow_nonneg (by positivity) _
  rw [weightMass, ← ofReal_integral_eq_lintegral_ofReal hint hnn]

/-- Pulling a nonnegative real constant out of an `ofReal` set integral. -/
theorem lintegral_ofReal_const_mul {c : ℝ} (hc : 0 ≤ c) {g : E → ℝ} (hg : Measurable g)
    {t : Set E} :
    ∫⁻ y in t, ENNReal.ofReal (c * g y) = ENNReal.ofReal c * ∫⁻ y in t, ENNReal.ofReal (g y) := by
  rw [← lintegral_const_mul]
  · apply lintegral_congr
    intro y
    rw [ENNReal.ofReal_mul hc]
  · exact hg.ennreal_ofReal

theorem integrableOn_rpow_neg_ball {s : ℝ} (hs0 : 0 < s)
    (hsl : s < (Module.finrank ℝ E : ℝ)) (S : ℝ) :
    IntegrableOn (fun z : E => ‖z‖ ^ (-s)) (ball (0 : E) S) volume := by
  have hfin : 1 ≤ Module.finrank ℝ E := by
    have h : (0 : ℝ) < (Module.finrank ℝ E : ℝ) := lt_trans hs0 hsl
    have h' : 0 < Module.finrank ℝ E := by exact_mod_cast h
    omega
  refine integrableOn_ball_of_norm_le_rpow (F := ℝ) (C := 1) hfin hsl ?_ ?_
  · filter_upwards with z
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _), one_mul]
  · exact (by fun_prop : Measurable fun z : E => ‖z‖ ^ (-s)).aestronglyMeasurable

theorem lintegral_ball_rpow {s : ℝ} (hs0 : 0 < s) (hsl : s < (Module.finrank ℝ E : ℝ))
    {S : ℝ} (hS : 0 < S) :
    ∫⁻ z in ball (0 : E) S, ENNReal.ofReal (‖z‖ ^ (-s)) =
      ENNReal.ofReal (S ^ ((Module.finrank ℝ E : ℝ) - s) * ballKernelMass (E := E) s) := by
  have hβ0 : 0 < (Module.finrank ℝ E : ℝ) - s := by linarith
  have hβ : (Module.finrank ℝ E : ℝ) - s < (Module.finrank ℝ E : ℝ) := by linarith
  have h1 : ∫⁻ z in ball (0 : E) S, ENNReal.ofReal (‖z‖ ^ (-s)) =
      ∫⁻ z in ball (0 : E) S, rieszKernel ((Module.finrank ℝ E : ℝ) - s) z 0 := by
    apply lintegral_congr
    intro z
    rw [rieszKernel_eq_ofReal_rpow, sub_zero]
    congr 1
    ring_nf
  have h2 : ∫⁻ z in ball (0 : E) 1, rieszKernel ((Module.finrank ℝ E : ℝ) - s) z 0 =
      ENNReal.ofReal (ballKernelMass (E := E) s) := by
    have h1' : ∫⁻ z in ball (0 : E) 1, rieszKernel ((Module.finrank ℝ E : ℝ) - s) z 0 =
        ∫⁻ z in ball (0 : E) 1, ENNReal.ofReal (‖z‖ ^ (-s)) := by
      apply lintegral_congr
      intro z
      rw [rieszKernel_eq_ofReal_rpow, sub_zero]
      congr 1
      ring_nf
    rw [h1', ballKernelMass, ofReal_integral_eq_lintegral_ofReal
      (integrableOn_rpow_neg_ball hs0 hsl 1)
      (Filter.Eventually.of_forall fun z => Real.rpow_nonneg (norm_nonneg z) _)]
  rw [h1, lintegral_rieszKernel_ball hβ0 hβ hS, h2, ← ENNReal.ofReal_mul
    (Real.rpow_nonneg hS.le _)]

theorem lintegral_compl_ball_decay_le {q : ℝ} (hq : 0 < q)
    (hn : (Module.finrank ℝ E : ℝ) < q) {R : ℝ} (hR : 0 < R) :
    ∫⁻ y in (ball (0 : E) R)ᶜ, ENNReal.ofReal ((1 + ‖y‖) ^ (-q)) ≤
      ENNReal.ofReal (R ^ ((Module.finrank ℝ E : ℝ) - q) * farMass (E := E) q) := by
  have hint1 : IntegrableOn (fun y : E => (1 + ‖y‖) ^ (-q)) ((ball (0 : E) R)ᶜ) volume :=
    (integrable_one_add_norm (μ := volume) (E := E) hn).integrableOn
  rw [farMass, ← ofReal_integral_eq_lintegral_ofReal hint1
    (Filter.Eventually.of_forall fun y => Real.rpow_nonneg (by positivity) _)]
  exact ENNReal.ofReal_le_ofReal (integral_compl_ball_weight_le hq hn hR)

/-! ## Elementary real inequalities for the powers -/

theorem one_add_rpow_neg_anti {c : ℝ} (hc : 0 ≤ c) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (1 + b) ^ (-c) ≤ (1 + a) ^ (-c) :=
  Real.rpow_le_rpow_of_nonpos (by linarith : (0:ℝ) < 1 + a) (by linarith) (by linarith)

theorem rpow_neg_mono {c : ℝ} (hc : 0 ≤ c) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    b ^ (-c) ≤ a ^ (-c) :=
  Real.rpow_le_rpow_of_nonpos ha hab (by linarith)

theorem rpow_half_neg (c : ℝ) : ((2 : ℝ)⁻¹) ^ (-c) = 2 ^ c := by
  rw [Real.inv_rpow (by norm_num : (0:ℝ) ≤ 2), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), inv_inv]

theorem div_two_rpow_neg {a : ℝ} (ha : 0 ≤ a) (c : ℝ) :
    (a / 2) ^ (-c) = 2 ^ c * a ^ (-c) := by
  rw [div_eq_mul_inv, Real.mul_rpow ha (by positivity), rpow_half_neg]
  ring

theorem rpow_neg_le_two_mul {c : ℝ} (hc : 0 ≤ c) {t : ℝ} (ht : 1 ≤ t) :
    t ^ (-c) ≤ 2 ^ c * (1 + t) ^ (-c) := by
  have ht0 : (0:ℝ) < t := by linarith
  have h1 : 1 + t ≤ 2 * t := by linarith
  have h2 : (2 * t) ^ (-c) ≤ (1 + t) ^ (-c) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
  calc t ^ (-c) = 2 ^ c * (2 ^ (-c) * t ^ (-c)) := by
        rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0:ℝ) < 2), add_neg_cancel,
          Real.rpow_zero, one_mul]
    _ = 2 ^ c * (2 * t) ^ (-c) := by rw [Real.mul_rpow (by norm_num) (le_of_lt ht0)]
    _ ≤ 2 ^ c * (1 + t) ^ (-c) := mul_le_mul_of_nonneg_left h2 (by positivity)

/-! ## The real arithmetic of the two cases -/

/-- Case `1 ≤ ‖x‖`: the three region bounds sum to at most `convK s · (1 + ‖x‖) ^ (-s)`. -/
theorem key_ineq_large {s : ℝ} (hs : 0 < s) (hsl : s < (Module.finrank ℝ E : ℝ))
    (h2s : (Module.finrank ℝ E : ℝ) < 2 * s) {r : ℝ} (hr : 1 ≤ r) :
    2 ^ s * r ^ (-s) * weightMass (E := E) (2 * s) +
        2 ^ (2 * s) * (1 + r) ^ (-(2 * s)) * (3 * r) ^ ((Module.finrank ℝ E : ℝ) - s) *
          ballKernelMass (E := E) s +
      4 ^ s * (2 * r) ^ ((Module.finrank ℝ E : ℝ) - 3 * s) * farMass (E := E) (3 * s) ≤
      convK (E := E) s * (1 + r) ^ (-s) := by
  have hr0 : (0 : ℝ) < r := by linarith
  have h1r : (0 : ℝ) < 1 + r := by linarith
  set n : ℝ := (Module.finrank ℝ E : ℝ) with hn_def
  have hβ0 : 0 < n - s := by linarith
  have hβs : n - s ≤ s := by linarith
  set w : ℝ := weightMass (E := E) (2 * s) with hw_def
  set b : ℝ := ballKernelMass (E := E) s with hb_def
  set f : ℝ := farMass (E := E) (3 * s) with hf_def
  have hw : 0 ≤ w := weightMass_nonneg (E := E) (2 * s)
  have hb : 0 ≤ b := ballKernelMass_nonneg (E := E) s
  have hf : 0 ≤ f := farMass_nonneg (E := E) (3 * s)
  have hC : (0 : ℝ) ≤ (1 + r) ^ (-s) := Real.rpow_nonneg (le_of_lt h1r) _
  -- Ingredient 1: the weight region
  have e1 : 2 ^ s * r ^ (-s) * w ≤ 4 ^ s * w * (1 + r) ^ (-s) := by
    have hle : r ^ (-s) ≤ 2 ^ s * (1 + r) ^ (-s) := rpow_neg_le_two_mul hs.le hr
    have h4 : (2:ℝ) ^ s * (2:ℝ) ^ s = (4:ℝ) ^ s := by
      rw [← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (0:ℝ) ≤ 2)]
      norm_num
    calc 2 ^ s * r ^ (-s) * w ≤ 2 ^ s * (2 ^ s * (1 + r) ^ (-s)) * w := by
          apply mul_le_mul_of_nonneg_right _ hw
          exact mul_le_mul_of_nonneg_left hle (by positivity)
      _ = 4 ^ s * w * (1 + r) ^ (-s) := by rw [← h4]; ring
  -- Ingredient 2: the middle region
  have e2 : 2 ^ (2 * s) * (1 + r) ^ (-(2 * s)) * (3 * r) ^ (n - s) * b ≤
      2 ^ (2 * s) * 3 ^ (n - s) * b * (1 + r) ^ (-s) := by
    have h3 : (0 : ℝ) < 3 * r := by linarith
    have hkey1 : (3 * r) ^ (n - s) ≤ 3 ^ (n - s) * (1 + r) ^ s := by
      have hbase : 3 * r ≤ 3 * (1 + r) := by linarith
      have hstep1 : (3 * r) ^ (n - s) ≤ (3 * (1 + r)) ^ (n - s) :=
        Real.rpow_le_rpow (le_of_lt h3) hbase (le_of_lt hβ0)
      have hstep2 : (3 * (1 + r)) ^ (n - s) = 3 ^ (n - s) * (1 + r) ^ (n - s) :=
        Real.mul_rpow (by norm_num) (le_of_lt h1r)
      have hstep3 : (1 + r) ^ (n - s) ≤ (1 + r) ^ s :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) hβs
      rw [hstep2] at hstep1
      exact hstep1.trans (mul_le_mul_of_nonneg_left hstep3
        (le_of_lt (Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 3) (n - s))))
    have hstep : 2 ^ (2 * s) * (1 + r) ^ (-(2 * s)) * (3 ^ (n - s) * (1 + r) ^ s) * b =
        2 ^ (2 * s) * 3 ^ (n - s) * b * (1 + r) ^ (-s) := by
      have hpow : (1 + r) ^ (-(2 * s)) * (1 + r) ^ s = (1 + r) ^ (-s) := by
        rw [← Real.rpow_add h1r]
        congr 1
        ring
      calc 2 ^ (2 * s) * (1 + r) ^ (-(2 * s)) * (3 ^ (n - s) * (1 + r) ^ s) * b
          = 2 ^ (2 * s) * 3 ^ (n - s) * b * ((1 + r) ^ (-(2 * s)) * (1 + r) ^ s) := by ring
        _ = 2 ^ (2 * s) * 3 ^ (n - s) * b * (1 + r) ^ (-s) := by rw [hpow]
    calc 2 ^ (2 * s) * (1 + r) ^ (-(2 * s)) * (3 * r) ^ (n - s) * b
        ≤ 2 ^ (2 * s) * (1 + r) ^ (-(2 * s)) * (3 ^ (n - s) * (1 + r) ^ s) * b := by
          apply mul_le_mul_of_nonneg_right _ hb
          exact mul_le_mul_of_nonneg_left hkey1 (by positivity)
      _ = 2 ^ (2 * s) * 3 ^ (n - s) * b * (1 + r) ^ (-s) := hstep
  -- Ingredient 3: the far region
  have e3 : 4 ^ s * (2 * r) ^ (n - 3 * s) * f ≤ 4 ^ s * f * (1 + r) ^ (-s) := by
    have hkey1 : (2 * r) ^ (n - 3 * s) ≤ (1 + r) ^ (n - 3 * s) :=
      Real.rpow_le_rpow_of_nonpos h1r (by linarith) (by linarith)
    have hkey2 : (1 + r) ^ (n - 3 * s) ≤ (1 + r) ^ (-s) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    calc 4 ^ s * (2 * r) ^ (n - 3 * s) * f
        ≤ 4 ^ s * (1 + r) ^ (n - 3 * s) * f := by
          apply mul_le_mul_of_nonneg_right _ hf
          exact mul_le_mul_of_nonneg_left hkey1 (by positivity)
      _ ≤ 4 ^ s * (1 + r) ^ (-s) * f := by
          apply mul_le_mul_of_nonneg_right _ hf
          exact mul_le_mul_of_nonneg_left hkey2 (by positivity)
      _ = 4 ^ s * f * (1 + r) ^ (-s) := by ring
  -- sum up
  have hnonneg4 : (0 : ℝ) ≤ 2 ^ s * (3 ^ (n - s) * b + 4 ^ s * 2 ^ (n - 3 * s) * f) := by
    have h1 := Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) s
    have h2 := Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 4) s
    have h3 := Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) (n - 3 * s)
    have h4 := Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 3) (n - s)
    positivity
  have hconv : convK (E := E) s =
      4 ^ s * w + 2 ^ (2 * s) * 3 ^ (n - s) * b + 4 ^ s * f +
        2 ^ s * (3 ^ (n - s) * b + 4 ^ s * 2 ^ (n - 3 * s) * f) := rfl
  have hsum : 2 ^ s * r ^ (-s) * w + 2 ^ (2 * s) * (1 + r) ^ (-(2 * s)) * (3 * r) ^ (n - s) * b +
      4 ^ s * (2 * r) ^ (n - 3 * s) * f ≤
      (4 ^ s * w + 2 ^ (2 * s) * 3 ^ (n - s) * b + 4 ^ s * f) * (1 + r) ^ (-s) := by
    calc 2 ^ s * r ^ (-s) * w + 2 ^ (2 * s) * (1 + r) ^ (-(2 * s)) * (3 * r) ^ (n - s) * b +
          4 ^ s * (2 * r) ^ (n - 3 * s) * f
        ≤ 4 ^ s * w * (1 + r) ^ (-s) + 2 ^ (2 * s) * 3 ^ (n - s) * b * (1 + r) ^ (-s) +
            4 ^ s * f * (1 + r) ^ (-s) := by linarith
      _ = (4 ^ s * w + 2 ^ (2 * s) * 3 ^ (n - s) * b + 4 ^ s * f) * (1 + r) ^ (-s) := by ring
  calc 2 ^ s * r ^ (-s) * w + 2 ^ (2 * s) * (1 + r) ^ (-(2 * s)) * (3 * r) ^ (n - s) * b +
        4 ^ s * (2 * r) ^ (n - 3 * s) * f
      ≤ (4 ^ s * w + 2 ^ (2 * s) * 3 ^ (n - s) * b + 4 ^ s * f) * (1 + r) ^ (-s) := hsum
    _ ≤ convK (E := E) s * (1 + r) ^ (-s) := by
        rw [hconv]
        apply mul_le_mul_of_nonneg_right _ hC
        linarith

/-- Case `‖x‖ ≤ 1`. -/
theorem key_ineq_small {s : ℝ} (hs : 0 < s) {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1) :
    3 ^ ((Module.finrank ℝ E : ℝ) - s) * ballKernelMass (E := E) s +
        4 ^ s * 2 ^ ((Module.finrank ℝ E : ℝ) - 3 * s) * farMass (E := E) (3 * s) ≤
      convK (E := E) s * (1 + r) ^ (-s) := by
  set n : ℝ := (Module.finrank ℝ E : ℝ) with hn_def
  set b : ℝ := ballKernelMass (E := E) s with hb_def
  set f : ℝ := farMass (E := E) (3 * s) with hf_def
  have hb : 0 ≤ b := ballKernelMass_nonneg (E := E) s
  have hf : 0 ≤ f := farMass_nonneg (E := E) (3 * s)
  have h1r : (0 : ℝ) < 1 + r := by linarith
  have hC : (0 : ℝ) < (1 + r) ^ (-s) := Real.rpow_pos_of_pos h1r _
  have h2s : (0 : ℝ) < 2 ^ s := Real.rpow_pos_of_pos (by norm_num) s
  have hunit : 2 ^ s * 2 ^ (-s) = (1 : ℝ) := by
    rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2), add_neg_cancel, Real.rpow_zero]
  -- `2 ^ (-s) ≤ (1 + r) ^ (-s)`
  have hle : (2:ℝ) ^ (-s) ≤ (1 + r) ^ (-s) := by
    have h := one_add_rpow_neg_anti (c := s) hs.le hr0 hr
    simpa only [one_add_one_eq_two] using h
  have hSp : 0 ≤ 3 ^ (n - s) * b + 4 ^ s * 2 ^ (n - 3 * s) * f := by
    have h1 := Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 3) (n - s)
    have h2 := Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) (n - 3 * s)
    have h3 := Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 4) s
    positivity
  have hS : 3 ^ (n - s) * b + 4 ^ s * 2 ^ (n - 3 * s) * f ≤
      2 ^ s * (3 ^ (n - s) * b + 4 ^ s * 2 ^ (n - 3 * s) * f) * (1 + r) ^ (-s) := by
    calc 3 ^ (n - s) * b + 4 ^ s * 2 ^ (n - 3 * s) * f
        = 2 ^ s * 2 ^ (-s) * (3 ^ (n - s) * b + 4 ^ s * 2 ^ (n - 3 * s) * f) := by
          rw [hunit]; ring
      _ ≤ 2 ^ s * (1 + r) ^ (-s) * (3 ^ (n - s) * b + 4 ^ s * 2 ^ (n - 3 * s) * f) := by
          apply mul_le_mul_of_nonneg_right _ hSp
          exact mul_le_mul_of_nonneg_left hle h2s.le
      _ = 2 ^ s * (3 ^ (n - s) * b + 4 ^ s * 2 ^ (n - 3 * s) * f) * (1 + r) ^ (-s) := by ring
  have hconv : convK (E := E) s =
      4 ^ s * weightMass (E := E) (2 * s) + 2 ^ (2 * s) * 3 ^ (n - s) * b + 4 ^ s * f +
        2 ^ s * (3 ^ (n - s) * b + 4 ^ s * 2 ^ (n - 3 * s) * f) := rfl
  have hdom : 2 ^ s * (3 ^ (n - s) * b + 4 ^ s * 2 ^ (n - 3 * s) * f) ≤ convK (E := E) s := by
    rw [hconv]
    have h1 : 0 ≤ 4 ^ s * weightMass (E := E) (2 * s) := by
      have := weightMass_nonneg (E := E) (2 * s)
      positivity
    have h2 : 0 ≤ 2 ^ (2 * s) * 3 ^ (n - s) * b := by
      have := Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 3) (n - s)
      positivity
    have h3 : 0 ≤ 4 ^ s * f := by positivity
    linarith
  calc 3 ^ (n - s) * b + 4 ^ s * 2 ^ (n - 3 * s) * f
      ≤ 2 ^ s * (3 ^ (n - s) * b + 4 ^ s * 2 ^ (n - 3 * s) * f) * (1 + r) ^ (-s) := hS
    _ ≤ convK (E := E) s * (1 + r) ^ (-s) :=
        mul_le_mul_of_nonneg_right hdom hC.le

/-! ## The convolution-decay estimate for the real Riesz kernel -/

theorem lintegral_rpow_mul_decay_le {s : ℝ} (hs0 : 0 < s)
    (hsl : s < (Module.finrank ℝ E : ℝ)) (hn2 : (Module.finrank ℝ E : ℝ) < 2 * s) (x : E) :
    ∫⁻ y, ENNReal.ofReal (‖x - y‖ ^ (-s)) * ENNReal.ofReal ((1 + ‖y‖) ^ (-(2 * s))) ≤
      ENNReal.ofReal (convK (E := E) s) * ENNReal.ofReal ((1 + ‖x‖) ^ (-s)) := by
  have hn : (Module.finrank ℝ E : ℝ) < 3 * s := by linarith
  have hF : ∀ y : E, ENNReal.ofReal (‖x - y‖ ^ (-s)) * ENNReal.ofReal ((1 + ‖y‖) ^ (-(2 * s)))
      = ENNReal.ofReal (‖x - y‖ ^ (-s) * (1 + ‖y‖) ^ (-(2 * s))) := by
    intro y
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _)]
  simp only [hF]
  set F : E → ℝ≥0∞ := fun y => ENNReal.ofReal (‖x - y‖ ^ (-s) * (1 + ‖y‖) ^ (-(2 * s))) with hFdef
  obtain hr | hr := le_or_gt 1 ‖x‖
  · -- ## the case `1 ≤ ‖x‖`
    have hx0 : (0 : ℝ) < ‖x‖ := lt_of_lt_of_le one_pos hr
    set sA : Set E := ball (0 : E) (‖x‖ / 2) with hsA
    set sB : Set E := (ball (0 : E) (‖x‖ / 2))ᶜ ∩ ball (0 : E) (2 * ‖x‖) with hsB
    set sC : Set E := (ball (0 : E) (2 * ‖x‖))ᶜ with hsC
    have hmeasA : MeasurableSet sA := by rw [hsA]; exact measurableSet_ball
    have hmeasB : MeasurableSet sB := by
      rw [hsB]; exact measurableSet_ball.compl.inter measurableSet_ball
    have hmeasC : MeasurableSet sC := by rw [hsC]; exact measurableSet_ball.compl
    -- piece A
    have hA : ∫⁻ y in sA, F y ≤
        ENNReal.ofReal (2 ^ s * ‖x‖ ^ (-s) * weightMass (E := E) (2 * s)) := by
      have hpt : ∀ y ∈ sA, F y ≤
          ENNReal.ofReal (2 ^ s * ‖x‖ ^ (-s) * (1 + ‖y‖) ^ (-(2 * s))) := by
        intro y hy
        rw [hsA, mem_ball_zero_iff_norm] at hy
        apply ENNReal.ofReal_le_ofReal
        have hnorm : ‖x‖ / 2 ≤ ‖x - y‖ := by
          have h3 : ‖x‖ ≤ ‖y‖ + ‖x - y‖ := by
            have h4 := norm_le_norm_add_norm_sub y x
            rw [norm_sub_rev] at h4
            linarith
          linarith
        have hk : ‖x - y‖ ^ (-s) ≤ (‖x‖ / 2) ^ (-s) :=
          rpow_neg_mono hs0.le (by linarith) hnorm
        rw [div_two_rpow_neg (norm_nonneg x) s] at hk
        exact mul_le_mul_of_nonneg_right hk (Real.rpow_nonneg (by positivity) _)
      calc ∫⁻ y in sA, F y
          ≤ ∫⁻ y in sA, ENNReal.ofReal (2 ^ s * ‖x‖ ^ (-s) * (1 + ‖y‖) ^ (-(2 * s))) :=
            setLIntegral_mono' hmeasA hpt
        _ = ENNReal.ofReal (2 ^ s * ‖x‖ ^ (-s)) *
              ∫⁻ y in sA, ENNReal.ofReal ((1 + ‖y‖) ^ (-(2 * s))) :=
            lintegral_ofReal_const_mul (by positivity) (by fun_prop)
        _ ≤ ENNReal.ofReal (2 ^ s * ‖x‖ ^ (-s)) *
              ∫⁻ y : E, ENNReal.ofReal ((1 + ‖y‖) ^ (-(2 * s))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [hsA]
            simpa using lintegral_mono_set (Set.subset_univ (ball (0 : E) (‖x‖ / 2)))
        _ = ENNReal.ofReal (2 ^ s * ‖x‖ ^ (-s)) *
              ENNReal.ofReal (weightMass (E := E) (2 * s)) := by
            rw [lintegral_ofReal_weightMass (by linarith)]
        _ = ENNReal.ofReal (2 ^ s * ‖x‖ ^ (-s) * weightMass (E := E) (2 * s)) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
    -- piece B
    have hB : ∫⁻ y in sB, F y ≤
        ENNReal.ofReal (2 ^ (2 * s) * (1 + ‖x‖) ^ (-(2 * s)) *
          (3 * ‖x‖) ^ ((Module.finrank ℝ E : ℝ) - s) * ballKernelMass (E := E) s) := by
      have hpt : ∀ y ∈ sB, F y ≤
          ENNReal.ofReal (2 ^ (2 * s) * (1 + ‖x‖) ^ (-(2 * s)) * ‖x - y‖ ^ (-s)) := by
        intro y hy
        rw [hsB, Set.mem_inter_iff, Set.mem_compl_iff, mem_ball_zero_iff_norm, not_lt] at hy
        have hhalf : ‖x‖ / 2 ≤ ‖y‖ := hy.1
        apply ENNReal.ofReal_le_ofReal
        have hw : (1 + ‖y‖) ^ (-(2 * s)) ≤ 2 ^ (2 * s) * (1 + ‖x‖) ^ (-(2 * s)) := by
          have h5 : (1 + ‖y‖) ^ (-(2 * s)) ≤ (1 + ‖x‖ / 2) ^ (-(2 * s)) :=
            one_add_rpow_neg_anti (c := 2 * s) (by positivity) (by linarith) hhalf
          have h4 : (2 * (1 + ‖x‖ / 2)) ^ (-(2 * s)) =
              2 ^ (-(2 * s)) * (1 + ‖x‖ / 2) ^ (-(2 * s)) :=
            Real.mul_rpow (by norm_num) (by linarith)
          have h3 : (2 * (1 + ‖x‖ / 2)) ^ (-(2 * s)) ≤ (1 + ‖x‖) ^ (-(2 * s)) :=
            Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
          have hunit : 2 ^ (2 * s) * 2 ^ (-(2 * s)) = (1 : ℝ) := by
            rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2), add_neg_cancel, Real.rpow_zero]
          calc (1 + ‖y‖) ^ (-(2 * s)) ≤ (1 + ‖x‖ / 2) ^ (-(2 * s)) := h5
            _ = 2 ^ (2 * s) * ((2 * (1 + ‖x‖ / 2)) ^ (-(2 * s))) := by
                rw [h4, ← mul_assoc, hunit, one_mul]
            _ ≤ 2 ^ (2 * s) * (1 + ‖x‖) ^ (-(2 * s)) :=
                mul_le_mul_of_nonneg_left h3 (by positivity)
        calc ‖x - y‖ ^ (-s) * (1 + ‖y‖) ^ (-(2 * s))
            ≤ ‖x - y‖ ^ (-s) * (2 ^ (2 * s) * (1 + ‖x‖) ^ (-(2 * s))) :=
              mul_le_mul_of_nonneg_left hw (Real.rpow_nonneg (norm_nonneg _) _)
          _ = 2 ^ (2 * s) * (1 + ‖x‖) ^ (-(2 * s)) * ‖x - y‖ ^ (-s) := by ring
      calc ∫⁻ y in sB, F y
          ≤ ∫⁻ y in sB, ENNReal.ofReal
              (2 ^ (2 * s) * (1 + ‖x‖) ^ (-(2 * s)) * ‖x - y‖ ^ (-s)) :=
            setLIntegral_mono' hmeasB hpt
        _ ≤ ∫⁻ y in ball (0 : E) (2 * ‖x‖), ENNReal.ofReal
              (2 ^ (2 * s) * (1 + ‖x‖) ^ (-(2 * s)) * ‖x - y‖ ^ (-s)) := by
            apply lintegral_mono_set
            rw [hsB]
            exact Set.inter_subset_right
        _ = ENNReal.ofReal (2 ^ (2 * s) * (1 + ‖x‖) ^ (-(2 * s))) *
              ∫⁻ y in ball (0 : E) (2 * ‖x‖), ENNReal.ofReal (‖x - y‖ ^ (-s)) :=
            lintegral_ofReal_const_mul (by positivity) (by fun_prop)
        _ ≤ ENNReal.ofReal (2 ^ (2 * s) * (1 + ‖x‖) ^ (-(2 * s))) *
              ∫⁻ y in ball (0 : E) (‖x‖ + 2 * ‖x‖), ENNReal.ofReal (‖y‖ ^ (-s)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact lintegral_ball_riesz_le x
        _ = ENNReal.ofReal (2 ^ (2 * s) * (1 + ‖x‖) ^ (-(2 * s))) *
              ENNReal.ofReal ((3 * ‖x‖) ^ ((Module.finrank ℝ E : ℝ) - s) *
                ballKernelMass (E := E) s) := by
            have h3 : ‖x‖ + 2 * ‖x‖ = 3 * ‖x‖ := by ring
            rw [h3, lintegral_ball_rpow hs0 hsl (by linarith)]
        _ = ENNReal.ofReal (2 ^ (2 * s) * (1 + ‖x‖) ^ (-(2 * s)) *
              (3 * ‖x‖) ^ ((Module.finrank ℝ E : ℝ) - s) * ballKernelMass (E := E) s) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1
            ring_nf
    -- piece C
    have hkerC : ∀ y : E, y ∈ sC → ‖x - y‖ ^ (-s) ≤ 2 ^ s * ‖y‖ ^ (-s) := by
      intro y hy
      rw [hsC, Set.mem_compl_iff, mem_ball_zero_iff_norm, not_lt] at hy
      have hnorm : ‖y‖ / 2 ≤ ‖x - y‖ := by
        have h3 : ‖y‖ - ‖x‖ ≤ ‖x - y‖ := by
          have h4 := norm_le_norm_add_norm_sub x y
          linarith
        linarith
      have hk : ‖x - y‖ ^ (-s) ≤ (‖y‖ / 2) ^ (-s) :=
        rpow_neg_mono hs0.le (by linarith) hnorm
      rwa [div_two_rpow_neg (norm_nonneg y) s] at hk
    have hptC : ∀ y : E, y ∈ sC → ‖x - y‖ ^ (-s) * (1 + ‖y‖) ^ (-(2 * s)) ≤
        4 ^ s * (1 + ‖y‖) ^ (-(3 * s)) := by
      intro y hy
      have hy1 : 1 ≤ ‖y‖ := by
        rw [hsC, Set.mem_compl_iff, mem_ball_zero_iff_norm, not_lt] at hy
        linarith
      have hw : ‖y‖ ^ (-s) ≤ 2 ^ s * (1 + ‖y‖) ^ (-s) := rpow_neg_le_two_mul hs0.le hy1
      calc ‖x - y‖ ^ (-s) * (1 + ‖y‖) ^ (-(2 * s))
          ≤ (2 ^ s * ‖y‖ ^ (-s)) * (1 + ‖y‖) ^ (-(2 * s)) :=
            mul_le_mul_of_nonneg_right (hkerC y hy) (Real.rpow_nonneg (by positivity) _)
        _ ≤ (2 ^ s * (2 ^ s * (1 + ‖y‖) ^ (-s))) * (1 + ‖y‖) ^ (-(2 * s)) := by
            apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by positivity) _)
            exact mul_le_mul_of_nonneg_left hw (by positivity)
        _ = 4 ^ s * (1 + ‖y‖) ^ (-(3 * s)) := by
            have h1 : 2 ^ s * (2 ^ s * (1 + ‖y‖) ^ (-s)) * (1 + ‖y‖) ^ (-(2 * s)) =
                2 ^ s * 2 ^ s * ((1 + ‖y‖) ^ (-s) * (1 + ‖y‖) ^ (-(2 * s))) := by ring
            rw [h1, ← Real.rpow_add (by linarith : (0:ℝ) < 1 + ‖y‖), ← Real.mul_rpow
              (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (0:ℝ) ≤ 2)]
            congr 1
            · ring
            · ring
    have hC : ∫⁻ y in sC, F y ≤
        ENNReal.ofReal (4 ^ s * (2 * ‖x‖) ^ ((Module.finrank ℝ E : ℝ) - 3 * s) *
          farMass (E := E) (3 * s)) := by
      have hpt : ∀ y ∈ sC, F y ≤ ENNReal.ofReal (4 ^ s * (1 + ‖y‖) ^ (-(3 * s))) := by
        intro y hy
        exact ENNReal.ofReal_le_ofReal (hptC y hy)
      calc ∫⁻ y in sC, F y
          ≤ ∫⁻ y in sC, ENNReal.ofReal (4 ^ s * (1 + ‖y‖) ^ (-(3 * s))) :=
            setLIntegral_mono' hmeasC hpt
        _ = ENNReal.ofReal (4 ^ s) *
              ∫⁻ y in sC, ENNReal.ofReal ((1 + ‖y‖) ^ (-(3 * s))) :=
            lintegral_ofReal_const_mul (by positivity) (by fun_prop)
        _ ≤ ENNReal.ofReal (4 ^ s) *
              ENNReal.ofReal ((2 * ‖x‖) ^ ((Module.finrank ℝ E : ℝ) - 3 * s) *
                farMass (E := E) (3 * s)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [hsC]
            exact lintegral_compl_ball_decay_le (by linarith) hn (by linarith)
        _ = ENNReal.ofReal (4 ^ s * (2 * ‖x‖) ^ ((Module.finrank ℝ E : ℝ) - 3 * s) *
              farMass (E := E) (3 * s)) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1
            ring_nf
    -- combine
    have hcov : sA ∪ sB ∪ sC = Set.univ := by
      rw [hsA, hsB, hsC]
      ext y
      simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_univ, iff_true]
      by_cases h : y ∈ ball (0 : E) (2 * ‖x‖)
      · by_cases h' : y ∈ ball (0 : E) (‖x‖ / 2)
        · exact Or.inl (Or.inl h')
        · exact Or.inl (Or.inr ⟨h', h⟩)
      · exact Or.inr h
    have hdis1 : Disjoint sA sB := by
      rw [hsA, hsB, Set.disjoint_left]
      intro y hy1 hy2
      exact hy2.1 hy1
    have hdis2 : Disjoint (sA ∪ sB) sC := by
      rw [hsA, hsB, hsC, Set.disjoint_left]
      rintro y (hy1 | ⟨hy1, hy2⟩) hy3
      · exact hy3 (ball_subset_ball (by linarith) hy1)
      · exact hy3 hy2
    set IA : ℝ≥0∞ := ∫⁻ y in sA, F y with hIA
    set IB : ℝ≥0∞ := ∫⁻ y in sB, F y with hIB
    set IC : ℝ≥0∞ := ∫⁻ y in sC, F y with hIC
    have hsplit : ∫⁻ y, F y = (IA + IB) + IC := by
      have h1 := lintegral_union (μ := volume) (f := F) (A := sA) (B := sB) hmeasB hdis1
      have h2 := lintegral_union (μ := volume) (f := F) (A := sA ∪ sB) (B := sC) hmeasC hdis2
      calc ∫⁻ y, F y = ∫⁻ y in sA ∪ sB ∪ sC, F y := by rw [hcov, Measure.restrict_univ]
        _ = (∫⁻ y in sA ∪ sB, F y) + ∫⁻ y in sC, F y := h2
        _ = ((∫⁻ y in sA, F y) + ∫⁻ y in sB, F y) + ∫⁻ y in sC, F y := by rw [h1]
        _ = (IA + IB) + IC := by rw [hIA, hIB, hIC]
    rw [hsplit]
    refine (add_le_add (add_le_add hA hB) hC).trans ?_
    have hna : (0:ℝ) ≤ 2 ^ s * ‖x‖ ^ (-s) * weightMass (E := E) (2 * s) := by
      have h := weightMass_nonneg (E := E) (2 * s); positivity
    have hnb : (0:ℝ) ≤ 2 ^ (2 * s) * (1 + ‖x‖) ^ (-(2 * s)) *
        (3 * ‖x‖) ^ ((Module.finrank ℝ E : ℝ) - s) * ballKernelMass (E := E) s := by
      have h := ballKernelMass_nonneg (E := E) s; positivity
    have hnc : (0:ℝ) ≤ 4 ^ s * (2 * ‖x‖) ^ ((Module.finrank ℝ E : ℝ) - 3 * s) *
        farMass (E := E) (3 * s) := by
      have h := farMass_nonneg (E := E) (3 * s); positivity
    have hncv : (0:ℝ) ≤ convK (E := E) s := convK_nonneg s
    rw [← ENNReal.ofReal_add hna hnb, ← ENNReal.ofReal_add (add_nonneg hna hnb) hnc,
      ← ENNReal.ofReal_mul hncv]
    exact ENNReal.ofReal_le_ofReal (key_ineq_large hs0 hsl hn2 hr)
  · -- ## the case `‖x‖ ≤ 1`
    -- piece A'
    have hA' : ∫⁻ y in ball (0 : E) 2, F y ≤
        ENNReal.ofReal (3 ^ ((Module.finrank ℝ E : ℝ) - s) * ballKernelMass (E := E) s) := by
      have hpt : ∀ y ∈ ball (0 : E) 2, F y ≤ ENNReal.ofReal (‖x - y‖ ^ (-s)) := by
        intro y _
        apply ENNReal.ofReal_le_ofReal
        have hw : (1 + ‖y‖) ^ (-(2 * s)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg y]) (by linarith)
        calc ‖x - y‖ ^ (-s) * (1 + ‖y‖) ^ (-(2 * s)) ≤ ‖x - y‖ ^ (-s) * 1 :=
              mul_le_mul_of_nonneg_left hw (Real.rpow_nonneg (norm_nonneg _) _)
          _ = ‖x - y‖ ^ (-s) := by ring
      calc ∫⁻ y in ball (0 : E) 2, F y
          ≤ ∫⁻ y in ball (0 : E) 2, ENNReal.ofReal (‖x - y‖ ^ (-s)) :=
            setLIntegral_mono' measurableSet_ball hpt
        _ ≤ ∫⁻ y in ball (0 : E) (‖x‖ + 2), ENNReal.ofReal (‖y‖ ^ (-s)) :=
            lintegral_ball_riesz_le x
        _ ≤ ∫⁻ y in ball (0 : E) 3, ENNReal.ofReal (‖y‖ ^ (-s)) := by
            apply lintegral_mono_set
            exact ball_subset_ball (by linarith)
        _ = ENNReal.ofReal (3 ^ ((Module.finrank ℝ E : ℝ) - s) * ballKernelMass (E := E) s) :=
            lintegral_ball_rpow hs0 hsl (by norm_num)
    -- piece B'
    have hB' : ∫⁻ y in (ball (0 : E) 2)ᶜ, F y ≤
        ENNReal.ofReal (4 ^ s * 2 ^ ((Module.finrank ℝ E : ℝ) - 3 * s) *
          farMass (E := E) (3 * s)) := by
      have hpt : ∀ y ∈ (ball (0 : E) 2)ᶜ, F y ≤
          ENNReal.ofReal (4 ^ s * (1 + ‖y‖) ^ (-(3 * s))) := by
        intro y hy
        rw [Set.mem_compl_iff, mem_ball_zero_iff_norm, not_lt] at hy
        have hy1 : 1 ≤ ‖y‖ := by linarith
        apply ENNReal.ofReal_le_ofReal
        have hker : ‖x - y‖ ^ (-s) ≤ 2 ^ s * ‖y‖ ^ (-s) := by
          have hnorm : ‖y‖ / 2 ≤ ‖x - y‖ := by
            have h3 : ‖y‖ - ‖x‖ ≤ ‖x - y‖ := by
              have h4 := norm_le_norm_add_norm_sub x y
              linarith
            linarith
          have hk : ‖x - y‖ ^ (-s) ≤ (‖y‖ / 2) ^ (-s) :=
            rpow_neg_mono hs0.le (by linarith) hnorm
          rwa [div_two_rpow_neg (norm_nonneg y) s] at hk
        have hw : ‖y‖ ^ (-s) ≤ 2 ^ s * (1 + ‖y‖) ^ (-s) := rpow_neg_le_two_mul hs0.le hy1
        calc ‖x - y‖ ^ (-s) * (1 + ‖y‖) ^ (-(2 * s))
            ≤ (2 ^ s * ‖y‖ ^ (-s)) * (1 + ‖y‖) ^ (-(2 * s)) :=
              mul_le_mul_of_nonneg_right hker (Real.rpow_nonneg (by positivity) _)
          _ ≤ (2 ^ s * (2 ^ s * (1 + ‖y‖) ^ (-s))) * (1 + ‖y‖) ^ (-(2 * s)) := by
              apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by positivity) _)
              exact mul_le_mul_of_nonneg_left hw (by positivity)
          _ = 4 ^ s * (1 + ‖y‖) ^ (-(3 * s)) := by
              have h1 : 2 ^ s * (2 ^ s * (1 + ‖y‖) ^ (-s)) * (1 + ‖y‖) ^ (-(2 * s)) =
                  2 ^ s * 2 ^ s * ((1 + ‖y‖) ^ (-s) * (1 + ‖y‖) ^ (-(2 * s))) := by ring
              rw [h1, ← Real.rpow_add (by linarith : (0:ℝ) < 1 + ‖y‖), ← Real.mul_rpow
                (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (0:ℝ) ≤ 2)]
              congr 1
              · ring
              · ring
      calc ∫⁻ y in (ball (0 : E) 2)ᶜ, F y
          ≤ ∫⁻ y in (ball (0 : E) 2)ᶜ, ENNReal.ofReal (4 ^ s * (1 + ‖y‖) ^ (-(3 * s))) :=
            setLIntegral_mono' measurableSet_ball.compl hpt
        _ = ENNReal.ofReal (4 ^ s) *
              ∫⁻ y in (ball (0 : E) 2)ᶜ, ENNReal.ofReal ((1 + ‖y‖) ^ (-(3 * s))) :=
            lintegral_ofReal_const_mul (by positivity) (by fun_prop)
        _ ≤ ENNReal.ofReal (4 ^ s) *
              ENNReal.ofReal (2 ^ ((Module.finrank ℝ E : ℝ) - 3 * s) *
                farMass (E := E) (3 * s)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact lintegral_compl_ball_decay_le (by linarith) hn (by norm_num)
        _ = ENNReal.ofReal (4 ^ s * 2 ^ ((Module.finrank ℝ E : ℝ) - 3 * s) *
              farMass (E := E) (3 * s)) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1
            ring_nf
    -- split into the ball of radius `2` and its complement
    set IA : ℝ≥0∞ := ∫⁻ y in ball (0 : E) 2, F y with hIA
    set IB : ℝ≥0∞ := ∫⁻ y in (ball (0 : E) 2)ᶜ, F y with hIB
    have hsplit : ∫⁻ y, F y = IA + IB := by
      have h := lintegral_add_compl (μ := volume) F (s := ball (0 : E) 2)
        measurableSet_ball
      rw [hIA, hIB]
      exact h.symm
    rw [hsplit]
    refine (add_le_add hA' hB').trans ?_
    have hna : (0:ℝ) ≤ 3 ^ ((Module.finrank ℝ E : ℝ) - s) * ballKernelMass (E := E) s := by
      have h := ballKernelMass_nonneg (E := E) s; positivity
    have hnb : (0:ℝ) ≤ 4 ^ s * 2 ^ ((Module.finrank ℝ E : ℝ) - 3 * s) *
        farMass (E := E) (3 * s) := by
      have h := farMass_nonneg (E := E) (3 * s); positivity
    have hncv : (0:ℝ) ≤ convK (E := E) s := convK_nonneg s
    rw [← ENNReal.ofReal_add hna hnb, ← ENNReal.ofReal_mul hncv]
    exact ENNReal.ofReal_le_ofReal (key_ineq_small hs0 (norm_nonneg x) hr.le)

/-! ## The hypothesis `hconv` of `I534/Primitive/Final.lean`, proved -/

/-- **The convolution-decay estimate**: the Riesz kernel `‖x - y‖ ^ (-(d - β))` maps the
weight class `(1 + ‖y‖) ^ (-2 (d - β))` into the weight class `(1 + ‖x‖) ^ (-(d - β))`,
with the explicit constant `convK`.  This is exactly the shape of the hypothesis `hconv`
of `diagramWeight_le` and `rootDiagram_le` in `Primitive/Final.lean`. -/
theorem hconv_rieszKernel {β : ℝ} (hβ0 : 0 < β)
    (hβ2 : 2 * β < (Module.finrank ℝ E : ℝ)) :
    ∀ (x : E) (B : ℝ≥0∞) (u : E → ℝ≥0∞),
      (∀ y, u y ≤ B * decayWeight (E := E) (2 * ((Module.finrank ℝ E : ℝ) - β)) y) →
      ∫⁻ y, rieszKernel β x y * u y ≤
        B * ENNReal.ofReal (convK (E := E) ((Module.finrank ℝ E : ℝ) - β)) *
          decayWeight (E := E) ((Module.finrank ℝ E : ℝ) - β) x := by
  intro x B u hu
  set s : ℝ := (Module.finrank ℝ E : ℝ) - β with hs
  have hs0 : 0 < s := by rw [hs]; linarith
  have hsl : s < (Module.finrank ℝ E : ℝ) := by rw [hs]; linarith
  have hn2 : (Module.finrank ℝ E : ℝ) < 2 * s := by rw [hs]; linarith
  have hmain := lintegral_rpow_mul_decay_le (E := E) hs0 hsl hn2 x
  have hkernel : ∀ y : E, rieszKernel β x y = ENNReal.ofReal (‖x - y‖ ^ (-s)) := by
    intro y
    rw [rieszKernel_eq_ofReal_rpow, hs]
  have hstep : ∫⁻ y, rieszKernel β x y * decayWeight (E := E) (2 * s) y ≤
      ENNReal.ofReal (convK (E := E) s) * ENNReal.ofReal ((1 + ‖x‖) ^ (-s)) := by
    have h1 : ∫⁻ y, rieszKernel β x y * decayWeight (E := E) (2 * s) y =
        ∫⁻ y, ENNReal.ofReal (‖x - y‖ ^ (-s)) *
          ENNReal.ofReal ((1 + ‖y‖) ^ (-(2 * s))) := by
      apply lintegral_congr
      intro y
      rw [hkernel y]
      rfl
    rw [h1]
    exact hmain
  calc ∫⁻ y, rieszKernel β x y * u y
      ≤ ∫⁻ y, rieszKernel β x y * (B * decayWeight (E := E) (2 * s) y) := by
        apply lintegral_mono
        intro y
        exact mul_le_mul' le_rfl (hu y)
    _ = ∫⁻ y, B * (rieszKernel β x y * decayWeight (E := E) (2 * s) y) := by
        apply lintegral_congr
        intro y
        ring
    _ = B * ∫⁻ y, rieszKernel β x y * decayWeight (E := E) (2 * s) y :=
        lintegral_const_mul'' B
          ((measurable_rieszKernel β x).mul (measurable_decayWeight (E := E) (2 * s))).aemeasurable
    _ ≤ B * (ENNReal.ofReal (convK (E := E) s) * ENNReal.ofReal ((1 + ‖x‖) ^ (-s))) :=
        mul_le_mul_of_nonneg_left hstep zero_le
    _ = B * ENNReal.ofReal (convK (E := E) s) * ENNReal.ofReal ((1 + ‖x‖) ^ (-s)) := by
        rw [mul_assoc]

/-- The `hconv` witness is finite. -/
theorem convK_ofReal_ne_top (β : ℝ) :
    ENNReal.ofReal (convK (E := E) ((Module.finrank ℝ E : ℝ) - β)) ≠ ⊤ :=
  ENNReal.ofReal_ne_top

/-- Existence form of the convolution-decay estimate. -/
theorem exists_convBound {β : ℝ} (hβ0 : 0 < β)
    (hβ2 : 2 * β < (Module.finrank ℝ E : ℝ)) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ (x : E) (B : ℝ≥0∞) (u : E → ℝ≥0∞),
      (∀ y, u y ≤ B * decayWeight (E := E) (2 * ((Module.finrank ℝ E : ℝ) - β)) y) →
      ∫⁻ y, rieszKernel β x y * u y ≤ B * K *
        decayWeight (E := E) ((Module.finrank ℝ E : ℝ) - β) x :=
  ⟨_, convK_ofReal_ne_top β, hconv_rieszKernel hβ0 hβ2⟩

/-! ## The tree estimates of `Primitive/Final.lean`, unconditionally -/

/-- **Subtree bound for the Riesz kernel, with no `hconv` hypothesis.** -/
theorem diagramWeight_le_riesz {β : ℝ} (hβ0 : 0 < β)
    (hβ2 : 2 * β < (Module.finrank ℝ E : ℝ)) {A : ℝ≥0∞} (hA : 1 ≤ A)
    {f : E → ℝ≥0∞}
    (hf : ∀ y, f y ≤ A * decayWeight (E := E) (2 * ((Module.finrank ℝ E : ℝ) - β)) y)
    (T : RTree Unit) (x : E) :
    diagramWeight (rieszKernel β) f T x ≤
      (A * ENNReal.ofReal (convK (E := E) ((Module.finrank ℝ E : ℝ) - β))) ^ T.leafCount *
        (ENNReal.ofReal (convK (E := E) ((Module.finrank ℝ E : ℝ) - β))) ^ T.nodeCount *
          decayWeight (E := E) ((Module.finrank ℝ E : ℝ) - β) x :=
  diagramWeight_le (β := β) (G := rieszKernel β)
    (K := ENNReal.ofReal (convK (E := E) ((Module.finrank ℝ E : ℝ) - β)))
    hA (hconv_rieszKernel hβ0 hβ2) hf T x

/-- **Root-diagram bound for the Riesz kernel, with no `hconv` hypothesis.** -/
theorem rootDiagram_le_riesz {β : ℝ} (hβ0 : 0 < β)
    (hβ2 : 2 * β < (Module.finrank ℝ E : ℝ)) {A : ℝ≥0∞} (hA : 1 ≤ A)
    {f : E → ℝ≥0∞}
    (hf : ∀ y, f y ≤ A * decayWeight (E := E) (2 * ((Module.finrank ℝ E : ℝ) - β)) y)
    (L R : RTree Unit) :
    rootDiagram (rieszKernel β) f L R ≤
      (A * ENNReal.ofReal (convK (E := E) ((Module.finrank ℝ E : ℝ) - β))) ^
          (L.leafCount + R.leafCount) *
        (ENNReal.ofReal (convK (E := E) ((Module.finrank ℝ E : ℝ) - β))) ^
          (L.nodeCount + R.nodeCount) *
          ∫⁻ y, decayWeight (E := E) (2 * ((Module.finrank ℝ E : ℝ) - β)) y :=
  rootDiagram_le (β := β) (G := rieszKernel β)
    (K := ENNReal.ofReal (convK (E := E) ((Module.finrank ℝ E : ℝ) - β)))
    hA (hconv_rieszKernel hβ0 hβ2) hf L R

/-! ## The finite shape sum

The diagram sum over all plane tree shapes of `p` leaves is bounded by the number of
shapes times the per-shape bound of `rootDiagram_le`.  This is the finite-shape sum
bound needed by the reduction `lemma_I_5_34_reduced`. -/

theorem nodeCount_le_leafCount (T : RTree Unit) : T.nodeCount ≤ T.leafCount := by
  have h := RTree.nodeCount_add_one T
  omega

section ShapeSum

variable {β : ℝ}

/-- The per-shape bound with the number of nodes absorbed into the `p`-th power. -/
theorem rootDiagram_le_shape {β : ℝ} (hβ0 : 0 < β)
    (hβ2 : 2 * β < (Module.finrank ℝ E : ℝ)) {A : ℝ≥0∞} (hA : 1 ≤ A)
    {f : E → ℝ≥0∞}
    (hf : ∀ y, f y ≤ A * decayWeight (E := E) (2 * ((Module.finrank ℝ E : ℝ) - β)) y)
    (K : ℝ≥0∞) (hK : ENNReal.ofReal (convK (E := E) ((Module.finrank ℝ E : ℝ) - β)) ≤ K)
    (hK1 : 1 ≤ K) (p : ℕ) {L R : RTree Unit}
    (hL : L.leafCount + R.leafCount = p) :
    rootDiagram (rieszKernel β) f L R ≤
      (A * K) ^ p * K ^ p * ∫⁻ y, decayWeight (E := E) (2 * ((Module.finrank ℝ E : ℝ) - β)) y := by
  have hconv' : ∀ (x : E) (B : ℝ≥0∞) (u : E → ℝ≥0∞),
      (∀ y, u y ≤ B * decayWeight (E := E) (2 * ((Module.finrank ℝ E : ℝ) - β)) y) →
      ∫⁻ y, rieszKernel β x y * u y ≤ B * K *
        decayWeight (E := E) ((Module.finrank ℝ E : ℝ) - β) x := by
    intro x B u hu
    refine (hconv_rieszKernel hβ0 hβ2 x B u hu).trans ?_
    gcongr
  have hroot := rootDiagram_le (β := β) (G := rieszKernel β) (K := K) hA hconv' hf L R
  have hexp : L.nodeCount + R.nodeCount ≤ p := by
    have h1 := nodeCount_le_leafCount L
    have h2 := nodeCount_le_leafCount R
    omega
  have h1 : (A * K) ^ (L.leafCount + R.leafCount) = (A * K) ^ p := by rw [hL]
  have h2 : K ^ (L.nodeCount + R.nodeCount) ≤ K ^ p := pow_le_pow_right' hK1 hexp
  calc rootDiagram (rieszKernel β) f L R
      ≤ (A * K) ^ (L.leafCount + R.leafCount) * K ^ (L.nodeCount + R.nodeCount) *
          ∫⁻ y, decayWeight (E := E) (2 * ((Module.finrank ℝ E : ℝ) - β)) y := hroot
    _ = (A * K) ^ p * K ^ (L.nodeCount + R.nodeCount) *
          ∫⁻ y, decayWeight (E := E) (2 * ((Module.finrank ℝ E : ℝ) - β)) y := by rw [h1]
    _ ≤ (A * K) ^ p * K ^ p *
          ∫⁻ y, decayWeight (E := E) (2 * ((Module.finrank ℝ E : ℝ) - β)) y := by
        apply mul_le_mul_of_nonneg_right _ zero_le
        exact mul_le_mul_of_nonneg_left h2 zero_le

/-- **The finite shape sum bound.**  For a leaf weight `f` dominated by
`A · (1 + ‖y‖) ^ (-2 (d - β))`, the sum of all plane diagrams with `p ≥ 1` leaves and
root vertex is at most `(p + 1) · (4 A K² C) ^ p`, where `K ≥ max (convK (d - β)) 1`
and `C ≥ max (∫⁻ (1 + ‖y‖) ^ (-2 (d - β))) 1`. -/
theorem diagramSum_le_riesz {β : ℝ} (hβ0 : 0 < β)
    (hβ2 : 2 * β < (Module.finrank ℝ E : ℝ)) {A : ℝ≥0∞} (hA : 1 ≤ A)
    {f : E → ℝ≥0∞}
    (hf : ∀ y, f y ≤ A * decayWeight (E := E) (2 * ((Module.finrank ℝ E : ℝ) - β)) y)
    (K C : ℝ≥0∞)
    (hK : ENNReal.ofReal (convK (E := E) ((Module.finrank ℝ E : ℝ) - β)) ≤ K) (hK1 : 1 ≤ K)
    (hC : (∫⁻ y, decayWeight (E := E) (2 * ((Module.finrank ℝ E : ℝ) - β)) y) ≤ C)
    (hC1 : 1 ≤ C) {p : ℕ} (hp : 1 ≤ p) :
    diagramSum (rieszKernel β) f p ≤
      (↑(p + 1) : ℝ≥0∞) * (4 * A * K * K * C) ^ p := by
  set Cw : ℝ≥0∞ := ∫⁻ y, decayWeight (E := E) (2 * ((Module.finrank ℝ E : ℝ) - β)) y with hCw
  set B : ℝ≥0∞ := (A * K) ^ p * K ^ p * Cw with hB
  have hCp : Cw ≤ C ^ p := by
    refine hC.trans ?_
    calc C = C ^ 1 := (pow_one C).symm
      _ ≤ C ^ p := pow_le_pow_right' hC1 hp
  have hterm : ∀ k ∈ Finset.range (p + 1),
      (∑ L : {L : RTree Unit // RTree.leafCount L = k},
        ∑ R : {R : RTree Unit // RTree.leafCount R = p - k},
          rootDiagram (rieszKernel β) f L.1 R.1) ≤ (4 : ℝ≥0∞) ^ p * B := by
    intro k hk
    have hkp : k ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hinner : ∀ L : {L : RTree Unit // RTree.leafCount L = k},
        (∑ R : {R : RTree Unit // RTree.leafCount R = p - k},
          rootDiagram (rieszKernel β) f L.1 R.1) ≤
          (Fintype.card {R : RTree Unit // RTree.leafCount R = p - k} : ℝ≥0∞) * B := by
      intro L
      have hLk : L.1.leafCount = k := L.2
      calc ∑ R : {R : RTree Unit // RTree.leafCount R = p - k},
            rootDiagram (rieszKernel β) f L.1 R.1
          ≤ ∑ _R : {R : RTree Unit // RTree.leafCount R = p - k}, B := by
            apply Finset.sum_le_sum
            intro R _
            have hsum : L.1.leafCount + R.1.leafCount = p := by
              rw [hLk, R.2]
              omega
            exact rootDiagram_le_shape hβ0 hβ2 hA hf K hK hK1 p hsum
        _ = (Fintype.card {R : RTree Unit // RTree.leafCount R = p - k} : ℝ≥0∞) * B := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    calc ∑ L : {L : RTree Unit // RTree.leafCount L = k},
          ∑ R : {R : RTree Unit // RTree.leafCount R = p - k},
            rootDiagram (rieszKernel β) f L.1 R.1
        ≤ ∑ _L : {L : RTree Unit // RTree.leafCount L = k},
            ((Fintype.card {R : RTree Unit // RTree.leafCount R = p - k} : ℝ≥0∞) * B) :=
          Finset.sum_le_sum (fun L _ => hinner L)
      _ = (Fintype.card {L : RTree Unit // RTree.leafCount L = k} : ℝ≥0∞) *
            ((Fintype.card {R : RTree Unit // RTree.leafCount R = p - k} : ℝ≥0∞) * B) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (4 : ℝ≥0∞) ^ k * ((4 : ℝ≥0∞) ^ (p - k) * B) := by
          have h1 : (Fintype.card {L : RTree Unit // RTree.leafCount L = k} : ℝ≥0∞) ≤
              (4 : ℝ≥0∞) ^ k := by
            exact_mod_cast RTree.card_shape_le_pow k
          have h2 : (Fintype.card {R : RTree Unit // RTree.leafCount R = p - k} : ℝ≥0∞) ≤
              (4 : ℝ≥0∞) ^ (p - k) := by
            exact_mod_cast RTree.card_shape_le_pow (p - k)
          exact mul_le_mul' h1 (mul_le_mul' h2 le_rfl)
      _ = (4 : ℝ≥0∞) ^ p * B := by
          rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hkp]
  have hkey : (4 : ℝ≥0∞) ^ p * B ≤ (4 * A * K * K * C) ^ p := by
    have h1 : (4 : ℝ≥0∞) ^ p * B = 4 ^ p * (A * K) ^ p * K ^ p * Cw := by
      rw [hB]
      ring
    rw [h1]
    calc (4 : ℝ≥0∞) ^ p * (A * K) ^ p * K ^ p * Cw
        ≤ (4 : ℝ≥0∞) ^ p * (A * K) ^ p * K ^ p * C ^ p :=
          mul_le_mul_of_nonneg_left hCp zero_le
      _ = (4 * A * K * K * C) ^ p := by
          rw [← mul_pow, ← mul_pow, ← mul_pow]
          congr 1
          ring
  calc diagramSum (rieszKernel β) f p
      = ∑ k ∈ Finset.range (p + 1),
          ∑ L : {L : RTree Unit // RTree.leafCount L = k},
            ∑ R : {R : RTree Unit // RTree.leafCount R = p - k},
              rootDiagram (rieszKernel β) f L.1 R.1 := rfl
    _ ≤ ∑ _k ∈ Finset.range (p + 1), (4 : ℝ≥0∞) ^ p * B := Finset.sum_le_sum hterm
    _ = (↑(p + 1) : ℝ≥0∞) * ((4 : ℝ≥0∞) ^ p * B) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (↑(p + 1) : ℝ≥0∞) * (4 * A * K * K * C) ^ p :=
        mul_le_mul_of_nonneg_left hkey zero_le

/-- **The factorial diagram bound**: the conclusion of Lemma I.5.34 for the Riesz model. -/
theorem diagramSum_factorial_le {β : ℝ} (hβ0 : 0 < β)
    (hβ2 : 2 * β < (Module.finrank ℝ E : ℝ)) {A : ℝ≥0∞} (hA : 1 ≤ A)
    {f : E → ℝ≥0∞}
    (hf : ∀ y, f y ≤ A * decayWeight (E := E) (2 * ((Module.finrank ℝ E : ℝ) - β)) y)
    (K C : ℝ≥0∞)
    (hK : ENNReal.ofReal (convK (E := E) ((Module.finrank ℝ E : ℝ) - β)) ≤ K) (hK1 : 1 ≤ K)
    (hC : (∫⁻ y, decayWeight (E := E) (2 * ((Module.finrank ℝ E : ℝ) - β)) y) ≤ C)
    (hC1 : 1 ≤ C) {p : ℕ} (hp : 1 ≤ p) :
    diagramSum (rieszKernel β) f p ≤
      (8 * A * K * K * C) ^ p * (p.factorial : ℝ≥0∞) :=
  lemma_I_5_34_reduced (A := A) (K := K) (C := C)
    (M := fun p => diagramSum (rieszKernel β) f p) (Cc := 8 * A * K * K * C) rfl
    (fun _ hq => diagramSum_le_riesz hβ0 hβ2 hA hf K C hK hK1 hC hC1 hq) p hp

end ShapeSum

/-! ## The compact-support bridge

The leaf weight of the source's diagram formula is the indicator of a compact set.
This note records that such an indicator lies in the weighted class of
`diagramSum_le_riesz` with `A = (1 + R) ^ (2 (d - β))` when the compact set is
contained in the closed ball of radius `R`.  It makes the weighted hypothesis
`f ≤ A · (1 + ‖y‖) ^ (-2 (d - β))` (and hence the shape sum bound) applicable to
`f = 1_Λ`, so no compactly supported leaf weight is lost; the identification with the
canonical excursion measure `N` of (I.1.11) is, however, *not* made here. -/

theorem indicator_ball_le_decayWeight {s : ℝ} (hs0 : 0 < s) {R : ℝ} (hR : 0 ≤ R)
    (y : E) :
    (ball (0 : E) R).indicator (fun _ => (1 : ℝ≥0∞)) y ≤
      ENNReal.ofReal ((1 + R) ^ (2 * s)) * decayWeight (E := E) (2 * s) y := by
  have hbase : (0 : ℝ) < 1 + R := by linarith
  by_cases hy : y ∈ ball (0 : E) R
  · have hyn : ‖y‖ < R := mem_ball_zero_iff_norm.mp hy
    rw [Set.indicator_of_mem hy, decayWeight, ← ENNReal.ofReal_mul
      (Real.rpow_nonneg (le_of_lt hbase) _), ← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    have h1 : (0:ℝ) < 1 + ‖y‖ := by linarith [norm_nonneg y]
    have h2 : (1 + ‖y‖) ^ (-(2 * s)) = ((1 + ‖y‖) ^ (2 * s))⁻¹ := Real.rpow_neg h1.le _
    rw [h2, ← div_eq_mul_inv]
    have h3 : (1 + ‖y‖) ^ (2 * s) ≤ (1 + R) ^ (2 * s) :=
      Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
    have h4 : (0:ℝ) < (1 + ‖y‖) ^ (2 * s) := Real.rpow_pos_of_pos h1 _
    rw [le_div_iff₀ h4]
    simpa using h3
  · rw [Set.indicator_of_notMem hy]
    exact zero_le

end PercLib.CriticalLRP.Orchestration.I534

end
