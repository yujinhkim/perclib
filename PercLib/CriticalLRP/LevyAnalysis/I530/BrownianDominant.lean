/-
Direction D, Proposition I.5.30 (arXiv:2508.18807v1), Brownian branch:
exponential moments and a *local spatial dominant* for the stopped heat kernel
family `Q_lam(x) = ∫_0^∞ e^{-lam^{-2} s} p_s(x) ds` on a whole neighbourhood of
the cutoff `lam = 1`.

The production packet `I530/BrownianRate` proves the parameter derivative at
every positive cutoff; `I530/Brownian/Basic` and `I530/ReplacedIntegrability`
prove the Fréchet-integrability inputs at cutoff one.  What is missing for the
recurrence (I.5.38) is a *single* spatial majorant, integrable in the filled
product variables, that dominates every edge-replaced diagram uniformly over a
neighbourhood of the cutoff.  This file proves that majorant for the
one-dimensional Brownian stopped kernel, with explicit constants, from the
monotonicity in the clock rate and the Gaussian exponential moment.

Source anchors: proof of Proposition I.5.30, displays (I.5.42)/(I.5.43).
-/
module

public import PercLib.CriticalLRP.LevyAnalysis.I530.BrownianRate
public import PercLib.CriticalLRP.LevyAnalysis.I530.ReplacedIntegrability
public import PercLib.CriticalLRP.LevyAnalysis.I530.Brownian.Basic
public import Mathlib.Tactic

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.unusedSectionVars false
set_option linter.style.setOption false
set_option linter.dupNamespace false

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology Pointwise BigOperators

namespace PercLib.CriticalLRP.LevyAnalysis

/-! ## The exponential moment of a centred Gaussian heat density -/

/-- **Exact Gaussian exponential moment.**  For every positive variance `t` and
every real `u`, `∫ x, p_t(x) e^{u x} dx = e^{t u²/2}`.  (Completion of squares;
the `2 * t` normalisation is the one of `gaussianPDFReal`.) -/
theorem integral_gaussianPDFReal_mul_exp {t u : ℝ} (ht : 0 < t) :
    (∫ x : ℝ, gaussianPDFReal 0 t.toNNReal x * Real.exp (u * x)) =
      Real.exp (t * u ^ 2 / 2) := by
  have hsq : (0 : ℝ) < t ^ 2 := pow_pos ht 2
  have hshift : ∀ x : ℝ,
      gaussianPDFReal 0 t.toNNReal x * Real.exp (u * x) =
        Real.exp (t * u ^ 2 / 2) * gaussianPDFReal 0 t.toNNReal (x - t * u) := by
    intro x
    rw [gaussianPDFReal_toNNReal_eq ht, gaussianPDFReal_toNNReal_eq ht]
    have hexp : -(x ^ 2) / (2 * t) + u * x =
        t * u ^ 2 / 2 - (x - t * u) ^ 2 / (2 * t) := by
      field_simp
      ring
    calc (Real.sqrt (2 * Real.pi))⁻¹ * t ^ (-1 / 2 : ℝ) * Real.exp (-(x ^ 2) / (2 * t)) *
          Real.exp (u * x)
        = (Real.sqrt (2 * Real.pi))⁻¹ * t ^ (-1 / 2 : ℝ) *
            (Real.exp (-(x ^ 2) / (2 * t)) * Real.exp (u * x)) := by ring
      _ = (Real.sqrt (2 * Real.pi))⁻¹ * t ^ (-1 / 2 : ℝ) *
            Real.exp (-(x ^ 2) / (2 * t) + u * x) := by rw [Real.exp_add]
      _ = (Real.sqrt (2 * Real.pi))⁻¹ * t ^ (-1 / 2 : ℝ) *
            Real.exp (t * u ^ 2 / 2 - (x - t * u) ^ 2 / (2 * t)) := by rw [hexp]
      _ = Real.exp (t * u ^ 2 / 2) * ((Real.sqrt (2 * Real.pi))⁻¹ *
            t ^ (-1 / 2 : ℝ) * Real.exp (-((x - t * u) ^ 2) / (2 * t))) := by
        rw [show t * u ^ 2 / 2 - (x - t * u) ^ 2 / (2 * t) =
              t * u ^ 2 / 2 + -((x - t * u) ^ 2) / (2 * t) by ring, Real.exp_add]
        ring
  calc (∫ x : ℝ, gaussianPDFReal 0 t.toNNReal x * Real.exp (u * x))
      = ∫ x : ℝ, Real.exp (t * u ^ 2 / 2) *
          gaussianPDFReal 0 t.toNNReal (x - t * u) := by
        exact integral_congr_ae (Eventually.of_forall hshift)
    _ = Real.exp (t * u ^ 2 / 2) *
          ∫ x : ℝ, gaussianPDFReal 0 t.toNNReal (x - t * u) := by
        rw [MeasureTheory.integral_const_mul]
    _ = Real.exp (t * u ^ 2 / 2) * ∫ x : ℝ, gaussianPDFReal 0 t.toNNReal x := by
        rw [integral_sub_right_eq_self (μ := volume)
          (fun x : ℝ => gaussianPDFReal 0 t.toNNReal x) (t * u)]
    _ = Real.exp (t * u ^ 2 / 2) := by
        rw [integral_gaussianPDFReal_eq_one 0 (Real.toNNReal_pos.mpr ht).ne', mul_one]

/-- **The Gaussian heat density has a finite exponential moment at every real
frequency.** -/
theorem integrable_gaussianPDFReal_mul_exp {t u : ℝ} (ht : 0 < t) :
    Integrable (fun x : ℝ => gaussianPDFReal 0 t.toNNReal x * Real.exp (u * x)) volume := by
  have hshift : ∀ x : ℝ,
      gaussianPDFReal 0 t.toNNReal x * Real.exp (u * x) =
        Real.exp (t * u ^ 2 / 2) * gaussianPDFReal 0 t.toNNReal (x - t * u) := by
    intro x
    rw [gaussianPDFReal_toNNReal_eq ht, gaussianPDFReal_toNNReal_eq ht]
    have hexp : -(x ^ 2) / (2 * t) + u * x =
        t * u ^ 2 / 2 - (x - t * u) ^ 2 / (2 * t) := by
      field_simp
      ring
    calc (Real.sqrt (2 * Real.pi))⁻¹ * t ^ (-1 / 2 : ℝ) * Real.exp (-(x ^ 2) / (2 * t)) *
          Real.exp (u * x)
        = (Real.sqrt (2 * Real.pi))⁻¹ * t ^ (-1 / 2 : ℝ) *
            (Real.exp (-(x ^ 2) / (2 * t)) * Real.exp (u * x)) := by ring
      _ = (Real.sqrt (2 * Real.pi))⁻¹ * t ^ (-1 / 2 : ℝ) *
            Real.exp (-(x ^ 2) / (2 * t) + u * x) := by rw [Real.exp_add]
      _ = (Real.sqrt (2 * Real.pi))⁻¹ * t ^ (-1 / 2 : ℝ) *
            Real.exp (t * u ^ 2 / 2 - (x - t * u) ^ 2 / (2 * t)) := by rw [hexp]
      _ = Real.exp (t * u ^ 2 / 2) * ((Real.sqrt (2 * Real.pi))⁻¹ *
            t ^ (-1 / 2 : ℝ) * Real.exp (-((x - t * u) ^ 2) / (2 * t))) := by
        rw [show t * u ^ 2 / 2 - (x - t * u) ^ 2 / (2 * t) =
              t * u ^ 2 / 2 + -((x - t * u) ^ 2) / (2 * t) by ring, Real.exp_add]
        ring
  have hbase : Integrable (fun x : ℝ => gaussianPDFReal 0 t.toNNReal (x - t * u)) volume :=
    (integrable_gaussianPDFReal 0 t.toNNReal).comp_sub_right (t * u)
  refine (hbase.const_mul (Real.exp (t * u ^ 2 / 2))).congr (Eventually.of_forall ?_)
  intro x
  exact (hshift x).symm




/-! ## Monotonicity of the stopped heat kernels in the clock rate -/

/-- Integrability of the Gamma(2)-timed heat integrand at a fixed point. -/
theorem integrableOn_gammaTwoHeat {a : ℝ} (ha : 1 / 2 ≤ a) (x : ℝ) :
    IntegrableOn (fun t : ℝ => t * Real.exp (-(a * t)) * gaussianPDFReal 0 t.toNNReal x)
      (Ioi (0 : ℝ)) := by
  have h := (integrable_clockHeat_rateDeriv ha x).neg
  refine h.congr (Eventually.of_forall fun t => ?_)
  simp only [Pi.neg_apply]
  ring

/-- **The stopped heat kernel decreases in the clock rate.**  For `1/2 ≤ b ≤ a` and
every `x`, `∫ e^{-a t} p_t(x) dt ≤ ∫ e^{-b t} p_t(x) dt`.  This is the elementary
half of the resolvent identity, and it is what converts a neighbourhood of the
cutoff into a *single* majorant. -/
theorem realBrownianResolventDensity_mono {a b : ℝ} (hba : b ≤ a) (hb : 1 / 2 ≤ b)
    (x : ℝ) :
    realBrownianResolventDensity a x ≤ realBrownianResolventDensity b x := by
  have ha : 1 / 2 ≤ a := le_trans hb hba
  unfold realBrownianResolventDensity
  refine integral_mono (integrable_clockHeat ha x) (integrable_clockHeat hb x) ?_
  intro t
  by_cases ht : 0 < t
  · have h1 : Real.exp (-(a * t)) ≤ Real.exp (-(b * t)) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    exact mul_le_mul_of_nonneg_right h1 (gaussianPDFReal_nonneg 0 t.toNNReal x)
  · simp only [not_lt] at ht
    simp [Real.toNNReal_eq_zero.mpr ht]

/-- **The Gamma(2)-timed heat kernel decreases in the clock rate.** -/
theorem realGammaTwoGaussianDensityAt_mono {a b : ℝ} (hba : b ≤ a) (hb : 1 / 2 ≤ b)
    (x : ℝ) :
    realGammaTwoGaussianDensityAt a x ≤ realGammaTwoGaussianDensityAt b x := by
  have ha : 1 / 2 ≤ a := le_trans hb hba
  unfold realGammaTwoGaussianDensityAt
  refine integral_mono (integrableOn_gammaTwoHeat ha x) (integrableOn_gammaTwoHeat hb x) ?_
  intro t
  by_cases ht : 0 < t
  · have h1 : Real.exp (-(a * t)) ≤ Real.exp (-(b * t)) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    have h2 : (0:ℝ) ≤ gaussianPDFReal 0 t.toNNReal x := gaussianPDFReal_nonneg 0 t.toNNReal x
    have h3 : (0:ℝ) ≤ t := ht.le
    have h4 : t * Real.exp (-(a * t)) ≤ t * Real.exp (-(b * t)) :=
      mul_le_mul_of_nonneg_left h1 h3
    exact mul_le_mul h4 le_rfl h2 (mul_nonneg h3 (Real.exp_pos _).le)
  · simp only [not_lt] at ht
    simp [Real.toNNReal_eq_zero.mpr ht]



/-! ## Two elementary inputs for the Gamma(2) moment -/

/-- The stopping weight `t e^{-b t}` is integrable on the positive half-line. -/
theorem integrableOn_gammaTwoWeight {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun t : ℝ => t * Real.exp (-b * t)) (Ioi (0 : ℝ)) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := (1 : ℝ)) (s := (1 : ℝ))
    (b := b / 2) (by norm_num) (by norm_num) (by linarith)
  simp only [Real.rpow_one] at h
  refine h.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' : (0:ℝ) ≤ t := mem_Ioi.mp ht |>.le
  rw [Real.norm_of_nonneg (mul_nonneg ht' (Real.exp_pos _).le)]
  have : Real.exp (-b * t) ≤ Real.exp (-(b / 2) * t) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  exact mul_le_mul_of_nonneg_left this ht'

/-- The Gamma(2)-timed stopped kernel is nonnegative. -/
theorem realGammaTwoGaussianDensityAt_nonneg (a x : ℝ) :
    0 ≤ realGammaTwoGaussianDensityAt a x := by
  unfold realGammaTwoGaussianDensityAt
  refine integral_nonneg fun t => ?_
  by_cases ht : 0 < t
  · exact mul_nonneg (mul_nonneg ht.le (Real.exp_pos _).le)
      (gaussianPDFReal_nonneg 0 t.toNNReal x)
  · simp only [not_lt] at ht
    simp [Real.toNNReal_eq_zero.mpr ht]

/-! ## Exponential moments of the stopped kernels -/

/-- **Exponential moment of the stopped heat kernel.**  The Gaussian frequency
`satisfies `u²/2 < a`.  The proof is Tonelli's theorem on `(0,∞) × ℝ` with the
exact Gaussian exponential moment; no decay estimate in `x` is needed. -/
theorem integrable_resolventDensity_mul_exp {a u : ℝ} (ha : 1 / 2 ≤ a)
    (hu : u ^ 2 < 2 * a) :
    Integrable (fun x : ℝ => realBrownianResolventDensity a x * Real.exp (u * x)) volume := by
  have hb : 0 < a - u ^ 2 / 2 := by linarith
  set F : ℝ → ℝ → ℝ := fun t x =>
    Real.exp (-(a * t)) * gaussianPDFReal 0 t.toNNReal x * Real.exp (u * x) with hF
  have hFmeas : Measurable (Function.uncurry F) := by
    rw [hF]
    change Measurable fun p : ℝ × ℝ =>
      Real.exp (-(a * p.1)) * gaussianPDFReal 0 p.1.toNNReal p.2 * Real.exp (u * p.2)
    have h1 : Measurable fun p : ℝ × ℝ => Real.exp (-(a * p.1)) := by fun_prop
    have h2 : Measurable fun p : ℝ × ℝ => gaussianPDFReal 0 p.1.toNNReal p.2 :=
      measurable_uncurry_gaussianPDFReal.comp
        (measurable_const.prodMk
          ((by fun_prop : Measurable fun p : ℝ × ℝ => p.1.toNNReal).prodMk measurable_snd))
    have h3 : Measurable fun p : ℝ × ℝ => Real.exp (u * p.2) := by fun_prop
    exact (h1.mul h2).mul h3
  have hpt : ∀ x : ℝ, realBrownianResolventDensity a x * Real.exp (u * x) =
      ∫ t in Ioi (0 : ℝ), F t x := by
    intro x
    have h := MeasureTheory.integral_mul_const (μ := volume.restrict (Ioi (0 : ℝ)))
      (Real.exp (u * x)) (fun t : ℝ => Real.exp (-(a * t)) * gaussianPDFReal 0 t.toNNReal x)
    rw [realBrownianResolventDensity, ← h]
  have hstep1 : ∀ x : ℝ,
      ENNReal.ofReal (realBrownianResolventDensity a x * Real.exp (u * x))
        = ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (F t x) := by
    intro x
    rw [hpt x, ofReal_integral_eq_lintegral_ofReal]
    · exact (integrable_clockHeat ha x).mul_const (Real.exp (u * x))
    · exact ae_of_all _ fun t => by
        have h := gaussianPDFReal_nonneg 0 t.toNNReal x
        exact mul_nonneg (mul_nonneg (Real.exp_pos _).le h) (Real.exp_pos _).le
  have hstep2 : ∀ t ∈ Ioi (0 : ℝ), (∫⁻ x, ENNReal.ofReal (F t x)) =
      ENNReal.ofReal (Real.exp (-(a - u ^ 2 / 2) * t)) := by
    intro t ht
    have ht' : 0 < t := ht
    have hsplit : (fun x : ℝ => ENNReal.ofReal (F t x)) =
        fun x : ℝ => ENNReal.ofReal (Real.exp (-(a * t))) *
          ENNReal.ofReal (gaussianPDFReal 0 t.toNNReal x * Real.exp (u * x)) := by
      funext x
      simp only [hF]
      rw [mul_assoc, ENNReal.ofReal_mul (Real.exp_pos _).le]
    have hint : (∫⁻ x, ENNReal.ofReal (gaussianPDFReal 0 t.toNNReal x * Real.exp (u * x)))
        = ENNReal.ofReal (Real.exp (t * u ^ 2 / 2)) := by
      rw [← ofReal_integral_eq_lintegral_ofReal (integrable_gaussianPDFReal_mul_exp ht')
        (ae_of_all _ fun x => mul_nonneg (gaussianPDFReal_nonneg 0 t.toNNReal x)
          (Real.exp_pos _).le), integral_gaussianPDFReal_mul_exp ht']
    rw [hsplit, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hint,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1
    rw [← Real.exp_add]
    congr 1
    ring
  have hfin : (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(a - u ^ 2 / 2) * t)))
      ≠ ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      (integrableOn_exp_mul_Ioi (by linarith : -(a - u ^ 2 / 2) < 0) 0)
      (ae_of_all _ fun t => (Real.exp_pos _).le)]
    exact ENNReal.ofReal_ne_top
  have hmain : (∫⁻ x,
      ENNReal.ofReal (realBrownianResolventDensity a x * Real.exp (u * x))) ≠ ⊤ := by
    calc ∫⁻ x, ENNReal.ofReal (realBrownianResolventDensity a x * Real.exp (u * x))
        = ∫⁻ x, ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (F t x) := lintegral_congr hstep1
      _ = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x, ENNReal.ofReal (F t x) :=
          lintegral_lintegral_swap ((hFmeas.comp measurable_swap).ennreal_ofReal).aemeasurable
      _ = ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(a - u ^ 2 / 2) * t)) :=
          setLIntegral_congr_fun measurableSet_Ioi hstep2
      _ ≠ ⊤ := hfin
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ => realBrownianResolventDensity a x * Real.exp (u * x)) volume := by
    have hsm : StronglyMeasurable
        (fun x : ℝ => ∫ t, F t x ∂(volume.restrict (Ioi (0 : ℝ)))) :=
      (hFmeas.comp measurable_swap).stronglyMeasurable.integral_prod_right'
    refine hsm.measurable.aestronglyMeasurable.congr ?_
    filter_upwards with x using (hpt x).symm
  exact (lintegral_ofReal_ne_top_iff_integrable hmeas
    (ae_of_all _ fun x => mul_nonneg (realBrownianResolventDensity_nonneg x)
      (Real.exp_pos _).le)).mp hmain

/-- **Exponential moment of the Gamma(2)-timed heat kernel** (the parameter
derivative of the stopped kernel). -/
theorem integrable_gammaTwoDensityAt_mul_exp {a u : ℝ} (ha : 1 / 2 ≤ a)
    (hu : u ^ 2 < 2 * a) :
    Integrable (fun x : ℝ => realGammaTwoGaussianDensityAt a x * Real.exp (u * x)) volume := by
  have hb : 0 < a - u ^ 2 / 2 := by linarith
  set F : ℝ → ℝ → ℝ := fun t x =>
    (t * Real.exp (-(a * t))) * gaussianPDFReal 0 t.toNNReal x * Real.exp (u * x) with hF
  have hFmeas : Measurable (Function.uncurry F) := by
    rw [hF]
    change Measurable fun p : ℝ × ℝ =>
      (p.1 * Real.exp (-(a * p.1))) * gaussianPDFReal 0 p.1.toNNReal p.2 *
        Real.exp (u * p.2)
    have h1 : Measurable fun p : ℝ × ℝ => p.1 * Real.exp (-(a * p.1)) := by fun_prop
    have h2 : Measurable fun p : ℝ × ℝ => gaussianPDFReal 0 p.1.toNNReal p.2 :=
      measurable_uncurry_gaussianPDFReal.comp
        (measurable_const.prodMk
          ((by fun_prop : Measurable fun p : ℝ × ℝ => p.1.toNNReal).prodMk measurable_snd))
    have h3 : Measurable fun p : ℝ × ℝ => Real.exp (u * p.2) := by fun_prop
    exact (h1.mul h2).mul h3
  have hpt : ∀ x : ℝ, realGammaTwoGaussianDensityAt a x * Real.exp (u * x) =
      ∫ t in Ioi (0 : ℝ), F t x := by
    intro x
    have h := MeasureTheory.integral_mul_const (μ := volume.restrict (Ioi (0 : ℝ)))
      (Real.exp (u * x))
      (fun t : ℝ => (t * Real.exp (-(a * t))) * gaussianPDFReal 0 t.toNNReal x)
    rw [realGammaTwoGaussianDensityAt, ← h]
  have hstep1 : ∀ x : ℝ,
      ENNReal.ofReal (realGammaTwoGaussianDensityAt a x * Real.exp (u * x))
        = ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (F t x) := by
    intro x
    rw [hpt x, ofReal_integral_eq_lintegral_ofReal]
    · exact (integrableOn_gammaTwoHeat ha x).mul_const (Real.exp (u * x))
    · exact ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => by
        have h := gaussianPDFReal_nonneg 0 t.toNNReal x
        exact mul_nonneg (mul_nonneg (mul_nonneg (mem_Ioi.mp ht).le (Real.exp_pos _).le) h)
          (Real.exp_pos _).le
  have hstep2 : ∀ t ∈ Ioi (0 : ℝ), (∫⁻ x, ENNReal.ofReal (F t x)) =
      ENNReal.ofReal (t * Real.exp (-(a - u ^ 2 / 2) * t)) := by
    intro t ht
    have ht' : 0 < t := ht
    have hsplit : (fun x : ℝ => ENNReal.ofReal (F t x)) =
        fun x : ℝ => ENNReal.ofReal (t * Real.exp (-(a * t))) *
          ENNReal.ofReal (gaussianPDFReal 0 t.toNNReal x * Real.exp (u * x)) := by
      funext x
      simp only [hF]
      rw [mul_assoc, ENNReal.ofReal_mul (mul_nonneg ht'.le (Real.exp_pos _).le)]
    have hint : (∫⁻ x, ENNReal.ofReal (gaussianPDFReal 0 t.toNNReal x * Real.exp (u * x)))
        = ENNReal.ofReal (Real.exp (t * u ^ 2 / 2)) := by
      rw [← ofReal_integral_eq_lintegral_ofReal (integrable_gaussianPDFReal_mul_exp ht')
        (ae_of_all _ fun x => mul_nonneg (gaussianPDFReal_nonneg 0 t.toNNReal x)
          (Real.exp_pos _).le), integral_gaussianPDFReal_mul_exp ht']
    rw [hsplit, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hint,
      ← ENNReal.ofReal_mul (mul_nonneg ht'.le (Real.exp_pos _).le)]
    congr 1
    rw [show t * Real.exp (-(a * t)) * Real.exp (t * u ^ 2 / 2) =
      t * (Real.exp (-(a * t)) * Real.exp (t * u ^ 2 / 2)) by ring, ← Real.exp_add]
    congr 1
    ring
  have hfin : (∫⁻ t in Ioi (0 : ℝ),
      ENNReal.ofReal (t * Real.exp (-(a - u ^ 2 / 2) * t))) ≠ ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      (integrableOn_gammaTwoWeight hb) (ae_restrict_of_forall_mem measurableSet_Ioi
        fun t ht => mul_nonneg (mem_Ioi.mp ht).le (Real.exp_pos _).le)]
    exact ENNReal.ofReal_ne_top
  have hmain : (∫⁻ x,
      ENNReal.ofReal (realGammaTwoGaussianDensityAt a x * Real.exp (u * x))) ≠ ⊤ := by
    calc ∫⁻ x, ENNReal.ofReal (realGammaTwoGaussianDensityAt a x * Real.exp (u * x))
        = ∫⁻ x, ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (F t x) := lintegral_congr hstep1
      _ = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x, ENNReal.ofReal (F t x) :=
          lintegral_lintegral_swap ((hFmeas.comp measurable_swap).ennreal_ofReal).aemeasurable
      _ = ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t * Real.exp (-(a - u ^ 2 / 2) * t)) :=
          setLIntegral_congr_fun measurableSet_Ioi hstep2
      _ ≠ ⊤ := hfin
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ => realGammaTwoGaussianDensityAt a x * Real.exp (u * x)) volume := by
    have hsm : StronglyMeasurable
        (fun x : ℝ => ∫ t, F t x ∂(volume.restrict (Ioi (0 : ℝ)))) :=
      (hFmeas.comp measurable_swap).stronglyMeasurable.integral_prod_right'
    refine hsm.measurable.aestronglyMeasurable.congr ?_
    filter_upwards with x using (hpt x).symm
  exact (lintegral_ofReal_ne_top_iff_integrable hmeas
    (ae_of_all _ fun x => mul_nonneg (realGammaTwoGaussianDensityAt_nonneg a x)
      (Real.exp_pos _).le)).mp hmain



open PercLib.CriticalLRP.TreeRecurrence

/-! ## The one-dimensional Euclidean carrier

Production tree diagrams live on `Fin k → (Fin d → ℝ)`, while the Gaussian
exponential-moment machinery needs an inner-product carrier.  For `d = 1` the
inner-product carrier is `EuclideanSpace ℝ (Fin 1) = WithLp 2 (Fin 1 → ℝ)`, and
the coordinate projection is measure preserving. -/

/-- The coordinate projection of the one-dimensional Euclidean space is measure
preserving. -/
theorem measurePreserving_euclideanCoord :
    MeasurePreserving (fun y : EuclideanSpace ℝ (Fin 1) => y.ofLp 0) volume volume := by
  have hfun : (fun x : Fin 1 → ℝ => x 0) = ⇑(MeasurableEquiv.funUnique (Fin 1) ℝ) := by
    funext x
    rw [MeasurableEquiv.funUnique_apply]
    rfl
  refine ⟨by fun_prop, ?_⟩
  rw [← (PiLp.volume_preserving_toLp (Fin 1)).map_eq, Measure.map_map (by fun_prop)
    (by fun_prop)]
  change Measure.map (fun x : Fin 1 → ℝ => x 0) volume = volume
  rw [hfun]
  exact (volume_preserving_funUnique (Fin 1) ℝ).map_eq

/-- The inner product on the one-dimensional Euclidean carrier is the product of
the coordinates. -/
theorem inner_euclideanCoord (y u : EuclideanSpace ℝ (Fin 1)) :
    inner ℝ y u = y.ofLp 0 * u.ofLp 0 := by
  simp [PiLp.inner_apply, mul_comm]

/-- **Exponential moment of the stopped kernel on the Euclidean carrier.** -/
theorem integrable_exp_inner_euclidResolvent {a : ℝ} (ha : 1 / 2 ≤ a)
    {u : EuclideanSpace ℝ (Fin 1)} (hu : (u.ofLp 0) ^ 2 < 2 * a) :
    Integrable (fun y : EuclideanSpace ℝ (Fin 1) =>
      realBrownianResolventDensity a (y.ofLp 0) * Real.exp (inner ℝ y u)) volume := by
  have h1 : Integrable (fun s : ℝ =>
      realBrownianResolventDensity a s * Real.exp (s * u.ofLp 0)) volume := by
    have h := integrable_resolventDensity_mul_exp (a := a) (u := u.ofLp 0) ha
      (by linarith [hu] : (u.ofLp 0) ^ 2 < 2 * a)
    simpa [mul_comm] using h
  have h2 : Integrable ((fun s : ℝ =>
      realBrownianResolventDensity a s * Real.exp (s * u.ofLp 0)) ∘
      fun y : EuclideanSpace ℝ (Fin 1) => y.ofLp 0) volume :=
    (measurePreserving_euclideanCoord.integrable_comp h1.aestronglyMeasurable).mpr h1
  refine h2.congr (Eventually.of_forall fun y => ?_)
  simp only [Function.comp_apply, inner_euclideanCoord]

/-- **Exponential moment of the Gamma(2)-timed kernel on the Euclidean carrier.** -/
theorem integrable_exp_inner_euclidGamma {a : ℝ} (ha : 1 / 2 ≤ a)
    {u : EuclideanSpace ℝ (Fin 1)} (hu : (u.ofLp 0) ^ 2 < 2 * a) :
    Integrable (fun y : EuclideanSpace ℝ (Fin 1) =>
      realGammaTwoGaussianDensityAt a (y.ofLp 0) * Real.exp (inner ℝ y u)) volume := by
  have h1 : Integrable (fun s : ℝ =>
      realGammaTwoGaussianDensityAt a s * Real.exp (s * u.ofLp 0)) volume := by
    have h := integrable_gammaTwoDensityAt_mul_exp (a := a) (u := u.ofLp 0) ha
      (by linarith [hu] : (u.ofLp 0) ^ 2 < 2 * a)
    simpa [mul_comm] using h
  have h2 : Integrable ((fun s : ℝ =>
      realGammaTwoGaussianDensityAt a s * Real.exp (s * u.ofLp 0)) ∘
      fun y : EuclideanSpace ℝ (Fin 1) => y.ofLp 0) volume :=
    (measurePreserving_euclideanCoord.integrable_comp h1.aestronglyMeasurable).mpr h1
  refine h2.congr (Eventually.of_forall fun y => ?_)
  simp only [Function.comp_apply, inner_euclideanCoord]



open PercLib.CriticalLRP.TreeRecurrence

/-- Measurability of the real stopped heat integral in its space variable. -/
theorem measurable_realBrownianResolventDensity (a : ℝ) :
    Measurable (realBrownianResolventDensity a) := by
  have hmeas : Measurable (fun p : ℝ × ℝ =>
      Real.exp (-(a * p.2)) * gaussianPDFReal 0 p.2.toNNReal p.1) := by
    have h1 : Measurable fun p : ℝ × ℝ => Real.exp (-(a * p.2)) := by fun_prop
    have h2 : Measurable fun p : ℝ × ℝ => gaussianPDFReal 0 p.2.toNNReal p.1 :=
      measurable_uncurry_gaussianPDFReal.comp
        (measurable_const.prodMk ((by fun_prop : Measurable fun p : ℝ × ℝ => p.2.toNNReal).prodMk
          measurable_fst))
    exact h1.mul h2
  unfold realBrownianResolventDensity
  exact (hmeas.stronglyMeasurable.integral_prod_right'
    (ν := (volume.restrict (Ioi (0 : ℝ))))).measurable

/-! ## The one-dimensional Brownian kernels on the Euclidean carrier -/

/-- The stopped heat kernel, read on the one-dimensional Euclidean carrier. -/
noncomputable def euclidResolventKernel (a : ℝ) : EuclideanSpace ℝ (Fin 1) → ℝ :=
  fun y => realBrownianResolventDensity a (y.ofLp 0)

/-- The Gamma(2)-timed stopped kernel, read on the one-dimensional Euclidean carrier. -/
noncomputable def euclidGammaKernel (a : ℝ) : EuclideanSpace ℝ (Fin 1) → ℝ :=
  fun y => realGammaTwoGaussianDensityAt a (y.ofLp 0)

theorem measurable_euclidResolventKernel (a : ℝ) : Measurable (euclidResolventKernel a) :=
  (measurable_realBrownianResolventDensity a).comp (by fun_prop)

theorem euclidResolventKernel_nonneg (a : ℝ) (y : EuclideanSpace ℝ (Fin 1)) :
    0 ≤ euclidResolventKernel a y := realBrownianResolventDensity_nonneg _

theorem measurable_euclidGammaKernel (a : ℝ) : Measurable (euclidGammaKernel a) := by
  have h : Measurable (fun s : ℝ => realGammaTwoGaussianDensityAt a s) := by
    unfold realGammaTwoGaussianDensityAt
    have hmeas : Measurable (fun p : ℝ × ℝ =>
        (p.2 * Real.exp (-(a * p.2))) * gaussianPDFReal 0 p.2.toNNReal p.1) := by
      have h1 : Measurable fun p : ℝ × ℝ => p.2 * Real.exp (-(a * p.2)) := by fun_prop
      have h2 : Measurable fun p : ℝ × ℝ => gaussianPDFReal 0 p.2.toNNReal p.1 :=
        measurable_uncurry_gaussianPDFReal.comp
          (measurable_const.prodMk ((by fun_prop : Measurable fun p : ℝ × ℝ =>
            p.2.toNNReal).prodMk measurable_fst))
      exact h1.mul h2
    exact hmeas.stronglyMeasurable.integral_prod_right'.measurable
  exact h.comp (by fun_prop)

theorem euclidGammaKernel_nonneg (a : ℝ) (y : EuclideanSpace ℝ (Fin 1)) :
    0 ≤ euclidGammaKernel a y := realGammaTwoGaussianDensityAt_nonneg a _

/-- The coordinate monomial lifted to the Euclidean carrier.  In dimension one a
vertex monomial is a single power of the single coordinate. -/
noncomputable def euclidMonomial {k : ℕ} (w : Fin k → Fin 1 → ℕ) :
    Fin k → EuclideanSpace ℝ (Fin 1) → ℝ :=
  fun i y => (inner ℝ (EuclideanSpace.basisFun (Fin 1) ℝ 0) y) ^ (w i 0)

/-- On the plain carrier the lifted monomial is the production coordinate
monomial. -/
theorem euclidMonomial_eq_coordinateMonomial {k : ℕ} (w : Fin k → Fin 1 → ℕ)
    (x : Fin k → (Fin 1 → ℝ)) (i : Fin k) :
    euclidMonomial w i (toEuclideanTree x i) = coordinateMonomial (w i) (x i) := by
  rw [euclidMonomial, coordinateMonomial, EuclideanSpace.basisFun_inner, Fin.prod_univ_one]
  rfl

/-- The Euclidean edge difference projects to the plain edge difference. -/
theorem euclidEdgeDiff_apply {k : ℕ} (x : Fin k → (Fin 1 → ℝ))
    (q : Fin (k + 1) × Fin (k + 1)) :
    (rootExtend (toEuclideanTree x) q.1 - rootExtend (toEuclideanTree x) q.2).ofLp 0 =
      (rootExtend x q.1 - rootExtend x q.2) 0 := by
  rw [rootExtend_toEuclideanTree_sub, WithLp.ofLp_toLp]



open PercLib.CriticalLRP.TreeRecurrence

/-! ## The cutoff neighbourhood and the pointwise kernel bounds -/

/-- The neighbourhood of the cutoff on which the local majorant is uniform. -/
def brownianCutoffNhd : Set ℝ := Ioo (3 / 4) (5 / 4)

theorem brownianCutoffNhd_mem_nhds : brownianCutoffNhd ∈ 𝓝 (1 : ℝ) :=
  isOpen_Ioo.mem_nhds ⟨by norm_num, by norm_num⟩

/-- On the cutoff neighbourhood the clock rate is at least `16/25`. -/
theorem inv_sq_ge_sixteen {t : ℝ} (ht : t ∈ brownianCutoffNhd) :
    (16 / 25 : ℝ) ≤ (t ^ 2)⁻¹ := by
  have ht0 : 0 < t := lt_trans (by norm_num) ht.1
  have ht2 : t ≤ 5 / 4 := ht.2.le
  have hsq : t ^ 2 ≤ (5 / 4) ^ 2 := by nlinarith
  have hpos : (0 : ℝ) < t ^ 2 := by positivity
  have hpos2 : (0 : ℝ) < (5 / 4) ^ 2 := by norm_num
  have hle : ((5 / 4) ^ 2)⁻¹ ≤ (t ^ 2)⁻¹ := (inv_le_inv₀ hpos2 hpos).mpr hsq
  calc (16 / 25 : ℝ) = ((5 / 4) ^ 2)⁻¹ := by norm_num
    _ ≤ (t ^ 2)⁻¹ := hle

theorem brownianStoppedKernel_nonneg (t z : ℝ) : 0 ≤ brownianStoppedKernel t z :=
  realBrownianResolventDensity_nonneg z

theorem brownianStoppedKernel_le_majorant {t : ℝ} (ht : t ∈ brownianCutoffNhd) (z : ℝ) :
    brownianStoppedKernel t z ≤ realBrownianResolventDensity (16 / 25) z :=
  realBrownianResolventDensity_mono (inv_sq_ge_sixteen ht) (by norm_num) z

theorem brownianStoppedKernelSlope_le_majorant {t : ℝ} (ht : t ∈ brownianCutoffNhd) (z : ℝ) :
    ‖brownianStoppedKernelSlope t z‖ ≤
      (128 / 27) * realGammaTwoGaussianDensityAt (16 / 25) z := by
  have ht0 : 0 < t := lt_trans (by norm_num) ht.1
  have ht3 : (3 : ℝ) / 4 ≤ t := ht.1.le
  have hcube : ((3 : ℝ) / 4) ^ 3 ≤ t ^ 3 :=
    pow_le_pow_left₀ (by norm_num) ht3 3
  have hinv : (t ^ 3)⁻¹ ≤ (((3 : ℝ) / 4) ^ 3)⁻¹ :=
    (inv_le_inv₀ (by positivity) (by positivity)).mpr hcube
  have h64 : (((3 : ℝ) / 4) ^ 3)⁻¹ = 64 / 27 := by norm_num
  have hcoef : (2 : ℝ) * (t ^ 3)⁻¹ ≤ 128 / 27 := by
    nlinarith [hinv, h64]
  have hgamma : realGammaTwoGaussianDensityAt (t ^ 2)⁻¹ z ≤
      realGammaTwoGaussianDensityAt (16 / 25) z :=
    realGammaTwoGaussianDensityAt_mono (inv_sq_ge_sixteen ht) (by norm_num) z
  have hgnn : (0:ℝ) ≤ realGammaTwoGaussianDensityAt (t ^ 2)⁻¹ z :=
    realGammaTwoGaussianDensityAt_nonneg _ _
  have htinv : (0:ℝ) ≤ (t ^ 3)⁻¹ := by positivity
  have hone : (0:ℝ) ≤ 2 * (t ^ 3)⁻¹ * realGammaTwoGaussianDensityAt (t ^ 2)⁻¹ z :=
    mul_nonneg (mul_nonneg (by norm_num) htinv) hgnn
  rw [brownianStoppedKernelSlope, Real.norm_eq_abs, abs_of_nonneg hone]
  calc (2 : ℝ) * (t ^ 3)⁻¹ * realGammaTwoGaussianDensityAt (t ^ 2)⁻¹ z
      = (2 * (t ^ 3)⁻¹) * realGammaTwoGaussianDensityAt (t ^ 2)⁻¹ z := rfl
    _ ≤ (128 / 27) * realGammaTwoGaussianDensityAt (t ^ 2)⁻¹ z :=
        mul_le_mul_of_nonneg_right hcoef hgnn
    _ ≤ (128 / 27) * realGammaTwoGaussianDensityAt (16 / 25) z :=
        mul_le_mul_of_nonneg_left hgamma (by norm_num)



open PercLib.CriticalLRP.TreeRecurrence

/-- The fibre form of the lifted monomial, matching the production integrability
engine. -/
theorem euclidMonomial_eq_vertex {k : ℕ} (w : Fin k → Fin 1 → ℕ) :
    (fun i (x : EuclideanSpace ℝ (Fin 1)) =>
      ∏ q ∈ (Finset.univ : Finset (Fin k)) with id q = i,
        (inner ℝ (EuclideanSpace.basisFun (Fin 1) ℝ 0) x) ^ (w q 0)) =
      euclidMonomial w := by
  funext i x
  simp only [euclidMonomial, id_eq]
  rw [Finset.prod_filter]
  simp

/-- The majorant frequency domain: the Gaussian exponential moments of both
one-dimensional Brownian stopped kernels. -/
def brownianMajorantDomain : Set (EuclideanSpace ℝ (Fin 1)) :=
  {u | (u.ofLp 0) ^ 2 < 32 / 25}

theorem brownianMajorantDomain_mem_nhds : brownianMajorantDomain ∈ 𝓝 0 := by
  have hcont : Continuous fun u : EuclideanSpace ℝ (Fin 1) => (u.ofLp 0) ^ 2 := by fun_prop
  exact (isOpen_lt hcont continuous_const).mem_nhds (by norm_num [brownianMajorantDomain])

/-- The local spatial majorant of the edge-replacement integrands, on the
Euclidean carrier. -/
noncomputable def brownianDominantEuclid {k : ℕ} (G : SimpleGraph (Fin (k + 1)))
    (w : Fin k → Fin 1 → ℕ) (y : Fin k → EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (128 / 27) * ∑ e ∈ orderedEdges G,
    ‖replacedIntegrand G (euclidResolventKernel (16 / 25)) (euclidGammaKernel (16 / 25))
      (euclidMonomial w) e y‖

/-- **Integrability of the local spatial majorant** on the Euclidean carrier. -/
theorem integrable_brownianDominantEuclid {k : ℕ} {G : SimpleGraph (Fin (k + 1))}
    (hG : G.IsTree) (w : Fin k → Fin 1 → ℕ) :
    Integrable (brownianDominantEuclid G w)
      (Measure.pi (fun _ : Fin k => (volume : Measure (EuclideanSpace ℝ (Fin 1))))) := by
  have hterm : ∀ e ∈ orderedEdges G,
      Integrable (fun y : Fin k → EuclideanSpace ℝ (Fin 1) =>
        ‖replacedIntegrand G (euclidResolventKernel (16 / 25)) (euclidGammaKernel (16 / 25))
          (euclidMonomial w) e y‖)
        (Measure.pi (fun _ : Fin k => (volume : Measure (EuclideanSpace ℝ (Fin 1))))) := by
    intro e he
    have h := integrable_replacedIntegrand_of_mgf_prod (E := EuclideanSpace ℝ (Fin 1))
      (k := k) (G := G) hG
      (κ := euclidResolventKernel (16 / 25)) (R := euclidGammaKernel (16 / 25))
      (measurable_euclidResolventKernel _) (euclidResolventKernel_nonneg _)
      (measurable_euclidGammaKernel _) (euclidGammaKernel_nonneg _)
      brownianMajorantDomain brownianMajorantDomain_mem_nhds
      (fun u hu => integrable_exp_inner_euclidResolvent (a := 16 / 25) (by norm_num) (by
        have := hu
        simp only [brownianMajorantDomain, Set.mem_ofPred_eq] at this
        linarith))
      (fun u hu => integrable_exp_inner_euclidGamma (a := 16 / 25) (by norm_num) (by
        have := hu
        simp only [brownianMajorantDomain, Set.mem_ofPred_eq] at this
        linarith))
      he (Finset.univ : Finset (Fin k)) id
      (fun _ => EuclideanSpace.basisFun (Fin 1) ℝ 0) (fun i => w i 0)
    rw [euclidMonomial_eq_vertex w] at h
    exact h.norm
  have hsum := integrable_finsetSum (orderedEdges G) hterm
  refine (hsum.const_mul (128 / 27)).congr (Eventually.of_forall fun y => ?_)
  rw [brownianDominantEuclid]



open PercLib.CriticalLRP.TreeRecurrence

/-- The stopped heat kernel read on the production carrier `Fin 1 → ℝ`. -/
noncomputable def plainBrownianStoppedKernel (t : ℝ) : (Fin 1 → ℝ) → ℝ :=
  fun z => brownianStoppedKernel t (z 0)

/-- The cutoff derivative read on the production carrier `Fin 1 → ℝ`. -/
noncomputable def plainBrownianStoppedKernelSlope (t : ℝ) : (Fin 1 → ℝ) → ℝ :=
  fun z => brownianStoppedKernelSlope t (z 0)

/-- The explicit product-form local majorant on the production carrier. -/
noncomputable def brownianDominantProd {k : ℕ} (G : SimpleGraph (Fin (k + 1)))
    (w : Fin k → Fin 1 → ℕ) (x : Fin k → (Fin 1 → ℝ)) : ℝ :=
  (128 / 27) * ∑ e ∈ orderedEdges G,
    (realGammaTwoGaussianDensityAt (16 / 25) ((rootExtend x e.1 - rootExtend x e.2) 0) *
      (∏ e' ∈ (orderedEdges G).erase e,
        realBrownianResolventDensity (16 / 25) ((rootExtend x e'.1 - rootExtend x e'.2) 0))) *
      ∏ i, ‖coordinateMonomial (w i) (x i)‖




open PercLib.CriticalLRP.TreeRecurrence

/-- A finite product of pointwise dominated nonnegative factors is dominated. -/
theorem Finset_prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (h : ∀ i ∈ s, f i ≤ g i) :
    (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      refine mul_le_mul (h a (Finset.mem_insert_self a s)) (ih ?_ ?_)
        (Finset.prod_nonneg fun b hb => hf b (Finset.mem_insert_of_mem hb))
        (le_trans (hf a (Finset.mem_insert_self a s)) (h a (Finset.mem_insert_self a s)))
      · intro b hb; exact hf b (Finset.mem_insert_of_mem hb)
      · intro b hb; exact h b (Finset.mem_insert_of_mem hb)

set_option maxHeartbeats 1200000 in
-- The unfolded edge-replacement integrand is large; the default budget is not enough.
/-- **The pointwise local domination.**  On the whole cutoff neighbourhood every
edge-replacement integrand of every tree is dominated, uniformly in the cutoff, by
the single product-form majorant. -/
theorem norm_parametricReplacedIntegrand_le {k : ℕ} (G : SimpleGraph (Fin (k + 1)))
    (w : Fin k → Fin 1 → ℕ) {t : ℝ} (ht : t ∈ brownianCutoffNhd)
    (x : Fin k → (Fin 1 → ℝ)) (e : Fin (k + 1) × Fin (k + 1)) :
    ‖parametricReplacedIntegrand G plainBrownianStoppedKernel plainBrownianStoppedKernelSlope
        (fun i => coordinateMonomial (w i)) e t x‖ ≤
      (128 / 27) *
        (realGammaTwoGaussianDensityAt (16 / 25) ((rootExtend x e.1 - rootExtend x e.2) 0) *
          (∏ e' ∈ (orderedEdges G).erase e,
            realBrownianResolventDensity (16 / 25)
              ((rootExtend x e'.1 - rootExtend x e'.2) 0)) *
          ∏ i, ‖coordinateMonomial (w i) (x i)‖) := by
  have hD := brownianStoppedKernelSlope_le_majorant ht
    ((rootExtend x e.1 - rootExtend x e.2) 0)
  have hK : ∀ e' ∈ (orderedEdges G).erase e,
      ‖brownianStoppedKernel t ((rootExtend x e'.1 - rootExtend x e'.2) 0)‖ ≤
        realBrownianResolventDensity (16 / 25) ((rootExtend x e'.1 - rootExtend x e'.2) 0) := by
    intro e' _
    rw [Real.norm_of_nonneg (brownianStoppedKernel_nonneg _ _)]
    exact brownianStoppedKernel_le_majorant ht _
  have hKprod := Finset_prod_le_prod_of_nonneg ((orderedEdges G).erase e)
    (fun e' _ => norm_nonneg _) hK
  have hKnn : (0:ℝ) ≤ ∏ e' ∈ (orderedEdges G).erase e,
      realBrownianResolventDensity (16 / 25) ((rootExtend x e'.1 - rootExtend x e'.2) 0) :=
    Finset.prod_nonneg fun e' _ => realBrownianResolventDensity_nonneg _
  have hPnn : (0:ℝ) ≤ ∏ i, ‖coordinateMonomial (w i) (x i)‖ :=
    Finset.prod_nonneg fun i _ => norm_nonneg _
  have hGnn : (0:ℝ) ≤ realGammaTwoGaussianDensityAt (16 / 25)
      ((rootExtend x e.1 - rootExtend x e.2) 0) := realGammaTwoGaussianDensityAt_nonneg _ _
  have hunfold : ‖parametricReplacedIntegrand G plainBrownianStoppedKernel
      plainBrownianStoppedKernelSlope (fun i => coordinateMonomial (w i)) e t x‖ =
      ‖brownianStoppedKernelSlope t ((rootExtend x e.1 - rootExtend x e.2) 0)‖ *
        (∏ e' ∈ (orderedEdges G).erase e,
          ‖brownianStoppedKernel t ((rootExtend x e'.1 - rootExtend x e'.2) 0)‖) *
        ∏ i, ‖coordinateMonomial (w i) (x i)‖ := by
    rw [parametricReplacedIntegrand, norm_mul, norm_mul, norm_prod, norm_prod]
    simp only [plainBrownianStoppedKernel, plainBrownianStoppedKernelSlope]
  rw [hunfold]
  have h1 : ‖brownianStoppedKernelSlope t ((rootExtend x e.1 - rootExtend x e.2) 0)‖ *
      (∏ e' ∈ (orderedEdges G).erase e,
        ‖brownianStoppedKernel t ((rootExtend x e'.1 - rootExtend x e'.2) 0)‖) ≤
      ((128 / 27) * realGammaTwoGaussianDensityAt (16 / 25)
          ((rootExtend x e.1 - rootExtend x e.2) 0)) *
        (∏ e' ∈ (orderedEdges G).erase e,
          realBrownianResolventDensity (16 / 25)
            ((rootExtend x e'.1 - rootExtend x e'.2) 0)) :=
    mul_le_mul hD hKprod (Finset.prod_nonneg fun e' _ => norm_nonneg _)
      (mul_nonneg (by norm_num) hGnn)
  have h2 : ‖brownianStoppedKernelSlope t ((rootExtend x e.1 - rootExtend x e.2) 0)‖ *
      (∏ e' ∈ (orderedEdges G).erase e,
        ‖brownianStoppedKernel t ((rootExtend x e'.1 - rootExtend x e'.2) 0)‖) *
        ∏ i, ‖coordinateMonomial (w i) (x i)‖ ≤
      (((128 / 27) * realGammaTwoGaussianDensityAt (16 / 25)
          ((rootExtend x e.1 - rootExtend x e.2) 0)) *
        (∏ e' ∈ (orderedEdges G).erase e,
          realBrownianResolventDensity (16 / 25)
            ((rootExtend x e'.1 - rootExtend x e'.2) 0))) *
        ∏ i, ‖coordinateMonomial (w i) (x i)‖ :=
    mul_le_mul h1 (le_refl _) hPnn (by positivity)
  refine h2.trans (le_of_eq ?_)
  ring

end PercLib.CriticalLRP.LevyAnalysis
