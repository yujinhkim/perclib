/-
New source-faithful development for Ultramath `smx5its8m`, member `m8`.
Production evidence base: `4a97f6679c333f484d245d983c36fbbb032dd829`.

Source: Tom Hutchcroft, *Critical long-range percolation I: High effective dimension*,
arXiv:2508.18807v1, proof of Theorem I.5.24, especially the inverse-Gaussian
integral and the Gamma(m) total-length conclusion.  No CRT sample is defined.
-/
module

public import PercLib.CriticalLRP.LevyAnalysis.CRTLength.Basic
public import Mathlib.Probability.Distributions.Gamma

/-!
# Probability laws in the CRT total-length calculation

The positive-time law `sourceMixtureMeasure x` normalizes the exact scalar
integral already proved in `CRTLength.Basic`.  It is the inverse-Gaussian law
with density

`x * exp x / sqrt (2 * pi) * t^(-3/2) * exp (-t / 2 - x^2 / (2 * t))`.

It is an ingredient in the mass mixture, not the final CRT total-length law.
The latter, after the mass bias in the source, is `crtTotalLengthMeasure n`,
the Gamma(2n-1,1) law.  Here `1` is the rate, and `n` is the number of sampled
points in Theorem I.5.24.  No assertion about a CRT, its distances, or Theorem
I.5.24 itself is made in this module.
-/

set_option autoImplicit false
set_option linter.hashCommand false

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace PercLib.CriticalLRP.CRTLength

/-- The reciprocal of the exact source integral, as a multiplicative factor. -/
noncomputable def sourceMixtureNormalizer (x : ℝ) : ℝ :=
  x * Real.exp x / √(2 * Real.pi)

/-- The normalized inverse-Gaussian density in the source's mass mixture.
It is considered on positive times; the enclosing measure restricts to `Ioi 0`. -/
noncomputable def sourceMixtureDensity (x t : ℝ) : ℝ :=
  sourceMixtureNormalizer x * sourceMixtureIntegrand x t

/-- The positive-time inverse-Gaussian law obtained by normalizing the source
integral.  The parameter `x` is positive in all probability-law theorems. -/
noncomputable def sourceMixtureMeasure (x : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi (0 : ℝ))).withDensity
    (fun t => ENNReal.ofReal (sourceMixtureDensity x t))

/-- The source's final biased-CRT total-length law: shape `2n-1`, rate `1`.
This definition does not construct the CRT whose length has this law. -/
noncomputable def crtTotalLengthMeasure (n : ℕ) : Measure ℝ :=
  gammaMeasure (2 * (n : ℝ) - 1) 1

lemma sourceMixtureNormalizer_pos {x : ℝ} (hx : 0 < x) :
    0 < sourceMixtureNormalizer x := by
  unfold sourceMixtureNormalizer
  have hpi : 0 < √(2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  positivity

lemma measurable_sourceMixtureIntegrand (x : ℝ) :
    Measurable (sourceMixtureIntegrand x) := by
  unfold sourceMixtureIntegrand
  fun_prop

lemma measurable_sourceMixtureDensity (x : ℝ) :
    Measurable (sourceMixtureDensity x) := by
  exact (measurable_const).mul (measurable_sourceMixtureIntegrand x)

lemma sourceMixtureIntegrand_pos {x t : ℝ} (ht : 0 < t) :
    0 < sourceMixtureIntegrand x t := by
  unfold sourceMixtureIntegrand
  positivity

lemma sourceMixtureDensity_pos {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    0 < sourceMixtureDensity x t := by
  exact mul_pos (sourceMixtureNormalizer_pos hx) (sourceMixtureIntegrand_pos ht)

lemma sourceMixtureDensity_nonneg {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    0 ≤ sourceMixtureDensity x t :=
  (sourceMixtureDensity_pos hx ht).le

lemma integrableOn_sourceMixtureIntegrand {x : ℝ} (hx : 0 < x) :
    IntegrableOn (sourceMixtureIntegrand x) (Ioi (0 : ℝ)) := by
  have h := LevyAnalysis.integrableOn_rpow_mul_exp_neg_mul_exp_neg_div
    (b := (1 : ℝ) / 2) (c := x ^ 2 / 2) (s := -(3 : ℝ) / 2)
    (by norm_num) (by positivity)
  refine h.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  unfold sourceMixtureIntegrand
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  field_simp [ht.ne']
  ring

lemma integrableOn_sourceMixtureDensity {x : ℝ} (hx : 0 < x) :
    IntegrableOn (sourceMixtureDensity x) (Ioi (0 : ℝ)) := by
  exact (integrableOn_sourceMixtureIntegrand hx).const_mul _

lemma integrableOn_sourceMixtureIntegrand_mul_self {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t => sourceMixtureIntegrand x t * t) (Ioi (0 : ℝ)) := by
  have h := LevyAnalysis.integrableOn_rpow_mul_exp_neg_mul_exp_neg_div
    (b := (1 : ℝ) / 2) (c := x ^ 2 / 2) (s := -(1 : ℝ) / 2)
    (by norm_num) (by positivity)
  refine h.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hpow : t ^ (-(1 : ℝ) / 2) = t ^ (-(3 : ℝ) / 2) * t := by
    calc
      t ^ (-(1 : ℝ) / 2) = t ^ (-(3 : ℝ) / 2 + 1) := by congr 1; ring
      _ = t ^ (-(3 : ℝ) / 2) * t ^ (1 : ℝ) := Real.rpow_add ht _ _
      _ = t ^ (-(3 : ℝ) / 2) * t := by rw [Real.rpow_one]
  have hexp : -(1 / 2 : ℝ) * t + -(x ^ 2 / 2) / t = -t / 2 - x ^ 2 / (2 * t) := by
    field_simp [ht.ne']
    ring
  unfold sourceMixtureIntegrand
  calc
    t ^ (-(1 : ℝ) / 2) * Real.exp (-(1 / 2 : ℝ) * t) *
        Real.exp (-(x ^ 2 / 2) / t) =
      t ^ (-(1 : ℝ) / 2) * Real.exp (-t / 2 - x ^ 2 / (2 * t)) := by
        rw [mul_assoc, ← Real.exp_add, hexp]
    _ = (t ^ (-(3 : ℝ) / 2) * t) * Real.exp (-t / 2 - x ^ 2 / (2 * t)) := by
      rw [hpow]
    _ = t ^ (-(3 : ℝ) / 2) * Real.exp (-t / 2 - x ^ 2 / (2 * t)) * t := by ring

lemma integrableOn_sourceMixtureDensity_mul_self {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t => sourceMixtureDensity x t * t) (Ioi (0 : ℝ)) := by
  have h := (integrableOn_sourceMixtureIntegrand_mul_self hx).const_mul
    (sourceMixtureNormalizer x)
  refine h.congr ?_
  filter_upwards [] with t
  unfold sourceMixtureDensity
  ring

/-- The normalized source density has exactly unit mass on positive times. -/
theorem integral_sourceMixtureDensity {x : ℝ} (hx : 0 < x) :
    (∫ t in Ioi (0 : ℝ), sourceMixtureDensity x t) = 1 := by
  unfold sourceMixtureDensity sourceMixtureIntegrand
  rw [integral_const_mul, integral_sourceMixtureIntegrand hx]
  unfold sourceMixtureNormalizer
  have hpi : √(2 * Real.pi) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  rw [Real.exp_neg]
  field_simp [hx.ne', hpi, Real.exp_ne_zero]

/-- The actual positive-time measure constructed from the density has unit mass. -/
theorem sourceMixtureMeasure_univ {x : ℝ} (hx : 0 < x) :
    sourceMixtureMeasure x univ = 1 := by
  rw [sourceMixtureMeasure, withDensity_apply _ MeasurableSet.univ]
  simp only [setLIntegral_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_sourceMixtureDensity hx)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun _t ht =>
      sourceMixtureDensity_nonneg hx ht),
    integral_sourceMixtureDensity hx, ENNReal.ofReal_one]

theorem isProbabilityMeasure_sourceMixtureMeasure {x : ℝ} (hx : 0 < x) :
    IsProbabilityMeasure (sourceMixtureMeasure x) :=
  ⟨sourceMixtureMeasure_univ hx⟩

lemma isFiniteMeasure_sourceMixtureMeasure {x : ℝ} (hx : 0 < x) :
    IsFiniteMeasure (sourceMixtureMeasure x) := by
  apply isFiniteMeasure_withDensity_ofReal
  exact (integrableOn_sourceMixtureDensity hx).hasFiniteIntegral

/-- Integration against the actual measure reduces to the source density. -/
theorem integral_sourceMixtureMeasure {x : ℝ} (hx : 0 < x) (f : ℝ → ℝ) :
    (∫ t, f t ∂sourceMixtureMeasure x) =
      ∫ t in Ioi (0 : ℝ), sourceMixtureDensity x t * f t := by
  rw [sourceMixtureMeasure, integral_withDensity_eq_integral_toReal_smul
    (measurable_sourceMixtureDensity x).ennreal_ofReal
    (Eventually.of_forall fun _t => ENNReal.ofReal_lt_top)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  change (ENNReal.ofReal (sourceMixtureDensity x t)).toReal • f t =
    sourceMixtureDensity x t * f t
  rw [ENNReal.toReal_ofReal (sourceMixtureDensity_nonneg hx ht)]
  rfl

lemma massKernel_comp_inv_smul {a s : ℝ} (hs : 0 < s) :
    (|(-1 : ℝ)| * s ^ ((-1 : ℝ) - 1)) • massKernel a (s ^ (-1 : ℝ)) =
      s * massKernel a s := by
  have hcoeff : |(-1 : ℝ)| * s ^ ((-1 : ℝ) - 1) = s ^ (-2 : ℝ) := by
    norm_num
  have hpow : (s ^ (-1 : ℝ)) ^ (-(3 : ℝ) / 2) = s ^ ((3 : ℝ) / 2) := by
    rw [← Real.rpow_mul hs.le]
    congr 1
    ring
  have hleft : s ^ (-2 : ℝ) * s ^ ((3 : ℝ) / 2) = s ^ (-(1 : ℝ) / 2) := by
    rw [← Real.rpow_add hs]
    congr 1
    ring
  have hright : s * s ^ (-(3 : ℝ) / 2) = s ^ (-(1 : ℝ) / 2) := by
    calc
      s * s ^ (-(3 : ℝ) / 2) = s ^ (1 : ℝ) * s ^ (-(3 : ℝ) / 2) := by
        rw [Real.rpow_one]
      _ = s ^ (-(1 : ℝ) / 2) := by
        rw [← Real.rpow_add hs]
        congr 1
        ring
  simp only [smul_eq_mul]
  rw [hcoeff]
  unfold massKernel
  rw [hpow, Real.rpow_neg_one, inv_inv]
  rw [show s⁻¹ + s = s + s⁻¹ by ring]
  calc
    s ^ (-2 : ℝ) * (s ^ ((3 : ℝ) / 2) * Real.exp (-a * (s + s⁻¹))) =
        (s ^ (-2 : ℝ) * s ^ ((3 : ℝ) / 2)) * Real.exp (-a * (s + s⁻¹)) := by ring
    _ = s ^ (-(1 : ℝ) / 2) * Real.exp (-a * (s + s⁻¹)) := by rw [hleft]
    _ = (s * s ^ (-(3 : ℝ) / 2)) * Real.exp (-a * (s + s⁻¹)) := by rw [hright]
    _ = s * (s ^ (-(3 : ℝ) / 2) * Real.exp (-a * (s + s⁻¹))) := by ring

/-- Reciprocation identifies the unnormalised first moment with the total mass. -/
lemma integral_massKernel_mul_self (a : ℝ) :
    (∫ t in Ioi (0 : ℝ), massKernel a t * t) = ∫ t in Ioi (0 : ℝ), massKernel a t := by
  calc
    (∫ t in Ioi (0 : ℝ), massKernel a t * t) =
        ∫ t in Ioi (0 : ℝ), t * massKernel a t := by
      exact setIntegral_congr_fun measurableSet_Ioi fun _t _ht => mul_comm _ _
    _ = ∫ t in Ioi (0 : ℝ),
        (|(-1 : ℝ)| * t ^ ((-1 : ℝ) - 1)) • massKernel a (t ^ (-1 : ℝ)) := by
      exact setIntegral_congr_fun measurableSet_Ioi fun _t ht =>
        (massKernel_comp_inv_smul ht).symm
    _ = ∫ t in Ioi (0 : ℝ), massKernel a t :=
      integral_comp_rpow_Ioi (massKernel a) (by norm_num : (-1 : ℝ) ≠ 0)

lemma integral_sourceMixtureIntegrand_scaled {x : ℝ} (hx : 0 < x) :
    (∫ t in Ioi (0 : ℝ), sourceMixtureIntegrand x t) =
      x * (x ^ (-(3 : ℝ) / 2) * ∫ t in Ioi (0 : ℝ), massKernel (x / 2) t) := by
  have hscale := integral_comp_mul_left_Ioi' (sourceMixtureIntegrand x) 0 hx
  simp only [mul_zero, smul_eq_mul] at hscale
  calc
    (∫ t in Ioi (0 : ℝ), sourceMixtureIntegrand x t) =
        x * ∫ t in Ioi (0 : ℝ), sourceMixtureIntegrand x (x * t) := hscale.symm
    _ = x * ∫ t in Ioi (0 : ℝ), x ^ (-(3 : ℝ) / 2) * massKernel (x / 2) t := by
      congr 1
      exact setIntegral_congr_fun measurableSet_Ioi fun _t ht =>
        sourceMixtureIntegrand_mul_left hx ht
    _ = x * (x ^ (-(3 : ℝ) / 2) * ∫ t in Ioi (0 : ℝ), massKernel (x / 2) t) := by
      rw [integral_const_mul]

lemma integral_sourceMixtureIntegrand_mul_self_scaled {x : ℝ} (hx : 0 < x) :
    (∫ t in Ioi (0 : ℝ), sourceMixtureIntegrand x t * t) =
      x * ((x ^ (-(3 : ℝ) / 2) * x) *
        ∫ t in Ioi (0 : ℝ), massKernel (x / 2) t * t) := by
  have hscale := integral_comp_mul_left_Ioi'
    (fun t => sourceMixtureIntegrand x t * t) 0 hx
  simp only [mul_zero, smul_eq_mul] at hscale
  calc
    (∫ t in Ioi (0 : ℝ), sourceMixtureIntegrand x t * t) =
        x * ∫ t in Ioi (0 : ℝ), sourceMixtureIntegrand x (x * t) * (x * t) := hscale.symm
    _ = x * ∫ t in Ioi (0 : ℝ),
        (x ^ (-(3 : ℝ) / 2) * x) * (massKernel (x / 2) t * t) := by
      congr 1
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      change sourceMixtureIntegrand x (x * t) * (x * t) =
        (x ^ (-(3 : ℝ) / 2) * x) * (massKernel (x / 2) t * t)
      rw [sourceMixtureIntegrand_mul_left hx ht]
      ring
    _ = x * ((x ^ (-(3 : ℝ) / 2) * x) *
        ∫ t in Ioi (0 : ℝ), massKernel (x / 2) t * t) := by
      rw [integral_const_mul]

/-- The unnormalised source first moment is exactly `x` times its mass. -/
theorem integral_sourceMixtureIntegrand_mul_self {x : ℝ} (hx : 0 < x) :
    (∫ t in Ioi (0 : ℝ), sourceMixtureIntegrand x t * t) =
      x * ∫ t in Ioi (0 : ℝ), sourceMixtureIntegrand x t := by
  calc
    (∫ t in Ioi (0 : ℝ), sourceMixtureIntegrand x t * t) =
        x * ((x ^ (-(3 : ℝ) / 2) * x) *
          ∫ t in Ioi (0 : ℝ), massKernel (x / 2) t * t) :=
      integral_sourceMixtureIntegrand_mul_self_scaled hx
    _ = x * ((x ^ (-(3 : ℝ) / 2) * x) *
        ∫ t in Ioi (0 : ℝ), massKernel (x / 2) t) := by
      rw [integral_massKernel_mul_self]
    _ = x * (x * (x ^ (-(3 : ℝ) / 2) *
        ∫ t in Ioi (0 : ℝ), massKernel (x / 2) t)) := by ring
    _ = x * ∫ t in Ioi (0 : ℝ), sourceMixtureIntegrand x t := by
      rw [integral_sourceMixtureIntegrand_scaled hx]

/-- The normalized inverse-Gaussian density has mean `x`. -/
theorem integral_sourceMixtureDensity_mul_self {x : ℝ} (hx : 0 < x) :
    (∫ t in Ioi (0 : ℝ), sourceMixtureDensity x t * t) = x := by
  have hunit : sourceMixtureNormalizer x *
      (∫ t in Ioi (0 : ℝ), sourceMixtureIntegrand x t) = 1 := by
    have h := integral_sourceMixtureDensity hx
    unfold sourceMixtureDensity at h
    rwa [integral_const_mul] at h
  unfold sourceMixtureDensity
  simp_rw [mul_assoc]
  rw [integral_const_mul, integral_sourceMixtureIntegrand_mul_self hx]
  calc
    sourceMixtureNormalizer x *
        (x * ∫ t in Ioi (0 : ℝ), sourceMixtureIntegrand x t) =
      x * (sourceMixtureNormalizer x *
        ∫ t in Ioi (0 : ℝ), sourceMixtureIntegrand x t) := by ring
    _ = x := by rw [hunit, mul_one]

/-- The first moment is integrable with respect to the actual measure. -/
theorem integrable_id_sourceMixtureMeasure {x : ℝ} (hx : 0 < x) :
    Integrable id (sourceMixtureMeasure x) := by
  rw [sourceMixtureMeasure, integrable_withDensity_iff_integrable_smul'
    (measurable_sourceMixtureDensity x).ennreal_ofReal
    (Eventually.of_forall fun _t => ENNReal.ofReal_lt_top)]
  refine (integrableOn_sourceMixtureDensity_mul_self hx).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  change sourceMixtureDensity x t * t =
    (ENNReal.ofReal (sourceMixtureDensity x t)).toReal • id t
  rw [ENNReal.toReal_ofReal (sourceMixtureDensity_nonneg hx ht)]
  rfl

/-- The mean of the actual inverse-Gaussian measure is exactly `x`. -/
theorem integral_id_sourceMixtureMeasure {x : ℝ} (hx : 0 < x) :
    (∫ t, t ∂sourceMixtureMeasure x) = x := by
  rw [integral_sourceMixtureMeasure hx]
  exact integral_sourceMixtureDensity_mul_self hx

/-- Scaling by `r⁻²` turns an exponential tilt into the source kernel at `x*r`. -/
lemma sourceMixtureIntegrand_mul_exp_neg_mul_left {x r s t : ℝ}
    (hr : 0 < r) (ht : 0 < t) (hrs : r ^ 2 = 1 + 2 * s) :
    (r ^ 2)⁻¹ * (sourceMixtureIntegrand x ((r ^ 2)⁻¹ * t) *
      Real.exp (-s * ((r ^ 2)⁻¹ * t))) = r * sourceMixtureIntegrand (x * r) t := by
  let c : ℝ := (r ^ 2)⁻¹
  change c * (sourceMixtureIntegrand x (c * t) * Real.exp (-s * (c * t))) = _
  have hc : 0 < c := inv_pos.mpr (pow_pos hr 2)
  have hc_rpow : c = r ^ (-2 : ℝ) := by
    dsimp [c]
    rw [Real.rpow_neg hr.le]
    congr 1
    exact (Real.rpow_natCast r 2).symm
  have hcpow : c ^ (-(3 : ℝ) / 2) = r ^ (3 : ℕ) := by
    rw [hc_rpow, ← Real.rpow_mul hr.le]
    norm_num [Real.rpow_natCast]
  have hcconst : c * c ^ (-(3 : ℝ) / 2) = r := by
    rw [hcpow]
    dsimp [c]
    field_simp [hr.ne']
  have hcconst' : c * r ^ (3 : ℕ) = r := by
    rw [← hcpow]
    exact hcconst
  have hexponent :
      -(c * t) / 2 - x ^ 2 / (2 * (c * t)) + -s * (c * t) =
        -t / 2 - (x * r) ^ 2 / (2 * t) := by
    dsimp [c]
    field_simp [hr.ne', ht.ne']
    nlinarith [hrs]
  unfold sourceMixtureIntegrand
  rw [Real.mul_rpow hc.le ht.le, hcpow]
  calc
    c * ((r ^ (3 : ℕ) * t ^ (-(3 : ℝ) / 2)) *
        Real.exp (-(c * t) / 2 - x ^ 2 / (2 * (c * t))) *
          Real.exp (-s * (c * t))) =
      (c * r ^ (3 : ℕ)) * t ^ (-(3 : ℝ) / 2) *
        (Real.exp (-(c * t) / 2 - x ^ 2 / (2 * (c * t))) *
          Real.exp (-s * (c * t))) := by ring
    _ = r * t ^ (-(3 : ℝ) / 2) *
        (Real.exp (-(c * t) / 2 - x ^ 2 / (2 * (c * t))) *
          Real.exp (-s * (c * t))) := by rw [hcconst']
    _ = r * t ^ (-(3 : ℝ) / 2) * Real.exp
        (-(c * t) / 2 - x ^ 2 / (2 * (c * t)) + -s * (c * t)) := by
      rw [← Real.exp_add]
    _ = r * (t ^ (-(3 : ℝ) / 2) *
        Real.exp (-t / 2 - (x * r) ^ 2 / (2 * t))) := by
      rw [hexponent]
      ring

/-- The exact exponentially tilted source integral. -/
theorem integral_sourceMixtureIntegrand_mul_exp_neg_mul {x s : ℝ}
    (hx : 0 < x) (hs : 0 ≤ s) :
    (∫ t in Ioi (0 : ℝ), sourceMixtureIntegrand x t * Real.exp (-s * t)) =
      √(2 * Real.pi) * x⁻¹ * Real.exp (-x * √(1 + 2 * s)) := by
  let r : ℝ := √(1 + 2 * s)
  have hpos : 0 < 1 + 2 * s := by linarith
  have hr : 0 < r := Real.sqrt_pos.2 hpos
  have hrs : r ^ 2 = 1 + 2 * s := Real.sq_sqrt hpos.le
  have hc : 0 < (r ^ 2)⁻¹ := inv_pos.mpr (pow_pos hr 2)
  have hscale := integral_comp_mul_left_Ioi'
    (fun t => sourceMixtureIntegrand x t * Real.exp (-s * t)) 0 hc
  simp only [mul_zero, smul_eq_mul] at hscale
  calc
    (∫ t in Ioi (0 : ℝ), sourceMixtureIntegrand x t * Real.exp (-s * t)) =
        (r ^ 2)⁻¹ * ∫ t in Ioi (0 : ℝ), sourceMixtureIntegrand x ((r ^ 2)⁻¹ * t) *
          Real.exp (-s * ((r ^ 2)⁻¹ * t)) := hscale.symm
    _ = ∫ t in Ioi (0 : ℝ), (r ^ 2)⁻¹ *
        (sourceMixtureIntegrand x ((r ^ 2)⁻¹ * t) *
          Real.exp (-s * ((r ^ 2)⁻¹ * t))) := by
      rw [integral_const_mul]
    _ = ∫ t in Ioi (0 : ℝ), r * sourceMixtureIntegrand (x * r) t := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      exact sourceMixtureIntegrand_mul_exp_neg_mul_left hr ht hrs
    _ = r * ∫ t in Ioi (0 : ℝ), sourceMixtureIntegrand (x * r) t := by
      rw [integral_const_mul]
    _ = r * (√(2 * Real.pi) * (x * r)⁻¹ * Real.exp (-(x * r))) := by
      exact congrArg (fun y : ℝ => r * y)
        (integral_sourceMixtureIntegrand (x := x * r) (mul_pos hx hr))
    _ = √(2 * Real.pi) * x⁻¹ * Real.exp (-x * √(1 + 2 * s)) := by
      change r * (√(2 * Real.pi) * (x * r)⁻¹ * Real.exp (-(x * r))) =
        √(2 * Real.pi) * x⁻¹ * Real.exp (-x * r)
      field_simp [hx.ne', hr.ne']

lemma integrableOn_sourceMixtureIntegrand_mul_exp_neg_mul {x s : ℝ}
    (hx : 0 < x) (hs : 0 ≤ s) :
    IntegrableOn (fun t => sourceMixtureIntegrand x t * Real.exp (-s * t))
      (Ioi (0 : ℝ)) := by
  have h := LevyAnalysis.integrableOn_rpow_mul_exp_neg_mul_exp_neg_div
    (b := (1 : ℝ) / 2 + s) (c := x ^ 2 / 2) (s := -(3 : ℝ) / 2)
    (by linarith) (by positivity)
  refine h.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hexp : -((1 : ℝ) / 2 + s) * t + -(x ^ 2 / 2) / t =
      (-t / 2 - x ^ 2 / (2 * t)) + -s * t := by
    field_simp [ht.ne']
    ring
  unfold sourceMixtureIntegrand
  calc
    t ^ (-(3 : ℝ) / 2) * Real.exp (-((1 : ℝ) / 2 + s) * t) *
        Real.exp (-(x ^ 2 / 2) / t) =
      t ^ (-(3 : ℝ) / 2) * Real.exp ((-t / 2 - x ^ 2 / (2 * t)) + -s * t) := by
        rw [mul_assoc, ← Real.exp_add, hexp]
    _ = t ^ (-(3 : ℝ) / 2) * Real.exp (-t / 2 - x ^ 2 / (2 * t)) *
        Real.exp (-s * t) := by
      rw [Real.exp_add]
      ring

lemma integrableOn_sourceMixtureDensity_mul_exp_neg_mul {x s : ℝ}
    (hx : 0 < x) (hs : 0 ≤ s) :
    IntegrableOn (fun t => sourceMixtureDensity x t * Real.exp (-s * t))
      (Ioi (0 : ℝ)) := by
  have h := (integrableOn_sourceMixtureIntegrand_mul_exp_neg_mul hx hs).const_mul
    (sourceMixtureNormalizer x)
  refine h.congr ?_
  filter_upwards [] with t
  unfold sourceMixtureDensity
  ring

/-- The normalized density has the exact inverse-Gaussian Laplace transform. -/
theorem integral_sourceMixtureDensity_mul_exp_neg_mul {x s : ℝ}
    (hx : 0 < x) (hs : 0 ≤ s) :
    (∫ t in Ioi (0 : ℝ), sourceMixtureDensity x t * Real.exp (-s * t)) =
      Real.exp (x - x * √(1 + 2 * s)) := by
  have hpi : √(2 * Real.pi) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have hnorm : sourceMixtureNormalizer x * (√(2 * Real.pi) * x⁻¹) = Real.exp x := by
    unfold sourceMixtureNormalizer
    field_simp [hx.ne', hpi]
  calc
    (∫ t in Ioi (0 : ℝ), sourceMixtureDensity x t * Real.exp (-s * t)) =
        sourceMixtureNormalizer x *
          ∫ t in Ioi (0 : ℝ), sourceMixtureIntegrand x t * Real.exp (-s * t) := by
      unfold sourceMixtureDensity
      simp_rw [mul_assoc]
      rw [integral_const_mul]
    _ = sourceMixtureNormalizer x *
        (√(2 * Real.pi) * x⁻¹ * Real.exp (-x * √(1 + 2 * s))) := by
      rw [integral_sourceMixtureIntegrand_mul_exp_neg_mul hx hs]
    _ = (sourceMixtureNormalizer x * (√(2 * Real.pi) * x⁻¹)) *
        Real.exp (-x * √(1 + 2 * s)) := by ring
    _ = Real.exp x * Real.exp (-x * √(1 + 2 * s)) := by rw [hnorm]
    _ = Real.exp (x - x * √(1 + 2 * s)) := by
      rw [← Real.exp_add]
      congr 1
      ring

/-- The Laplace integrand is integrable with respect to the actual measure. -/
theorem integrable_exp_neg_mul_sourceMixtureMeasure {x s : ℝ}
    (hx : 0 < x) (hs : 0 ≤ s) :
    Integrable (fun t => Real.exp (-s * t)) (sourceMixtureMeasure x) := by
  rw [sourceMixtureMeasure, integrable_withDensity_iff_integrable_smul'
    (measurable_sourceMixtureDensity x).ennreal_ofReal
    (Eventually.of_forall fun _t => ENNReal.ofReal_lt_top)]
  refine (integrableOn_sourceMixtureDensity_mul_exp_neg_mul hx hs).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  change sourceMixtureDensity x t * Real.exp (-s * t) =
    (ENNReal.ofReal (sourceMixtureDensity x t)).toReal • Real.exp (-s * t)
  rw [ENNReal.toReal_ofReal (sourceMixtureDensity_nonneg hx ht)]
  rfl

/-- The actual measure has Laplace transform `exp (x - x * sqrt (1 + 2s))`. -/
theorem laplace_sourceMixtureMeasure {x s : ℝ} (hx : 0 < x) (hs : 0 ≤ s) :
    (∫ t, Real.exp (-s * t) ∂sourceMixtureMeasure x) =
      Real.exp (x - x * √(1 + 2 * s)) := by
  rw [integral_sourceMixtureMeasure hx]
  exact integral_sourceMixtureDensity_mul_exp_neg_mul hx hs

lemma crtTotalLength_shape_pos {n : ℕ} (hn : 0 < n) :
    0 < 2 * (n : ℝ) - 1 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

/-- The final total-length law is normalized by the Gamma distribution, not by
the inverse-Gaussian integral used to derive its density. -/
theorem crtTotalLengthMeasure_univ {n : ℕ} (hn : 0 < n) :
    crtTotalLengthMeasure n univ = 1 := by
  let _ : IsProbabilityMeasure (crtTotalLengthMeasure n) :=
    isProbabilityMeasure_gammaMeasure (crtTotalLength_shape_pos hn) zero_lt_one
  exact measure_univ

/-- The final total-length density is strictly positive at every positive time. -/
theorem crtTotalLengthDensity_pos {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 < t) :
    0 < gammaPDFReal (2 * (n : ℝ) - 1) 1 t := by
  exact gammaPDFReal_pos (crtTotalLength_shape_pos hn) zero_lt_one ht

#print axioms sourceMixtureMeasure_univ
#print axioms integrable_id_sourceMixtureMeasure
#print axioms integral_id_sourceMixtureMeasure
#print axioms integrable_exp_neg_mul_sourceMixtureMeasure
#print axioms laplace_sourceMixtureMeasure
#print axioms crtTotalLengthMeasure_univ
#print axioms crtTotalLengthDensity_pos

end PercLib.CriticalLRP.CRTLength
