module

public import PercLib.CriticalLRP.LevyAnalysis.GaussianCovariance.Carrier
public import PercLib.CriticalLRP.LevyAnalysis.LevyTransition.PiLamAbsoluteContinuity.Basic
public import PercLib.CriticalLRP.LevyAnalysis.LevyTransition.AbsoluteContinuity
public import PercLib.CriticalLRP.LevyAnalysis.LevyTransition.SourceNorm.Basic
public import PercLib.CriticalLRP.LevyAnalysis.LevyLocalL1
public import PercLib.CriticalLRP.LevyAnalysis.LevyTransition.JointDensity.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# The Brownian component of Lemma I.5.35

The isotropic heat kernel is integrated directly against the killed and unkilled
positive-time measures.  Scaling and local Green integrability are proved from
that formula, rather than inferred from existence of a Radon--Nikodym density.
-/

/-!
# Brownian and inner-product stable local-L1 analysis, with covariance transport.
-/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology Pointwise RealInnerProductSpace MatrixOrder

namespace PercLib.CriticalLRP.LevyAnalysis.I535

variable {ι : Type*} [Fintype ι]

/-- The isotropic Brownian transition density, with nonpositive times clipped to variance zero. -/
noncomputable def isoHeatReal (t : ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  euclideanGaussianPDFReal t.toNNReal x

/-- The isotropic Brownian resolvent with killing rate `a`; setting `a = 0` gives the
unnormalised Green density. -/
noncomputable def isoResolventReal (a : ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  ∫ t in Ioi (0 : ℝ), Real.exp (-(a * t)) * isoHeatReal t x

/-- The density before Lemma I.5.35: Brownian motion stopped at an independent rate-one
exponential time. -/
noncomputable def isoKappaReal (x : EuclideanSpace ℝ ι) : ℝ :=
  isoResolventReal 1 x

/-- The unnormalised isotropic Green density `∫₀∞ p_t(0,x) dt`. -/
noncomputable def isoGreenReal (x : EuclideanSpace ℝ ι) : ℝ :=
  isoResolventReal 0 x

/-- Nonnegativity of the literal heat density. -/
lemma isoHeatReal_nonneg (t : ℝ) (x : EuclideanSpace ℝ ι) : 0 ≤ isoHeatReal t x :=
  euclideanGaussianPDFReal_nonneg _ _

/-- Positive-time Gaussian formula for the isotropic transition density. -/
lemma isoHeatReal_eq_normalized_exp {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ ι) :
    isoHeatReal t x =
      (Real.sqrt (2 * Real.pi * t))⁻¹ ^ Fintype.card ι *
        Real.exp (-(‖x‖ ^ 2) / (2 * t)) := by
  rw [isoHeatReal, euclideanGaussianPDFReal_eq_normalized_exp]
  simp only [Real.coe_toNNReal _ ht.le]

/-- The Gaussian normalization separates into a time-independent constant and a real power. -/
lemma gaussianPrefactor_eq (n : ℕ) {t : ℝ} (ht : 0 < t) :
    (Real.sqrt (2 * Real.pi * t))⁻¹ ^ n =
      (Real.sqrt (2 * Real.pi))⁻¹ ^ n * t ^ (-(n : ℝ) / 2) := by
  rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi), mul_inv_rev, mul_pow,
    Real.sqrt_eq_rpow]
  have htpower : (t ^ (1 / 2 : ℝ))⁻¹ ^ n = t ^ (-(n : ℝ) / 2) := by
    rw [← Real.rpow_natCast ((t ^ (1 / 2 : ℝ))⁻¹) n,
      Real.inv_rpow (Real.rpow_nonneg ht.le _),
      ← Real.rpow_neg (Real.rpow_nonneg ht.le _), ← Real.rpow_mul ht.le]
    congr 1
    field_simp
  rw [htpower]
  ring

/-- Positive-time heat density with its normalization written as a real power. -/
lemma isoHeatReal_eq_time_rpow {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ ι) :
    isoHeatReal t x = (Real.sqrt (2 * Real.pi))⁻¹ ^ Fintype.card ι *
      t ^ (-(Fintype.card ι : ℝ) / 2) * Real.exp (-(‖x‖ ^ 2) / (2 * t)) := by
  rw [isoHeatReal_eq_normalized_exp ht, gaussianPrefactor_eq _ ht]

/-- Exact space-time scaling of the isotropic heat density. -/
lemma isoHeatReal_scaling {t lam : ℝ} (ht : 0 < t) (hlam : 0 < lam)
    (x : EuclideanSpace ℝ ι) :
    isoHeatReal t (lam⁻¹ • x) =
      lam ^ Fintype.card ι * isoHeatReal (lam ^ 2 * t) x := by
  have hlt : 0 < lam ^ 2 * t := mul_pos (sq_pos_of_pos hlam) ht
  have hsqrt : Real.sqrt (2 * Real.pi * (lam ^ 2 * t)) =
      lam * Real.sqrt (2 * Real.pi * t) := by
    rw [show 2 * Real.pi * (lam ^ 2 * t) = lam ^ 2 * (2 * Real.pi * t) by ring,
      Real.sqrt_mul (sq_nonneg lam), Real.sqrt_sq hlam.le]
  have hnorm : ‖lam⁻¹ • x‖ = lam⁻¹ * ‖x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hlam)]
  rw [isoHeatReal_eq_normalized_exp ht, isoHeatReal_eq_normalized_exp hlt, hsqrt, hnorm]
  have hexponent : -((lam⁻¹ * ‖x‖) ^ 2) / (2 * t) =
      -(‖x‖ ^ 2) / (2 * (lam ^ 2 * t)) := by
    field_simp
  rw [hexponent, mul_inv_rev, mul_pow]
  have hst : Real.sqrt (2 * Real.pi * t) ≠ 0 := by positivity
  field_simp
  simp [hlam.ne']

/-- Brownian scaling for the killed resolvent, with its exact Gaussian prefactor. -/
lemma isoResolventReal_scaling {a lam : ℝ} (hlam : 0 < lam)
    (x : EuclideanSpace ℝ ι) :
    isoResolventReal a (lam⁻¹ • x) =
      lam ^ ((Fintype.card ι : ℝ) - 2) *
        isoResolventReal (a * lam ^ (-2 : ℝ)) x := by
  let g : ℝ → ℝ := fun t => Real.exp (-((a * lam ^ (-2 : ℝ)) * t)) * isoHeatReal t x
  have hchange : lam ^ 2 * (∫ t in Ioi (0 : ℝ), g (lam ^ 2 * t)) =
      ∫ t in Ioi (0 : ℝ), g t := by
    have h := integral_comp_mul_left_Ioi' g 0 (sq_pos_of_pos hlam)
    simpa only [mul_zero, smul_eq_mul] using h
  have hpoint (t : ℝ) (ht : 0 < t) :
      Real.exp (-(a * t)) * isoHeatReal t (lam⁻¹ • x) =
        lam ^ Fintype.card ι * g (lam ^ 2 * t) := by
    rw [isoHeatReal_scaling ht hlam]
    dsimp [g]
    have hcancel : lam ^ (-2 : ℝ) * lam ^ 2 = 1 := by
      rw [← Real.rpow_natCast lam 2, ← Real.rpow_add hlam]
      norm_num
    rw [show a * lam ^ (-2 : ℝ) * (lam ^ 2 * t) = a * t by
      calc
        a * lam ^ (-2 : ℝ) * (lam ^ 2 * t) =
            (a * t) * (lam ^ (-2 : ℝ) * lam ^ 2) := by ring
        _ = a * t := by rw [hcancel]; ring]
    ring
  have hpow : lam ^ ((Fintype.card ι : ℝ) - 2) * lam ^ 2 =
      lam ^ Fintype.card ι := by
    rw [← Real.rpow_natCast lam 2, ← Real.rpow_add hlam]
    norm_num
  rw [isoResolventReal, isoResolventReal]
  calc
    (∫ t in Ioi (0 : ℝ), Real.exp (-(a * t)) * isoHeatReal t (lam⁻¹ • x)) =
        lam ^ Fintype.card ι * ∫ t in Ioi (0 : ℝ), g (lam ^ 2 * t) := by
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      exact hpoint t ht
    _ = lam ^ ((Fintype.card ι : ℝ) - 2) *
        (lam ^ 2 * ∫ t in Ioi (0 : ℝ), g (lam ^ 2 * t)) := by
      rw [← mul_assoc, hpow]
    _ = lam ^ ((Fintype.card ι : ℝ) - 2) * ∫ t in Ioi (0 : ℝ), g t := by
      rw [hchange]
    _ = lam ^ ((Fintype.card ι : ℝ) - 2) *
        isoResolventReal (a * lam ^ (-2 : ℝ)) x := rfl

/-- At every nonzero spatial point, the unnormalised Green integrand is integrable exactly when
`d > 2`.  The inverse-time substitution produces a convergent Gamma integral, including both the
zero-time singularity and the infinite-time tail. -/
lemma isoHeatReal_integrableOn_time {x : EuclideanSpace ℝ ι} (hx : x ≠ 0)
    (hd : 2 < Fintype.card ι) : IntegrableOn (fun t => isoHeatReal t x) (Ioi (0 : ℝ)) := by
  let d : ℝ := Fintype.card ι
  let q : ℝ := d / 2 - 2
  let b : ℝ := ‖x‖ ^ 2 / 2
  let C : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ ^ Fintype.card ι
  let g : ℝ → ℝ := fun u => C * (u ^ q * Real.exp (-b * u ^ (1 : ℝ)))
  have hd' : 2 < d := by dsimp [d]; exact_mod_cast hd
  have hb : 0 < b := by
    dsimp [b]
    positivity
  have hq : -1 < q := by dsimp [q]; linarith
  have hg : IntegrableOn g (Ioi (0 : ℝ)) := by
    exact (integrableOn_rpow_mul_exp_neg_mul_rpow hq zero_lt_one hb).const_mul C
  have hchange := (integrableOn_Ioi_comp_rpow_iff' g
    (p := (-1 : ℝ)) (by norm_num)).mpr hg
  apply hchange.congr_fun _ measurableSet_Ioi
  intro t ht
  have hpow : t ^ ((-1 : ℝ) - 1) * (t ^ (-1 : ℝ)) ^ q = t ^ (-d / 2) := by
    rw [← Real.rpow_mul ht.le, ← Real.rpow_add ht]
    congr 1
    dsimp [q, d]
    ring
  have hexp : -b * (t ^ (-1 : ℝ)) ^ (1 : ℝ) = -(‖x‖ ^ 2) / (2 * t) := by
    rw [Real.rpow_one, Real.rpow_neg_one]
    dsimp [b]
    field_simp
  change t ^ ((-1 : ℝ) - 1) • g (t ^ (-1 : ℝ)) = isoHeatReal t x
  rw [isoHeatReal_eq_time_rpow ht]
  dsimp only [g]
  simp only [smul_eq_mul]
  rw [hexp]
  change t ^ ((-1 : ℝ) - 1) * (C * ((t ^ (-1 : ℝ)) ^ q *
    Real.exp (-(‖x‖ ^ 2) / (2 * t)))) = C * t ^ (-d / 2) *
      Real.exp (-(‖x‖ ^ 2) / (2 * t))
  calc
    t ^ ((-1 : ℝ) - 1) * (C * ((t ^ (-1 : ℝ)) ^ q *
        Real.exp (-(‖x‖ ^ 2) / (2 * t)))) =
        C * (t ^ ((-1 : ℝ) - 1) * (t ^ (-1 : ℝ)) ^ q) *
          Real.exp (-(‖x‖ ^ 2) / (2 * t)) := by ring
    _ = C * t ^ (-d / 2) * Real.exp (-(‖x‖ ^ 2) / (2 * t)) := by rw [hpow]

/-- Resolvent densities are nonnegative, including their convention at a nonintegrable point. -/
lemma isoResolventReal_nonneg (a : ℝ) (x : EuclideanSpace ℝ ι) :
    0 ≤ isoResolventReal a x := by
  apply integral_nonneg
  intro t
  exact mul_nonneg (Real.exp_pos _).le (isoHeatReal_nonneg _ _)

/-- Spatial measurability of the time-integrated resolvent follows from joint measurability,
not from an a.e.-only family of independently chosen spatial densities. -/
lemma measurable_isoResolventReal (a : ℝ) : Measurable (isoResolventReal (ι := ι) a) := by
  let f : EuclideanSpace ℝ ι → ℝ → ℝ := fun x t =>
    Real.exp (-(a * t)) * isoHeatReal t x
  have hf : Measurable (Function.uncurry f) := by
    dsimp [f, isoHeatReal, euclideanGaussianPDFReal, piGaussianPDFReal]
    fun_prop
  have h := hf.stronglyMeasurable.integral_prod_right
    (ν := volume.restrict (Ioi (0 : ℝ)))
  exact h.measurable

/-- The Green kernel inherits the exact Brownian scaling law. -/
lemma isoGreenReal_scaling {lam : ℝ} (hlam : 0 < lam) (x : EuclideanSpace ℝ ι) :
    isoGreenReal (lam⁻¹ • x) =
      lam ^ ((Fintype.card ι : ℝ) - 2) * isoGreenReal x := by
  simpa only [isoGreenReal, zero_mul] using
    (isoResolventReal_scaling (a := (0 : ℝ)) hlam x)

/-- Isotropy of the Green kernel: its value depends only on the Euclidean norm. -/
lemma isoGreenReal_eq_of_norm_eq {x y : EuclideanSpace ℝ ι} (hxy : ‖x‖ = ‖y‖) :
    isoGreenReal x = isoGreenReal y := by
  unfold isoGreenReal isoResolventReal
  simp only [zero_mul, neg_zero, Real.exp_zero, one_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  change isoHeatReal t x = isoHeatReal t y
  rw [isoHeatReal_eq_time_rpow ht, isoHeatReal_eq_time_rpow ht, hxy]

section Radial

variable [DecidableEq ι]

/-- Exact radial form of the Green kernel away from the origin, in terms of any prescribed
coordinate unit vector. -/
lemma isoGreenReal_eq_unit_mul {x : EuclideanSpace ℝ ι} (hx : x ≠ 0) (i : ι) :
    isoGreenReal x = ‖x‖ ^ (2 - (Fintype.card ι : ℝ)) *
      isoGreenReal (EuclideanSpace.single i (1 : ℝ)) := by
  classical
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hy : ‖‖x‖⁻¹ • x‖ = ‖EuclideanSpace.single i (1 : ℝ)‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr),
      EuclideanSpace.orthonormal_single.norm_eq_one]
    field_simp
  have hs := isoGreenReal_scaling hr x
  rw [isoGreenReal_eq_of_norm_eq hy] at hs
  have hpow : ‖x‖ ^ (2 - (Fintype.card ι : ℝ)) *
      ‖x‖ ^ ((Fintype.card ι : ℝ) - 2) = 1 := by
    rw [← Real.rpow_add hr]
    simp
  calc
    isoGreenReal x = (‖x‖ ^ (2 - (Fintype.card ι : ℝ)) *
        ‖x‖ ^ ((Fintype.card ι : ℝ) - 2)) * isoGreenReal x := by rw [hpow, one_mul]
    _ = ‖x‖ ^ (2 - (Fintype.card ι : ℝ)) *
        (‖x‖ ^ ((Fintype.card ι : ℝ) - 2) * isoGreenReal x) := by rw [mul_assoc]
    _ = ‖x‖ ^ (2 - (Fintype.card ι : ℝ)) *
        isoGreenReal (EuclideanSpace.single i (1 : ℝ)) := by rw [← hs]

end Radial

/-- Spatial local integrability of the Green kernel on every ball when `d > 2`. -/
lemma isoGreenReal_integrableOn_ball [Nonempty ι] (hd : 2 < Fintype.card ι)
    (i : ι) (r : ℝ) : IntegrableOn (isoGreenReal (ι := ι)) (Metric.ball 0 r) := by
  classical
  let d : ℝ := Fintype.card ι
  have hd' : 2 < d := by dsimp [d]; exact_mod_cast hd
  have hdim : 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ ι) := by
    rw [finrank_euclideanSpace]
    exact_mod_cast (show 1 ≤ Fintype.card ι by omega)
  have hα : d - 2 < Module.finrank ℝ (EuclideanSpace ℝ ι) := by
    rw [finrank_euclideanSpace]
    exact sub_lt_self _ (by norm_num)
  apply integrableOn_ball_of_norm_le_rpow
    (E := EuclideanSpace ℝ ι) (F := ℝ) (μ := volume)
    (f := isoGreenReal) (C := isoGreenReal (EuclideanSpace.single i (1 : ℝ)))
    (α := d - 2) (r := r) hdim hα _
    (measurable_isoResolventReal 0).aestronglyMeasurable
  filter_upwards [ae_mono Measure.restrict_le_self
    (ae_ne_zero (E := EuclideanSpace ℝ ι) volume)] with x hx
  change ‖isoResolventReal 0 x‖ ≤ isoGreenReal (EuclideanSpace.single i (1 : ℝ)) *
    ‖x‖ ^ (-(d - 2))
  rw [Real.norm_of_nonneg (isoResolventReal_nonneg 0 x)]
  change isoGreenReal x ≤ isoGreenReal (EuclideanSpace.single i (1 : ℝ)) *
    ‖x‖ ^ (-(d - 2))
  rw [isoGreenReal_eq_unit_mul hx i]
  have he : -(d - 2) = 2 - d := by ring
  rw [he, mul_comm]

/-- Positive-time integrability of every nonnegative-killing resolvent at a nonzero point. -/
lemma isoResolventReal_integrableOn_time {a : ℝ} (ha : 0 ≤ a)
    {x : EuclideanSpace ℝ ι} (hx : x ≠ 0) (hd : 2 < Fintype.card ι) :
    IntegrableOn (fun t => Real.exp (-(a * t)) * isoHeatReal t x) (Ioi (0 : ℝ)) := by
  have htime := isoHeatReal_integrableOn_time hx hd
  have hpoint : ∀ t ∈ Ioi (0 : ℝ),
      Real.exp (-(a * t)) * isoHeatReal t x ≤ isoHeatReal t x := by
    intro t ht
    have hα : -(a * t) ≤ 0 := by
      have ht0 : 0 < t := ht
      nlinarith
    calc
      Real.exp (-(a * t)) * isoHeatReal t x ≤ 1 * isoHeatReal t x :=
        mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr hα) (isoHeatReal_nonneg _ _)
      _ = isoHeatReal t x := one_mul _
  have hmeas : AEStronglyMeasurable (fun t => Real.exp (-(a * t)) * isoHeatReal t x)
      (volume.restrict (Ioi (0 : ℝ))) := by
    dsimp [isoHeatReal, euclideanGaussianPDFReal, piGaussianPDFReal]
    fun_prop
  apply Integrable.mono' htime hmeas
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (isoHeatReal_nonneg _ _))]
  exact hpoint t ht

/-- A nonnegative killing rate only decreases the positive-time Brownian resolvent. -/
lemma isoResolventReal_le_green {a : ℝ} (ha : 0 ≤ a) {x : EuclideanSpace ℝ ι}
    (hx : x ≠ 0) (hd : 2 < Fintype.card ι) :
    isoResolventReal a x ≤ isoGreenReal x := by
  have htime := isoHeatReal_integrableOn_time hx hd
  have hpoint : ∀ t ∈ Ioi (0 : ℝ),
      Real.exp (-(a * t)) * isoHeatReal t x ≤ isoHeatReal t x := by
    intro t ht
    have hα : -(a * t) ≤ 0 := by
      have ht0 : 0 < t := ht
      nlinarith
    calc
      Real.exp (-(a * t)) * isoHeatReal t x ≤ 1 * isoHeatReal t x :=
        mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr hα) (isoHeatReal_nonneg _ _)
      _ = isoHeatReal t x := one_mul _
  have hmeas : AEStronglyMeasurable (fun t => Real.exp (-(a * t)) * isoHeatReal t x)
      (volume.restrict (Ioi (0 : ℝ))) := by
    dsimp [isoHeatReal, euclideanGaussianPDFReal, piGaussianPDFReal]
    fun_prop
  have hk : IntegrableOn (fun t => Real.exp (-(a * t)) * isoHeatReal t x)
      (Ioi (0 : ℝ)) := by
    apply Integrable.mono' htime hmeas
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (isoHeatReal_nonneg _ _))]
    exact hpoint t ht
  unfold isoGreenReal isoResolventReal
  simp only [zero_mul, neg_zero, Real.exp_zero, one_mul]
  apply integral_mono_ae hk htime
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact hpoint t ht

/-- At every nonzero point, the killed resolvents increase to the unkilled Green density as the
killing rate tends to zero through the Brownian square scale. -/
lemma isoResolventReal_tendsto_green {x : EuclideanSpace ℝ ι} (hx : x ≠ 0)
    (hd : 2 < Fintype.card ι) :
    Tendsto (fun lam : ℝ => isoResolventReal (lam ^ (-2 : ℝ)) x) atTop
      (𝓝 (isoGreenReal x)) := by
  have htime := isoHeatReal_integrableOn_time hx hd
  have hpow : Tendsto (fun lam : ℝ => lam ^ (-2 : ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (y := (2 : ℝ)) (by norm_num))
  have hlim (t : ℝ) :
      Tendsto (fun lam : ℝ => Real.exp (-((lam ^ (-2 : ℝ)) * t)) * isoHeatReal t x)
        atTop (𝓝 (isoHeatReal t x)) := by
    have hz := hpow.mul_const t
    have hz0 : Tendsto (fun lam : ℝ => -(lam ^ (-2 : ℝ) * t)) atTop (𝓝 0) := by
      simpa using hz.neg
    have he := (Real.continuous_exp.tendsto (0 : ℝ)).comp hz0
    have hh := he.mul_const (isoHeatReal t x)
    simpa using hh
  have hmeas (lam : ℝ) :
      AEStronglyMeasurable (fun t => Real.exp (-((lam ^ (-2 : ℝ)) * t)) * isoHeatReal t x)
        (volume.restrict (Ioi (0 : ℝ))) := by
    dsimp [isoHeatReal, euclideanGaussianPDFReal, piGaussianPDFReal]
    fun_prop
  have hbound (lam : ℝ) (hlam0 : 0 ≤ lam) :
      ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      ‖Real.exp (-((lam ^ (-2 : ℝ)) * t)) * isoHeatReal t x‖ ≤ isoHeatReal t x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    have hlam : 0 ≤ lam ^ (-2 : ℝ) := Real.rpow_nonneg hlam0 _
    have he : Real.exp (-((lam ^ (-2 : ℝ)) * t)) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      nlinarith
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (isoHeatReal_nonneg _ _))]
    calc
      Real.exp (-((lam ^ (-2 : ℝ)) * t)) * isoHeatReal t x ≤
          1 * isoHeatReal t x :=
        mul_le_mul_of_nonneg_right he (isoHeatReal_nonneg _ _)
      _ = isoHeatReal t x := one_mul _
  have h := tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun lam : ℝ => fun t =>
      Real.exp (-((lam ^ (-2 : ℝ)) * t)) * isoHeatReal t x)
    (f := fun t => isoHeatReal t x) (fun t => isoHeatReal t x)
    (Eventually.of_forall hmeas)
    (by filter_upwards [eventually_ge_atTop (1 : ℝ)] with lam hlam
        exact hbound lam (zero_le_one.trans hlam))
    htime (ae_of_all _ hlim)
  simpa only [isoGreenReal, isoResolventReal, zero_mul, neg_zero, Real.exp_zero, one_mul] using h

/-- The Green density is integrable on every compact subset when `d > 2`. -/
lemma isoGreenReal_integrableOn_compact [Nonempty ι] (hd : 2 < Fintype.card ι)
    (i : ι) {D : Set (EuclideanSpace ℝ ι)} (hD : IsCompact D) :
    IntegrableOn (isoGreenReal (ι := ι)) D := by
  obtain ⟨R, hR, hDR⟩ := hD.isBounded.exists_pos_norm_lt
  apply (isoGreenReal_integrableOn_ball hd i R).mono_set
  intro x hx
  exact mem_ball_zero_iff.mpr (hDR x hx)

/-- **Isotropic Brownian branch of Lemma I.5.35.**  The resolvents at killing rate `λ⁻²`
converge to the unnormalised Green kernel in `L¹(D)` for every compact `D`. -/
lemma isoResolventReal_tendsto_green_localL1 [Nonempty ι] (hd : 2 < Fintype.card ι)
    (i : ι) {D : Set (EuclideanSpace ℝ ι)} (hD : IsCompact D) :
    Tendsto (fun lam : ℝ =>
      ∫ x in D, |isoGreenReal x - isoResolventReal (lam ^ (-2 : ℝ)) x|)
      atTop (𝓝 0) := by
  have hG := isoGreenReal_integrableOn_compact hd i hD
  have hdiff_nonneg (lam : ℝ) (hlam : 0 ≤ lam) (x : EuclideanSpace ℝ ι) (hx : x ≠ 0) :
      0 ≤ isoGreenReal x - isoResolventReal (lam ^ (-2 : ℝ)) x :=
    sub_nonneg.mpr (isoResolventReal_le_green
      (Real.rpow_nonneg hlam _) hx hd)
  have h := tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict D)
    (F := fun lam : ℝ => fun x =>
      isoGreenReal x - isoResolventReal (lam ^ (-2 : ℝ)) x)
    (f := fun _ : EuclideanSpace ℝ ι => (0 : ℝ)) (fun x => isoGreenReal x)
    (Eventually.of_forall fun lam =>
      ((measurable_isoResolventReal 0).sub
        (measurable_isoResolventReal (lam ^ (-2 : ℝ)))).aestronglyMeasurable.restrict)
    (by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with lam hlam
      filter_upwards [ae_mono Measure.restrict_le_self
        (ae_ne_zero (E := EuclideanSpace ℝ ι) volume)] with x hx
      rw [Real.norm_of_nonneg (hdiff_nonneg lam (zero_le_one.trans hlam) x hx)]
      exact sub_le_self _ (isoResolventReal_nonneg _ _))
    hG
    (by
      filter_upwards [ae_mono Measure.restrict_le_self
        (ae_ne_zero (E := EuclideanSpace ℝ ι) volume)] with x hx
      have ht : Tendsto (fun lam : ℝ =>
          isoGreenReal x - isoResolventReal (lam ^ (-2 : ℝ)) x) atTop
          (𝓝 (isoGreenReal x - isoGreenReal x)) :=
        tendsto_const_nhds.sub (isoResolventReal_tendsto_green hx hd)
      simpa using ht)
  have heq : (fun lam : ℝ =>
      ∫ x in D, |isoGreenReal x - isoResolventReal (lam ^ (-2 : ℝ)) x|) =ᶠ[atTop]
      (fun lam : ℝ =>
        ∫ x in D, (isoGreenReal x - isoResolventReal (lam ^ (-2 : ℝ)) x)) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with lam hlam
    apply integral_congr_ae
    filter_upwards [ae_mono Measure.restrict_le_self
      (ae_ne_zero (E := EuclideanSpace ℝ ι) volume)] with x hx
    exact abs_of_nonneg (hdiff_nonneg lam (zero_le_one.trans hlam) x hx)
  have hf := Tendsto.congr' heq.symm h
  simpa using hf

/-- The precisely normalized kernel appearing in Lemma I.5.35 in the Brownian regime. -/
noncomputable def isoBrownianScaled (lam : ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  lam ^ (2 - (Fintype.card ι : ℝ)) * isoKappaReal (lam⁻¹ • x)

/-- Brownian space-time scaling turns the normalized stopped density into the resolvent at
killing rate `λ⁻²`, with no change in constants. -/
lemma isoBrownianScaled_eq_resolvent {lam : ℝ} (hlam : 0 < lam)
    (x : EuclideanSpace ℝ ι) :
    isoBrownianScaled lam x = isoResolventReal (lam ^ (-2 : ℝ)) x := by
  have hs := isoResolventReal_scaling (a := (1 : ℝ)) hlam x
  have hpow : lam ^ (2 - (Fintype.card ι : ℝ)) *
      lam ^ ((Fintype.card ι : ℝ) - 2) = 1 := by
    rw [← Real.rpow_add hlam]
    simp
  rw [isoBrownianScaled, isoKappaReal, hs, ← mul_assoc, hpow, one_mul, one_mul]

/-- **Brownian clause of Lemma I.5.35 at unit covariance.**  For every compact `D`,
`λ^(2-d) κ(λ⁻¹x) → G(x)` in `L¹(D)`. -/
theorem lemma_I_5_35_isotropic_brownian [Nonempty ι] (hd : 2 < Fintype.card ι)
    (i : ι) {D : Set (EuclideanSpace ℝ ι)} (hD : IsCompact D) :
    Tendsto (fun lam : ℝ => ∫ x in D, |isoBrownianScaled lam x - isoGreenReal x|)
      atTop (𝓝 0) := by
  have h := isoResolventReal_tendsto_green_localL1 hd i hD
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  apply integral_congr_ae
  filter_upwards [] with x
  rw [isoBrownianScaled_eq_resolvent hlam, abs_sub_comm]

/-- At a nonzero point the real stopped-kernel representative coincides with the canonical
extended-nonnegative exponential-time heat density. -/
lemma ofReal_isoKappaReal_of_ne_zero [Nonempty ι] (hd : 2 < Fintype.card ι)
    {x : EuclideanSpace ℝ ι} (hx : x ≠ 0) :
    ENNReal.ofReal (isoKappaReal x) =
      euclideanGaussianTimeMixtureDensity (ι := ι) expOne x := by
  have hk := isoResolventReal_integrableOn_time (a := (1 : ℝ)) zero_le_one hx hd
  rw [isoKappaReal, isoResolventReal]
  rw [ofReal_integral_eq_lintegral_ofReal hk
    (ae_of_all _ fun t => mul_nonneg (Real.exp_pos _).le (isoHeatReal_nonneg _ _))]
  unfold euclideanGaussianTimeMixtureDensity expOne
  rw [lintegral_withDensity_eq_lintegral_mul _ measurable_expOne_density
    (by
      unfold euclideanGaussianPDF euclideanGaussianPDFReal piGaussianPDFReal
      fun_prop)]
  apply lintegral_congr
  intro t
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
  simp only [one_mul, isoHeatReal, euclideanGaussianPDF, Pi.mul_apply]

/-- The real representative is a genuine density of the standard stopped Brownian law away
from the Haar-null origin. -/
theorem withDensity_isoKappaReal_stdGaussian [Nonempty ι] (hd : 2 < Fintype.card ι) :
    volume.withDensity (fun x : EuclideanSpace ℝ ι => ENNReal.ofReal (isoKappaReal x)) =
      expGaussianMixture (stdGaussian (EuclideanSpace ℝ ι)) := by
  unfold expGaussianMixture
  rw [euclideanGaussianTimeMixture_eq_withDensity expOne ae_pos_expOne]
  apply withDensity_congr_ae
  filter_upwards [ae_ne_zero (E := EuclideanSpace ℝ ι) volume] with x hx
  exact ofReal_isoKappaReal_of_ne_zero hd hx

section Covariance

variable (f : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι)
variable (hf : LinearMap.det f ≠ 0)

/-- The invertible linear map transporting an arbitrary covariance square root. -/
noncomputable def covarianceRoot : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι :=
  (f.equivOfDetNeZero hf).toContinuousLinearEquiv

/-- The density factor for transport by `f`; it is exactly cancelled by the spatial Jacobian. -/
noncomputable def covarianceDensityFactor : ℝ := |(LinearMap.det f)⁻¹|

/-- Covariance roots commute with exponential-time Gaussian mixtures. -/
lemma map_covarianceRoot_expGaussianMixture (γ : Measure (EuclideanSpace ℝ ι)) [SFinite γ] :
    Measure.map (covarianceRoot f hf) (expGaussianMixture γ) =
      expGaussianMixture (Measure.map (covarianceRoot f hf) γ) := by
  let A := covarianceRoot f hf
  let H : ℝ × EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun p => Real.sqrt p.1 • p.2
  change Measure.map A (Measure.map H (expOne.prod γ)) =
    Measure.map H (expOne.prod (Measure.map A γ))
  calc
    Measure.map A (Measure.map H (expOne.prod γ)) =
        Measure.map (A ∘ H) (expOne.prod γ) :=
      Measure.map_map A.continuous.measurable measurable_expGaussianMixture_map
    _ = Measure.map (H ∘ Prod.map id A) (expOne.prod γ) := by
      congr 1
      funext p
      simp [A, H]
    _ = Measure.map H (Measure.map (Prod.map id A) (expOne.prod γ)) :=
      (Measure.map_map measurable_expGaussianMixture_map
        (measurable_id.prodMap A.continuous.measurable)).symm
    _ = Measure.map H (expOne.prod (Measure.map A γ)) := by
      rw [← Measure.map_prod_map expOne γ measurable_id A.continuous.measurable]
      simp

/-- The stopped Brownian density transported by an arbitrary invertible covariance root. -/
noncomputable def transportedKappaReal (x : EuclideanSpace ℝ ι) : ℝ :=
  covarianceDensityFactor f * isoKappaReal ((covarianceRoot f hf).symm x)

/-- The Green density transported by the same covariance root. -/
noncomputable def transportedGreenReal (x : EuclideanSpace ℝ ι) : ℝ :=
  covarianceDensityFactor f * isoGreenReal ((covarianceRoot f hf).symm x)

/-- The printed Brownian normalization after covariance transport. -/
noncomputable def transportedBrownianScaled (lam : ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  lam ^ (2 - (Fintype.card ι : ℝ)) * transportedKappaReal f hf (lam⁻¹ • x)

/-- Covariance transport commutes with the source normalization. -/
lemma transportedBrownianScaled_eq (lam : ℝ) (x : EuclideanSpace ℝ ι) :
    transportedBrownianScaled f hf lam x = covarianceDensityFactor f *
      isoBrownianScaled lam ((covarianceRoot f hf).symm x) := by
  rw [transportedBrownianScaled, transportedKappaReal, isoBrownianScaled]
  simp only [map_smul]
  ring

/-- The absolute local error transports with exactly one copy of the density factor. -/
lemma transportedBrownian_abs_error (lam : ℝ) (x : EuclideanSpace ℝ ι) :
    |transportedBrownianScaled f hf lam x - transportedGreenReal f hf x| =
      covarianceDensityFactor f *
        |isoBrownianScaled lam ((covarianceRoot f hf).symm x) -
          isoGreenReal ((covarianceRoot f hf).symm x)| := by
  rw [transportedBrownianScaled_eq, transportedGreenReal, ← mul_sub, abs_mul]
  simp only [covarianceDensityFactor, abs_abs]

/-- Haar transport converts the covariance-weighted error on `D` exactly into the isotropic
error on the compact set `A⁻¹ '' D`. -/
lemma transportedBrownian_setIntegral {lam : ℝ}
    {D : Set (EuclideanSpace ℝ ι)} (hD : IsCompact D) :
    (∫ x in D, |transportedBrownianScaled f hf lam x - transportedGreenReal f hf x|) =
      ∫ y in (covarianceRoot f hf).symm '' D,
        |isoBrownianScaled lam y - isoGreenReal y| := by
  let A := covarianceRoot f hf
  let c := covarianceDensityFactor f
  have hmap : Measure.map (fun x => A x) volume =
      ENNReal.ofReal c • (volume : Measure (EuclideanSpace ℝ ι)) := by
    exact Measure.map_linearMap_addHaar_eq_smul_addHaar volume hf
  have hmp : MeasurePreserving (fun x => A x) volume
      (ENNReal.ofReal c • (volume : Measure (EuclideanSpace ℝ ι))) :=
    ⟨A.continuous.measurable, hmap⟩
  let g : EuclideanSpace ℝ ι → ℝ := fun y =>
    |isoBrownianScaled lam (A.symm y) - isoGreenReal (A.symm y)|
  have hi := hmp.setIntegral_image_emb A.toHomeomorph.measurableEmbedding g
    (A.symm '' D)
  have hAs : A '' (A.symm '' D) = D := by
    ext y
    constructor
    · rintro ⟨x, ⟨z, hz, rfl⟩, rfl⟩
      simpa using hz
    · intro hy
      exact ⟨A.symm y, ⟨y, hy, rfl⟩, by simp⟩
  rw [hAs, Measure.restrict_smul, integral_smul_measure,
    ENNReal.toReal_ofReal (show 0 ≤ c by
      dsimp [c, covarianceDensityFactor]
      positivity)] at hi
  simp only [smul_eq_mul] at hi
  have hpoint (y : EuclideanSpace ℝ ι) :
      |transportedBrownianScaled f hf lam y - transportedGreenReal f hf y| = c * g y := by
    exact transportedBrownian_abs_error f hf lam y
  calc
    (∫ x in D, |transportedBrownianScaled f hf lam x - transportedGreenReal f hf x|) =
        ∫ x in D, c * g x := by
      apply setIntegral_congr_fun hD.measurableSet
      intro x hx
      exact hpoint x
    _ = c * ∫ x in D, g x := integral_const_mul _ _
    _ = ∫ x in A.symm '' D, g (A x) := hi
    _ = ∫ y in A.symm '' D, |isoBrownianScaled lam y - isoGreenReal y| := by
      apply setIntegral_congr_fun (hD.image A.symm.continuous).measurableSet
      intro x hx
      simp [g, A]

/-- **Lemma I.5.35 for any nondegenerate transported covariance.**  The carrier, density
normalization and compact-set `L¹` statement are unchanged. -/
theorem lemma_I_5_35_transported_brownian [Nonempty ι]
    (hd : 2 < Fintype.card ι) (i : ι) {D : Set (EuclideanSpace ℝ ι)}
    (hD : IsCompact D) :
    Tendsto (fun lam : ℝ =>
      ∫ x in D, |transportedBrownianScaled f hf lam x - transportedGreenReal f hf x|)
      atTop (𝓝 0) := by
  let A := covarianceRoot f hf
  have hs : IsCompact (A.symm '' D) := hD.image A.symm.continuous
  have h := lemma_I_5_35_isotropic_brownian hd i hs
  apply h.congr'
  filter_upwards [] with lam
  exact (transportedBrownian_setIntegral f hf hD).symm

/-- Covariance transport also preserves the actual stopped-law meaning of `κ`, not just its
formal scaling relation. -/
theorem withDensity_transportedKappaReal [Nonempty ι] (hd : 2 < Fintype.card ι) :
    volume.withDensity (fun x => ENNReal.ofReal (transportedKappaReal f hf x)) =
      expGaussianMixture (Measure.map (covarianceRoot f hf)
        (stdGaussian (EuclideanSpace ℝ ι))) := by
  let g : EuclideanSpace ℝ ι → ℝ≥0∞ := fun y => ENNReal.ofReal (isoKappaReal y)
  have hmapdens := map_withDensity_linearMap_addHaar
    (μ := (volume : Measure (EuclideanSpace ℝ ι))) f hf g
  rw [withDensity_isoKappaReal_stdGaussian hd] at hmapdens
  change Measure.map (covarianceRoot f hf) (expGaussianMixture
    (stdGaussian (EuclideanSpace ℝ ι))) = _ at hmapdens
  rw [map_covarianceRoot_expGaussianMixture] at hmapdens
  rw [hmapdens]
  apply withDensity_congr_ae
  filter_upwards [] with x
  simp only [transportedKappaReal, covarianceDensityFactor, covarianceRoot, g,
    ENNReal.ofReal_mul (abs_nonneg _), LinearEquiv.coe_toContinuousLinearEquiv_symm']

/-- The transported Green kernel is literally the positive-time integral of the transported
Brownian heat kernel. -/
lemma transportedGreenReal_eq_integral (x : EuclideanSpace ℝ ι) :
    transportedGreenReal f hf x = ∫ t in Ioi (0 : ℝ),
      covarianceDensityFactor f * isoHeatReal t ((covarianceRoot f hf).symm x) := by
  rw [transportedGreenReal, isoGreenReal, isoResolventReal]
  simp only [zero_mul, neg_zero, Real.exp_zero, one_mul, integral_const_mul]

end Covariance

section MatrixCovariance

variable [DecidableEq ι]

/-- The linear map induced by the square root of a covariance matrix. -/
noncomputable def matrixCovarianceMap (S : Matrix ι ι ℝ) :
    EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι :=
  (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (CFC.sqrt S)).toLinearMap

/-- The transported covariance root sends the standard Gaussian to the centred Gaussian with
exactly the prescribed covariance matrix. -/
lemma map_matrixCovarianceRoot_stdGaussian {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    Measure.map (covarianceRoot (matrixCovarianceMap S)
      (det_sqrt_toEuclideanCLM_ne_zero hS)) (stdGaussian (EuclideanSpace ℝ ι)) =
        multivariateGaussian 0 S := by
  rw [multivariateGaussian]
  simp only [zero_add]
  rfl

/-- **Brownian clause of Lemma I.5.35 for an arbitrary nondegenerate covariance matrix.**
The normalization exponent, transported kernel and compact-set `L¹` mode are exactly preserved. -/
theorem lemma_I_5_35_covariance_brownian [Nonempty ι] (hd : 2 < Fintype.card ι)
    (i : ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) {D : Set (EuclideanSpace ℝ ι)}
    (hD : IsCompact D) :
    Tendsto (fun lam : ℝ =>
      ∫ x in D, |transportedBrownianScaled (matrixCovarianceMap S)
        (det_sqrt_toEuclideanCLM_ne_zero hS) lam x -
        transportedGreenReal (matrixCovarianceMap S)
          (det_sqrt_toEuclideanCLM_ne_zero hS) x|)
      atTop (𝓝 0) :=
  lemma_I_5_35_transported_brownian (matrixCovarianceMap S)
    (det_sqrt_toEuclideanCLM_ne_zero hS) hd i hD

/-- The same matrix-covariance representative is an actual Haar density of the source's
exponential-time multivariate Laplace law. -/
theorem withDensity_matrixCovarianceKappaReal [Nonempty ι] (hd : 2 < Fintype.card ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    volume.withDensity (fun x => ENNReal.ofReal
      (transportedKappaReal (matrixCovarianceMap S)
        (det_sqrt_toEuclideanCLM_ne_zero hS) x)) =
      expGaussianMixture (multivariateGaussian 0 S) := by
  rw [← map_matrixCovarianceRoot_stdGaussian hS]
  exact withDensity_transportedKappaReal (matrixCovarianceMap S)
    (det_sqrt_toEuclideanCLM_ne_zero hS) hd

end MatrixCovariance

section Stable

open Module Complex Asymptotics
open scoped BigOperators FourierTransform

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- The literal stable fixed-time law generated by `Π_∞`. -/
noncomputable def piInfTransition (μ : Measure E) [μ.IsAddHaarMeasure] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (t : ℝ≥0) : ProbabilityMeasure E :=
  levyTransition (PiInf α μ) (PiInf_levy_measure μ hα hα2) (PiInf_symm μ α) t

/-- Characteristic function of the actual stable fixed-time marginal. -/
theorem charFun_piInfTransition (μ : Measure E) [μ.IsAddHaarMeasure] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (t : ℝ≥0) (u : E) :
    charFun (piInfTransition μ hα hα2 t : Measure E) u =
      Complex.exp (-(t : ℂ) * (levyPsi (PiInf α μ) u : ℂ)) :=
  charFun_levyTransition _ _ _ _ _

/-- The explicit pointwise density domination `dΠ_λ/dx ≤ dΠ_∞/dx`, lifted to measures. -/
theorem piLam_le_piInf (μ : Measure E) [μ.IsAddHaarMeasure] {α lam : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) : PiLam α lam μ ≤ PiInf α μ := by
  apply withDensity_mono
  exact ae_of_all _ (levyDensLam_le_levyDensInf hα hlam)

/-- The corresponding domination of positive Lévy exponents. -/
theorem levyExp_piLam_le_piInf (μ : Measure E) [μ.IsAddHaarMeasure] {α lam : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (u : E) :
    levyExp (PiLam α lam μ) u ≤ levyExp (PiInf α μ) u :=
  lintegral_mono' (piLam_le_piInf μ hα hlam) le_rfl

/-- High-frequency coercivity of the actual stable exponent, inherited from the smaller `Π₁`
measure.  This is not an assumed smoothness or absolute-continuity premise. -/
theorem levyPsi_PiInf_coercive_uniform (μ : Measure E) [μ.IsAddHaarMeasure] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) {u : E} (hu : 2 ≤ ‖u‖) :
    ((2 / Real.pi ^ 2) * (α / ((finrank ℝ E : ℝ) + α) / 2) *
      ((2 + (finrank ℝ E : ℝ)) / (2 - α)) * ‖u‖ ^ α) *
        (piOneAngularMoment μ).toReal ≤ levyPsi (PiInf α μ) u := by
  have hone : levyExp (PiOne α μ) u ≤ levyExp (PiInf α μ) u := by
    simpa only [PiOne] using levyExp_piLam_le_piInf μ hα zero_lt_one u
  have h := (levyExp_PiOne_coercive_uniform μ hα hα2 hu).trans hone
  have ht := ENNReal.toReal_mono (levyExp_ne_top (PiInf α μ)
    (PiInf_levy_measure μ hα hα2) u) h
  have hC : 0 ≤ (2 / Real.pi ^ 2) * (α / ((finrank ℝ E : ℝ) + α) / 2) *
      ((2 + (finrank ℝ E : ℝ)) / (2 - α)) * ‖u‖ ^ α := by
    have hd : (0 : ℝ) < (finrank ℝ E : ℝ) := by
      exact_mod_cast Module.finrank_pos (R := ℝ) (M := E)
    positivity
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC,
    ← levyPsi_eq_levyExp_toReal (PiInf α μ) (PiInf_levy_measure μ hα hα2) u] at ht
  exact ht

/-- Exact real characteristic modulus of the stable fixed-time law. -/
theorem norm_charFun_piInfTransition (μ : Measure E) [μ.IsAddHaarMeasure] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (t : ℝ≥0) (u : E) :
    ‖charFun (piInfTransition μ hα hα2 t : Measure E) u‖ =
      Real.exp (-(t : ℝ) * levyPsi (PiInf α μ) u) := by
  rw [charFun_piInfTransition, Complex.norm_exp]
  simp

/-- Every positive-time stable characteristic function is globally integrable. -/
theorem integrable_norm_charFun_piInfTransition (μ : Measure E) [μ.IsAddHaarMeasure]
    {α : ℝ} (hα : 0 < α) (hα2 : α < 2) {t : ℝ≥0} (ht : 0 < t) :
    Integrable (fun u : E => ‖charFun (piInfTransition μ hα hα2 t : Measure E) u‖) μ := by
  let C : ℝ := (2 / Real.pi ^ 2) * (α / ((finrank ℝ E : ℝ) + α) / 2) *
    ((2 + (finrank ℝ E : ℝ)) / (2 - α)) * (piOneAngularMoment μ).toReal
  let c : ℝ := (t : ℝ) * C
  have hd : (0 : ℝ) < (finrank ℝ E : ℝ) := by
    exact_mod_cast Module.finrank_pos (R := ℝ) (M := E)
  have hJ : 0 < (piOneAngularMoment μ).toReal :=
    ENNReal.toReal_pos (piOneAngularMoment_pos μ).ne' (piOneAngularMoment_ne_top μ)
  have hC : 0 < C := by dsimp [C]; positivity
  have hc : 0 < c := mul_pos (by exact_mod_cast ht) hC
  have hloc : LocallyIntegrable
      (fun u : E => ‖charFun (piInfTransition μ hα hα2 t : Measure E) u‖) μ :=
    continuous_charFun.norm.locallyIntegrable
  apply hloc.integrable_of_isBigO_cocompact
    (g := fun u : E => Real.exp (-c * ‖u‖ ^ α)) _
    ((integrable_exp_neg_mul_norm_rpow μ hc hα).integrableAtFilter (cocompact E))
  apply IsBigO.of_bound 1
  filter_upwards [tendsto_norm_cocompact_atTop (E := E) (eventually_ge_atTop 2)] with u hu
  rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (Real.exp_pos _).le, one_mul]
  rw [norm_charFun_piInfTransition]
  apply Real.exp_le_exp.mpr
  have hψ := levyPsi_PiInf_coercive_uniform μ hα hα2 hu
  have ht0 : (0 : ℝ) ≤ (t : ℝ) := t.coe_nonneg
  dsimp [c, C]
  nlinarith [mul_le_mul_of_nonneg_left hψ ht0]

/-- Complex form of fixed-time stable Fourier integrability. -/
theorem integrable_charFun_piInfTransition (μ : Measure E) [μ.IsAddHaarMeasure]
    {α : ℝ} (hα : 0 < α) (hα2 : α < 2) {t : ℝ≥0} (ht : 0 < t) :
    Integrable (fun u : E => charFun (piInfTransition μ hα hα2 t : Measure E) u) μ := by
  exact (integrable_norm_iff continuous_charFun.aestronglyMeasurable).mp
    (integrable_norm_charFun_piInfTransition μ hα hα2 ht)

/-- The continuous real Fourier representative of a positive-time stable density. -/
noncomputable def piInfDensity (μ : Measure E) [μ.IsAddHaarMeasure] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (t : ℝ≥0) (x : E) : ℝ :=
  (fourierCandidateDensity (piInfTransition μ hα hα2 t : Measure E) x).re

/-- Positive-time Fourier reconstruction of the actual stable law by its explicit continuous
representative. -/
theorem withDensity_piInfDensity_of_pos (μ : Measure E) [μ.IsAddHaarMeasure]
    {α : ℝ} (hα : 0 < α) (hα2 : α < 2) {t : ℝ≥0} (ht : 0 < t) :
    volume.withDensity (fun x => ENNReal.ofReal (piInfDensity μ hα hα2 t x)) =
      (piInfTransition μ hα hα2 t : Measure E) := by
  apply withDensity_fourierCandidateDensity_re
  exact integrable_volume_of_integrable_addHaar μ
    (integrable_charFun_piInfTransition μ hα hα2 ht)

/-- Nonnegativity and continuity of the explicit positive-time stable density. -/
theorem piInfDensity_nonneg_and_continuous (μ : Measure E) [μ.IsAddHaarMeasure]
    {α : ℝ} (hα : 0 < α) (hα2 : α < 2) {t : ℝ≥0} (ht : 0 < t) :
    (∀ x, 0 ≤ piInfDensity μ hα hα2 t x) ∧ Continuous (piInfDensity μ hα hα2 t) := by
  have hInt : Integrable (charFun (piInfTransition μ hα hα2 t : Measure E)) volume :=
    integrable_volume_of_integrable_addHaar μ (integrable_charFun_piInfTransition μ hα hα2 ht)
  have h := fourierCandidateDensity_im_eq_zero_and_re_nonneg
    (piInfTransition μ hα hα2 t : Measure E) hInt
  exact ⟨fun x => (h x).2,
    Complex.continuous_re.comp (continuous_fourierCandidateDensity _ hInt)⟩

/-- Exact homogeneity of the actual `α`-stable Lévy exponent. -/
theorem levyPsi_PiInf_smul (μ : Measure E) [μ.IsAddHaarMeasure] {α lam : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (u : E) :
    levyPsi (PiInf α μ) (lam • u) = lam ^ α * levyPsi (PiInf α μ) u := by
  have h := congrArg (fun ν : Measure E => levyPsi ν u) (map_const_smul_PiInf μ hα hlam)
  rw [levyPsi_map_smul, levyPsi_smul_measure,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hlam.le _)] at h
  exact h

/-- Measure-level `α`-stable spatial self-similarity for the constructed fixed-time laws. -/
theorem piInfTransition_map_smul (μ : Measure E) [μ.IsAddHaarMeasure] {α lam : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (hlam : 0 < lam) (t : ℝ≥0) :
    Measure.map (fun x : E => lam • x)
        (piInfTransition μ hα hα2 (levyRescaleTime α lam (t : ℝ)) : Measure E) =
      (piInfTransition μ hα hα2 t : Measure E) := by
  apply Measure.ext_of_charFun
  funext u
  rw [charFun_map_smul, charFun_piInfTransition, charFun_piInfTransition,
    levyPsi_PiInf_smul μ hα hlam]
  have htime : 0 ≤ lam ^ (-α) * (t : ℝ) :=
    mul_nonneg (Real.rpow_nonneg hlam.le _) t.coe_nonneg
  have hcoe : ((levyRescaleTime α lam (t : ℝ) : ℝ≥0) : ℝ) = lam ^ (-α) * (t : ℝ) :=
    Real.coe_toNNReal _ htime
  congr 1
  have hcoeC : ((levyRescaleTime α lam (t : ℝ) : ℝ≥0) : ℂ) =
      (((lam ^ (-α) * (t : ℝ) : ℝ)) : ℂ) := by rw [← hcoe]
  rw [hcoeC]
  push_cast
  have hpow : lam ^ (-α) * lam ^ α = 1 := by
    rw [← Real.rpow_add hlam]
    simp
  have hpowC : ((lam ^ (-α) : ℝ) : ℂ) * ((lam ^ α : ℝ) : ℂ) = 1 := by
    exact_mod_cast hpow
  linear_combination -(t : ℂ) * (levyPsi (PiInf α μ) u : ℂ) * hpowC

/-- The finite extra-jump measure `Π_∞ - Π_λ`, represented by its literal density gap. -/
noncomputable def piGap (α lam : ℝ) (μ : Measure E) : Measure E :=
  μ.withDensity (fun x => levyDensInf (E := E) α x - levyDensLam α lam x)

/-- Measurability of the exact density-gap representative. -/
theorem measurable_piGapDensity (α lam : ℝ) :
    Measurable (fun x : E => levyDensInf (E := E) α x - levyDensLam α lam x) :=
  (measurable_levyDensInf α).sub (measurable_levyDensLam α lam)

/-- The gap and cutoff measures sum to the stable measure, with no measure-level truncation. -/
theorem piGap_add_piLam (μ : Measure E) [μ.IsAddHaarMeasure] {α lam : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) : piGap α lam μ + PiLam α lam μ = PiInf α μ := by
  unfold piGap PiLam PiInf
  rw [← withDensity_add_left (measurable_piGapDensity α lam)]
  apply congrArg (fun ρ : E → ℝ≥0∞ => μ.withDensity ρ)
  funext x
  exact tsub_add_cancel_of_le (levyDensLam_le_levyDensInf hα hlam x)

/-- Exact total mass of the extra-jump measure, including the Haar normalization. -/
theorem piGap_univ (μ : Measure E) [μ.IsAddHaarMeasure] {α lam : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) :
    piGap α lam μ Set.univ = ENNReal.ofReal (lam ^ (-α)) * μ (Metric.ball 0 1) := by
  rw [piGap, withDensity_apply _ MeasurableSet.univ]
  simpa only [Measure.restrict_univ] using lintegral_levyDens_gap μ hα hlam

/-- Every density-gap measure is finite. -/
theorem piGap_isFiniteMeasure (μ : Measure E) [μ.IsAddHaarMeasure] {α lam : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) : IsFiniteMeasure (piGap α lam μ) := by
  apply isFiniteMeasure_withDensity
  rw [lintegral_levyDens_gap μ hα hlam]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne

/-- Real-valued extra-jump rate, with exactly the source's `λ⁻α` and unit-ball Haar mass. -/
theorem piGap_real_univ (μ : Measure E) [μ.IsAddHaarMeasure] {α lam : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) :
    (piGap α lam μ).real Set.univ = lam ^ (-α) * (μ (Metric.ball 0 1)).toReal := by
  rw [Measure.real_def, piGap_univ μ hα hlam, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hlam.le _)]

/-- Symmetry of a Haar-density measure whenever its density is even. -/
theorem map_neg_withDensity_of_even (μ : Measure E) [μ.IsAddHaarMeasure]
    (ρ : E → ℝ≥0∞) (hρ : ∀ x, ρ (-x) = ρ x) (hρm : Measurable ρ) :
    Measure.map (fun x : E => -x) (μ.withDensity ρ) = μ.withDensity ρ := by
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply measurable_neg hs, withDensity_apply _ (measurable_neg hs),
    withDensity_apply _ hs]
  have hstep : ∫⁻ x in (fun x : E => -x) ⁻¹' s, ρ x ∂μ =
      ∫⁻ x, (s.indicator ρ) (-x) ∂μ := by
    rw [← lintegral_indicator (measurable_neg hs)]
    apply lintegral_congr
    intro x
    by_cases hx : x ∈ (fun x : E => -x) ⁻¹' s
    · have hx' : -x ∈ s := hx
      rw [indicator_of_mem hx, Set.indicator_of_mem hx', hρ]
    · have hx' : -x ∉ s := hx
      rw [indicator_of_notMem hx, Set.indicator_of_notMem hx']
  rw [hstep, ← lintegral_map (f := s.indicator ρ) (g := fun x : E => -x)
    (hρm.indicator hs) measurable_neg, map_neg_eq_self_haar μ, lintegral_indicator hs]

/-- Symmetry of the exact extra-jump measure. -/
theorem piGap_symm (μ : Measure E) [μ.IsAddHaarMeasure] (α lam : ℝ) :
    Measure.map (fun x : E => -x) (piGap α lam μ) = piGap α lam μ := by
  apply map_neg_withDensity_of_even
  · intro x
    simp only [levyDensInf, levyDensLam, norm_neg]
  · exact measurable_piGapDensity α lam

/-- The cutoff measure inherits the stable Lévy-integrability bound by domination. -/
theorem piLam_levy_measure (μ : Measure E) [μ.IsAddHaarMeasure] {α lam : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (hlam : 0 < lam) :
    ∫⁻ x, ENNReal.ofReal (min (‖x‖ ^ 2) 1) ∂(PiLam α lam μ) ≠ ⊤ := by
  exact ne_top_of_le_ne_top (PiInf_levy_measure μ hα hα2)
    (lintegral_mono' (piLam_le_piInf μ hα hlam) le_rfl)

/-- Lévy integrability of the finite gap, proved from its total mass rather than assumed. -/
theorem piGap_levy_measure (μ : Measure E) [μ.IsAddHaarMeasure] {α lam : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) :
    ∫⁻ x, ENNReal.ofReal (min (‖x‖ ^ 2) 1) ∂(piGap α lam μ) ≠ ⊤ := by
  let _ : IsFiniteMeasure (piGap α lam μ) := piGap_isFiniteMeasure μ hα hlam
  refine ne_top_of_le_ne_top (measure_lt_top (piGap α lam μ) Set.univ).ne ?_
  calc
    (∫⁻ x, ENNReal.ofReal (min (‖x‖ ^ 2) 1) ∂(piGap α lam μ)) ≤
        ∫⁻ _x, (1 : ℝ≥0∞) ∂(piGap α lam μ) := by
      apply lintegral_mono
      intro x
      simpa only [ENNReal.ofReal_one] using
        (ENNReal.ofReal_le_ofReal (min_le_right (‖x‖ ^ 2) (1 : ℝ)))
    _ = piGap α lam μ Set.univ := lintegral_one

/-- **Actual stable-cutoff convolution coupling.**  The finite extra jumps are independent of
the cutoff process, with the precise source laws at every fixed time. -/
theorem piInf_eq_compoundPoisson_addConv_piLam (μ : Measure E) [μ.IsAddHaarMeasure]
    {α lam : ℝ} (hα : 0 < α) (hα2 : α < 2) (hlam : 0 < lam) (t : ℝ≥0) :
    (piInfTransition μ hα hα2 t : Measure E) =
      addConv (compoundPoisson t (piGap α lam μ))
        (piLamTransition μ hα hα2 lam t : Measure E) := by
  let _ : IsFiniteMeasure (piGap α lam μ) := piGap_isFiniteMeasure μ hα hlam
  let hI := PiInf_levy_measure μ hα hα2
  let hL := piLam_levy_measure μ hα hα2 hlam
  let hG := piGap_levy_measure μ hα hlam
  let canonical : ProbabilityMeasure E :=
    levyTransition (PiLam α lam μ) hL (PiLam_symm μ α lam) t
  have hcanonical : canonical = piLamTransition μ hα hα2 lam t := by
    apply eq_piLamTransition_of_charFun μ hα hα2 hlam t canonical
    intro u
    exact charFun_levyTransition _ _ _ _ _
  rw [← hcanonical]
  exact levyTransition_eq_addConv_compoundPoisson_of_split
    (PiInf α μ) (piGap α lam μ) (PiLam α lam μ) hI hG hL
    (PiInf_symm μ α) (piGap_symm μ α lam) (PiLam_symm μ α lam)
    (piGap_add_piLam μ hα hlam) t

/-- No-jump part of the coupling is a genuine lower bound for the stable law. -/
theorem noJump_smaller_piInf (μ : Measure E) [μ.IsAddHaarMeasure]
    {α lam : ℝ} (hα : 0 < α) (hα2 : α < 2) (hlam : 0 < lam) (t : ℝ≥0) :
    ENNReal.ofReal (Real.exp (-(t : ℝ) * (piGap α lam μ).real Set.univ)) •
        (piLamTransition μ hα hα2 lam t : Measure E) ≤
      (piInfTransition μ hα hα2 t : Measure E) := by
  let _ : IsFiniteMeasure (piGap α lam μ) := piGap_isFiniteMeasure μ hα hlam
  have hsplit := piInf_eq_compoundPoisson_addConv_piLam μ hα hα2 hlam t
  have hcp := compoundPoisson_eq_zeroAtom_add_restrict_compl_zero μ t (piGap α lam μ)
    (withDensity_absolutelyContinuous μ _)
  rw [hsplit, addConv_eq_conv', hcp, Measure.add_conv, Measure.conv_smul_left,
    Measure.dirac_zero_conv]
  exact Measure.le_add_right le_rfl

/-- Pointwise almost-everywhere form of the no-jump coupling inequality for the literal density
representatives.  This is a theorem derived from the measure coupling, not an added domination
hypothesis. -/
theorem noJump_density_le_piInfDensity {α lam : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (hlam : 0 < lam) {t : ℝ≥0} (ht : 0 < t) :
    ∀ᵐ (x : E) ∂(volume : Measure E),
      ENNReal.ofReal (Real.exp (-(t : ℝ) * (piGap α lam (volume : Measure E)).real Set.univ) *
        piLamDensity (volume : Measure E) hα hα2 lam (t : ℝ) x) ≤
      ENNReal.ofReal (piInfDensity (volume : Measure E) hα hα2 t x) := by
  have htR : 0 < (t : ℝ) := by exact_mod_cast ht
  let q : ℝ := Real.exp (-(t : ℝ) * (piGap α lam (volume : Measure E)).real Set.univ)
  have hl : volume.withDensity (fun x => ENNReal.ofReal (q *
      piLamDensity (volume : Measure E) hα hα2 lam (t : ℝ) x)) =
      ENNReal.ofReal q • (piLamTransition (volume : Measure E) hα hα2 lam t : Measure E) := by
    have hmeas : Measurable (fun x => ENNReal.ofReal
        (piLamDensity (volume : Measure E) hα hα2 lam (t : ℝ) x)) :=
      (measurable_piLamDensity (volume : Measure E) hα hα2 lam (t : ℝ)).ennreal_ofReal
    have hf : (fun x => ENNReal.ofReal (q *
        piLamDensity (volume : Measure E) hα hα2 lam (t : ℝ) x)) =
        ENNReal.ofReal q • fun x => ENNReal.ofReal
          (piLamDensity (volume : Measure E) hα hα2 lam (t : ℝ) x) := by
      funext x
      rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
      rfl
    rw [hf, withDensity_smul _ hmeas]
    have ht'' : 0 < (t : ℝ) := htR
    have htId : (t : ℝ).toNNReal = t := Real.toNNReal_coe
    have hw := withDensity_piLamDensity_of_pos_fourier
      (μ := (volume : Measure E)) hα hα2 hlam ht''
    rw [htId] at hw
    exact congrArg (fun m : Measure E => ENNReal.ofReal q • m) hw
  have hm := noJump_smaller_piInf (volume : Measure E) hα hα2 hlam t
  rw [← hl, ← withDensity_piInfDensity_of_pos (volume : Measure E) hα hα2 ht] at hm
  apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite
    (measurable_const.mul
      (measurable_piLamDensity (volume : Measure E) hα hα2 lam
        (t : ℝ))).ennreal_ofReal
  intro s hs hfin
  exact (withDensity_apply _ hs).symm.trans_le
    ((Measure.le_iff'.mp hm s).trans_eq (withDensity_apply _ hs))

end Stable

section FixedTimeL1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
open Module Complex
open scoped BigOperators FourierTransform

/-- Two probability densities dominated after multiplication by `q` have global `L¹`
distance at most `2 * (1 - q)`.  This is the exact analytic content of retaining the
no-jump atom in a compound-Poisson coupling. -/
theorem integral_abs_sub_le_two_mul_one_sub_of_ofReal_mul_le
    {X : Type*} [MeasurableSpace X] {ν : Measure X} {f g : X → ℝ} {q : ℝ}
    (hq1 : q ≤ 1) (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (hf : Integrable f ν) (hg : Integrable g ν)
    (hfmass : ∫ x, f x ∂ν = 1) (hgmass : ∫ x, g x ∂ν = 1)
    (hdom : ∀ᵐ x ∂ν, ENNReal.ofReal (q * g x) ≤ ENNReal.ofReal (f x)) :
    (∫ x, |f x - g x| ∂ν) ≤ 2 * (1 - q) := by
  have hpoint : ∀ᵐ x ∂ν, |f x - g x| ≤ (f x - q * g x) + (1 - q) * g x := by
    filter_upwards [hdom] with x hx
    have hqx : q * g x ≤ f x := (ENNReal.ofReal_le_ofReal_iff (hf0 x)).mp hx
    calc
      |f x - g x| ≤ |f x - q * g x| + |q * g x - g x| := abs_sub_le _ _ _
      _ = (f x - q * g x) + (1 - q) * g x := by
        rw [abs_of_nonneg (sub_nonneg.mpr hqx)]
        have hnonpos : q * g x - g x ≤ 0 := by
          nlinarith [hg0 x]
        rw [abs_of_nonpos hnonpos]
        ring
  have hright : Integrable (fun x => (f x - q * g x) + (1 - q) * g x) ν :=
    (hf.sub (hg.const_mul q)).add (hg.const_mul (1 - q))
  calc
    (∫ x, |f x - g x| ∂ν) ≤ ∫ x, ((f x - q * g x) + (1 - q) * g x) ∂ν :=
      integral_mono_ae (hf.sub hg).abs hright hpoint
    _ = 2 * (1 - q) := by
      rw [integral_add (f := fun x => f x - q * g x) (g := fun x => (1 - q) * g x)
        (hf.sub (hg.const_mul q)) (hg.const_mul (1 - q)),
        integral_sub (f := f) (g := fun x => q * g x) hf (hg.const_mul q),
        integral_const_mul, integral_const_mul, hfmass, hgmass]
      ring

/-- Global integrability of the continuous positive-time stable Fourier density. -/
theorem integrable_piInfDensity (μ : Measure E) [μ.IsAddHaarMeasure] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) {t : ℝ≥0} (ht : 0 < t) :
    Integrable (piInfDensity μ hα hα2 t) volume := by
  exact integrable_fourierCandidateDensity_re _
    (integrable_volume_of_integrable_addHaar μ
      (integrable_charFun_piInfTransition μ hα hα2 ht))

/-- The stable Fourier representative has total mass exactly one. -/
theorem integral_piInfDensity (μ : Measure E) [μ.IsAddHaarMeasure] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) {t : ℝ≥0} (ht : 0 < t) :
    ∫ x, piInfDensity μ hα hα2 t x ∂volume = 1 := by
  apply ENNReal.ofReal_eq_one.mp
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_piInfDensity μ hα hα2 ht)
    (ae_of_all _ fun x => (piInfDensity_nonneg_and_continuous μ hα hα2 ht).1 x)]
  have h := congrArg (fun m : Measure E => m Set.univ)
    (withDensity_piInfDensity_of_pos μ hα hα2 ht)
  simpa only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    measure_univ] using h

/-- **Fixed-time global `L¹` error from the actual no-jump coupling.**  No uniform
compact-time premise is needed: the right-hand side is an explicit integrable function
of time and tends to zero as `lam → ∞`. -/
theorem integral_abs_piInfDensity_sub_piLamDensity_le {α lam : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (hlam : 0 < lam) {t : ℝ≥0} (ht : 0 < t) :
    (∫ x, |piInfDensity (volume : Measure E) hα hα2 t x -
      piLamDensity (volume : Measure E) hα hα2 lam (t : ℝ) x|) ≤
    2 * (1 - Real.exp (-(t : ℝ) *
      (piGap α lam (volume : Measure E)).real Set.univ)) := by
  let q : ℝ := Real.exp (-(t : ℝ) * (piGap α lam (volume : Measure E)).real Set.univ)
  have hq1 : q ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr t.coe_nonneg)
      ENNReal.toReal_nonneg
  have hL0 : ∀ x, 0 ≤ piLamDensity (volume : Measure E) hα hα2 lam (t : ℝ) x :=
    piLamDensity_nonneg _ hα hα2 hlam _
  have htR : 0 < (t : ℝ) := by exact_mod_cast ht
  exact integral_abs_sub_le_two_mul_one_sub_of_ofReal_mul_le hq1
    (fun x => (piInfDensity_nonneg_and_continuous (volume : Measure E) hα hα2 ht).1 x)
    hL0 (integrable_piInfDensity (volume : Measure E) hα hα2 ht)
    (integrable_piLamDensity_of_pos_fourier (volume : Measure E) hα hα2 hlam htR)
    (integral_piInfDensity (volume : Measure E) hα hα2 ht)
    (integral_piLamDensity_of_pos_fourier (volume : Measure E) hα hα2 hlam htR)
    (noJump_density_le_piInfDensity hα hα2 hlam ht)

end FixedTimeL1

section StableTimeBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
open Module Complex
open scoped BigOperators FourierTransform

/-- Stable homogeneity expressed entirely at the level of the actual fixed-time
characteristic functions. -/
theorem charFun_piInfTransition_eq_time_one_smul
    (μ : Measure E) [μ.IsAddHaarMeasure] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) {t : ℝ≥0} (ht : 0 < t) (u : E) :
    charFun (piInfTransition μ hα hα2 t : Measure E) u =
      charFun (piInfTransition μ hα hα2 1 : Measure E)
        (((t : ℝ) ^ (1 / α)) • u) := by
  have htR : 0 < (t : ℝ) := by exact_mod_cast ht
  let c : ℝ := (t : ℝ) ^ (1 / α)
  have hc : 0 < c := Real.rpow_pos_of_pos htR _
  have hcα : c ^ α = (t : ℝ) := by
    dsimp [c]
    rw [← Real.rpow_mul htR.le]
    convert Real.rpow_one (t : ℝ) using 1
    field_simp
  rw [charFun_piInfTransition, charFun_piInfTransition,
    levyPsi_PiInf_smul μ hα hc]
  have hcαC : ((c ^ α : ℝ) : ℂ) = (t : ℂ) := by exact_mod_cast hcα
  rw [hcα]
  congr 1
  push_cast
  ring

/-- The rescaled Fourier integrands at arbitrary positive time are dilates of the
unit-time integrand. -/
theorem fourierRescaledCharFun_piInf_eq_time_one_smul
    (μ : Measure E) [μ.IsAddHaarMeasure] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) {t : ℝ≥0} (ht : 0 < t) (u : E) :
    fourierRescaledCharFun (piInfTransition μ hα hα2 t : Measure E) u =
      fourierRescaledCharFun (piInfTransition μ hα hα2 1 : Measure E)
        (((t : ℝ) ^ (1 / α)) • u) := by
  unfold fourierRescaledCharFun
  rw [charFun_piInfTransition_eq_time_one_smul μ hα hα2 ht ((2 * Real.pi) • u)]
  simp only [smul_smul, mul_comm]

/-- The exact time dependence of the Fourier-side mass of the stable density. -/
theorem integral_norm_fourierRescaledCharFun_piInf
    (μ : Measure E) [μ.IsAddHaarMeasure] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) {t : ℝ≥0} (ht : 0 < t) :
    (∫ u, ‖fourierRescaledCharFun (piInfTransition μ hα hα2 t : Measure E) u‖ ∂volume) =
      (t : ℝ) ^ (-(finrank ℝ E : ℝ) / α) *
        ∫ u, ‖fourierRescaledCharFun (piInfTransition μ hα hα2 1 : Measure E) u‖ ∂volume := by
  have htR : 0 < (t : ℝ) := by exact_mod_cast ht
  let c : ℝ := (t : ℝ) ^ (1 / α)
  have hc : 0 < c := Real.rpow_pos_of_pos htR _
  have hfun : (fun u => ‖fourierRescaledCharFun
      (piInfTransition μ hα hα2 t : Measure E) u‖) = fun u =>
      ‖fourierRescaledCharFun (piInfTransition μ hα hα2 1 : Measure E) (c • u)‖ := by
    funext u
    rw [fourierRescaledCharFun_piInf_eq_time_one_smul μ hα hα2 ht]
  rw [hfun, Measure.integral_comp_smul_of_nonneg volume
    (fun u : E => ‖fourierRescaledCharFun
      (piInfTransition μ hα hα2 1 : Measure E) u‖) c (hR := hc.le)]
  simp only [smul_eq_mul]
  have hcPow : (c ^ Module.finrank ℝ E : ℝ) = (t : ℝ) ^ ((finrank ℝ E : ℝ) / α) := by
    rw [← Real.rpow_natCast c, ← Real.rpow_mul htR.le]
    congr 1
    ring
  rw [hcPow, ← Real.rpow_neg_one ((t : ℝ) ^ ((finrank ℝ E : ℝ) / α)),
    ← Real.rpow_mul htR.le]
  have he : ((finrank ℝ E : ℝ) / α) * (-1) = -(finrank ℝ E : ℝ) / α := by ring
  rw [he]

/-- A uniform spatial bound for the actual stable Fourier density, with the exact
transient exponent `d / alpha`. -/
theorem abs_piInfDensity_le_time_rpow
    (μ : Measure E) [μ.IsAddHaarMeasure] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) {t : ℝ≥0} (ht : 0 < t) (x : E) :
    |piInfDensity μ hα hα2 t x| ≤
      (t : ℝ) ^ (-(finrank ℝ E : ℝ) / α) *
        ∫ u, ‖fourierRescaledCharFun (piInfTransition μ hα hα2 1 : Measure E) u‖ ∂volume := by
  have hnorm := VectorFourier.norm_fourierIntegral_le_integral_norm
    Real.fourierChar (volume : Measure E) (innerₗ E)
    (fourierRescaledCharFun (piInfTransition μ hα hα2 t : Measure E)) x
  change ‖fourierCandidateDensity (piInfTransition μ hα hα2 t : Measure E) x‖ ≤
    ∫ u, ‖fourierRescaledCharFun (piInfTransition μ hα hα2 t : Measure E) u‖ ∂volume at hnorm
  calc
    |piInfDensity μ hα hα2 t x| ≤
        ‖fourierCandidateDensity (piInfTransition μ hα hα2 t : Measure E) x‖ :=
      Complex.abs_re_le_norm _
    _ ≤ ∫ u, ‖fourierRescaledCharFun (piInfTransition μ hα hα2 t : Measure E) u‖ ∂volume := hnorm
    _ = (t : ℝ) ^ (-(finrank ℝ E : ℝ) / α) *
        ∫ u, ‖fourierRescaledCharFun (piInfTransition μ hα hα2 1 : Measure E) u‖ ∂volume :=
      integral_norm_fourierRescaledCharFun_piInf μ hα hα2 ht

end StableTimeBounds

section JointStable

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
open Module Complex
open scoped BigOperators FourierTransform

/-- The stable transition marginals as a Markov kernel on real time, with nonpositive
times clipped to time zero. -/
noncomputable def piInfKernel (μ : Measure E) [μ.IsAddHaarMeasure] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) : Kernel ℝ E :=
  ⟨fun t => (piInfTransition μ hα hα2 t.toNNReal : Measure E),
    measurable_levyTransition_toNNReal (PiInf α μ)
      (PiInf_levy_measure μ hα hα2) (PiInf_symm μ α)⟩

instance piInfKernel_isMarkovKernel (μ : Measure E) [μ.IsAddHaarMeasure] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) : IsMarkovKernel (piInfKernel μ hα hα2) :=
  ⟨fun _t => (piInfTransition μ hα hα2 _).2⟩

@[simp] theorem piInfKernel_apply (μ : Measure E) [μ.IsAddHaarMeasure] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (t : ℝ) :
    piInfKernel μ hα hα2 t = (piInfTransition μ hα hα2 t.toNNReal : Measure E) := rfl

/-- A jointly measurable time-space density for the actual stable transition law. -/
noncomputable def piInfJointDensity (μ : Measure E) [μ.IsAddHaarMeasure] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) : ℝ → E → ℝ≥0∞ :=
  finiteReferenceJointDensity (piInfKernel μ hα hα2) volume

/-- Joint measurability is supplied by the kernel RN construction, not assumed sectionwise. -/
theorem measurable_piInfJointDensity (μ : Measure E) [μ.IsAddHaarMeasure] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) :
    Measurable (Function.uncurry (piInfJointDensity μ hα hα2)) := by
  exact measurable_finiteReferenceJointDensity (piInfKernel μ hα hα2) volume

/-- Positive-time density identification for the joint stable representative. -/
theorem withDensity_piInfJointDensity_of_pos (μ : Measure E) [μ.IsAddHaarMeasure] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) {t : ℝ} (ht : 0 < t) :
    volume.withDensity (piInfJointDensity μ hα hα2 t) =
      (piInfTransition μ hα hα2 t.toNNReal : Measure E) := by
  rw [← piInfKernel_apply μ hα hα2 t]
  apply withDensity_finiteReferenceJointDensity
  rw [piInfKernel_apply]
  have htNN : 0 < t.toNNReal := Real.toNNReal_pos.mpr ht
  rw [← withDensity_piInfDensity_of_pos μ hα hα2 htNN]
  exact withDensity_absolutelyContinuous _ _

/-- At each positive time, the jointly measurable and continuous Fourier representatives
agree almost everywhere. -/
theorem piInfJointDensity_eq_ofReal_piInfDensity
    (μ : Measure E) [μ.IsAddHaarMeasure] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) {t : ℝ} (ht : 0 < t) :
    piInfJointDensity μ hα hα2 t =ᵐ[volume] fun x =>
      ENNReal.ofReal (piInfDensity μ hα hα2 t.toNNReal x) := by
  have htNN : 0 < t.toNNReal := Real.toNNReal_pos.mpr ht
  have hm : Measurable (fun x => ENNReal.ofReal (piInfDensity μ hα hα2 t.toNNReal x)) :=
    (piInfDensity_nonneg_and_continuous μ hα hα2 htNN).2.measurable.ennreal_ofReal
  apply (withDensity_eq_iff_of_sigmaFinite
    ((measurable_piInfJointDensity μ hα hα2).comp
      (measurable_const.prodMk measurable_id)).aemeasurable hm.aemeasurable).mp
  change volume.withDensity (piInfJointDensity μ hα hα2 t) =
    volume.withDensity (fun x => ENNReal.ofReal (piInfDensity μ hα hα2 t.toNNReal x))
  rw [withDensity_piInfJointDensity_of_pos μ hα hα2 ht,
    withDensity_piInfDensity_of_pos μ hα hα2 htNN]

/-- The corresponding positive-time comparison for the unit-cutoff joint representative. -/
theorem piOneJointDensity_eq_ofReal_piOneDensity
    (μ : Measure E) [μ.IsAddHaarMeasure] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) {t : ℝ} (ht : 0 < t) :
    piOneJointDensity μ hα hα2 t =ᵐ[μ] fun x =>
      ENNReal.ofReal (piOneDensity μ hα hα2 t x) := by
  apply (withDensity_eq_iff_of_sigmaFinite
    ((measurable_piOneJointDensity μ hα hα2).comp
      (measurable_const.prodMk measurable_id)).aemeasurable
    ((Measure.measurable_rnDeriv _ _).ennreal_toReal.ennreal_ofReal).aemeasurable).mp
  change μ.withDensity (piOneJointDensity μ hα hα2 t) =
    μ.withDensity (fun x => ENNReal.ofReal (piOneDensity μ hα hα2 t x))
  rw [withDensity_piOneJointDensity_of_pos μ hα hα2 ht]
  have htNN : 0 < t.toNNReal := Real.toNNReal_pos.mpr ht
  symm
  rw [← Measure.withDensity_rnDeriv_eq
    (piOneTransition μ hα hα2 t.toNNReal : Measure E) μ
    (piOneTransition_absolutelyContinuous_of_pos μ hα hα2 htNN)]
  apply withDensity_congr_ae
  filter_upwards [Measure.rnDeriv_ne_top
    (piOneTransition μ hα hα2 t.toNNReal : Measure E) μ] with x hx
  rw [piOneDensity, ENNReal.ofReal_toReal hx]

end JointStable

section StableGreen

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
open Module Complex
open scoped BigOperators FourierTransform

/-- The actual stable Green density obtained by integrating the jointly measurable
transition representative over positive time. -/
noncomputable def stableGreenJointDensity (μ : Measure E) [μ.IsAddHaarMeasure] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) : E → ℝ≥0∞ :=
  mixtureDensity (volume.restrict (Ioi (0 : ℝ))) (piInfJointDensity μ hα hα2)

/-- Spatial measurability of the stable potential follows by Tonelli. -/
theorem measurable_stableGreenJointDensity (μ : Measure E) [μ.IsAddHaarMeasure] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) : Measurable (stableGreenJointDensity μ hα hα2) := by
  exact measurable_mixtureDensity _ _ (measurable_piInfJointDensity μ hα hα2)

/-- **Compact-set integrability of the actual stable Green potential.**  The time interval
is split at one.  Short times use unit transition mass; long times use the exact stable
Fourier time-decay bound and the hypothesis `d > alpha`. -/
theorem stableGreenJointDensity_lintegral_compact_ne_top
    (μ : Measure E) [μ.IsAddHaarMeasure] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (hd : α < (finrank ℝ E : ℝ))
    {D : Set E} (hD : IsCompact D) :
    (∫⁻ x in D, stableGreenJointDensity μ hα hα2 x ∂volume) ≠ ⊤ := by
  let C : ℝ := ∫ u, ‖fourierRescaledCharFun
    (piInfTransition μ hα hα2 1 : Measure E) u‖ ∂volume
  let F : ℝ → ℝ≥0∞ := fun t => ∫⁻ x in D, piInfJointDensity μ hα hα2 t x
  let B : ℝ≥0∞ := ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (t ^ (-(finrank ℝ E : ℝ) / α) * C)
  let A : ℝ≥0∞ := B * volume D
  have hC : 0 ≤ C := by dsimp [C]; exact integral_nonneg fun u => norm_nonneg _
  have hswap : (∫⁻ x in D, stableGreenJointDensity μ hα hα2 x ∂volume) =
      ∫⁻ t in Ioi (0 : ℝ), F t := by
    have hm : Measurable (Function.uncurry fun x : E =>
        fun t : ℝ => piInfJointDensity μ hα hα2 t x) :=
      (measurable_piInfJointDensity μ hα hα2).comp measurable_swap
    change (∫⁻ x in D, ∫⁻ t in Ioi (0 : ℝ), piInfJointDensity μ hα hα2 t x) =
      ∫⁻ t in Ioi (0 : ℝ), F t
    simpa only [F] using (lintegral_lintegral_swap
      (μ := volume.restrict D) (ν := volume.restrict (Ioi (0 : ℝ)))
      (f := fun x t => piInfJointDensity μ hα hα2 t x) hm.aemeasurable)
  have hmass (t : ℝ) (ht : 0 < t) : F t ≤ 1 := by
    calc
      F t ≤ ∫⁻ x, piInfJointDensity μ hα hα2 t x ∂volume := setLIntegral_le_lintegral _ _
      _ = 1 := by
        have h := congrArg (fun m : Measure E => m Set.univ)
          (withDensity_piInfJointDensity_of_pos μ hα hα2 ht)
        simpa only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
          measure_univ] using h
  have htail (t : ℝ) (ht : 0 < t) :
      F t ≤ ENNReal.ofReal (t ^ (-(finrank ℝ E : ℝ) / α) * C) * volume D := by
    have htNN : 0 < t.toNNReal := Real.toNNReal_pos.mpr ht
    have heq := piInfJointDensity_eq_ofReal_piInfDensity μ hα hα2 ht
    calc
      F t ≤ ∫⁻ _x in D, ENNReal.ofReal (t ^ (-(finrank ℝ E : ℝ) / α) * C) ∂volume := by
        apply setLIntegral_mono_ae measurable_const.aemeasurable
        filter_upwards [heq] with x hx
        intro _hxD
        rw [show piInfJointDensity μ hα hα2 t x =
          ENNReal.ofReal (piInfDensity μ hα hα2 t.toNNReal x) from hx]
        apply ENNReal.ofReal_le_ofReal
        calc
          piInfDensity μ hα hα2 t.toNNReal x ≤ |piInfDensity μ hα hα2 t.toNNReal x| :=
            le_abs_self _
          _ ≤ (t.toNNReal : ℝ) ^ (-(finrank ℝ E : ℝ) / α) * C := by
            exact abs_piInfDensity_le_time_rpow μ hα hα2 htNN x
          _ = t ^ (-(finrank ℝ E : ℝ) / α) * C := by rw [Real.coe_toNNReal _ ht.le]
      _ = ENNReal.ofReal (t ^ (-(finrank ℝ E : ℝ) / α) * C) * volume D :=
        setLIntegral_const _ _
  have hnear : (∫⁻ t in Ioc (0 : ℝ) 1, F t) ≤ 1 := by
    calc
      (∫⁻ t in Ioc (0 : ℝ) 1, F t) ≤ ∫⁻ _t in Ioc (0 : ℝ) 1, (1 : ℝ≥0∞) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact hmass t ht.1
      _ = 1 := by simp
  have hfar : (∫⁻ t in Ioi (1 : ℝ), F t) ≤ A := by
    calc
      (∫⁻ t in Ioi (1 : ℝ), F t) ≤
          ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (t ^ (-(finrank ℝ E : ℝ) / α) * C) * volume D := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact htail t (zero_lt_one.trans ht)
      _ = B * volume D := lintegral_mul_const' _ _ hD.measure_lt_top.ne
  have hB : B ≠ ⊤ := by
    have hd0 : 0 < (finrank ℝ E : ℝ) := hα.trans hd
    have ha : -(finrank ℝ E : ℝ) / α < -1 := by
      apply (div_lt_iff₀ hα).mpr
      linarith
    have hint : Integrable (fun t : ℝ => t ^ (-(finrank ℝ E : ℝ) / α) * C)
        (volume.restrict (Ioi (1 : ℝ))) :=
      (integrableOn_Ioi_rpow_of_lt ha zero_lt_one).mul_const C
    apply (lintegral_ofReal_ne_top_iff_integrable hint.aestronglyMeasurable ?_).mpr hint
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 ≤ t := (zero_lt_one.trans ht).le
    exact mul_nonneg (Real.rpow_nonneg ht0 _) hC
  have hA : A ≠ ⊤ := ENNReal.mul_ne_top hB hD.measure_lt_top.ne
  have htime : (∫⁻ t in Ioi (0 : ℝ), F t) ≤ 1 + A := by
    calc
      (∫⁻ t in Ioi (0 : ℝ), F t) = ∫⁻ t in Ioc (0 : ℝ) 1 ∪ Ioi (1 : ℝ), F t := by
        rw [Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1)]
      _ = (∫⁻ t in Ioc (0 : ℝ) 1, F t) + ∫⁻ t in Ioi (1 : ℝ), F t :=
        lintegral_union measurableSet_Ioi (Set.Ioc_disjoint_Ioi le_rfl)
      _ ≤ 1 + A := add_le_add hnear hfar
  rw [hswap]
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, hA⟩) htime

end StableGreen

section JointCutoff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
open Module Complex
open scoped BigOperators FourierTransform

/-- The explicit spatial transport of the jointly measurable unit-cutoff density. -/
noncomputable def piLamJointDensity (μ : Measure E) [μ.IsAddHaarMeasure] {α lam : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (t : ℝ) (x : E) : ℝ≥0∞ :=
  ENNReal.ofReal (lam ^ (-(finrank ℝ E : ℝ))) *
    piOneJointDensity μ hα hα2 (levyRescaleTime α lam t : ℝ) (lam⁻¹ • x)

/-- Joint time-space measurability is preserved by dilation. -/
theorem measurable_piLamJointDensity (μ : Measure E) [μ.IsAddHaarMeasure] {α lam : ℝ}
    (hα : 0 < α) (hα2 : α < 2) :
    Measurable (Function.uncurry (piLamJointDensity μ hα hα2 (lam := lam))) := by
  apply Measurable.mul
  · exact measurable_const.ennreal_ofReal.comp measurable_fst
  · have hpair : Measurable (fun z : ℝ × E =>
        ((levyRescaleTime α lam z.1 : ℝ), lam⁻¹ • z.2)) := by
      apply Measurable.prodMk
      · dsimp [levyRescaleTime]
        fun_prop
      · exact (measurable_const_smul lam⁻¹).comp measurable_snd
    exact (measurable_piOneJointDensity μ hα hα2).comp hpair

/-- The joint transported representative agrees with the original transported RN density at
positive times. -/
theorem piLamJointDensity_eq_ofReal_piLamDensity
    (μ : Measure E) [μ.IsAddHaarMeasure] {α lam : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (hlam : 0 < lam) {t : ℝ} (ht : 0 < t) :
    piLamJointDensity μ hα hα2 (lam := lam) t =ᵐ[μ] fun x =>
      ENNReal.ofReal (piLamDensity μ hα hα2 lam t x) := by
  have hb : 0 < (levyRescaleTime α lam t : ℝ) := by
    rw [levyRescaleTime, Real.coe_toNNReal _
      (mul_nonneg (Real.rpow_nonneg hlam.le _) ht.le)]
    positivity
  have heq := piOneJointDensity_eq_ofReal_piOneDensity μ hα hα2 hb
  filter_upwards [(μ.quasiMeasurePreserving_smul
    (inv_ne_zero hlam.ne')).tendsto_ae heq] with x hx
  unfold piLamJointDensity piLamDensity
  rw [hx, ENNReal.ofReal_mul (Real.rpow_nonneg hlam.le _)]
  simp only [piOneDensity, Real.toNNReal_coe]

/-- Positive-time with-density identity for the joint transported representative. -/
theorem withDensity_piLamJointDensity_of_pos
    (μ : Measure E) [μ.IsAddHaarMeasure] {α lam : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (hlam : 0 < lam) {t : ℝ} (ht : 0 < t) :
    μ.withDensity (piLamJointDensity μ hα hα2 (lam := lam) t) =
      (piLamTransition μ hα hα2 lam t.toNNReal : Measure E) := by
  rw [withDensity_congr_ae (piLamJointDensity_eq_ofReal_piLamDensity μ hα hα2 hlam ht)]
  exact withDensity_piLamDensity_of_pos_fourier μ hα hα2 hlam ht

/-- No-jump domination in the jointly measurable representatives, derived from the actual
convolution coupling rather than added as a pointwise premise. -/
theorem noJump_piLamJointDensity_le_piInfJointDensity {α lam : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (hlam : 0 < lam) {t : ℝ} (ht : 0 < t) :
    ∀ᵐ (x : E) ∂(volume : Measure E),
      ENNReal.ofReal (Real.exp (-t * (piGap α lam (volume : Measure E)).real Set.univ)) *
          piLamJointDensity (volume : Measure E) hα hα2 (lam := lam) t x ≤
        piInfJointDensity (volume : Measure E) hα hα2 t x := by
  have htNN : 0 < t.toNNReal := Real.toNNReal_pos.mpr ht
  have hL := piLamJointDensity_eq_ofReal_piLamDensity
    (volume : Measure E) hα hα2 hlam ht
  have hI := piInfJointDensity_eq_ofReal_piInfDensity
    (volume : Measure E) hα hα2 ht
  have hOld := noJump_density_le_piInfDensity (E := E) hα hα2 hlam htNN
  filter_upwards [hL, hI, hOld] with x hxL hxI hxOld
  calc
    ENNReal.ofReal (Real.exp (-t * (piGap α lam (volume : Measure E)).real Set.univ)) *
        piLamJointDensity (volume : Measure E) hα hα2 (lam := lam) t x =
      ENNReal.ofReal (Real.exp (-t * (piGap α lam (volume : Measure E)).real Set.univ)) *
        ENNReal.ofReal (piLamDensity (volume : Measure E) hα hα2 lam t x) := by rw [hxL]
    _ = ENNReal.ofReal (Real.exp (-t * (piGap α lam (volume : Measure E)).real Set.univ) *
        piLamDensity (volume : Measure E) hα hα2 lam t x) :=
      (ENNReal.ofReal_mul (Real.exp_pos _).le).symm
    _ ≤ ENNReal.ofReal (piInfDensity (volume : Measure E) hα hα2 t.toNNReal x) := by
      simpa only [Real.coe_toNNReal _ ht.le] using hxOld
    _ = piInfJointDensity (volume : Measure E) hα hα2 t x := hxI.symm

end JointCutoff

section UniformCutoffCoercivity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
open Module Complex
open scoped BigOperators FourierTransform

/-- Real-valued small-ball lower bound with the common unit-direction angular moment. -/
theorem levyPsi_PiOne_small_ball_uniform
    (μ : Measure E) [μ.IsAddHaarMeasure] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) {u : E} (hu : u ≠ 0) {R : ℝ}
    (hR : 0 < R) (hR2 : R ≤ 1 / 2) (hRu : R * ‖u‖ ≤ 1) :
    ((2 / Real.pi ^ 2) * (α / ((finrank ℝ E : ℝ) + α) / 2) *
      ((2 + (finrank ℝ E : ℝ)) / (2 - α))) *
        (R ^ (2 - α) * ‖u‖ ^ 2) * (piOneAngularMoment μ).toReal ≤
      levyPsi (PiOne α μ) u := by
  let K : ℝ := (2 / Real.pi ^ 2) * (α / ((finrank ℝ E : ℝ) + α) / 2) *
    ((2 + (finrank ℝ E : ℝ)) / (2 - α))
  let v : E := ‖u‖⁻¹ • u
  have hu0 : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hv : ‖v‖ = 1 := by
    dsimp [v]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hu0, inv_mul_cancel₀ hu0.ne']
  have hinner (x : E) : inner ℝ x u = ‖u‖ * inner ℝ x v := by
    dsimp [v]
    rw [real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hu0.ne', one_mul]
  have hJ : (∫⁻ x in Metric.ball (0 : E) 1, ENNReal.ofReal ((inner ℝ x u) ^ 2) ∂μ) =
      ENNReal.ofReal (‖u‖ ^ 2) * piOneAngularMoment μ := by
    calc
      (∫⁻ x in Metric.ball (0 : E) 1, ENNReal.ofReal ((inner ℝ x u) ^ 2) ∂μ) =
          ∫⁻ x in Metric.ball (0 : E) 1, ENNReal.ofReal (‖u‖ ^ 2) *
            ENNReal.ofReal ((inner ℝ x v) ^ 2) ∂μ := by
        apply lintegral_congr
        intro x
        rw [hinner, mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
      _ = ENNReal.ofReal (‖u‖ ^ 2) *
          (∫⁻ x in Metric.ball (0 : E) 1, ENNReal.ofReal ((inner ℝ x v) ^ 2) ∂μ) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ = ENNReal.ofReal (‖u‖ ^ 2) * piOneAngularMoment μ := by
        rw [lintegral_ball_inner_sq_eq_piOneAngularMoment μ hv]
  have hmain := levyExp_PiOne_small_ball_lower μ hα hα2 u hR hR2 hRu
  rw [hJ] at hmain
  have hto := ENNReal.toReal_mono (levyExp_ne_top (PiOne α μ)
    (PiOne_levy_measure μ hα hα2) u) hmain
  have hK : 0 ≤ K * R ^ (2 - α) := by
    dsimp [K]
    positivity
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hK, ENNReal.toReal_ofReal (sq_nonneg ‖u‖),
    ← levyPsi_eq_levyExp_toReal (PiOne α μ) (PiOne_levy_measure μ hα hα2) u] at hto
  dsimp [K] at hto ⊢
  nlinarith


end UniformCutoffCoercivity

section StoppedClock

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
open Module Complex
open scoped BigOperators FourierTransform

/-- Positive-line change of variables for nonnegative extended-real integrals. -/
theorem lintegral_comp_mul_left_Ioi_ennreal (f : ℝ → ℝ≥0∞) (hf : Measurable f)
    {b : ℝ} (hb : 0 < b) :
    (∫⁻ t in Ioi (0 : ℝ), f (b * t)) =
      ENNReal.ofReal (b⁻¹) * ∫⁻ t in Ioi (0 : ℝ), f t := by
  let F : ℝ → ℝ≥0∞ := (Ioi (0 : ℝ)).indicator f
  have hFm : Measurable F := hf.indicator measurableSet_Ioi
  have hchange : (∫⁻ t, F (b * t)) = ENNReal.ofReal (b⁻¹) * ∫⁻ t, F t := by
    rw [← lintegral_map hFm (measurable_const_mul b), Real.map_volume_mul_left hb.ne',
      lintegral_smul_measure, abs_of_pos (inv_pos.mpr hb)]
    rfl
  calc
    (∫⁻ t in Ioi (0 : ℝ), f (b * t)) = ∫⁻ t, F (b * t) := by
      rw [← lintegral_indicator measurableSet_Ioi]
      apply lintegral_congr
      intro t
      by_cases ht : 0 < t
      · have hbt : 0 < b * t := mul_pos hb ht
        change (Ioi (0 : ℝ)).indicator (fun t => f (b * t)) t =
          (Ioi (0 : ℝ)).indicator f (b * t)
        rw [Set.indicator_of_mem (show t ∈ Ioi (0 : ℝ) from ht),
          Set.indicator_of_mem (show b * t ∈ Ioi (0 : ℝ) from hbt)]
      · have ht0 : t ≤ 0 := not_lt.mp ht
        have hbt : b * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb.le ht0
        change (Ioi (0 : ℝ)).indicator (fun t => f (b * t)) t =
          (Ioi (0 : ℝ)).indicator f (b * t)
        rw [Set.indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht),
          Set.indicator_of_notMem (show b * t ∉ Ioi (0 : ℝ) from not_lt.mpr hbt)]
    _ = ENNReal.ofReal (b⁻¹) * ∫⁻ t, F t := hchange
    _ = ENNReal.ofReal (b⁻¹) * ∫⁻ t in Ioi (0 : ℝ), f t := by
      rw [lintegral_indicator measurableSet_Ioi]

/-- The stopped unit-cutoff density chosen from the jointly measurable representative. -/
noncomputable def stableKappaJointDensity (μ : Measure E) [μ.IsAddHaarMeasure] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) : E → ℝ≥0∞ :=
  mixtureDensity expOne (piOneJointDensity μ hα hα2)

/-- Its actual density law is the exponentially stopped source `PiOne` process. -/
theorem withDensity_stableKappaJointDensity
    (μ : Measure E) [μ.IsAddHaarMeasure] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) :
    μ.withDensity (stableKappaJointDensity μ hα hα2) =
      expOne.bind (fun t : ℝ => (piOneTransition μ hα hα2 t.toNNReal : Measure E)) :=
  withDensity_mixtureDensity_expOne_piOneJointDensity μ hα hα2

/-- The normalized stopped kernel in Lemma I.5.35. -/
noncomputable def stableScaledKappaJointDensity
    (μ : Measure E) [μ.IsAddHaarMeasure] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (lam : ℝ) (x : E) : ℝ≥0∞ :=
  ENNReal.ofReal (lam ^ (α - (finrank ℝ E : ℝ))) *
    stableKappaJointDensity μ hα hα2 (lam⁻¹ • x)

/-- The killed cutoff resolvent on the right side of the stopped-clock identity. -/
noncomputable def stableKilledClockJointDensity
    (μ : Measure E) [μ.IsAddHaarMeasure] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (lam : ℝ) (x : E) : ℝ≥0∞ :=
  ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(lam ^ (-α) * t))) *
    piLamJointDensity μ hα hα2 (lam := lam) t x

/-- Exact pointwise transition-density scaling for the joint representatives. -/
theorem piOneJointDensity_eq_scaled_piLamJointDensity
    (μ : Measure E) [μ.IsAddHaarMeasure] {α lam : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (hlam : 0 < lam) {t : ℝ} (ht : 0 < t) (x : E) :
    piOneJointDensity μ hα hα2 t (lam⁻¹ • x) =
      ENNReal.ofReal (lam ^ (finrank ℝ E : ℝ)) *
        piLamJointDensity μ hα hα2 (lam := lam) (lam ^ α * t) x := by
  have htime : levyRescaleTime α lam (lam ^ α * t) = t.toNNReal := by
    unfold levyRescaleTime
    rw [← mul_assoc, ← Real.rpow_add hlam]
    simp
  rw [piLamJointDensity, htime, Real.coe_toNNReal _ ht.le, ← mul_assoc,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hlam.le _), ← Real.rpow_add hlam]
  simp

/-- **Complete stopped-clock identity (I.5.53) for the explicit joint density.**  The
positive-time substitution is performed at the lintegral level, so no integrability or
`toReal`-at-infinity convention is used. -/
theorem stableScaledKappaJointDensity_eq_killedClock
    (μ : Measure E) [μ.IsAddHaarMeasure] {α lam : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (hlam : 0 < lam) (x : E) :
    stableScaledKappaJointDensity μ hα hα2 lam x =
      stableKilledClockJointDensity μ hα hα2 lam x := by
  let g : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (Real.exp (-(lam ^ (-α) * t))) *
    piLamJointDensity μ hα hα2 (lam := lam) t x
  have hg : Measurable g := by
    apply Measurable.mul
    · exact (Real.continuous_exp.measurable.comp (by fun_prop)).ennreal_ofReal
    · exact (measurable_piLamJointDensity μ hα hα2).comp
        (measurable_id.prodMk measurable_const)
  have hb : 0 < lam ^ α := Real.rpow_pos_of_pos hlam _
  have hchange := lintegral_comp_mul_left_Ioi_ennreal g hg hb
  have hpow : lam ^ (-α) * lam ^ α = 1 := by
    rw [← Real.rpow_add hlam]
    simp
  have hpoint (t : ℝ) (ht : 0 < t) :
      ENNReal.ofReal (Real.exp (-t)) * piOneJointDensity μ hα hα2 t (lam⁻¹ • x) =
        ENNReal.ofReal (lam ^ (finrank ℝ E : ℝ)) * g (lam ^ α * t) := by
    rw [piOneJointDensity_eq_scaled_piLamJointDensity μ hα hα2 hlam ht]
    dsimp [g]
    rw [show lam ^ (-α) * (lam ^ α * t) = t by rw [← mul_assoc, hpow, one_mul]]
    ac_rfl
  rw [stableScaledKappaJointDensity, stableKappaJointDensity, mixtureDensity,
    stableKilledClockJointDensity, expOne,
    lintegral_withDensity_eq_lintegral_mul _ measurable_expOne_density]
  · have hcongr :
        (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t)) *
          piOneJointDensity μ hα hα2 t (lam⁻¹ • x)) =
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (lam ^ (finrank ℝ E : ℝ)) *
          g (lam ^ α * t) :=
      setLIntegral_congr_fun measurableSet_Ioi hpoint
    simp only [Pi.mul_apply]
    rw [hcongr, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hchange]
    rw [← Real.rpow_neg hlam.le]
    rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hlam.le _),
      ← Real.rpow_add hlam, ← ENNReal.ofReal_mul (Real.rpow_nonneg hlam.le _),
      ← Real.rpow_add hlam]
    have he : α - (finrank ℝ E : ℝ) + (finrank ℝ E : ℝ) + (-α) = 0 := by ring
    rw [he]
    simp [g]
  · exact (measurable_piOneJointDensity μ hα hα2).comp
      (measurable_id.prodMk measurable_const)

end StoppedClock

section FixedTimeConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
open Module Complex
open scoped BigOperators FourierTransform

/-- The exact extra-jump rate tends to zero with its expected `lambda^-alpha` scale. -/
theorem tendsto_piGap_real_univ (μ : Measure E) [μ.IsAddHaarMeasure] {α : ℝ}
    (hα : 0 < α) : Tendsto (fun lam : ℝ => (piGap α lam μ).real Set.univ) atTop (𝓝 0) := by
  have hr : Tendsto (fun lam : ℝ => lam ^ (-α)) atTop (𝓝 0) := by
    simpa using tendsto_rpow_neg_atTop (y := α) hα
  have heq : (fun lam : ℝ => lam ^ (-α) * (μ (Metric.ball 0 1)).toReal) =ᶠ[atTop]
      (fun lam => (piGap α lam μ).real Set.univ) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    exact (piGap_real_univ μ hα hlam).symm
  have hlim := hr.mul_const (μ (Metric.ball 0 1)).toReal
  exact Tendsto.congr' heq (by simpa using hlim)

/-- **Global fixed-time `L¹` convergence of the cutoff transition densities.**  This is the
analytic consequence of the explicit no-jump error bound, valid at every fixed positive time. -/
theorem tendsto_integral_abs_piInfDensity_sub_piLamDensity {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) {t : ℝ≥0} (ht : 0 < t) :
    Tendsto (fun lam : ℝ => ∫ x, |piInfDensity (volume : Measure E) hα hα2 t x -
      piLamDensity (volume : Measure E) hα hα2 lam (t : ℝ) x|) atTop (𝓝 0) := by
  have hgap := tendsto_piGap_real_univ (volume : Measure E) hα
  have he : Tendsto (fun lam : ℝ => Real.exp (-(t : ℝ) *
      (piGap α lam (volume : Measure E)).real Set.univ)) atTop (𝓝 1) := by
    have harg : Tendsto (fun lam : ℝ => -(t : ℝ) *
        (piGap α lam (volume : Measure E)).real Set.univ) atTop (𝓝 0) := by
      simpa using hgap.const_mul (-(t : ℝ))
    simpa only [Function.comp_def, Real.exp_zero] using
      (Real.continuous_exp.tendsto (0 : ℝ)).comp harg
  have hbound : Tendsto (fun lam : ℝ => 2 * (1 - Real.exp (-(t : ℝ) *
      (piGap α lam (volume : Measure E)).real Set.univ))) atTop (𝓝 0) := by
    convert (tendsto_const_nhds.sub he).const_mul (2 : ℝ) using 1
    all_goals norm_num
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
    (Eventually.of_forall fun lam => integral_nonneg fun x => abs_nonneg _)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  exact integral_abs_piInfDensity_sub_piLamDensity_le hα hα2 hlam ht

end FixedTimeConvergence

#print axioms isoResolventReal_scaling
#print axioms lemma_I_5_35_isotropic_brownian
#print axioms lemma_I_5_35_covariance_brownian
#print axioms withDensity_matrixCovarianceKappaReal
#print axioms transportedGreenReal_eq_integral
#print axioms integrable_charFun_piInfTransition
#print axioms withDensity_piInfDensity_of_pos
#print axioms piInfTransition_map_smul
#print axioms piGap_add_piLam
#print axioms piGap_real_univ
#print axioms piInf_eq_compoundPoisson_addConv_piLam
#print axioms noJump_smaller_piInf
#print axioms noJump_density_le_piInfDensity
#print axioms integral_abs_sub_le_two_mul_one_sub_of_ofReal_mul_le
#print axioms integral_abs_piInfDensity_sub_piLamDensity_le
#print axioms charFun_piInfTransition_eq_time_one_smul
#print axioms integral_norm_fourierRescaledCharFun_piInf
#print axioms abs_piInfDensity_le_time_rpow
#print axioms withDensity_piInfJointDensity_of_pos
#print axioms piInfJointDensity_eq_ofReal_piInfDensity
#print axioms piOneJointDensity_eq_ofReal_piOneDensity
#print axioms stableGreenJointDensity_lintegral_compact_ne_top
#print axioms piLamJointDensity_eq_ofReal_piLamDensity
#print axioms withDensity_piLamJointDensity_of_pos
#print axioms noJump_piLamJointDensity_le_piInfJointDensity
#print axioms levyPsi_PiOne_small_ball_uniform
#print axioms lintegral_comp_mul_left_Ioi_ennreal
#print axioms piOneJointDensity_eq_scaled_piLamJointDensity
#print axioms stableScaledKappaJointDensity_eq_killedClock
#print axioms tendsto_piGap_real_univ
#print axioms tendsto_integral_abs_piInfDensity_sub_piLamDensity

end PercLib.CriticalLRP.LevyAnalysis.I535
