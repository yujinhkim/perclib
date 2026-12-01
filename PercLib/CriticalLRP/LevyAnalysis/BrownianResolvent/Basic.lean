/-
Accepted and independently rebuilt from Ultramath `smx46t47y`, member `m5`.
Production review base `9dd6fbfa87e027bb8195943fa5460c8398657e48`;
reviewed scratch source `.ultramath/smx46t47y/m5/Basic.lean`.

Source: Tom Hutchcroft, *Critical long-range percolation I: High effective dimension*,
arXiv:2508.18807v1, Definition I.5.16 and the Brownian case of (I.5.43).

The actual exponential-time Gaussian spatial laws are used.  No stable-process or
branching surrogate is introduced.
-/
module

public import PercLib.CriticalLRP.LevyAnalysis.GaussianMixtureSupport
public import PercLib.CriticalLRP.LevyAnalysis.GaussianCharFun

/-!
# Brownian resolvent factorization

Actual Gaussian time-space pushforwards give the Fourier-transformed Brownian
branch of (I.5.43), with the pointwise density statement still open.
-/

set_option autoImplicit false
set_option linter.hashCommand false

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology Pointwise MeasureTheory

namespace PercLib.CriticalLRP.LevyAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The positive-time measure with density `t ↦ exp (-(a*t))`.  Its mass is `a⁻¹`
when `a > 0`; it is deliberately not normalized. -/
noncomputable def brownianResolventTime (a : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi (0 : ℝ))).withDensity
    (fun t => ENNReal.ofReal (Real.exp (-(a * t))))

/-- The positive-time measure with density `t ↦ t * exp (-t)`, the Gamma(2,1) law. -/
noncomputable def gammaTwoTime : Measure ℝ :=
  (volume.restrict (Ioi (0 : ℝ))).withDensity
    (fun t => ENNReal.ofReal (t * Real.exp (-t)))

/-- The unnormalised Brownian resolvent, as an actual time-space pushforward. -/
noncomputable def brownianResolvent (γ : Measure E) (a : ℝ) : Measure E :=
  ((brownianResolventTime a).prod γ).map (fun p : ℝ × E => Real.sqrt p.1 • p.2)

/-- Brownian spatial motion with the Gamma(2,1) time weight `t * exp (-t)`. -/
noncomputable def gammaTwoGaussianMixture (γ : Measure E) : Measure E :=
  (gammaTwoTime.prod γ).map (fun p : ℝ × E => Real.sqrt p.1 • p.2)

/-- The standard real Brownian transition law at nonnegative time `t`. -/
noncomputable def realBrownianTransition (t : ℝ≥0) : Measure ℝ := gaussianReal 0 t

lemma integrableOn_exp_neg_mul (a : ℝ) (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => Real.exp (-(a * t))) (Ioi 0) := by
  convert integrableOn_exp_mul_Ioi (a := -a) (by linarith) (0 : ℝ) using 1
  ext t
  ring_nf

lemma integrableOn_mul_exp_neg :
    IntegrableOn (fun t : ℝ => t * Real.exp (-t)) (Ioi 0) := by
  have h := Real.GammaIntegral_convergent (s := (2 : ℝ)) (by norm_num)
  apply h.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  norm_num [Real.rpow_one]
  ring

lemma integral_exp_neg_mul (a : ℝ) (ha : 0 < a) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-(a * t)) = a⁻¹ := by
  have h := integral_exp_mul_Ioi (a := -a) (by linarith) (0 : ℝ)
  rw [mul_zero, Real.exp_zero] at h
  convert h using 1
  · apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    ring_nf
  · calc
      a⁻¹ = 1 / a := (one_div a).symm
      _ = -1 / -a := (neg_div_neg_eq 1 a).symm

lemma integral_mul_exp_neg :
    ∫ t in Ioi (0 : ℝ), t * Real.exp (-t) = 1 := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (a := (2 : ℝ)) (r := (1 : ℝ)) (by norm_num) (by norm_num)
  norm_num [Real.rpow_one, Real.rpow_two, Real.Gamma_two] at h
  exact h

/-- The unnormalised resolvent time measure has exactly mass `a⁻¹`. -/
theorem brownianResolventTime_univ {a : ℝ} (ha : 0 < a) :
    brownianResolventTime a univ = ENNReal.ofReal a⁻¹ := by
  rw [brownianResolventTime, withDensity_apply _ MeasurableSet.univ]
  simp only [setLIntegral_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_mul a ha)
    (Eventually.of_forall fun t => (Real.exp_pos _).le), integral_exp_neg_mul a ha]

/-- The Gamma(2,1) time measure has exactly unit mass. -/
theorem gammaTwoTime_univ : gammaTwoTime univ = 1 := by
  rw [gammaTwoTime, withDensity_apply _ MeasurableSet.univ]
  simp only [setLIntegral_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal integrableOn_mul_exp_neg
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
      mul_nonneg ht.le (Real.exp_pos _).le), integral_mul_exp_neg, ENNReal.ofReal_one]

instance instIsProbabilityMeasureGammaTwoTime : IsProbabilityMeasure gammaTwoTime :=
  ⟨gammaTwoTime_univ⟩

lemma isFiniteMeasure_brownianResolventTime {a : ℝ} (ha : 0 < a) :
    IsFiniteMeasure (brownianResolventTime a) := by
  apply isFiniteMeasure_withDensity_ofReal
  exact (integrableOn_exp_neg_mul a ha).hasFiniteIntegral

lemma isFiniteMeasure_gammaTwoTime : IsFiniteMeasure gammaTwoTime := by
  apply isFiniteMeasure_withDensity_ofReal
  exact integrableOn_mul_exp_neg.hasFiniteIntegral

lemma integral_brownianResolventTime (a : ℝ) (f : ℝ → ℂ) :
    ∫ t, f t ∂brownianResolventTime a =
      ∫ t in Ioi (0 : ℝ), (Real.exp (-(a * t)) : ℂ) * f t := by
  rw [brownianResolventTime, integral_withDensity_eq_integral_toReal_smul
    (by fun_prop) (Eventually.of_forall fun t => ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, Complex.real_smul]

lemma integral_gammaTwoTime (f : ℝ → ℂ) :
    ∫ t, f t ∂gammaTwoTime =
      ∫ t in Ioi (0 : ℝ), ((t * Real.exp (-t) : ℝ) : ℂ) * f t := by
  rw [gammaTwoTime, integral_withDensity_eq_integral_toReal_smul
    (by fun_prop) (Eventually.of_forall fun t => ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  rw [ENNReal.toReal_ofReal (mul_nonneg ht.le (Real.exp_pos _).le), Complex.real_smul]

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- At unit rate the resolvent is Definition I.5.16's stopped Brownian law. -/
theorem brownianResolvent_one (γ : Measure E) :
    brownianResolvent γ 1 = expGaussianMixture γ := by
  unfold brownianResolvent expGaussianMixture brownianResolventTime expOne
  congr 3
  funext t
  norm_num

/-- Literal Gaussian heat densities at every positive time. -/
theorem realBrownianTransition_density {t : ℝ≥0} (ht : t ≠ 0) :
    realBrownianTransition t = volume.withDensity (gaussianPDF 0 t) := by
  exact gaussianReal_of_var_ne_zero 0 ht

/-- Chapman--Kolmogorov for the actual real Gaussian measures (and hence their
heat densities), including the degenerate time-zero Dirac law. -/
theorem realBrownianTransition_semigroup (s t : ℝ≥0) :
    realBrownianTransition s ∗ realBrownianTransition t = realBrownianTransition (s + t) := by
  simpa [realBrownianTransition] using
    (gaussianReal_conv_gaussianReal (m₁ := (0 : ℝ)) (m₂ := (0 : ℝ))
      (v₁ := s) (v₂ := t))

/-- Characteristic function of the actual unnormalised Brownian resolvent. -/
theorem charFun_brownianResolvent (γ : Measure E) [IsProbabilityMeasure γ] [IsGaussian γ]
    (hmean : ∫ x, id x ∂γ = 0) (u : E) {a : ℝ} (ha : 0 < a) :
    charFun (brownianResolvent γ a) u =
      ((a + covarianceBilin γ u u / 2 : ℝ) : ℂ)⁻¹ := by
  let _ : IsFiniteMeasure (brownianResolventTime a) :=
    isFiniteMeasure_brownianResolventTime ha
  have hinner : ∀ t : ℝ, 0 < t →
      ∫ z, Complex.exp (↑(inner ℝ (Real.sqrt t • z) u) * Complex.I) ∂γ
        = Complex.exp (-((t * covarianceBilin γ u u / 2 : ℝ)) : ℂ) :=
    fun t ht => integral_cexp_smul_inner_gaussian γ hmean u ht
  have hstep1 : charFun (brownianResolvent γ a) u
      = ∫ t, (∫ z, Complex.exp (↑(inner ℝ (Real.sqrt t • z) u) * Complex.I) ∂γ)
          ∂brownianResolventTime a := by
    rw [charFun_apply, brownianResolvent,
      integral_map measurable_expGaussianMixture_map.aemeasurable]
    · refine integral_prod _ ?_
      refine Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun p => ?_)
      rw [Complex.norm_exp]
      simp
    · exact (by fun_prop : AEStronglyMeasurable
        (fun y : E => Complex.exp (↑(inner ℝ y u) * Complex.I))
        (Measure.map (fun p : ℝ × E => Real.sqrt p.1 • p.2)
          ((brownianResolventTime a).prod γ)))
  rw [hstep1, integral_brownianResolventTime]
  have hcongr : ∫ t in Ioi (0 : ℝ),
        (Real.exp (-(a * t)) : ℂ) *
          (∫ z, Complex.exp (↑(inner ℝ (Real.sqrt t • z) u) * Complex.I) ∂γ)
      = ∫ t in Ioi (0 : ℝ), (Real.exp (-(a * t)) : ℂ) *
          Complex.exp (-((t * covarianceBilin γ u u / 2 : ℝ)) : ℂ) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [hinner t ht]
  rw [hcongr]
  have hcombine : ∀ t : ℝ,
      (Real.exp (-(a * t)) : ℂ) * Complex.exp (-((t * covarianceBilin γ u u / 2 : ℝ)) : ℂ)
        = ((Real.exp (-((a + covarianceBilin γ u u / 2) * t)) : ℝ) : ℂ) := by
    intro t
    have h2 : Complex.exp (-((t * covarianceBilin γ u u / 2 : ℝ)) : ℂ)
        = ((Real.exp (-((t * covarianceBilin γ u u / 2 : ℝ))) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]
      congr 1
      push_cast
      ring
    rw [h2, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 2
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi (fun t _ => hcombine t)]
  have hab : 0 < a + covarianceBilin γ u u / 2 := by
    have := covarianceBilin_self_nonneg (μ := γ) u
    linarith
  have hreal : ∫ t in Ioi (0 : ℝ),
      Real.exp (-((a + covarianceBilin γ u u / 2) * t)) =
        (a + covarianceBilin γ u u / 2)⁻¹ := by
    rw [show (fun t : ℝ => Real.exp (-((a + covarianceBilin γ u u / 2) * t))) =
        fun t : ℝ => Real.exp ((-(a + covarianceBilin γ u u / 2)) * t) from by
      funext t
      rw [neg_mul]]
    rw [integral_exp_mul_Ioi (a := -(a + covarianceBilin γ u u / 2))
      (by linarith) 0, mul_zero, Real.exp_zero]
    field_simp
  calc ∫ t in Ioi (0 : ℝ),
      ((Real.exp (-((a + covarianceBilin γ u u / 2) * t)) : ℝ) : ℂ)
      = ((∫ t in Ioi (0 : ℝ),
        Real.exp (-((a + covarianceBilin γ u u / 2) * t)) : ℝ) : ℂ) := integral_ofReal
    _ = (((a + covarianceBilin γ u u / 2)⁻¹ : ℝ) : ℂ) := by rw [hreal]
    _ = ((a + covarianceBilin γ u u / 2 : ℝ) : ℂ)⁻¹ := Complex.ofReal_inv _

/-- The characteristic function of Brownian motion under the exact `t*exp(-t)`
time weighting. -/
theorem charFun_gammaTwoGaussianMixture (γ : Measure E) [IsProbabilityMeasure γ]
    [IsGaussian γ] (hmean : ∫ x, id x ∂γ = 0) (u : E) :
    charFun (gammaTwoGaussianMixture γ) u =
      ((1 + covarianceBilin γ u u / 2 : ℝ) : ℂ)⁻¹ ^ 2 := by
  let _ : IsFiniteMeasure gammaTwoTime := isFiniteMeasure_gammaTwoTime
  have hinner : ∀ t : ℝ, 0 < t →
      ∫ z, Complex.exp (↑(inner ℝ (Real.sqrt t • z) u) * Complex.I) ∂γ
        = Complex.exp (-((t * covarianceBilin γ u u / 2 : ℝ)) : ℂ) :=
    fun t ht => integral_cexp_smul_inner_gaussian γ hmean u ht
  have hstep1 : charFun (gammaTwoGaussianMixture γ) u
      = ∫ t, (∫ z, Complex.exp (↑(inner ℝ (Real.sqrt t • z) u) * Complex.I) ∂γ)
          ∂gammaTwoTime := by
    rw [charFun_apply, gammaTwoGaussianMixture,
      integral_map measurable_expGaussianMixture_map.aemeasurable]
    · refine integral_prod _ ?_
      refine Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun p => ?_)
      rw [Complex.norm_exp]
      simp
    · exact (by fun_prop : AEStronglyMeasurable
        (fun y : E => Complex.exp (↑(inner ℝ y u) * Complex.I))
        (Measure.map (fun p : ℝ × E => Real.sqrt p.1 • p.2) (gammaTwoTime.prod γ)))
  rw [hstep1, integral_gammaTwoTime]
  have hcongr : ∫ t in Ioi (0 : ℝ),
        ((t * Real.exp (-t) : ℝ) : ℂ) *
          (∫ z, Complex.exp (↑(inner ℝ (Real.sqrt t • z) u) * Complex.I) ∂γ)
      = ∫ t in Ioi (0 : ℝ), ((t * Real.exp (-t) : ℝ) : ℂ) *
          Complex.exp (-((t * covarianceBilin γ u u / 2 : ℝ)) : ℂ) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [hinner t ht]
  rw [hcongr]
  have hcombine : ∀ t : ℝ,
      ((t * Real.exp (-t) : ℝ) : ℂ) *
          Complex.exp (-((t * covarianceBilin γ u u / 2 : ℝ)) : ℂ)
        = ((t * Real.exp (-((1 + covarianceBilin γ u u / 2) * t)) : ℝ) : ℂ) := by
    intro t
    push_cast
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi (fun t _ => hcombine t)]
  have hb : 0 < 1 + covarianceBilin γ u u / 2 := by
    have := covarianceBilin_self_nonneg (μ := γ) u
    linarith
  have hreal : ∫ t in Ioi (0 : ℝ),
      t * Real.exp (-((1 + covarianceBilin γ u u / 2) * t)) =
        (1 + covarianceBilin γ u u / 2)⁻¹ ^ 2 := by
    have hbase := Real.integral_rpow_mul_exp_neg_mul_Ioi
      (a := (2 : ℝ)) (r := 1 + covarianceBilin γ u u / 2) (by norm_num) hb
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_two, Real.Gamma_two,
      mul_one, one_div] at hbase
    rw [← hbase]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [Real.rpow_one]
  calc ∫ t in Ioi (0 : ℝ),
      ((t * Real.exp (-((1 + covarianceBilin γ u u / 2) * t)) : ℝ) : ℂ)
      = ((∫ t in Ioi (0 : ℝ),
        t * Real.exp (-((1 + covarianceBilin γ u u / 2) * t)) : ℝ) : ℂ) := integral_ofReal
    _ = (((1 + covarianceBilin γ u u / 2)⁻¹ ^ 2 : ℝ) : ℂ) := by rw [hreal]
    _ = ((1 + covarianceBilin γ u u / 2 : ℝ) : ℂ)⁻¹ ^ 2 := by
      rw [Complex.ofReal_pow, Complex.ofReal_inv]

/-- **Brownian semigroup factorization behind (I.5.43).**  Self-convolution of the
unit-exponential stopped law is exactly the spatial law with time density `t*exp(-t)`. -/
theorem gammaTwoGaussianMixture_eq_conv (γ : Measure E) [IsProbabilityMeasure γ]
    [IsGaussian γ] (hmean : ∫ x, id x ∂γ = 0) :
    gammaTwoGaussianMixture γ = expGaussianMixture γ ∗ expGaussianMixture γ := by
  let _ : IsFiniteMeasure gammaTwoTime := isFiniteMeasure_gammaTwoTime
  let _ : IsFiniteMeasure (gammaTwoGaussianMixture γ) := by
    unfold gammaTwoGaussianMixture
    infer_instance
  apply Measure.ext_of_charFun
  funext u
  rw [charFun_gammaTwoGaussianMixture γ hmean, charFun_conv,
    charFun_expGaussianMixture γ hmean]
  push_cast
  ring

/-- **Fourier form of the Brownian derivative in (I.5.43).**  The parameter is the
literal source rate `λ⁻²`; the derivative is taken at `λ = 1`. -/
theorem hasDerivAt_charFun_brownianResolvent_inv_sq
    (γ : Measure E) [IsProbabilityMeasure γ] [IsGaussian γ]
    (hmean : ∫ x, id x ∂γ = 0) (u : E) :
    HasDerivAt (fun lam : ℝ => charFun (brownianResolvent γ (lam ^ 2)⁻¹) u)
      (2 * charFun (expGaussianMixture γ ∗ expGaussianMixture γ) u) 1 := by
  let b : ℝ := covarianceBilin γ u u / 2
  have hb : 0 < 1 + b := by
    dsimp [b]
    have := covarianceBilin_self_nonneg (μ := γ) u
    linarith
  have hsq : HasDerivAt (fun lam : ℝ => lam ^ 2) 2 1 := by
    convert (hasDerivAt_id (1 : ℝ)).pow 2 using 1
    · ext lam
      rfl
    · norm_num
  have hinvsq : HasDerivAt (fun lam : ℝ => (lam ^ 2)⁻¹) (-2) 1 := by
    convert hsq.inv (by norm_num : (1 : ℝ) ^ 2 ≠ 0) using 1
    norm_num
  have hreal : HasDerivAt (fun lam : ℝ => ((lam ^ 2)⁻¹ + b)⁻¹)
      (2 * (1 + b)⁻¹ ^ 2) 1 := by
    convert (hinvsq.add_const b).inv (by simpa using hb.ne') using 1
    norm_num
    ring
  have hcomplex := hreal.ofReal_comp
  have hcharconv : charFun (expGaussianMixture γ ∗ expGaussianMixture γ) u =
      ((1 + b : ℝ) : ℂ)⁻¹ ^ 2 := by
    rw [charFun_conv, charFun_expGaussianMixture γ hmean]
    dsimp [b]
    push_cast
    ring
  rw [hcharconv]
  have hderivcast : ((2 * (1 + b)⁻¹ ^ 2 : ℝ) : ℂ) =
      2 * ((1 + b : ℝ) : ℂ)⁻¹ ^ 2 := by
    push_cast
    ring
  apply (hcomplex.congr_deriv hderivcast).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with lam hlam
  rw [charFun_brownianResolvent γ hmean u (inv_pos.mpr (sq_pos_of_pos hlam))]
  simp only [Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_div,
    Complex.ofReal_ofNat]
  dsimp [b]
  push_cast
  rfl

/-- The derivative is also exactly twice the characteristic function of the actual
Gamma(2,1)-timed spatial law. -/
theorem hasDerivAt_charFun_brownianResolvent_inv_sq_gammaTwo
    (γ : Measure E) [IsProbabilityMeasure γ] [IsGaussian γ]
    (hmean : ∫ x, id x ∂γ = 0) (u : E) :
    HasDerivAt (fun lam : ℝ => charFun (brownianResolvent γ (lam ^ 2)⁻¹) u)
      (2 * charFun (gammaTwoGaussianMixture γ) u) 1 := by
  rw [gammaTwoGaussianMixture_eq_conv γ hmean]
  exact hasDerivAt_charFun_brownianResolvent_inv_sq γ hmean u

/-- Concrete non-vacuity at the standard real Gaussian: the source derivative has
value `2 * (1 + u²/2)⁻²`, and the time-one law has the literal Gaussian density. -/
example (u : ℝ) :
    HasDerivAt (fun lam : ℝ =>
        charFun (brownianResolvent (gaussianReal 0 1) (lam ^ 2)⁻¹) u)
      (2 * ((1 + (u : ℂ) ^ 2 / 2)⁻¹ ^ 2)) 1 := by
  have h := hasDerivAt_charFun_brownianResolvent_inv_sq
    (gaussianReal (0 : ℝ) 1) (by simp) u
  rw [charFun_conv, charFun_expGaussianMixture _ (by simp),
    covarianceBilin_real_self] at h
  simpa [pow_two] using h

end PercLib.CriticalLRP.LevyAnalysis

#print axioms PercLib.CriticalLRP.LevyAnalysis.brownianResolventTime_univ
#print axioms PercLib.CriticalLRP.LevyAnalysis.gammaTwoTime_univ
#print axioms PercLib.CriticalLRP.LevyAnalysis.charFun_brownianResolvent
#print axioms PercLib.CriticalLRP.LevyAnalysis.charFun_gammaTwoGaussianMixture
#print axioms PercLib.CriticalLRP.LevyAnalysis.gammaTwoGaussianMixture_eq_conv
#print axioms PercLib.CriticalLRP.LevyAnalysis.hasDerivAt_charFun_brownianResolvent_inv_sq
#print axioms PercLib.CriticalLRP.LevyAnalysis.hasDerivAt_charFun_brownianResolvent_inv_sq_gammaTwo
#print axioms PercLib.CriticalLRP.LevyAnalysis.realBrownianTransition_density
#print axioms PercLib.CriticalLRP.LevyAnalysis.realBrownianTransition_semigroup
