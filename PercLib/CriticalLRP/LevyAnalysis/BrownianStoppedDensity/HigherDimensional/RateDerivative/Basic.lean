/-
Accepted and independently rebuilt from Ultramath `smx55p1yd`, member `m7`.
Production review base `deb0ac22d0d6f02ea59b04ca385bde26cf2a619c`;
current integration base `d815821c3bab8ba642a7df757c35b6f3bf54bcc9`.
Reviewed scratch sources in `.ultramath/smx55p1yd/m7/`.
-/

module

public import PercLib.CriticalLRP.LevyAnalysis.BrownianStoppedDensity.HigherDimensional.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Differentiation of finite-dimensional stopped isotropic heat densities

This packet proves the pointwise heat semigroup on finite-dimensional
Euclidean space and the stopped-density convolution formula. It also develops
time-integrable bounds and differentiates the positive-time Brownian resolvent
at every nonzero spatial point. The arbitrary power below is the exact
heat-kernel power; the inverse-time exponential is the spatial Gaussian factor.

Provenance: new proofs in `smx55p1yd/m7`, based only on the accepted modules
imported above and Mathlib at the production Lean 4.35.0 pin. This is an
isotropic Brownian result, not a claim about general covariances, stable
processes, the stable branch of I.5.43, or differentiation at the origin in
arbitrarily high dimension.
-/

set_option autoImplicit false
set_option linter.hashCommand false

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set WithLp
open scoped ENNReal NNReal Topology Pointwise MeasureTheory Convolution

namespace PercLib.CriticalLRP.LevyAnalysis

/-- The inverse-time Gaussian singularity is bounded by the factorial term of
the exponential series. This is uniform over all positive times. -/
lemma inv_pow_mul_exp_neg_div_le {t c : ℝ} (ht : 0 < t) (hc : 0 < c) (n : ℕ) :
    (t ^ n)⁻¹ * Real.exp (-c / t) ≤ (Nat.factorial n : ℝ) / c ^ n := by
  have hy : 0 < c / t := div_pos hc ht
  have hseries := Real.pow_div_factorial_le_exp (c / t) hy.le n
  have hinv : (Real.exp (c / t))⁻¹ ≤
      ((c / t) ^ n / (Nat.factorial n : ℝ))⁻¹ := by
    rw [inv_le_inv₀ (Real.exp_pos _) (by positivity)]
    exact hseries
  rw [show -c / t = -(c / t) by ring_nf, Real.exp_neg]
  calc
    (t ^ n)⁻¹ * (Real.exp (c / t))⁻¹
        ≤ (t ^ n)⁻¹ * ((c / t) ^ n / (Nat.factorial n : ℝ))⁻¹ :=
      mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = (Nat.factorial n : ℝ) / c ^ n := by
      rw [inv_div, div_pow]
      field_simp [ht.ne', hc.ne']

/-- An arbitrary real power, tempered by the inverse-time Gaussian factor, has
one uniform bound throughout the unit positive-time interval. -/
lemma rpow_mul_exp_neg_div_bound (c s : ℝ) (hc : 0 < c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc (0 : ℝ) 1,
      t ^ s * Real.exp (-c / t) ≤ C := by
  obtain ⟨n : ℕ, hn⟩ := exists_nat_ge (-s)
  refine ⟨(Nat.factorial n : ℝ) / c ^ n, by positivity, ?_⟩
  intro t ht
  have ht0 : 0 < t := ht.1
  have hpow : t ^ s ≤ (t ^ n)⁻¹ := by
    calc
      t ^ s ≤ t ^ (-(n : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_ge ht0 ht.2 (by exact_mod_cast neg_le.mpr hn)
      _ = (t ^ n)⁻¹ := by rw [Real.rpow_neg ht0.le, Real.rpow_natCast]
  calc
    t ^ s * Real.exp (-c / t) ≤ (t ^ n)⁻¹ * Real.exp (-c / t) :=
      mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
    _ ≤ (Nat.factorial n : ℝ) / c ^ n := inv_pow_mul_exp_neg_div_le ht0 hc n

/-- Polynomial-clock-inverse-Gaussian functions are integrable on all positive
times. The exponents are arbitrary: the spatial singularity controls `t = 0`
and the clock exponential controls `t = ∞`. -/
lemma integrableOn_rpow_mul_exp_neg_mul_exp_neg_div {b c s : ℝ}
    (hb : 0 < b) (hc : 0 < c) :
    IntegrableOn (fun t : ℝ => t ^ s * Real.exp (-b * t) * Real.exp (-c / t))
      (Ioi (0 : ℝ)) := by
  rw [← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 1 by norm_num), integrableOn_union]
  constructor
  · obtain ⟨C, hC, hbound⟩ := rpow_mul_exp_neg_div_bound c s hc
    have hCint : IntegrableOn (fun _ : ℝ => C) (Ioc (0 : ℝ) 1) volume :=
      integrableOn_const measure_Ioc_lt_top.ne
    refine Integrable.mono' hCint (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hnonneg : 0 ≤ t ^ s * Real.exp (-b * t) * Real.exp (-c / t) :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.exp_pos _).le)
        (Real.exp_pos _).le
    rw [Real.norm_of_nonneg hnonneg]
    have he : Real.exp (-b * t) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb.le) ht.1.le
    calc
      t ^ s * Real.exp (-b * t) * Real.exp (-c / t) =
          Real.exp (-b * t) * (t ^ s * Real.exp (-c / t)) := by ring_nf
      _ ≤ 1 * C := mul_le_mul he (hbound t ht)
        (mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.exp_pos _).le) zero_le_one
      _ = C := one_mul C
  · have htail := integrableOn_rpow_mul_exp_neg_mul_rpow
      (p := (1 : ℝ)) (s := max s 0) (b := b)
      (lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) (le_max_right s 0))
      zero_lt_one hb
    simp only [Real.rpow_one] at htail
    refine Integrable.mono'
      (htail.mono_set (Ioi_subset_Ioi (show (0 : ℝ) ≤ 1 by norm_num)))
      (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := zero_lt_one.trans ht
    have hnonneg : 0 ≤ t ^ s * Real.exp (-b * t) * Real.exp (-c / t) :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg ht0.le _) (Real.exp_pos _).le)
        (Real.exp_pos _).le
    rw [Real.norm_of_nonneg hnonneg]
    have hpow : t ^ s ≤ t ^ max s 0 :=
      Real.rpow_le_rpow_of_exponent_le ht.le (le_max_left s 0)
    calc
      t ^ s * Real.exp (-b * t) * Real.exp (-c / t)
          ≤ t ^ max s 0 * Real.exp (-b * t) * Real.exp (-c / t) := by
        gcongr
      _ ≤ t ^ max s 0 * Real.exp (-b * t) * 1 := by
        gcongr
        rw [Real.exp_le_one_iff]
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) ht0.le
      _ = t ^ max s 0 * Real.exp (-b * t) := mul_one _

/-- Positive-time form of the finite-dimensional isotropic heat kernel, with
its exact dimension-dependent real power. -/
lemma euclideanGaussianPDFReal_toNNReal_eq {ι : Type*} [Fintype ι]
    {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ ι) :
    euclideanGaussianPDFReal t.toNNReal x =
      ((Real.sqrt (2 * Real.pi))⁻¹ ^ Fintype.card ι) *
        t ^ (-(Fintype.card ι : ℝ) / 2) *
          Real.exp (-(‖x‖ ^ 2 / 2) / t) := by
  rw [euclideanGaussianPDFReal_eq_normalized_exp, Real.coe_toNNReal _ ht.le]
  rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi) t,
    Real.sqrt_eq_rpow t, Real.sqrt_eq_rpow (2 * Real.pi), mul_inv,
    ← Real.rpow_neg ht.le, mul_pow,
    ← Real.rpow_natCast (t ^ (-(1 / 2 : ℝ))) (Fintype.card ι),
    ← Real.rpow_mul ht.le]
  congr 2
  · congr 1
    ring_nf
  · simp only [neg_div, div_mul_eq_div_div]

/-- Finite-product Chapman--Kolmogorov identity, evaluated coordinatewise by
the checked one-dimensional heat semigroup. -/
lemma integral_piGaussianPDFReal_mul {ι : Type*} [Fintype ι]
    {u v : ℝ≥0} (hu : u ≠ 0) (hv : v ≠ 0) (x : ι → ℝ) :
    ∫ z, piGaussianPDFReal u z * piGaussianPDFReal v (x - z) =
      piGaussianPDFReal (u + v) x := by
  unfold piGaussianPDFReal
  rw [volume_pi]
  calc
    ∫ (z : ι → ℝ), (∏ i, gaussianPDFReal 0 u (z i)) *
        ∏ i, gaussianPDFReal 0 v ((x - z) i) =
      ∫ (z : ι → ℝ), ∏ i, (gaussianPDFReal 0 u (z i) *
        gaussianPDFReal 0 v (x i - z i)) := by
      apply integral_congr_ae
      filter_upwards [] with z
      rw [← Finset.prod_mul_distrib]
      rfl
    _ = ∏ i, ∫ z : ℝ, gaussianPDFReal 0 u z *
        gaussianPDFReal 0 v (x i - z) :=
      integral_fintype_prod_volume_eq_prod (𝕜 := ℝ)
        (fun i (z : ℝ) => gaussianPDFReal 0 u z * gaussianPDFReal 0 v (x i - z))
    _ = ∏ i, gaussianPDFReal 0 (u + v) (x i) := by
      apply Finset.prod_congr rfl
      intro i _hi
      exact integral_realBrownianHeatDensity_mul hu hv (x i)

/-- Pointwise Chapman--Kolmogorov identity on the genuine finite-dimensional
Euclidean carrier, transported with the exact volume-preserving equivalence. -/
lemma integral_euclideanGaussianPDFReal_mul {ι : Type*} [Fintype ι]
    {u v : ℝ≥0} (hu : u ≠ 0) (hv : v ≠ 0) (x : EuclideanSpace ℝ ι) :
    ∫ z, euclideanGaussianPDFReal u z * euclideanGaussianPDFReal v (x - z) =
      euclideanGaussianPDFReal (u + v) x := by
  rw [← (PiLp.volume_preserving_toLp ι).integral_comp
    (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  exact integral_piGaussianPDFReal_mul hu hv (WithLp.ofLp x)

/-- Fubini also supplies integrability of every coordinate-product heat
convolution integrand, with no extra domination hypothesis. -/
lemma integrable_piGaussianPDFReal_convolution_integrand
    {ι : Type*} [Fintype ι] (u v : ℝ≥0) (x : ι → ℝ) :
    Integrable (fun z => piGaussianPDFReal u z * piGaussianPDFReal v (x - z)) := by
  rw [volume_pi]
  have h := Integrable.fintype_prod
    (f := fun i (z : ℝ) => gaussianPDFReal 0 u z * gaussianPDFReal 0 v (x i - z))
    (fun i => integrable_gaussianPDFReal_convolution_integrand 0 0 u v (x i))
  refine h.congr ?_
  filter_upwards [] with z
  unfold piGaussianPDFReal
  rw [← Finset.prod_mul_distrib]
  rfl

/-- Euclidean spatial integrability used to convert the real heat integral to
the literal ENNReal convolution. -/
lemma integrable_euclideanGaussianPDFReal_convolution_integrand
    {ι : Type*} [Fintype ι] (u v : ℝ≥0) (x : EuclideanSpace ℝ ι) :
    Integrable (fun z =>
      euclideanGaussianPDFReal u z * euclideanGaussianPDFReal v (x - z)) := by
  rw [← (PiLp.volume_preserving_toLp ι).integrable_comp_emb
    (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  exact integrable_piGaussianPDFReal_convolution_integrand u v (WithLp.ofLp x)

/-- The real heat integral is exactly the `ofReal` form of the Euclidean
`ENNReal` spatial convolution. -/
lemma ofReal_integral_euclideanGaussianPDFReal_mul {ι : Type*} [Fintype ι]
    (u v : ℝ≥0) (x : EuclideanSpace ℝ ι) :
    ENNReal.ofReal
      (∫ z, euclideanGaussianPDFReal u z * euclideanGaussianPDFReal v (x - z)) =
    (euclideanGaussianPDF u ⋆ₗ euclideanGaussianPDF v) x := by
  rw [lconvolution_def, ofReal_integral_eq_lintegral_ofReal]
  · apply lintegral_congr
    intro z
    change ENNReal.ofReal (euclideanGaussianPDFReal u z *
      euclideanGaussianPDFReal v (x - z)) =
        ENNReal.ofReal (euclideanGaussianPDFReal u z) *
          ENNReal.ofReal (euclideanGaussianPDFReal v (-z + x))
    rw [ENNReal.ofReal_mul (euclideanGaussianPDFReal_nonneg u z)]
    congr 2
    simp only [sub_eq_add_neg]
    rw [add_comm]
  · exact integrable_euclideanGaussianPDFReal_convolution_integrand u v x
  · exact ae_of_all _ fun z => mul_nonneg (euclideanGaussianPDFReal_nonneg u z)
      (euclideanGaussianPDFReal_nonneg v (x - z))

/-- Positive-variance Euclidean heat densities convolve pointwise. -/
lemma euclideanGaussianPDF_lconvolution {ι : Type*} [Fintype ι]
    {u v : ℝ≥0} (hu : u ≠ 0) (hv : v ≠ 0) :
    (euclideanGaussianPDF (ι := ι) u ⋆ₗ euclideanGaussianPDF v) =
      euclideanGaussianPDF (u + v) := by
  funext x
  rw [← ofReal_integral_euclideanGaussianPDFReal_mul,
    integral_euclideanGaussianPDFReal_mul hu hv]
  rfl

/-- The real unnormalised Brownian resolvent density on a finite-dimensional
Euclidean carrier. It is used below only where the time integral converges. -/
noncomputable def realEuclideanBrownianResolventDensity {ι : Type*} [Fintype ι]
    (a : ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  ∫ t in Ioi (0 : ℝ),
    Real.exp (-(a * t)) * euclideanGaussianPDFReal t.toNNReal x

/-- The real Gamma(2,1)-timed isotropic heat integral. -/
noncomputable def realEuclideanGammaTwoGaussianDensity {ι : Type*} [Fintype ι]
    (x : EuclideanSpace ℝ ι) : ℝ :=
  ∫ t in Ioi (0 : ℝ),
    (t * Real.exp (-t)) * euclideanGaussianPDFReal t.toNNReal x

/-- Positive-rate integrability of the finite-dimensional stopped heat
integrand away from the spatial origin. -/
lemma integrable_euclidean_clockHeat {ι : Type*} [Fintype ι]
    {a : ℝ} (ha : 0 < a) {x : EuclideanSpace ℝ ι} (hx : x ≠ 0) :
    IntegrableOn (fun t : ℝ =>
      Real.exp (-(a * t)) * euclideanGaussianPDFReal t.toNNReal x) (Ioi (0 : ℝ)) := by
  have hxnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hc : 0 < ‖x‖ ^ 2 / 2 := by positivity
  have hbase := (integrableOn_rpow_mul_exp_neg_mul_exp_neg_div
    (b := a) (c := ‖x‖ ^ 2 / 2) (s := -(Fintype.card ι : ℝ) / 2) ha hc).const_mul
      ((Real.sqrt (2 * Real.pi))⁻¹ ^ Fintype.card ι)
  refine hbase.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [euclideanGaussianPDFReal_toNNReal_eq ht x]
  ring_nf

/-- The stopping-rate derivative has the same convergence at every nonzero
spatial point; its heat power is increased by exactly one. -/
lemma integrable_euclidean_clockHeat_rateDeriv {ι : Type*} [Fintype ι]
    {a : ℝ} (ha : 0 < a) {x : EuclideanSpace ℝ ι} (hx : x ≠ 0) :
    IntegrableOn (fun t : ℝ => -(t : ℝ) *
      (Real.exp (-(a * t)) * euclideanGaussianPDFReal t.toNNReal x))
      (Ioi (0 : ℝ)) := by
  have hxnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hc : 0 < ‖x‖ ^ 2 / 2 := by positivity
  have hbase := ((integrableOn_rpow_mul_exp_neg_mul_exp_neg_div
    (b := a) (c := ‖x‖ ^ 2 / 2) (s := 1 - (Fintype.card ι : ℝ) / 2) ha hc).const_mul
      ((Real.sqrt (2 * Real.pi))⁻¹ ^ Fintype.card ι)).neg
  refine hbase.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [euclideanGaussianPDFReal_toNNReal_eq ht x]
  have hpow : t * t ^ (-(Fintype.card ι : ℝ) / 2) =
      t ^ (1 - (Fintype.card ι : ℝ) / 2) := by
    calc
      t * t ^ (-(Fintype.card ι : ℝ) / 2) =
          t ^ (1 : ℝ) * t ^ (-(Fintype.card ι : ℝ) / 2) := by rw [Real.rpow_one]
      _ = t ^ (1 + -(Fintype.card ι : ℝ) / 2) := (Real.rpow_add ht _ _).symm
      _ = t ^ (1 - (Fintype.card ι : ℝ) / 2) := by congr 1; ring_nf
  simp only [Pi.neg_apply]
  rw [← hpow]
  ring_nf

/-- Measurability in a real clock parameter at a fixed Euclidean point. -/
lemma measurable_euclideanGaussianPDF_toNNReal_time
    {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    Measurable (fun t : ℝ => euclideanGaussianPDF t.toNNReal x) := by
  unfold euclideanGaussianPDF euclideanGaussianPDFReal piGaussianPDFReal
  fun_prop

/-- Two finite-dimensional stopped heat densities have a literal double-time
integral form. Tonelli justifies every rearrangement in `ENNReal`. -/
theorem euclideanGaussianTimeMixtureDensity_lconvolution_doubleIntegral
    {ι : Type*} [Fintype ι] (ρ σ : Measure ℝ) [SFinite ρ] [SFinite σ]
    (hρ : ∀ᵐ t : ℝ ∂ρ, 0 < t) (hσ : ∀ᵐ t : ℝ ∂σ, 0 < t)
    (x : EuclideanSpace ℝ ι) :
    (euclideanGaussianTimeMixtureDensity ρ ⋆ₗ
      euclideanGaussianTimeMixtureDensity σ) x =
      ∫⁻ (u : ℝ), (∫⁻ (v : ℝ),
        euclideanGaussianPDF (u.toNNReal + v.toNNReal) x ∂σ) ∂ρ := by
  rw [lconvolution_def]
  unfold euclideanGaussianTimeMixtureDensity
  calc
    (∫⁻ (z : EuclideanSpace ℝ ι),
        (∫⁻ (u : ℝ), euclideanGaussianPDF u.toNNReal z ∂ρ) *
        (∫⁻ (v : ℝ), euclideanGaussianPDF v.toNNReal (-z + x) ∂σ)) =
        ∫⁻ (z : EuclideanSpace ℝ ι), (∫⁻ (u : ℝ), (∫⁻ (v : ℝ),
          euclideanGaussianPDF u.toNNReal z *
            euclideanGaussianPDF v.toNNReal (-z + x) ∂σ) ∂ρ) := by
      apply lintegral_congr
      intro z
      exact (lintegral_lintegral_mul
        (measurable_euclideanGaussianPDF_toNNReal_time z).aemeasurable
        (measurable_euclideanGaussianPDF_toNNReal_time (-z + x)).aemeasurable).symm
    _ = ∫⁻ (u : ℝ), (∫⁻ (z : EuclideanSpace ℝ ι), (∫⁻ (v : ℝ),
          euclideanGaussianPDF u.toNNReal z *
            euclideanGaussianPDF v.toNNReal (-z + x) ∂σ)) ∂ρ := by
      have hleft : Measurable (fun q : (EuclideanSpace ℝ ι × ℝ) × ℝ =>
          euclideanGaussianPDF q.1.2.toNNReal q.1.1) := by
        unfold euclideanGaussianPDF euclideanGaussianPDFReal piGaussianPDFReal
        fun_prop
      have hright : Measurable (fun q : (EuclideanSpace ℝ ι × ℝ) × ℝ =>
          euclideanGaussianPDF q.2.toNNReal (-q.1.1 + x)) := by
        unfold euclideanGaussianPDF euclideanGaussianPDFReal piGaussianPDFReal
        fun_prop
      exact lintegral_lintegral_swap (μ := volume) (ν := ρ)
        (f := fun (z : EuclideanSpace ℝ ι) (u : ℝ) => ∫⁻ (v : ℝ),
          euclideanGaussianPDF u.toNNReal z *
            euclideanGaussianPDF v.toNNReal (-z + x) ∂σ)
        (hleft.mul hright).lintegral_prod_right.aemeasurable
    _ = ∫⁻ (u : ℝ), (∫⁻ (v : ℝ), (∫⁻ (z : EuclideanSpace ℝ ι),
          euclideanGaussianPDF u.toNNReal z *
            euclideanGaussianPDF v.toNNReal (-z + x)) ∂σ) ∂ρ := by
      apply lintegral_congr
      intro u
      have hleft : Measurable (fun q : EuclideanSpace ℝ ι × ℝ =>
          euclideanGaussianPDF u.toNNReal q.1) :=
        (measurable_euclideanGaussianPDF u.toNNReal).comp measurable_fst
      have hright : Measurable (fun q : EuclideanSpace ℝ ι × ℝ =>
          euclideanGaussianPDF q.2.toNNReal (-q.1 + x)) := by
        unfold euclideanGaussianPDF euclideanGaussianPDFReal piGaussianPDFReal
        fun_prop
      exact lintegral_lintegral_swap (μ := volume) (ν := σ)
        (f := fun (z : EuclideanSpace ℝ ι) (v : ℝ) =>
          euclideanGaussianPDF u.toNNReal z * euclideanGaussianPDF v.toNNReal (-z + x))
        (hleft.mul hright).aemeasurable
    _ = ∫⁻ (u : ℝ), (∫⁻ (v : ℝ),
          euclideanGaussianPDF (u.toNNReal + v.toNNReal) x ∂σ) ∂ρ := by
      apply lintegral_congr_ae
      filter_upwards [hρ] with u hu
      apply lintegral_congr_ae
      filter_upwards [hσ] with v hv
      have hu0 : u.toNNReal ≠ 0 := by simpa [Real.toNNReal_eq_zero] using hu
      have hv0 : v.toNNReal ≠ 0 := by simpa [Real.toNNReal_eq_zero] using hv
      simpa only [lconvolution_def, add_zero] using
        congrFun (euclideanGaussianPDF_lconvolution (ι := ι) hu0 hv0) x

/-- A convolution of positive-time clocks gives the corresponding double-time
finite-dimensional heat integral. -/
theorem euclideanGaussianTimeMixtureDensity_conv
    {ι : Type*} [Fintype ι] (ρ σ : Measure ℝ) [SFinite ρ] [SFinite σ]
    (hρ : ∀ᵐ t : ℝ ∂ρ, 0 < t) (hσ : ∀ᵐ t : ℝ ∂σ, 0 < t)
    (x : EuclideanSpace ℝ ι) :
    euclideanGaussianTimeMixtureDensity (ρ ∗ σ) x =
      ∫⁻ u, ∫⁻ v, euclideanGaussianPDF (u.toNNReal + v.toNNReal) x ∂σ ∂ρ := by
  unfold euclideanGaussianTimeMixtureDensity
  rw [Measure.lintegral_conv (measurable_euclideanGaussianPDF_toNNReal_time x)]
  apply lintegral_congr_ae
  filter_upwards [hρ] with u hu
  apply lintegral_congr_ae
  filter_upwards [hσ] with v hv
  congr 2
  apply NNReal.eq
  simp [Real.coe_toNNReal _ hu.le, Real.coe_toNNReal _ hv.le,
    Real.coe_toNNReal _ (add_nonneg hu.le hv.le)]

/-- Pointwise stopped-density convolution in every finite dimension. -/
theorem euclideanGaussianTimeMixtureDensity_lconvolution
    {ι : Type*} [Fintype ι] (ρ σ : Measure ℝ) [SFinite ρ] [SFinite σ]
    (hρ : ∀ᵐ t : ℝ ∂ρ, 0 < t) (hσ : ∀ᵐ t : ℝ ∂σ, 0 < t)
    (x : EuclideanSpace ℝ ι) :
    (euclideanGaussianTimeMixtureDensity ρ ⋆ₗ
      euclideanGaussianTimeMixtureDensity σ) x =
      euclideanGaussianTimeMixtureDensity (ρ ∗ σ) x := by
  rw [euclideanGaussianTimeMixtureDensity_lconvolution_doubleIntegral ρ σ hρ hσ x,
    euclideanGaussianTimeMixtureDensity_conv ρ σ hρ hσ x]

/-- The two unit-rate stopped Brownian densities convolve to their literal
clock convolution. -/
theorem unitEuclideanBrownianDensity_self_lconvolution
    {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    (euclideanGaussianTimeMixtureDensity (brownianResolventTime 1) ⋆ₗ
      euclideanGaussianTimeMixtureDensity (brownianResolventTime 1)) x =
    euclideanGaussianTimeMixtureDensity
      (brownianResolventTime 1 ∗ brownianResolventTime 1) x := by
  let _ : IsFiniteMeasure (brownianResolventTime 1) :=
    isFiniteMeasure_brownianResolventTime zero_lt_one
  exact euclideanGaussianTimeMixtureDensity_lconvolution _ _
    (ae_pos_brownianResolventTime 1) (ae_pos_brownianResolventTime 1) x

/-- The exact higher-dimensional unit Brownian `κ * κ` is the Gamma(2,1)-timed
heat density, with no measure-level-only or a.e. qualification. -/
theorem unitEuclideanBrownianDensity_self_lconvolution_gammaTwo
    {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    (euclideanGaussianTimeMixtureDensity (brownianResolventTime 1) ⋆ₗ
      euclideanGaussianTimeMixtureDensity (brownianResolventTime 1)) x =
    euclideanGaussianTimeMixtureDensity gammaTwoTime x := by
  rw [unitEuclideanBrownianDensity_self_lconvolution, brownianResolventTime_one_conv]

/-- Differentiation under the positive-time integral in the stopping rate,
with an explicit integrable dominant on `Ioo (1/2) (3/2)`. -/
theorem hasDerivAt_integral_euclidean_clockHeat {ι : Type*} [Fintype ι]
    {x : EuclideanSpace ℝ ι} (hx : x ≠ 0) :
    HasDerivAt (fun a : ℝ => ∫ t in Ioi (0 : ℝ),
      Real.exp (-(a * t)) * euclideanGaussianPDFReal t.toNNReal x)
    (∫ t in Ioi (0 : ℝ), -(t : ℝ) *
      (Real.exp (-(1 * t)) * euclideanGaussianPDFReal t.toNNReal x)) 1 := by
  let F : ℝ → ℝ → ℝ := fun a t =>
    Real.exp (-(a * t)) * euclideanGaussianPDFReal t.toNNReal x
  let F' : ℝ → ℝ → ℝ := fun a t => -(t : ℝ) * F a t
  have hs : Ioo (1 / 2 : ℝ) (3 / 2) ∈ 𝓝 (1 : ℝ) :=
    isOpen_Ioo.mem_nhds ⟨by norm_num, by norm_num⟩
  have hF_meas : ∀ᶠ a in 𝓝 (1 : ℝ),
      AEStronglyMeasurable (F a) (volume.restrict (Ioi (0 : ℝ))) := by
    filter_upwards [] with a
    dsimp [F]
    unfold euclideanGaussianPDFReal piGaussianPDFReal
    fun_prop
  have hF_int : Integrable (F 1) (volume.restrict (Ioi (0 : ℝ))) :=
    integrable_euclidean_clockHeat (by norm_num) hx
  have hF'_meas : AEStronglyMeasurable (F' 1) (volume.restrict (Ioi (0 : ℝ))) := by
    dsimp [F', F]
    unfold euclideanGaussianPDFReal piGaussianPDFReal
    fun_prop
  have hbound : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      ∀ a ∈ Ioo (1 / 2 : ℝ) (3 / 2), ‖F' a t‖ ≤ ‖F' (1 / 2) t‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    intro a ha
    have htpos : 0 < t := mem_Ioi.mp ht
    simp only [F', F, norm_mul, norm_neg, Real.norm_of_nonneg htpos.le,
      Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le
        (euclideanGaussianPDFReal_nonneg _ _))]
    apply mul_le_mul_of_nonneg_left _ htpos.le
    apply mul_le_mul_of_nonneg_right _ (euclideanGaussianPDFReal_nonneg _ _)
    apply Real.exp_le_exp.mpr
    have hmul := mul_lt_mul_of_pos_right ha.1 htpos
    linarith
  have hbound_int : Integrable (fun t => ‖F' (1 / 2) t‖)
      (volume.restrict (Ioi (0 : ℝ))) := by
    exact (integrable_euclidean_clockHeat_rateDeriv
      (a := (1 / 2 : ℝ)) (by norm_num) hx).norm
  have hdiff : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      ∀ a ∈ Ioo (1 / 2 : ℝ) (3 / 2), HasDerivAt (fun b => F b t) (F' a t) a := by
    filter_upwards [] with t
    intro a _ha
    have hr : HasDerivAt (fun b : ℝ => -(b * t)) (-t) a := by
      convert (hasDerivAt_id a).neg.mul_const t using 1
      · funext b
        simp only [id_eq, Pi.neg_apply]
        ring_nf
      · ring_nf
    have hreal := hr.exp.mul_const (euclideanGaussianPDFReal t.toNNReal x)
    dsimp [F, F']
    convert hreal using 1
    ring_nf
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int
    hF'_meas hbound hbound_int hdiff).2

/-- The higher-dimensional real resolvent density differentiates in its
stopping rate to minus the real Gamma(2,1)-timed heat integral. -/
theorem hasDerivAt_realEuclideanBrownianResolventDensity_rate
    {ι : Type*} [Fintype ι] {x : EuclideanSpace ℝ ι} (hx : x ≠ 0) :
    HasDerivAt (fun a => realEuclideanBrownianResolventDensity a x)
      (-realEuclideanGammaTwoGaussianDensity x) 1 := by
  have h := hasDerivAt_integral_euclidean_clockHeat hx
  unfold realEuclideanBrownianResolventDensity realEuclideanGammaTwoGaussianDensity
  convert h using 1
  rw [← integral_neg]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _ht
  ring_nf

/-- **Pointwise higher-dimensional form of the Brownian clock derivative in
I.5.43.** At any nonzero spatial point, differentiating at `λ = 1` gives twice
the actual Gamma(2,1)-timed heat integral. -/
theorem hasDerivAt_realEuclideanBrownianResolventDensity_inv_sq
    {ι : Type*} [Fintype ι] {x : EuclideanSpace ℝ ι} (hx : x ≠ 0) :
    HasDerivAt (fun lam : ℝ => realEuclideanBrownianResolventDensity (lam ^ 2)⁻¹ x)
      (2 * realEuclideanGammaTwoGaussianDensity x) 1 := by
  have hsq : HasDerivAt (fun lam : ℝ => lam ^ 2) 2 1 := by
    convert (hasDerivAt_id (1 : ℝ)).pow 2 using 1
    · ext lam
      rfl
    · norm_num
  have hinvsq : HasDerivAt (fun lam : ℝ => (lam ^ 2)⁻¹) (-2) 1 := by
    convert hsq.inv (by norm_num : (1 : ℝ) ^ 2 ≠ 0) using 1
    norm_num
  have hrate : HasDerivAt (fun a => realEuclideanBrownianResolventDensity a x)
      (-realEuclideanGammaTwoGaussianDensity x) ((1 : ℝ) ^ 2)⁻¹ := by
    norm_num
    exact hasDerivAt_realEuclideanBrownianResolventDensity_rate hx
  have hcomp := hrate.comp 1 hinvsq
  convert hcomp using 1
  · ext lam
    rfl
  · ring_nf

/-- The Gamma(2,1) heat integrand is integrable at every nonzero point. -/
lemma integrable_realEuclideanGammaTwoHeat {ι : Type*} [Fintype ι]
    {x : EuclideanSpace ℝ ι} (hx : x ≠ 0) :
    IntegrableOn (fun t : ℝ => (t * Real.exp (-t)) *
      euclideanGaussianPDFReal t.toNNReal x) (Ioi (0 : ℝ)) := by
  have h := (integrable_euclidean_clockHeat_rateDeriv (a := (1 : ℝ))
    (by norm_num) hx).neg
  apply h.congr
  filter_upwards [] with t
  simp only [Pi.neg_apply, one_mul]
  ring_nf

lemma realEuclideanGammaTwoGaussianDensity_nonneg {ι : Type*} [Fintype ι]
    (x : EuclideanSpace ℝ ι) : 0 ≤ realEuclideanGammaTwoGaussianDensity x := by
  unfold realEuclideanGammaTwoGaussianDensity
  exact setIntegral_nonneg measurableSet_Ioi fun t ht =>
    mul_nonneg (mul_nonneg ht.le (Real.exp_pos _).le)
      (euclideanGaussianPDFReal_nonneg _ _)

/-- Pointwise `ofReal` bridge from the real Gamma(2,1) heat integral to the
actual ENNReal stopped density. -/
lemma ofReal_realEuclideanGammaTwoGaussianDensity {ι : Type*} [Fintype ι]
    {x : EuclideanSpace ℝ ι} (hx : x ≠ 0) :
    ENNReal.ofReal (realEuclideanGammaTwoGaussianDensity x) =
      euclideanGaussianTimeMixtureDensity gammaTwoTime x := by
  rw [realEuclideanGammaTwoGaussianDensity, ofReal_integral_eq_lintegral_ofReal
    (integrable_realEuclideanGammaTwoHeat hx)]
  · unfold euclideanGaussianTimeMixtureDensity gammaTwoTime
    rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop)
      (measurable_euclideanGaussianPDF_toNNReal_time x)]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simp only [Pi.mul_apply, euclideanGaussianPDF]
    rw [← ENNReal.ofReal_mul (mul_nonneg ht.le (Real.exp_pos _).le)]
  · exact ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
      mul_nonneg (mul_nonneg ht.le (Real.exp_pos _).le)
        (euclideanGaussianPDFReal_nonneg _ _)

/-- The real Gamma density is the `toReal` of the actual pointwise Euclidean
stopped self-convolution at every nonzero spatial point. -/
theorem realEuclideanGammaTwoGaussianDensity_eq_toReal_lconvolution
    {ι : Type*} [Fintype ι] {x : EuclideanSpace ℝ ι} (hx : x ≠ 0) :
    realEuclideanGammaTwoGaussianDensity x =
      ((euclideanGaussianTimeMixtureDensity (brownianResolventTime 1) ⋆ₗ
        euclideanGaussianTimeMixtureDensity (brownianResolventTime 1)) x).toReal := by
  rw [unitEuclideanBrownianDensity_self_lconvolution_gammaTwo,
    ← ofReal_realEuclideanGammaTwoGaussianDensity hx,
    ENNReal.toReal_ofReal (realEuclideanGammaTwoGaussianDensity_nonneg x)]

/-- Exact higher-dimensional self-convolution form of the Brownian part of
I.5.43, pointwise for every `x ≠ 0`. -/
theorem hasDerivAt_realEuclideanBrownianResolventDensity_inv_sq_toReal_lconvolution
    {ι : Type*} [Fintype ι] {x : EuclideanSpace ℝ ι} (hx : x ≠ 0) :
    HasDerivAt (fun lam : ℝ => realEuclideanBrownianResolventDensity (lam ^ 2)⁻¹ x)
      (2 * ((euclideanGaussianTimeMixtureDensity (brownianResolventTime 1) ⋆ₗ
        euclideanGaussianTimeMixtureDensity (brownianResolventTime 1)) x).toReal) 1 := by
  simpa only [realEuclideanGammaTwoGaussianDensity_eq_toReal_lconvolution hx] using
    hasDerivAt_realEuclideanBrownianResolventDensity_inv_sq hx

#print axioms inv_pow_mul_exp_neg_div_le
#print axioms rpow_mul_exp_neg_div_bound
#print axioms integrableOn_rpow_mul_exp_neg_mul_exp_neg_div
#print axioms euclideanGaussianPDFReal_toNNReal_eq
#print axioms integral_piGaussianPDFReal_mul
#print axioms integral_euclideanGaussianPDFReal_mul
#print axioms integrable_piGaussianPDFReal_convolution_integrand
#print axioms integrable_euclideanGaussianPDFReal_convolution_integrand
#print axioms ofReal_integral_euclideanGaussianPDFReal_mul
#print axioms euclideanGaussianPDF_lconvolution
#print axioms realEuclideanBrownianResolventDensity
#print axioms realEuclideanGammaTwoGaussianDensity
#print axioms integrable_euclidean_clockHeat
#print axioms integrable_euclidean_clockHeat_rateDeriv
#print axioms measurable_euclideanGaussianPDF_toNNReal_time
#print axioms euclideanGaussianTimeMixtureDensity_lconvolution_doubleIntegral
#print axioms euclideanGaussianTimeMixtureDensity_conv
#print axioms euclideanGaussianTimeMixtureDensity_lconvolution
#print axioms unitEuclideanBrownianDensity_self_lconvolution
#print axioms unitEuclideanBrownianDensity_self_lconvolution_gammaTwo
#print axioms hasDerivAt_integral_euclidean_clockHeat
#print axioms hasDerivAt_realEuclideanBrownianResolventDensity_rate
#print axioms hasDerivAt_realEuclideanBrownianResolventDensity_inv_sq
#print axioms integrable_realEuclideanGammaTwoHeat
#print axioms realEuclideanGammaTwoGaussianDensity_nonneg
#print axioms ofReal_realEuclideanGammaTwoGaussianDensity
#print axioms realEuclideanGammaTwoGaussianDensity_eq_toReal_lconvolution
#print axioms hasDerivAt_realEuclideanBrownianResolventDensity_inv_sq_toReal_lconvolution

end PercLib.CriticalLRP.LevyAnalysis
