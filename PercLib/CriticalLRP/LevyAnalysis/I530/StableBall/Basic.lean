/- Direction C, I.5.30: Gamma-clock and stopped-ball transition identities. -/
module

public import PercLib.CriticalLRP.LevyAnalysis.I530.StableBall.Defs
public import PercLib.CriticalLRP.LevyAnalysis.I530.ReplacedIntegrability

/-! Gamma-clock and stopped-ball transition identities for direction C of I.5.30. -/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Metric Set Filter ProbabilityTheory
open Module Complex
open PercLib.CriticalLRP.TreeRecurrence
open scoped ENNReal NNReal Topology Pointwise BigOperators ProbabilityTheory Convolution

namespace PercLib.CriticalLRP.LevyAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- Evaluation of the product-kernel construction is literally `1_B * p_t`. -/
theorem piOneBallTransitionKernel_apply (μ : Measure E) [μ.IsAddHaarMeasure]
    {α : ℝ} (hα : 0 < α) (hα2 : α < 2) (t : ℝ) :
    piOneBallTransitionKernel μ hα hα2 t =
      addConv (μ.restrict (Metric.closedBall (0 : E) 1))
        (piOneTransition μ hα hα2 t.toNNReal : Measure E) := by
  let _ : IsFiniteMeasure (μ.restrict (Metric.closedBall (0 : E) 1)) := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact measure_closedBall_lt_top⟩
  rw [piOneBallTransitionKernel, Kernel.map_apply _ measurable_add,
    Kernel.prod_apply, piOneKernel_apply]
  rfl

/-- The normalized unit-ball hypothesis makes the constructed time kernel Markov. -/
theorem isMarkovKernel_piOneBallTransitionKernel (μ : Measure E)
    [μ.IsAddHaarMeasure] {α : ℝ} (hα : 0 < α) (hα2 : α < 2)
    (hball : μ (Metric.closedBall (0 : E) 1) = 1) :
    IsMarkovKernel (piOneBallTransitionKernel μ hα hα2) := by
  let _ : IsProbabilityMeasure (μ.restrict (Metric.closedBall (0 : E) 1)) := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, hball]⟩
  unfold piOneBallTransitionKernel
  exact Kernel.IsMarkovKernel.map _ measurable_add

/-- The Gamma(2,1) mixture is a probability measure when the unit ball has
unit mass. -/
theorem isProbabilityMeasure_piOneGammaTwoBallMeasure (μ : Measure E)
    [μ.IsAddHaarMeasure] {α : ℝ} (hα : 0 < α) (hα2 : α < 2)
    (hball : μ (Metric.closedBall (0 : E) 1) = 1) :
    IsProbabilityMeasure (piOneGammaTwoBallMeasure μ hα hα2) := by
  let _ := isMarkovKernel_piOneBallTransitionKernel μ hα hα2 hball
  apply isProbabilityMeasure_bind (Kernel.measurable _).aemeasurable
  exact ae_of_all _ fun _ => inferInstance

/-- Real-valued integration against the actual Gamma(2,1) time law. -/
lemma integral_gammaTwoTime_real (f : ℝ → ℝ) :
    ∫ t, f t ∂gammaTwoTime =
      ∫ t in Set.Ioi (0 : ℝ), (t * Real.exp (-t)) * f t := by
  rw [gammaTwoTime, integral_withDensity_eq_integral_toReal_smul
    (by fun_prop) (Eventually.of_forall fun t => ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  rw [ENNReal.toReal_ofReal (mul_nonneg ht.le (Real.exp_pos _).le), smul_eq_mul]

/-- The characteristic function of the Gamma(2,1) stopped unit-ball mixture is
`charFun B / (1 + ψ)^2`. -/
theorem charFun_piOneGammaTwoBallMeasure (μ : Measure E) [μ.IsAddHaarMeasure]
    {α : ℝ} (hα : 0 < α) (hα2 : α < 2)
    (hball : μ (Metric.closedBall (0 : E) 1) = 1) (u : E) :
    charFun (piOneGammaTwoBallMeasure μ hα hα2) u =
      charFun (μ.restrict (Metric.closedBall (0 : E) 1)) u *
        (((1 + levyPsi (PiOne α μ) u : ℝ) : ℂ)⁻¹ ^ 2) := by
  let _ : IsProbabilityMeasure (μ.restrict (Metric.closedBall (0 : E) 1)) := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, hball]⟩
  let _ := isMarkovKernel_piOneBallTransitionKernel μ hα hα2 hball
  rw [piOneGammaTwoBallMeasure,
    charFun_comp_probability gammaTwoTime (piOneBallTransitionKernel μ hα hα2) u]
  have htime : (fun t => charFun (piOneBallTransitionKernel μ hα hα2 t) u) =
      fun t => charFun (μ.restrict (Metric.closedBall (0 : E) 1)) u *
        charFun (piOneTransition μ hα hα2 t.toNNReal : Measure E) u := by
    funext t
    rw [piOneBallTransitionKernel_apply, charFun_addConv]
  rw [htime, integral_gammaTwoTime]
  let A : ℝ := 1 + levyPsi (PiOne α μ) u
  have hA : 0 < A := add_pos_of_pos_of_nonneg one_pos (levyPsi_nonneg _ _)
  have hcombine : ∀ t ∈ Set.Ioi (0 : ℝ),
      ((t * Real.exp (-t) : ℝ) : ℂ) *
        (charFun (μ.restrict (Metric.closedBall (0 : E) 1)) u *
          charFun (piOneTransition μ hα hα2 t.toNNReal : Measure E) u) =
      charFun (μ.restrict (Metric.closedBall (0 : E) 1)) u *
        (((t * Real.exp (-(A * t))) : ℝ) : ℂ) := by
    intro t ht
    rw [charFun_piOneTransition]
    have htC : (t.toNNReal : ℂ) = (t : ℂ) := by
      exact_mod_cast Real.coe_toNNReal t ht.le
    have hexp : Complex.exp (-(t.toNNReal : ℂ) * (levyPsi (PiOne α μ) u : ℂ)) =
        ((Real.exp (-(t * levyPsi (PiOne α μ) u)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]
      congr 1
      rw [htC]
      push_cast
      ring
    rw [hexp]
    have hclock : Real.exp (-t) * Real.exp (-(t * levyPsi (PiOne α μ) u)) =
        Real.exp (-(A * t)) := by
      rw [← Real.exp_add]
      congr 1
      dsimp [A]
      ring
    calc
      ((t * Real.exp (-t) : ℝ) : ℂ) *
          (charFun (μ.restrict (Metric.closedBall (0 : E) 1)) u *
            ((Real.exp (-(t * levyPsi (PiOne α μ) u)) : ℝ) : ℂ)) =
          charFun (μ.restrict (Metric.closedBall (0 : E) 1)) u *
            (t : ℂ) * (((Real.exp (-t) *
              Real.exp (-(t * levyPsi (PiOne α μ) u))) : ℝ) : ℂ) := by
                push_cast
                ring
      _ = charFun (μ.restrict (Metric.closedBall (0 : E) 1)) u *
          (t : ℂ) * ((Real.exp (-(A * t)) : ℝ) : ℂ) := by rw [hclock]
      _ = charFun (μ.restrict (Metric.closedBall (0 : E) 1)) u *
          (((t * Real.exp (-(A * t))) : ℝ) : ℂ) := by
            push_cast
            ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcombine, integral_const_mul]
  have hreal : ∫ t in Set.Ioi (0 : ℝ), t * Real.exp (-(A * t)) = (1 / A) ^ 2 := by
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (2 : ℝ)) (r := A)
      (by norm_num) hA
    norm_num [Real.rpow_one, Real.Gamma_two] at h
    simpa only [one_div, inv_pow] using h
  have hcast := integral_ofReal (𝕜 := ℂ)
    (μ := volume.restrict (Set.Ioi (0 : ℝ)))
    (f := fun t => t * Real.exp (-(A * t)))
  apply congrArg (fun z : ℂ =>
    charFun (μ.restrict (Metric.closedBall (0 : E) 1)) u * z)
  calc
    (∫ t in Set.Ioi (0 : ℝ), (((t * Real.exp (-(A * t))) : ℝ) : ℂ)) =
        (((∫ t in Set.Ioi (0 : ℝ), t * Real.exp (-(A * t))) : ℝ) : ℂ) := hcast
    _ = (((1 / A) ^ 2 : ℝ) : ℂ) := congrArg (fun r : ℝ => ((r : ℂ))) hreal
    _ = (((A : ℝ) : ℂ)⁻¹ ^ 2) := by
      rw [one_div, inv_pow]
      push_cast
      rw [inv_pow]
    _ = (((1 + levyPsi (PiOne α μ) u : ℝ) : ℂ)⁻¹ ^ 2) := rfl

/-- The Gamma(2,1) stopped-ball mixture is exactly the stopped/ball/stopped
convolution appearing in the stable half of (I.5.43). -/
theorem piOneGammaTwoBallMeasure_eq_stopped_conv (μ : Measure E)
    [μ.IsAddHaarMeasure] {α : ℝ} (hα : 0 < α) (hα2 : α < 2)
    (hball : μ (Metric.closedBall (0 : E) 1) = 1) :
    piOneGammaTwoBallMeasure μ hα hα2 =
      addConv (μ.restrict (Metric.closedBall (0 : E) 1))
        (addConv (piOneStoppedMeasure μ hα hα2) (piOneStoppedMeasure μ hα hα2)) := by
  let _ := isProbabilityMeasure_piOneGammaTwoBallMeasure μ hα hα2 hball
  let _ : IsFiniteMeasure (μ.restrict (Metric.closedBall (0 : E) 1)) := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, hball]
    exact ENNReal.one_lt_top⟩
  apply Measure.ext_of_charFun
  funext u
  rw [charFun_piOneGammaTwoBallMeasure μ hα hα2 hball, charFun_addConv,
    charFun_addConv, charFun_piOneStoppedMeasure]
  ring

/-- The canonical ball-smoothed Fourier density represents the same measure as
its defining transition kernel. -/
theorem withDensity_piOneBallFourierDensity (μ : Measure E) [μ.IsAddHaarMeasure]
    {α : ℝ} (hα : 0 < α) (hα2 : α < 2)
    (hball : μ (Metric.closedBall (0 : E) 1) = 1) {t : ℝ≥0} (ht : 0 < t) :
    volume.withDensity (fun x => ENNReal.ofReal
      (piOneBallFourierDensity μ hα hα2 t x)) =
      addConv (μ.restrict (Metric.closedBall (0 : E) 1))
        (piOneTransition μ hα hα2 t : Measure E) := by
  let _ : IsProbabilityMeasure (μ.restrict (Metric.closedBall (0 : E) 1)) := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, hball]⟩
  apply withDensity_fourierCandidateDensity_re
  exact integrable_charFun_piOneBall μ hα hα2 hball ht

/-- Joint measurability of the stopped-ball Fourier representative on real time
and space. The derivative formula supplies the positive-time representative;
no separately chosen RN representatives are glued together. -/
theorem measurable_piOneBallFourierJointDensity (μ : Measure E)
    [μ.IsAddHaarMeasure] {α : ℝ} (hα : 0 < α) (hα2 : α < 2)
    (hball : μ (Metric.closedBall (0 : E) 1) = 1) :
    Measurable (Function.uncurry (piOneBallFourierJointDensity μ hα hα2)) := by
  have hD : Measurable (Function.uncurry
      (killedPiLamFourierDerivative μ hα hα2)) :=
    (stronglyMeasurable_killedPiLamFourierDerivative_uncurry μ hα hα2).measurable
  have hscalar : Measurable (fun z : ℝ × E =>
      (α * (z.1 * Real.exp (-z.1)))⁻¹ * killedPiLamFourierDerivative μ hα hα2 z.1 z.2) :=
    (by fun_prop : Measurable fun z : ℝ × E => α * (z.1 * Real.exp (-z.1))).inv.mul hD
  have hIte : Measurable (fun z : ℝ × E =>
      if 0 < z.1 then ENNReal.ofReal
        ((α * (z.1 * Real.exp (-z.1)))⁻¹ *
          killedPiLamFourierDerivative μ hα hα2 z.1 z.2) else 0) :=
    Measurable.ite (measurableSet_lt measurable_const measurable_fst)
      hscalar.ennreal_ofReal measurable_const
  have heq : Function.uncurry (piOneBallFourierJointDensity μ hα hα2) =
      (fun z : ℝ × E => if 0 < z.1 then ENNReal.ofReal
        ((α * (z.1 * Real.exp (-z.1)))⁻¹ *
          killedPiLamFourierDerivative μ hα hα2 z.1 z.2) else 0) := by
    funext z
    by_cases ht : 0 < z.1
    · simp only [piOneBallFourierJointDensity, Function.uncurry, ht, ite_true]
      rw [killedPiLamFourierDerivative_eq_gamma μ hα hα2 hball ht]
      have hc : α * (z.1 * Real.exp (-z.1)) ≠ 0 :=
        mul_ne_zero hα.ne' (mul_ne_zero ht.ne' (Real.exp_ne_zero _))
      congr 1
      field_simp
    · simp [Function.uncurry, piOneBallFourierJointDensity, ht]
  rw [heq]
  exact hIte

/-- The measure with the actual time-integrated Fourier derivative as density
is exactly `α` times the Gamma(2,1) stopped-ball law. This is an identity of
finite nonnegative measures, not a merely formal differentiation schema. -/
theorem withDensity_piOneStoppedFourierDerivative (μ : Measure E)
    [μ.IsAddHaarMeasure] {α : ℝ} (hα : 0 < α) (hα2 : α < 2)
    (hball : μ (Metric.closedBall (0 : E) 1) = 1) :
    volume.withDensity (fun x => ENNReal.ofReal
      (piOneStoppedFourierDerivative μ hα hα2 x)) =
        ENNReal.ofReal α • piOneGammaTwoBallMeasure μ hα hα2 := by
  let _ : IsProbabilityMeasure (μ.restrict (Metric.closedBall (0 : E) 1)) := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, hball]⟩
  let ν : ℝ → Measure E := piOneBallTransitionKernel μ hα hα2
  let f : ℝ → E → ℝ≥0∞ := piOneBallFourierJointDensity μ hα hα2
  have hν : AEMeasurable ν gammaTwoTime := (Kernel.measurable _).aemeasurable
  have hf : Measurable (Function.uncurry f) :=
    measurable_piOneBallFourierJointDensity μ hα hα2 hball
  have hrepr : ∀ᵐ t ∂gammaTwoTime, volume.withDensity (f t) = ν t := by
    filter_upwards [ae_pos_gammaTwoTime] with t ht
    have htNN : 0 < t.toNNReal := Real.toNNReal_pos.mpr ht
    have hfpos : f t = fun x => ENNReal.ofReal
        (piOneBallFourierDensity μ hα hα2 t.toNNReal x) := by
      funext x
      simp [f, piOneBallFourierJointDensity, ht]
    rw [hfpos, withDensity_piOneBallFourierDensity μ hα hα2 hball htNN]
    exact (piOneBallTransitionKernel_apply μ hα hα2 t).symm
  have hmix := withDensity_mixtureDensity_eq_bind gammaTwoTime volume ν hν f hf hrepr
  have hjoin := (integrable_killedPiLamFourierDerivative_timeSpace
    μ hα hα2 hball).prod_left_ae
  have hfun : (fun x => ENNReal.ofReal (piOneStoppedFourierDerivative μ hα hα2 x)) =ᵐ[volume]
      fun x => ENNReal.ofReal α * mixtureDensity gammaTwoTime f x := by
    filter_upwards [hjoin] with x hx
    have hxD : Integrable (fun t => killedPiLamFourierDerivative μ hα hα2 t x)
        (volume.restrict (Set.Ioi (0 : ℝ))) := by
      simpa only [Function.uncurry] using hx
    let b : ℝ → ℝ := fun t => piOneBallFourierDensity μ hα hα2 t.toNNReal x
    have hb : Integrable b gammaTwoTime := by
      rw [gammaTwoTime, integrable_withDensity_iff_integrable_smul'
        (by fun_prop) (ae_of_all _ fun t => ENNReal.ofReal_lt_top)]
      apply (hxD.const_mul α⁻¹).congr
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [ENNReal.toReal_ofReal (mul_nonneg ht.le (Real.exp_pos _).le), smul_eq_mul,
        killedPiLamFourierDerivative_eq_gamma μ hα hα2 hball ht]
      dsimp [b]
      field_simp
    have hb0 : ∀ᵐ t ∂gammaTwoTime, 0 ≤ b t := by
      filter_upwards [ae_pos_gammaTwoTime] with t ht
      exact fourierCandidateDensity_re_nonneg _
        (integrable_charFun_piOneBall μ hα hα2 hball (Real.toNNReal_pos.mpr ht)) x
    have hint : piOneStoppedFourierDerivative μ hα hα2 x = α * ∫ t, b t ∂gammaTwoTime := by
      rw [piOneStoppedFourierDerivative, integral_gammaTwoTime_real, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      simpa only [b, mul_assoc] using
        killedPiLamFourierDerivative_eq_gamma μ hα hα2 hball ht x
    calc
      ENNReal.ofReal (piOneStoppedFourierDerivative μ hα hα2 x) =
          ENNReal.ofReal (α * ∫ t, b t ∂gammaTwoTime) := congrArg ENNReal.ofReal hint
      _ = ENNReal.ofReal α * ENNReal.ofReal (∫ t, b t ∂gammaTwoTime) :=
          ENNReal.ofReal_mul hα.le
      _ = ENNReal.ofReal α * ∫⁻ t, ENNReal.ofReal (b t) ∂gammaTwoTime := by
          rw [ofReal_integral_eq_lintegral_ofReal hb hb0]
      _ = ENNReal.ofReal α * ∫⁻ t, f t x ∂gammaTwoTime := by
          congr 1
          apply lintegral_congr_ae
          filter_upwards [ae_pos_gammaTwoTime] with t ht
          simp [f, piOneBallFourierJointDensity, ht, b]
      _ = ENNReal.ofReal α * mixtureDensity gammaTwoTime f x := rfl
  calc
    volume.withDensity (fun x => ENNReal.ofReal
        (piOneStoppedFourierDerivative μ hα hα2 x)) =
      volume.withDensity (fun x => ENNReal.ofReal α * mixtureDensity gammaTwoTime f x) :=
        withDensity_congr_ae hfun
    _ = ENNReal.ofReal α • volume.withDensity (mixtureDensity gammaTwoTime f) := by
      exact withDensity_smul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal α • gammaTwoTime.bind ν := congrArg (fun m : Measure E =>
      ENNReal.ofReal α • m) hmix
    _ = ENNReal.ofReal α • piOneGammaTwoBallMeasure μ hα hα2 := rfl

/-- Reassociation inside the genuine convolution identifies the Gamma clock
with the source-ordered stopped/ball/stopped measure. -/
theorem piOneGammaTwoBallMeasure_eq_source_conv (μ : Measure E)
    [μ.IsAddHaarMeasure] {α : ℝ} (hα : 0 < α) (hα2 : α < 2)
    (hball : μ (Metric.closedBall (0 : E) 1) = 1) :
    piOneGammaTwoBallMeasure μ hα hα2 =
      addConv (addConv (piOneStoppedMeasure μ hα hα2)
        (μ.restrict (Metric.closedBall (0 : E) 1))) (piOneStoppedMeasure μ hα hα2) := by
  let _ := isProbabilityMeasure_piOneGammaTwoBallMeasure μ hα hα2 hball
  let _ : IsFiniteMeasure (μ.restrict (Metric.closedBall (0 : E) 1)) := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, hball]
    exact ENNReal.one_lt_top⟩
  apply Measure.ext_of_charFun
  funext u
  rw [charFun_piOneGammaTwoBallMeasure μ hα hα2 hball, charFun_addConv,
    charFun_addConv, charFun_piOneStoppedMeasure]
  ring

/-- Measure form of the time-integrated stable derivative, with the factors in
the exact order consumed by the source tree recurrence. -/
theorem withDensity_piOneStoppedFourierDerivative_eq_source_measure
    (μ : Measure E) [μ.IsAddHaarMeasure] {α : ℝ} (hα : 0 < α) (hα2 : α < 2)
    (hball : μ (Metric.closedBall (0 : E) 1) = 1) :
    volume.withDensity (fun x => ENNReal.ofReal
      (piOneStoppedFourierDerivative μ hα hα2 x)) =
        ENNReal.ofReal α • addConv (addConv (piOneStoppedMeasure μ hα hα2)
          (μ.restrict (Metric.closedBall (0 : E) 1))) (piOneStoppedMeasure μ hα hα2) := by
  rw [withDensity_piOneStoppedFourierDerivative μ hα hα2 hball,
    piOneGammaTwoBallMeasure_eq_source_conv μ hα hα2 hball]

/-- Nonnegative `L¹` Tonelli converts an arbitrary pair of real convolution
factors to the `ENNReal` convolution almost everywhere. -/
theorem ofReal_treeConv_pair_ae {E : Type*} [NormedAddCommGroup E]
    [MeasureSpace E] [BorelSpace E] [MeasurableAdd₂ E] [MeasurableNeg E]
    [(volume : Measure E).IsAddHaarMeasure] [SigmaFinite (volume : Measure E)]
    {f g : E → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (hf : Integrable f volume) (hg : Integrable g volume) :
    (fun x => ENNReal.ofReal (conv volume f g x)) =ᵐ[volume]
      ((fun x => ENNReal.ofReal (g x)) ⋆ₗ (fun x => ENNReal.ofReal (f x))) := by
  have hex : ∀ᵐ x : E ∂volume, Integrable (fun y => f (x - y) * g y) volume := by
    have h := hg.ae_convolution_exists (ContinuousLinearMap.lsmul ℝ ℝ) hf
    filter_upwards [h] with x hx
    have hx' : Integrable (fun y => g y * f (x - y)) volume := by
      simpa only [ConvolutionExistsAt, ContinuousLinearMap.lsmul_apply,
        smul_eq_mul] using hx
    exact hx'.congr (ae_of_all _ fun y => mul_comm _ _)
  filter_upwards [hex] with x hx
  unfold conv
  rw [ofReal_integral_eq_lintegral_ofReal hx]
  · unfold lconvolution
    apply lintegral_congr
    intro y
    rw [ENNReal.ofReal_mul (hf0 _), show -y + x = x - y by abel, mul_comm]
  · exact ae_of_all _ fun y => mul_nonneg (hf0 _) (hg0 _)

/-- Density form of the preceding real/nonnegative convolution conversion. -/
theorem withDensity_treeConv_pair {E : Type*} [NormedAddCommGroup E]
    [MeasureSpace E] [BorelSpace E] [MeasurableAdd₂ E] [MeasurableNeg E]
    [(volume : Measure E).IsAddHaarMeasure] [SigmaFinite (volume : Measure E)]
    {f g : E → ℝ} (hfm : Measurable f) (hgm : Measurable g)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (hf : Integrable f volume) (hg : Integrable g volume) :
    volume.withDensity (fun x => ENNReal.ofReal (conv volume f g x)) =
      (volume.withDensity (fun x => ENNReal.ofReal (f x))) ∗
        (volume.withDensity (fun x => ENNReal.ofReal (g x))) := by
  rw [Measure.conv_comm (volume.withDensity (fun x => ENNReal.ofReal (f x)))
      (volume.withDensity (fun x => ENNReal.ofReal (g x))),
    conv_withDensity_eq_lconvolution hgm.ennreal_ofReal hfm.ennreal_ofReal]
  exact withDensity_congr_ae (ofReal_treeConv_pair_ae hf0 hg0 hf hg)

/-- The real closed-unit-ball indicator is a density of restricted Haar measure. -/
theorem withDensity_unitBallIndicator {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasureSpace E] [BorelSpace E] :
    volume.withDensity (fun x => ENNReal.ofReal (unitBallIndicator (E := E) x)) =
      volume.restrict (Metric.closedBall (0 : E) 1) := by
  have heq : (fun x => ENNReal.ofReal (unitBallIndicator (E := E) x)) =
      (Metric.closedBall (0 : E) 1).indicator (1 : E → ℝ≥0∞) := by
    funext x
    by_cases hx : x ∈ Metric.closedBall (0 : E) 1
    · have hnorm : ‖x‖ ≤ 1 := by simpa using hx
      simp [unitBallIndicator, hx, hnorm]
    · have hnorm : ¬ ‖x‖ ≤ 1 := by simpa using hx
      simp [unitBallIndicator, hx, hnorm]
  rw [heq, withDensity_indicator_one measurableSet_closedBall]

/-- The actual stopped `κ * 1_B * κ` kernel is a Haar density of the same
stopped/ball/stopped law identified by the Gamma(2,1) characteristic function. -/
theorem withDensity_stoppedKernel_convBall
    {α : ℝ} (hα : 0 < α) (hα2 : α < 2) :
    volume.withDensity (fun x => ENNReal.ofReal
      (conv volume (conv volume (piLamStoppedFourierDensity (volume : Measure E) hα hα2 1)
        unitBallIndicator) (piLamStoppedFourierDensity (volume : Measure E) hα hα2 1) x)) =
      addConv (addConv (piOneStoppedMeasure (volume : Measure E) hα hα2)
        (volume.restrict (Metric.closedBall (0 : E) 1)))
          (piOneStoppedMeasure (volume : Measure E) hα hα2) := by
  let K : E → ℝ := piLamStoppedFourierDensity volume hα hα2 1
  let b : E → ℝ := unitBallIndicator
  have hKm : Measurable K := measurable_piLamStoppedFourierDensity volume hα hα2 one_pos
  have hK0 : ∀ x, 0 ≤ K x := piLamStoppedFourierDensity_nonneg volume hα hα2 one_pos
  have hKi : Integrable K volume := integrable_piLamStoppedFourierDensity volume hα hα2 one_pos
  have hbm : Measurable b := by
    unfold b unitBallIndicator
    exact Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
      measurable_const measurable_const
  have hb0 : ∀ x, 0 ≤ b x := by
    intro x
    unfold b unitBallIndicator
    split_ifs <;> norm_num
  have hbi : Integrable b volume := by
    simpa [b] using (integrable_unitBallIndicator_mul_exp (E := E) (0 : E))
  have hKw : Integrable (fun x => K x * Real.exp (inner ℝ x (0 : E))) volume := by
    simpa using hKi
  have hbw : Integrable (fun x => b x * Real.exp (inner ℝ x (0 : E))) volume := by
    simpa using hbi
  have hmidI : Integrable (conv volume K b) volume := by
    simpa using integrable_conv_mul_exp K b (0 : E) hKw hbw
  have hmidM : Measurable (conv volume K b) := measurable_conv _ _ hKm hbm
  have hmid0 : ∀ x, 0 ≤ conv volume K b x := conv_nonneg hK0 hb0
  rw [withDensity_treeConv_pair hmidM hKm hmid0 hK0 hmidI hKi,
    withDensity_treeConv_pair hKm hbm hK0 hb0 hKi hbi]
  change (volume.withDensity (fun x => ENNReal.ofReal (K x)) ∗
      volume.withDensity (fun x => ENNReal.ofReal (b x))) ∗
      volume.withDensity (fun x => ENNReal.ofReal (K x)) = _
  rw [show volume.withDensity (fun x => ENNReal.ofReal (K x)) =
      piOneStoppedMeasure volume hα hα2 from withDensity_piOneStoppedFourierDensity
        volume hα hα2]
  rw [show volume.withDensity (fun x => ENNReal.ofReal (b x)) =
      volume.restrict (Metric.closedBall (0 : E) 1) from withDensity_unitBallIndicator]
  rfl

/-- Joint measurability descends to the stopped explicit derivative. -/
theorem measurable_piOneStoppedFourierDerivative (μ : Measure E)
    [μ.IsAddHaarMeasure] {α : ℝ} (hα : 0 < α) (hα2 : α < 2) :
    Measurable (piOneStoppedFourierDerivative μ hα hα2) := by
  have hm : StronglyMeasurable (Function.uncurry
      (killedPiLamFourierDerivative μ hα hα2)) :=
    stronglyMeasurable_killedPiLamFourierDerivative_uncurry μ hα hα2
  exact hm.integral_prod_left'.measurable

/-- Nonnegativity of the explicit stopped derivative. -/
theorem piOneStoppedFourierDerivative_nonneg (μ : Measure E) [μ.IsAddHaarMeasure]
    {α : ℝ} (hα : 0 < α) (hα2 : α < 2)
    (hball : μ (Metric.closedBall (0 : E) 1) = 1) (x : E) :
    0 ≤ piOneStoppedFourierDerivative μ hα hα2 x := by
  unfold piOneStoppedFourierDerivative
  exact integral_nonneg fun t => killedPiLamFourierDerivative_nonneg μ hα hα2 hball t x

/-- **Integrated kernel identity, almost everywhere.** Under the paper's exact
unit-Lebesgue-ball normalization, the time-integrated explicit cutoff derivative
is `α(κ⋆1_B⋆κ)` almost everywhere. This theorem deliberately does not assert
pointwise off-diagonal regularity or the full tree recurrence. -/
theorem piOneStoppedFourierDerivative_eq_convBall_ae {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {α : ℝ} (hα : 0 < α) (hα2 : α < 2)
    (hball : volume (Metric.closedBall (0 : E) 1) = 1) :
    (fun (x : E) => piOneStoppedFourierDerivative volume hα hα2 x) =ᵐ[volume]
      fun (x : E) => α * conv volume (conv volume
        (piLamStoppedFourierDensity volume hα hα2 1) unitBallIndicator)
          (piLamStoppedFourierDensity volume hα hα2 1) x := by
  let K : E → ℝ := piLamStoppedFourierDensity volume hα hα2 1
  let R : E → ℝ := conv volume (conv volume K unitBallIndicator) K
  have hDmeasure := withDensity_piOneStoppedFourierDerivative_eq_source_measure
    volume hα hα2 hball
  have hRmeasure := withDensity_stoppedKernel_convBall (E := E) hα hα2
  rw [← hRmeasure] at hDmeasure
  have hscale : (fun x => ENNReal.ofReal α * ENNReal.ofReal (R x)) =
      fun x => ENNReal.ofReal (α * R x) := by
    funext x
    exact (ENNReal.ofReal_mul hα.le).symm
  have hK0 : ∀ x : E, 0 ≤ K x :=
    piLamStoppedFourierDensity_nonneg volume hα hα2 one_pos
  have hb0 : ∀ x : E, 0 ≤ unitBallIndicator x := by
    intro x
    unfold unitBallIndicator
    split_ifs <;> norm_num
  have hR0 : ∀ x, 0 ≤ R x := by
    intro x
    exact conv_nonneg (conv_nonneg hK0 hb0) hK0 x
  have hRm : Measurable R := by
    apply measurable_conv
    · apply measurable_conv
      · exact measurable_piLamStoppedFourierDensity volume hα hα2 one_pos
      · unfold unitBallIndicator
        exact Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
          measurable_const measurable_const
    · exact measurable_piLamStoppedFourierDensity volume hα hα2 one_pos
  have hscaled : volume.withDensity (fun x => ENNReal.ofReal
      (piOneStoppedFourierDerivative volume hα hα2 x)) =
      volume.withDensity (fun x => ENNReal.ofReal (α * R x)) := by
    calc
      _ = ENNReal.ofReal α • volume.withDensity (fun x => ENNReal.ofReal (R x)) := hDmeasure
      _ = volume.withDensity (fun x => ENNReal.ofReal α * ENNReal.ofReal (R x)) :=
        (withDensity_smul' _ _ ENNReal.ofReal_ne_top).symm
      _ = _ := by rw [hscale]
  have hae : (fun x => ENNReal.ofReal (piOneStoppedFourierDerivative volume hα hα2 x)) =ᵐ[volume]
      fun x => ENNReal.ofReal (α * R x) := by
    apply (withDensity_eq_iff_of_sigmaFinite
      (measurable_piOneStoppedFourierDerivative volume hα hα2).ennreal_ofReal.aemeasurable
      (measurable_const.mul hRm).ennreal_ofReal.aemeasurable).mp
    exact hscaled
  filter_upwards [hae] with x hx
  exact (ENNReal.ofReal_eq_ofReal_iff
    (piOneStoppedFourierDerivative_nonneg volume hα hα2 hball x)
    (mul_nonneg hα.le (hR0 x))).mp hx

/-- The actual global `L¹` cutoff derivative converges to the literal stable
replacement kernel `α(κ⋆1_B⋆κ)`. This strengthens the existing convergence to
`piOneStoppedFourierDerivative`; it is not a neighbourhood spatial dominant. -/
theorem tendsto_integral_norm_piLamStoppedFourierDensity_ratio_sub_convBall
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {α : ℝ} (hα : 0 < α) (hα2 : α < 2)
    (hball : volume (Metric.closedBall (0 : E) 1) = 1) :
    Tendsto (fun lam => ∫ x : E,
      ‖(piLamStoppedFourierDensity volume hα hα2 lam x -
        piLamStoppedFourierDensity volume hα hα2 1 x) / (lam - 1) -
        α * conv volume (conv volume
          (piLamStoppedFourierDensity volume hα hα2 1) unitBallIndicator)
            (piLamStoppedFourierDensity volume hα hα2 1) x‖)
      (𝓝[≠] 1) (𝓝 0) := by
  apply (tendsto_integral_norm_piLamStoppedFourierDensity_ratio_sub
    (volume : Measure E) hα hα2 hball).congr'
  filter_upwards with lam
  apply integral_congr_ae
  filter_upwards [piOneStoppedFourierDerivative_eq_convBall_ae hα hα2 hball] with x hx
  rw [hx]

end PercLib.CriticalLRP.LevyAnalysis

#print axioms PercLib.CriticalLRP.LevyAnalysis.piOneBallTransitionKernel_apply
#print axioms PercLib.CriticalLRP.LevyAnalysis.charFun_piOneGammaTwoBallMeasure
#print axioms PercLib.CriticalLRP.LevyAnalysis.piOneGammaTwoBallMeasure_eq_stopped_conv
#print axioms PercLib.CriticalLRP.LevyAnalysis.measurable_piOneBallFourierJointDensity
#print axioms PercLib.CriticalLRP.LevyAnalysis.withDensity_piOneStoppedFourierDerivative
#print axioms PercLib.CriticalLRP.LevyAnalysis.piOneGammaTwoBallMeasure_eq_source_conv
#print axioms
  PercLib.CriticalLRP.LevyAnalysis.withDensity_piOneStoppedFourierDerivative_eq_source_measure
#print axioms PercLib.CriticalLRP.LevyAnalysis.ofReal_treeConv_pair_ae
#print axioms PercLib.CriticalLRP.LevyAnalysis.withDensity_treeConv_pair
#print axioms PercLib.CriticalLRP.LevyAnalysis.withDensity_unitBallIndicator
#print axioms PercLib.CriticalLRP.LevyAnalysis.withDensity_stoppedKernel_convBall
#print axioms PercLib.CriticalLRP.LevyAnalysis.measurable_piOneStoppedFourierDerivative
#print axioms PercLib.CriticalLRP.LevyAnalysis.piOneStoppedFourierDerivative_nonneg
#print axioms PercLib.CriticalLRP.LevyAnalysis.piOneStoppedFourierDerivative_eq_convBall_ae
namespace PercLib.CriticalLRP.LevyAnalysis

#print axioms tendsto_integral_norm_piLamStoppedFourierDensity_ratio_sub_convBall

end PercLib.CriticalLRP.LevyAnalysis
