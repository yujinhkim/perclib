/-
Accepted and independently rebuilt from Ultramath `smx55p1yd`, member `m1`.
Production review base `deb0ac22d0d6f02ea59b04ca385bde26cf2a619c`;
current integration base `d815821c3bab8ba642a7df757c35b6f3bf54bcc9`.
Reviewed scratch sources in `.ultramath/smx55p1yd/m1/`.
-/

module

public import PercLib.CriticalLRP.LevyAnalysis.LevyTransition.Coercive.Integrability
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Measure-level Fourier inversion

Provenance: new packet for Ultramath `smx55p1yd`, member `m1`, against production
`deb0ac22d0d6f02ea59b04ca385bde26cf2a619c`. The imported `Coercive.Integrability` is the
accepted member-`m2` source, included unmodified in `deps/`.
Source comparison: this proves the fixed-time absolute-continuity step used for the stable
branch of Lemma I.5.17. It does not assemble the later dispersion mixture or the whole lemma.
The mathematical input is the standard inversion criterion for a finite measure with an
integrable characteristic function.
-/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Metric Set Filter ProbabilityTheory
open Module Complex
open scoped ENNReal NNReal Topology Pointwise BigOperators FourierTransform
open scoped RealInnerProductSpace SchwartzMap Convolution

namespace PercLib.CriticalLRP.LevyAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Frequencies rescaled to the `2 * π` convention of `Real.fourierIntegral`. -/
noncomputable def fourierRescaledCharFun (ν : Measure E) : E → ℂ := fun u =>
  charFun ν ((2 * Real.pi) • u)

/-- The continuous candidate furnished by the Fourier transform of the rescaled characteristic
function. Integrability of this candidate is proved separately, not built into its definition. -/
noncomputable def fourierCandidateDensity (ν : Measure E) : E → ℂ :=
  𝓕 (fourierRescaledCharFun ν)

section FiniteMeasure

variable (ν : Measure E) [IsFiniteMeasure ν]

theorem integrable_fourierRescaledCharFun (hν : Integrable (charFun ν) volume) :
    Integrable (fourierRescaledCharFun ν) volume := by
  exact hν.comp_smul (mul_ne_zero (by norm_num) Real.pi_ne_zero)

theorem continuous_fourierRescaledCharFun :
    Continuous (fourierRescaledCharFun (E := E) ν) := by
  exact continuous_charFun.comp (continuous_const_smul (2 * Real.pi))

/-- Fourier transforms of integrable functions are continuous, so the candidate density has a
canonical pointwise representative. -/
theorem continuous_fourierCandidateDensity
    (hν : Integrable (charFun ν) volume) :
    Continuous (fourierCandidateDensity (E := E) ν) := by
  exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ (integrable_fourierRescaledCharFun ν hν)

/-- A smooth bump, viewed as a complex Schwartz function. -/
noncomputable def contDiffBumpSchwartz {c : E} (b : ContDiffBump c) : 𝓢(E, ℂ) :=
  ((b.hasCompactSupport.comp_left (g := Complex.ofReal) Complex.ofReal_zero)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp b.contDiff)

@[simp] theorem contDiffBumpSchwartz_apply {c : E} (b : ContDiffBump c) (x : E) :
    contDiffBumpSchwartz b x = (b x : ℂ) := rfl

/-- Fubini against a Schwartz test identifies the candidate density without presupposing that
it is integrable. -/
theorem integral_schwartz_eq_integral_candidate
    (hν : Integrable (charFun ν) volume) (g : 𝓢(E, ℂ)) :
    ∫ x, g x ∂ν = ∫ x, g x * fourierCandidateDensity ν x ∂volume := by
  let ψ : E → ℂ := fourierRescaledCharFun ν
  let A : E × E → ℂ := fun z => Real.fourierChar (inner ℝ z.2 z.1) • (𝓕 (g : E → ℂ)) z.2
  have hψ : Integrable ψ volume := integrable_fourierRescaledCharFun ν hν
  have hbase : Integrable (fun z : E × E => (𝓕 (g : E → ℂ)) z.2)
      (ν.prod volume) := (𝓕 g).integrable.comp_snd ν
  have hA : Integrable A (ν.prod volume) := by
    apply hbase.mono
    · exact (Real.continuous_fourierChar.comp
        (continuous_inner.comp (continuous_snd.prodMk continuous_fst))).aestronglyMeasurable.smul
          hbase.aestronglyMeasurable
    · filter_upwards with z
      simp [A]
  have hgInv (x : E) :
      g x = ∫ u, Real.fourierChar (inner ℝ u x) • (𝓕 (g : E → ℂ)) u := by
    have h := g.continuous.fourierInv_fourier_eq g.integrable (𝓕 g).integrable
    rw [← Real.fourierInv_eq]
    exact (congrFun h x).symm
  calc
    ∫ x, g x ∂ν = ∫ x, ∫ u, A (x, u) ∂volume ∂ν := by
      apply integral_congr_ae
      filter_upwards with x
      exact hgInv x
    _ = ∫ u, ∫ x, A (x, u) ∂ν ∂volume := integral_integral_swap hA
    _ = ∫ u, (𝓕 (g : E → ℂ)) u * ψ u ∂volume := by
      apply integral_congr_ae
      filter_upwards with u
      simp only [A, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul,
        integral_mul_const]
      change (∫ x, cexp (↑(2 * Real.pi * inner ℝ u x) * I) ∂ν) * (𝓕 (g : E → ℂ)) u =
        (𝓕 (g : E → ℂ)) u * charFun ν ((2 * Real.pi) • u)
      rw [mul_comm]
      congr 1
      rw [charFun_apply]
      apply integral_congr_ae
      filter_upwards with x
      congr 2
      push_cast
      simp only [real_inner_smul_right, real_inner_comm]
      simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]
    _ = ∫ x, g x * fourierCandidateDensity ν x ∂volume := by
      have hflip := VectorFourier.integral_fourierIntegral_smul_eq_flip
        (L := innerₗ E) (μ := volume) (ν := volume) (f := (g : E → ℂ)) (g := ψ)
        Real.continuous_fourierChar continuous_inner g.integrable hψ
      simpa only [Real.fourier_eq, VectorFourier.fourierIntegral, innerₗ_apply_apply,
        LinearMap.flip_apply, real_inner_comm, smul_eq_mul, ψ,
        fourierCandidateDensity] using hflip

/-- A normalized bump reflected about `x`, viewed as a complex Schwartz test. -/
noncomputable def translatedNormedBumpSchwartz {c : E} (b : ContDiffBump c) (x : E) :
    𝓢(E, ℂ) :=
  ((((b.hasCompactSupport_normed (μ := volume)).comp_homeomorph
    (Homeomorph.subLeft x)).comp_left
    (g := Complex.ofReal) Complex.ofReal_zero)).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp
        ((b.contDiff_normed (μ := volume)).comp (contDiff_const.sub contDiff_id)))

@[simp] theorem translatedNormedBumpSchwartz_apply {c : E} (b : ContDiffBump c)
    (x y : E) : translatedNormedBumpSchwartz b x y = (b.normed volume (x - y) : ℂ) := by
  simp [translatedNormedBumpSchwartz, Function.comp_def]

/-- The candidate is real and nonnegative at every point. The proof first establishes these
properties for normalized smooth averages and then lets their outer radii shrink to zero. -/
theorem fourierCandidateDensity_im_eq_zero_and_re_nonneg
    (hν : Integrable (charFun ν) volume) (x : E) :
    (fourierCandidateDensity ν x).im = 0 ∧ 0 ≤ (fourierCandidateDensity ν x).re := by
  let b : ℕ → ContDiffBump (0 : E) := fun n =>
    ⟨1 / ((n : ℝ) + 1), 2 / ((n : ℝ) + 1), by positivity, by
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      exact (div_lt_div_iff_of_pos_right hn).mpr (by norm_num)⟩
  let A : ℕ → ℂ := fun n =>
    ((b n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      fourierCandidateDensity ν) x
  have hrout : Tendsto (fun n => (b n).rOut) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := (2 : ℝ)) (f := atTop (α := ℕ))).mul
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa only [b, div_eq_mul_inv, mul_zero, one_mul] using h
  have hlim : Tendsto A atTop (𝓝 (fourierCandidateDensity ν x)) :=
    ContDiffBump.convolution_tendsto_right_of_continuous hrout
      (continuous_fourierCandidateDensity ν hν) x
  have hreal (n : ℕ) : (A n).im = 0 ∧ 0 ≤ (A n).re := by
    have ht := integral_schwartz_eq_integral_candidate ν hν
      (translatedNormedBumpSchwartz (b n) x)
    have heq : A n = ((∫ y, (b n).normed volume (x - y) ∂ν : ℝ) : ℂ) := by
      calc
        A n = ∫ y, translatedNormedBumpSchwartz (b n) x y *
            fourierCandidateDensity ν y ∂volume := by
          rw [show A n = ∫ y, (b n).normed volume (x - y) •
            fourierCandidateDensity ν y ∂volume by
              simp only [A, convolution_eq_swap, ContinuousLinearMap.lsmul_apply]]
          apply integral_congr_ae
          filter_upwards with y
          exact Complex.real_smul
        _ = ∫ y, translatedNormedBumpSchwartz (b n) x y ∂ν := ht.symm
        _ = ((∫ y, (b n).normed volume (x - y) ∂ν : ℝ) : ℂ) := by
          simp only [translatedNormedBumpSchwartz_apply]
          exact integral_complex_ofReal
    rw [heq]
    constructor
    · simp
    · simp only [Complex.ofReal_re]
      exact integral_nonneg fun y => (b n).nonneg_normed (μ := volume) (x - y)
  constructor
  · have hi := (Complex.continuous_im.tendsto (fourierCandidateDensity ν x)).comp hlim
    change Tendsto (fun n => (A n).im) atTop (𝓝 (fourierCandidateDensity ν x).im) at hi
    have hseq : (fun n => (A n).im) = (fun _ => 0) := funext fun n => (hreal n).1
    rw [hseq] at hi
    exact tendsto_nhds_unique hi tendsto_const_nhds
  · have hre := (Complex.continuous_re.tendsto (fourierCandidateDensity ν x)).comp hlim
    exact ge_of_tendsto' hre fun n => (hreal n).2

/-- The candidate is the complexification of its real part. -/
theorem fourierCandidateDensity_eq_ofReal_re
    (hν : Integrable (charFun ν) volume) (x : E) :
    fourierCandidateDensity ν x = ((fourierCandidateDensity ν x).re : ℂ) := by
  have h := fourierCandidateDensity_im_eq_zero_and_re_nonneg ν hν x
  apply Complex.ext <;> simp [h.1]

theorem fourierCandidateDensity_re_nonneg
    (hν : Integrable (charFun ν) volume) (x : E) :
    0 ≤ (fourierCandidateDensity ν x).re :=
  (fourierCandidateDensity_im_eq_zero_and_re_nonneg ν hν x).2

/-- The real-valued test identity obtained from `integral_schwartz_eq_integral_candidate`. -/
theorem integral_bump_mul_candidate_re
    (hν : Integrable (charFun ν) volume) {c : E} (b : ContDiffBump c) :
    ∫ x, b x * (fourierCandidateDensity ν x).re ∂volume = ∫ x, b x ∂ν := by
  have ht := integral_schwartz_eq_integral_candidate ν hν (contDiffBumpSchwartz b)
  apply Complex.ofReal_inj.mp
  calc
    ((∫ x, b x * (fourierCandidateDensity ν x).re ∂volume : ℝ) : ℂ) =
        ∫ x, ((b x * (fourierCandidateDensity ν x).re : ℝ) : ℂ) ∂volume :=
      integral_complex_ofReal.symm
    _ = ∫ x, contDiffBumpSchwartz b x * fourierCandidateDensity ν x ∂volume := by
      apply integral_congr_ae
      filter_upwards with x
      rw [contDiffBumpSchwartz_apply]
      conv_rhs => rw [fourierCandidateDensity_eq_ofReal_re ν hν]
      exact Complex.ofReal_mul _ _
    _ = ∫ x, contDiffBumpSchwartz b x ∂ν := ht.symm
    _ = ((∫ x, b x ∂ν : ℝ) : ℂ) := by
      simp only [contDiffBumpSchwartz_apply]
      exact integral_complex_ofReal

/-- Global integrability follows from uniform mass bounds on an exhausting family of balls. -/
theorem integrable_fourierCandidateDensity_re
    (hν : Integrable (charFun ν) volume) :
    Integrable (fun x => (fourierCandidateDensity ν x).re) volume := by
  let F : E → ℝ := fun x => (fourierCandidateDensity ν x).re
  have hcont : Continuous F := Complex.continuous_re.comp (continuous_fourierCandidateDensity ν hν)
  have hnonneg : ∀ x, 0 ≤ F x := fun x => fourierCandidateDensity_re_nonneg ν hν x
  let b : ℕ → ContDiffBump (0 : E) := fun n =>
    ⟨(n : ℝ) + 1, 2 * ((n : ℝ) + 1), by positivity, by
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      nlinarith⟩
  have hbound (n : ℕ) : ∫ x in closedBall (0 : E) ((n : ℝ) + 1), F x ∂volume ≤
      ν.real Set.univ := by
    have hprod : Integrable (fun x => b n x * F x) volume :=
      ((b n).continuous.mul hcont).integrable_of_hasCompactSupport (b n).hasCompactSupport.mul_right
    calc
      ∫ x in closedBall (0 : E) ((n : ℝ) + 1), F x ∂volume =
          ∫ x in closedBall (0 : E) ((n : ℝ) + 1), b n x * F x ∂volume := by
        apply setIntegral_congr_fun measurableSet_closedBall
        intro x hx
        change F x = b n x * F x
        rw [(b n).one_of_mem_closedBall hx, one_mul]
      _ ≤ ∫ x, b n x * F x ∂volume := by
        exact setIntegral_le_integral hprod (ae_of_all _ fun x =>
          mul_nonneg ((b n).nonneg) (hnonneg x))
      _ = ∫ x, b n x ∂ν := integral_bump_mul_candidate_re ν hν (b n)
      _ ≤ ∫ _x, (1 : ℝ) ∂ν := by
        exact integral_mono ((b n).integrable (μ := ν)) (integrable_const (1 : ℝ))
          (fun x => (b n).le_one)
      _ = ν.real Set.univ := by simp
  have hr : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have cover := aecover_closedBall (μ := volume) (x := (0 : E)) hr
  exact cover.integrable_of_integral_bounded_of_nonneg_ae (ν.real Set.univ)
    (fun n => hcont.continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : E) ((n : ℝ) + 1)))
    (ae_of_all _ hnonneg) (Eventually.of_forall hbound)

/-- Integrability of the complex candidate, now that its pointwise real form is available. -/
theorem integrable_fourierCandidateDensity
    (hν : Integrable (charFun ν) volume) :
    Integrable (fourierCandidateDensity (E := E) ν) volume := by
  have h := (integrable_fourierCandidateDensity_re ν hν).ofReal (𝕜 := ℂ)
  exact h.congr (ae_of_all _ fun x => (fourierCandidateDensity_eq_ofReal_re ν hν x).symm)

/-- The characteristic function of the candidate-density measure is the original characteristic
function. This is Fourier inversion after all the required integrability has been established. -/
theorem charFun_withDensity_fourierCandidateDensity_re
    (hν : Integrable (charFun ν) volume) (t : E) :
    charFun (volume.withDensity
      (fun x => ENNReal.ofReal (fourierCandidateDensity ν x).re)) t = charFun ν t := by
  let F : E → ℝ := fun x => (fourierCandidateDensity ν x).re
  have hF : Integrable F volume := integrable_fourierCandidateDensity_re ν hν
  have hcont : Continuous F := Complex.continuous_re.comp (continuous_fourierCandidateDensity ν hν)
  have hnonneg : ∀ x, 0 ≤ F x := fun x => fourierCandidateDensity_re_nonneg ν hν x
  have hInv : 𝓕⁻ (fourierCandidateDensity (E := E) ν) = fourierRescaledCharFun ν :=
    (continuous_fourierRescaledCharFun ν).fourierInv_fourier_eq
      (integrable_fourierRescaledCharFun ν hν) (integrable_fourierCandidateDensity ν hν)
  have hc : (2 : ℝ) * Real.pi ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  have hinner (x : E) : 2 * Real.pi * inner ℝ x (((2 * Real.pi)⁻¹) • t) = inner ℝ x t := by
    calc
      2 * Real.pi * inner ℝ x (((2 * Real.pi)⁻¹) • t) =
          2 * Real.pi * ((2 * Real.pi)⁻¹ * inner ℝ x t) := by rw [real_inner_smul_right]
      _ = ((2 * Real.pi) * (2 * Real.pi)⁻¹) * inner ℝ x t := by ring
      _ = inner ℝ x t := by rw [mul_inv_cancel₀ hc, one_mul]
  calc
    charFun (volume.withDensity (fun x => ENNReal.ofReal (F x))) t =
        𝓕⁻ (fourierCandidateDensity (E := E) ν) (((2 * Real.pi)⁻¹) • t) := by
      rw [charFun_apply, Real.fourierInv_eq',
        integral_withDensity_eq_integral_toReal_smul hcont.measurable.ennreal_ofReal
          (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      apply integral_congr_ae
      filter_upwards with x
      simp only [ENNReal.toReal_ofReal (hnonneg x)]
      rw [← hinner x, fourierCandidateDensity_eq_ofReal_re ν hν x]
      simp only [Complex.real_smul, smul_eq_mul]
      ring
    _ = fourierRescaledCharFun ν (((2 * Real.pi)⁻¹) • t) := congrFun hInv _
    _ = charFun ν t := by
      simp only [fourierRescaledCharFun, smul_smul, mul_inv_cancel₀ hc, one_smul]

/-- Fourier inversion represents a finite measure with integrable characteristic function by a
continuous integrable nonnegative Lebesgue density. -/
theorem withDensity_fourierCandidateDensity_re
    (hν : Integrable (charFun ν) volume) :
    volume.withDensity (fun x => ENNReal.ofReal (fourierCandidateDensity ν x).re) = ν := by
  have hF : Integrable (fun x => (fourierCandidateDensity ν x).re) volume :=
    integrable_fourierCandidateDensity_re ν hν
  have hcont : Continuous (fun x => (fourierCandidateDensity ν x).re) :=
    Complex.continuous_re.comp (continuous_fourierCandidateDensity ν hν)
  have hnonneg : ∀ᵐ x ∂volume, 0 ≤ (fourierCandidateDensity ν x).re :=
    ae_of_all _ (fourierCandidateDensity_re_nonneg ν hν)
  have hfin : (∫⁻ x, ENNReal.ofReal (fourierCandidateDensity ν x).re ∂volume) ≠ ⊤ :=
    (lintegral_ofReal_ne_top_iff_integrable hF.1 hnonneg).mpr hF
  let _ : IsFiniteMeasure (volume.withDensity
    (fun x => ENNReal.ofReal (fourierCandidateDensity ν x).re)) :=
    isFiniteMeasure_withDensity hfin
  apply Measure.ext_of_charFun
  funext t
  exact charFun_withDensity_fourierCandidateDensity_re ν hν t

/-- A finite measure with integrable characteristic function is Lebesgue-absolutely-continuous. -/
theorem absolutelyContinuous_volume_of_integrable_charFun
    (hν : Integrable (charFun ν) volume) : ν ≪ (volume : Measure E) := by
  rw [← withDensity_fourierCandidateDensity_re ν hν]
  exact withDensity_absolutelyContinuous _ _

end FiniteMeasure

/-- Integrability transfers from any additive Haar measure to `volume`, since Haar uniqueness
expresses `volume` as a finite scalar multiple of the given measure. -/
theorem integrable_volume_of_integrable_addHaar
    (μ : Measure E) [μ.IsAddHaarMeasure] {f : E → ℂ} (hf : Integrable f μ) :
    Integrable f volume := by
  rw [Measure.isAddLeftInvariant_eq_smul volume μ]
  exact hf.smul_measure
    (c := ((volume.addHaarScalarFactor μ : ℝ≥0) : ℝ≥0∞)) ENNReal.coe_ne_top

/-- The same conclusion relative to any additive Haar measure on the finite-dimensional space. -/
theorem absolutelyContinuous_addHaar_of_integrable_charFun
    (ν μ : Measure E) [IsFiniteMeasure ν] [μ.IsAddHaarMeasure]
    (hν : Integrable (charFun ν) volume) : ν ≪ μ := by
  exact (absolutelyContinuous_volume_of_integrable_charFun ν hν).trans
    (Measure.absolutelyContinuous_isAddHaarMeasure volume μ)

/-- The actual `PiOne` fixed-time law is Haar-absolutely-continuous whenever its characteristic
function is integrable. This isolates precisely the remaining analytic input; it is not asserted
at time zero and is not inferred from compound-Poisson approximation. -/
theorem piOneTransition_absolutelyContinuous_of_integrable_charFun
    [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (t : ℝ≥0)
    (hInt : Integrable
      (charFun (piOneTransition μ hα hα2 t : Measure E)) volume) :
    (piOneTransition μ hα hα2 t : Measure E) ≪ μ :=
  absolutelyContinuous_addHaar_of_integrable_charFun _ μ hInt

/-- Positive-time absolute continuity of the actual `PiOne` transition law. The Fourier
integrability premise of the preceding theorem is discharged by the accepted coercive-tail
integrability packet, not by an absolute-continuity assumption. -/
theorem piOneTransition_absolutelyContinuous_of_pos
    [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) {t : ℝ≥0} (ht : 0 < t) :
    (piOneTransition μ hα hα2 t : Measure E) ≪ μ := by
  apply piOneTransition_absolutelyContinuous_of_integrable_charFun μ hα hα2 t
  exact integrable_volume_of_integrable_addHaar μ
    (integrable_charFun_piOneTransition μ hα hα2 ht)

/-- The production Radon--Nikodym representative is now a genuine positive-time `PiOne`
transition density, with its former absolute-continuity premise discharged by Fourier inversion. -/
theorem withDensity_piOneDensity_of_pos_fourier
    [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) {t : ℝ} (ht : 0 < t) :
    μ.withDensity (fun x => ENNReal.ofReal (piOneDensity μ hα hα2 t x)) =
      (piOneTransition μ hα hα2 t.toNNReal : Measure E) := by
  apply withDensity_piOneDensity_of_pos μ hα hα2 ?_ ht
  intro s hs
  exact piOneTransition_absolutelyContinuous_of_pos μ hα hα2 (pos_iff_ne_zero.mpr hs)

#print axioms integrable_fourierRescaledCharFun
#print axioms continuous_fourierRescaledCharFun
#print axioms continuous_fourierCandidateDensity
#print axioms contDiffBumpSchwartz_apply
#print axioms integral_schwartz_eq_integral_candidate
#print axioms translatedNormedBumpSchwartz_apply
#print axioms fourierCandidateDensity_im_eq_zero_and_re_nonneg
#print axioms fourierCandidateDensity_eq_ofReal_re
#print axioms fourierCandidateDensity_re_nonneg
#print axioms integral_bump_mul_candidate_re
#print axioms integrable_fourierCandidateDensity_re
#print axioms integrable_fourierCandidateDensity
#print axioms charFun_withDensity_fourierCandidateDensity_re
#print axioms withDensity_fourierCandidateDensity_re
#print axioms absolutelyContinuous_volume_of_integrable_charFun
#print axioms integrable_volume_of_integrable_addHaar
#print axioms absolutelyContinuous_addHaar_of_integrable_charFun
#print axioms piOneTransition_absolutelyContinuous_of_integrable_charFun
#print axioms piOneTransition_absolutelyContinuous_of_pos
#print axioms withDensity_piOneDensity_of_pos_fourier

end PercLib.CriticalLRP.LevyAnalysis
