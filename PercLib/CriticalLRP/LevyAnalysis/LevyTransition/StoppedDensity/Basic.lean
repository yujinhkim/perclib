/-
New packet for Ultramath `smx57g043`, member `m8`.
Production base: `aede80a19b766338aed92a30e2ae13c91edf967c`.
Source: Hutchcroft, arXiv:2508.18807v1, Lemma I.5.17.
-/

module

public import PercLib.CriticalLRP.LevyAnalysis.LevyTransition.FourierInversion.Basic
public import PercLib.CriticalLRP.LevyAnalysis.GaussianMixtureSupport
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Exponential-time stopped stable density

The fixed-time positive-time absolute-continuity theorem is integrated over the
actual exponential time law. Weak continuity supplies Giry measurability, while
characteristic-function uniqueness identifies the stopped law used in `Dispersion`.

Provenance: new packet for Ultramath `smx57g043`, member `m8`.
Source comparison: proves the stable branch of Lemma I.5.17 for the old stopped
law; it does not assert time-zero AC or assemble the Brownian branch.
-/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Metric Set Filter ProbabilityTheory
open Module Complex
open scoped ENNReal NNReal Topology Pointwise BigOperators

namespace PercLib.CriticalLRP.LevyAnalysis

section WeakContinuity

variable {X Ω : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] [TopologicalSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω] [HasOuterApproxClosed Ω]

/-- A weakly continuous family of probability measures is measurable for the Giry
measurable space. Closed-set evaluations are upper semicontinuous by Portmanteau. -/
theorem measurable_measure_of_continuous_probabilityMeasure
    {f : X → ProbabilityMeasure Ω} (hf : Continuous f) :
    Measurable (fun x => (f x : Measure Ω)) := by
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_isClosed (α := Ω)))
    isPiSystem_isClosed
  intro s hs
  apply UpperSemicontinuous.measurable
  rw [upperSemicontinuous_iff_limsup_le]
  intro x
  exact ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hf.continuousAt hs

end WeakContinuity

section MixtureIntegration

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]

/-- Bochner integration through a probability mixture, for a nonnegative bounded
measurable real integrand. This is `lintegral_bind` followed by `integral_toReal`. -/
theorem integral_bind_real_of_nonneg_of_bound (m : Measure A) [IsProbabilityMeasure m]
    (κ : A → ProbabilityMeasure B) (hκ : Measurable (fun a => (κ a : Measure B)))
    {f : B → ℝ} (hf : Measurable f) (hf0 : ∀ b, 0 ≤ f b)
    {C : ℝ} (hfC : ∀ b, f b ≤ C) :
    ∫ b, f b ∂(m.bind (fun a => (κ a : Measure B))) =
      ∫ a, ∫ b, f b ∂(κ a : Measure B) ∂m := by
  let L : A → ℝ≥0∞ := fun a => ∫⁻ b, ENNReal.ofReal (f b) ∂(κ a : Measure B)
  have hL : Measurable L :=
    (Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp hf)).comp hκ
  have hLtop (a : A) : L a < ⊤ := by
    calc
      L a ≤ ∫⁻ _b, ENNReal.ofReal C ∂(κ a : Measure B) :=
        lintegral_mono fun b => ENNReal.ofReal_le_ofReal (hfC b)
      _ = ENNReal.ofReal C := by simp
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hinner (a : A) : ∫ b, f b ∂(κ a : Measure B) = (L a).toReal := by
    simpa only [L] using integral_eq_lintegral_of_nonneg_ae
      (μ := (κ a : Measure B)) (ae_of_all _ hf0) hf.aestronglyMeasurable
  calc
    ∫ b, f b ∂(m.bind (fun a => (κ a : Measure B))) =
        (∫⁻ b, ENNReal.ofReal (f b) ∂(m.bind (fun a => (κ a : Measure B)))).toReal :=
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf0) hf.aestronglyMeasurable
    _ = (∫⁻ a, L a ∂m).toReal := by
      congr 1
      simpa only [Function.comp_apply, L] using
        (Measure.lintegral_bind hκ.aemeasurable
          (ENNReal.measurable_ofReal.comp hf).aemeasurable)
    _ = ∫ a, (L a).toReal ∂m :=
      (integral_toReal hL.aemeasurable (ae_of_all _ hLtop)).symm
    _ = ∫ a, ∫ b, f b ∂(κ a : Measure B) ∂m := by
      apply integral_congr_ae
      filter_upwards with a
      rw [hinner]

/-- Fiber integrals of a nonnegative bounded measurable function are integrable over
the mixing probability measure. -/
theorem integrable_integral_real_of_nonneg_of_bound (m : Measure A) [IsProbabilityMeasure m]
    (κ : A → ProbabilityMeasure B) (hκ : Measurable (fun a => (κ a : Measure B)))
    {f : B → ℝ} (hf : Measurable f) (hf0 : ∀ b, 0 ≤ f b)
    {C : ℝ} (hfC : ∀ b, f b ≤ C) :
    Integrable (fun a => ∫ b, f b ∂(κ a : Measure B)) m := by
  have hfint (a : A) : Integrable f (κ a : Measure B) := by
    apply Integrable.of_bound hf.aestronglyMeasurable C
    filter_upwards with b
    rw [Real.norm_of_nonneg (hf0 b)]
    exact hfC b
  let L : A → ℝ≥0∞ := fun a => ∫⁻ b, ENNReal.ofReal (f b) ∂(κ a : Measure B)
  have hL : Measurable L :=
    (Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp hf)).comp hκ
  have hinner (a : A) : ∫ b, f b ∂(κ a : Measure B) = (L a).toReal := by
    simpa only [L] using integral_eq_lintegral_of_nonneg_ae
      (μ := (κ a : Measure B)) (ae_of_all _ hf0) hf.aestronglyMeasurable
  have hm : Measurable (fun a => ∫ b, f b ∂(κ a : Measure B)) := by
    simpa only [hinner] using hL.ennreal_toReal
  apply Integrable.of_bound hm.aestronglyMeasurable C
  filter_upwards with a
  rw [Real.norm_of_nonneg (integral_nonneg hf0)]
  calc
    (∫ b, f b ∂(κ a : Measure B)) ≤ ∫ _b, C ∂(κ a : Measure B) :=
      integral_mono (hfint a) (integrable_const C) hfC
    _ = C := by simp

/-- Fiber integrals of a bounded measurable real function are integrable over the
mixing probability measure. -/
theorem integrable_integral_real_of_bound (m : Measure A) [IsProbabilityMeasure m]
    (κ : A → ProbabilityMeasure B) (hκ : Measurable (fun a => (κ a : Measure B)))
    {f : B → ℝ} (hf : Measurable f) {C : ℝ} (hfC : ∀ b, ‖f b‖ ≤ C) :
    Integrable (fun a => ∫ b, f b ∂(κ a : Measure B)) m := by
  have hfint (a : A) : Integrable f (κ a : Measure B) :=
    Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ hfC)
  let fp : B → ℝ := fun b => (Real.toNNReal (f b) : ℝ)
  let fn : B → ℝ := fun b => (Real.toNNReal (-f b) : ℝ)
  have hfp : Measurable fp := hf.real_toNNReal.coe_nnreal_real
  have hfn : Measurable fn := hf.neg.real_toNNReal.coe_nnreal_real
  have hfp0 (b : B) : 0 ≤ fp b := NNReal.coe_nonneg _
  have hfn0 (b : B) : 0 ≤ fn b := NNReal.coe_nonneg _
  have hfpC (b : B) : fp b ≤ C :=
    (Real.coe_toNNReal_le (f b)).trans ((Real.norm_eq_abs (f b)).symm.le.trans (hfC b))
  have hfnC (b : B) : fn b ≤ C :=
    (Real.coe_toNNReal_le (-f b)).trans
      ((Real.norm_eq_abs (-f b)).symm.le.trans (by simpa using hfC b))
  have hp := integrable_integral_real_of_nonneg_of_bound m κ hκ hfp hfp0 hfpC
  have hn := integrable_integral_real_of_nonneg_of_bound m κ hκ hfn hfn0 hfnC
  apply (hp.sub hn).congr
  filter_upwards with a
  simpa only [Pi.sub_apply, fp, fn] using
    (integral_eq_integral_pos_part_sub_integral_neg_part (hfint a)).symm

/-- Bochner integration through a probability mixture for a bounded measurable real
integrand. Positive and negative parts reduce it to the nonnegative identity. -/
theorem integral_bind_real_of_bound (m : Measure A) [IsProbabilityMeasure m]
    (κ : A → ProbabilityMeasure B) (hκ : Measurable (fun a => (κ a : Measure B)))
    {f : B → ℝ} (hf : Measurable f) {C : ℝ} (hfC : ∀ b, ‖f b‖ ≤ C) :
    ∫ b, f b ∂(m.bind (fun a => (κ a : Measure B))) =
      ∫ a, ∫ b, f b ∂(κ a : Measure B) ∂m := by
  let _ : IsProbabilityMeasure (m.bind (fun a => (κ a : Measure B))) :=
    MeasureTheory.isProbabilityMeasure_bind hκ.aemeasurable
      (ae_of_all _ fun a => (κ a).2)
  have hfint : Integrable f (m.bind (fun a => (κ a : Measure B))) :=
    Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ hfC)
  have hfintκ (a : A) : Integrable f (κ a : Measure B) :=
    Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ hfC)
  let fp : B → ℝ := fun b => (Real.toNNReal (f b) : ℝ)
  let fn : B → ℝ := fun b => (Real.toNNReal (-f b) : ℝ)
  have hfp : Measurable fp := hf.real_toNNReal.coe_nnreal_real
  have hfn : Measurable fn := hf.neg.real_toNNReal.coe_nnreal_real
  have hfp0 (b : B) : 0 ≤ fp b := NNReal.coe_nonneg _
  have hfn0 (b : B) : 0 ≤ fn b := NNReal.coe_nonneg _
  have hfpC (b : B) : fp b ≤ C :=
    (Real.coe_toNNReal_le (f b)).trans ((Real.norm_eq_abs (f b)).symm.le.trans (hfC b))
  have hfnC (b : B) : fn b ≤ C :=
    (Real.coe_toNNReal_le (-f b)).trans
      ((Real.norm_eq_abs (-f b)).symm.le.trans (by simpa using hfC b))
  have hfpint := integrable_integral_real_of_nonneg_of_bound m κ hκ hfp hfp0 hfpC
  have hfnint := integrable_integral_real_of_nonneg_of_bound m κ hκ hfn hfn0 hfnC
  calc
    ∫ b, f b ∂(m.bind (fun a => (κ a : Measure B))) =
        (∫ b, fp b ∂(m.bind (fun a => (κ a : Measure B)))) -
          ∫ b, fn b ∂(m.bind (fun a => (κ a : Measure B))) := by
      simpa only [fp, fn] using integral_eq_integral_pos_part_sub_integral_neg_part hfint
    _ = (∫ a, ∫ b, fp b ∂(κ a : Measure B) ∂m) -
          ∫ a, ∫ b, fn b ∂(κ a : Measure B) ∂m := by
      rw [integral_bind_real_of_nonneg_of_bound m κ hκ hfp hfp0 hfpC,
        integral_bind_real_of_nonneg_of_bound m κ hκ hfn hfn0 hfnC]
    _ = ∫ a, ((∫ b, fp b ∂(κ a : Measure B)) -
          ∫ b, fn b ∂(κ a : Measure B)) ∂m := (integral_sub hfpint hfnint).symm
    _ = ∫ a, ∫ b, f b ∂(κ a : Measure B) ∂m := by
      apply integral_congr_ae
      filter_upwards with a
      simpa only [fp, fn] using
        (integral_eq_integral_pos_part_sub_integral_neg_part (hfintκ a)).symm

/-- Bochner integration through a probability mixture for a bounded measurable complex
integrand, by applying the real identity to both coordinates. -/
theorem integral_bind_complex_of_bound (m : Measure A) [IsProbabilityMeasure m]
    (κ : A → ProbabilityMeasure B) (hκ : Measurable (fun a => (κ a : Measure B)))
    {f : B → ℂ} (hf : Measurable f) {C : ℝ} (hfC : ∀ b, ‖f b‖ ≤ C) :
    ∫ b, f b ∂(m.bind (fun a => (κ a : Measure B))) =
      ∫ a, ∫ b, f b ∂(κ a : Measure B) ∂m := by
  let _ : IsProbabilityMeasure (m.bind (fun a => (κ a : Measure B))) :=
    MeasureTheory.isProbabilityMeasure_bind hκ.aemeasurable
      (ae_of_all _ fun a => (κ a).2)
  have hfint : Integrable f (m.bind (fun a => (κ a : Measure B))) :=
    Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ hfC)
  have hfintκ (a : A) : Integrable f (κ a : Measure B) :=
    Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ hfC)
  have hre : Measurable (fun b => (f b).re) := Complex.continuous_re.measurable.comp hf
  have him : Measurable (fun b => (f b).im) := Complex.continuous_im.measurable.comp hf
  have hreC (b : B) : ‖(f b).re‖ ≤ C := (RCLike.norm_re_le_norm (f b)).trans (hfC b)
  have himC (b : B) : ‖(f b).im‖ ≤ C := (RCLike.norm_im_le_norm (f b)).trans (hfC b)
  have hreint := integrable_integral_real_of_bound m κ hκ hre hreC
  have himint := integrable_integral_real_of_bound m κ hκ him himC
  have hFint : Integrable (fun a => ∫ b, f b ∂(κ a : Measure B)) m := by
    apply Integrable.re_im_iff.mp
    constructor
    · apply hreint.congr
      filter_upwards with a
      change (∫ b, RCLike.re (f b) ∂(κ a : Measure B)) =
        RCLike.re (∫ b, f b ∂(κ a : Measure B))
      exact integral_re (hfintκ a)
    · apply himint.congr
      filter_upwards with a
      change (∫ b, RCLike.im (f b) ∂(κ a : Measure B)) =
        RCLike.im (∫ b, f b ∂(κ a : Measure B))
      exact integral_im (hfintκ a)
  apply Complex.ext
  · calc
      (∫ b, f b ∂(m.bind (fun a => (κ a : Measure B)))).re =
          ∫ b, (f b).re ∂(m.bind (fun a => (κ a : Measure B))) :=
        (integral_re hfint).symm
      _ = ∫ a, ∫ b, (f b).re ∂(κ a : Measure B) ∂m :=
        integral_bind_real_of_bound m κ hκ hre hreC
      _ = ∫ a, (∫ b, f b ∂(κ a : Measure B)).re ∂m := by
        apply integral_congr_ae
        filter_upwards with a
        change (∫ b, RCLike.re (f b) ∂(κ a : Measure B)) =
          RCLike.re (∫ b, f b ∂(κ a : Measure B))
        exact integral_re (hfintκ a)
      _ = (∫ a, ∫ b, f b ∂(κ a : Measure B) ∂m).re := integral_re hFint
  · calc
      (∫ b, f b ∂(m.bind (fun a => (κ a : Measure B)))).im =
          ∫ b, (f b).im ∂(m.bind (fun a => (κ a : Measure B))) :=
        (integral_im hfint).symm
      _ = ∫ a, ∫ b, (f b).im ∂(κ a : Measure B) ∂m :=
        integral_bind_real_of_bound m κ hκ him himC
      _ = ∫ a, (∫ b, f b ∂(κ a : Measure B)).im ∂m := by
        apply integral_congr_ae
        filter_upwards with a
        change (∫ b, RCLike.im (f b) ∂(κ a : Measure B)) =
          RCLike.im (∫ b, f b ∂(κ a : Measure B))
        exact integral_im (hfintκ a)
      _ = (∫ a, ∫ b, f b ∂(κ a : Measure B) ∂m).im := integral_im hFint

end MixtureIntegration

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- The canonical fixed-time Levy laws depend continuously on time in the weak topology. -/
theorem continuous_levyTransition (Pi : Measure E)
    (hPi : ∫⁻ x, ENNReal.ofReal (min (‖x‖ ^ 2) 1) ∂Pi ≠ ⊤)
    (hsymm : Measure.map (fun x : E => -x) Pi = Pi) :
    Continuous (levyTransition Pi hPi hsymm) := by
  rw [continuous_iff_seqContinuous]
  intro t s hs
  apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr
  intro u
  simp only [Function.comp_apply, charFun_levyTransition]
  have hcont : Continuous (fun r : ℝ≥0 =>
      Complex.exp (-(r : ℂ) * (levyPsi Pi u : ℂ))) := by
    fun_prop
  exact hcont.continuousAt.tendsto.comp hs

/-- The Giry-measurable real-time version of the canonical transition family. -/
theorem measurable_levyTransition_toNNReal (Pi : Measure E)
    (hPi : ∫⁻ x, ENNReal.ofReal (min (‖x‖ ^ 2) 1) ∂Pi ≠ ⊤)
    (hsymm : Measure.map (fun x : E => -x) Pi = Pi) :
    Measurable (fun t : ℝ =>
      (levyTransition Pi hPi hsymm t.toNNReal : Measure E)) := by
  apply measurable_measure_of_continuous_probabilityMeasure
  exact (continuous_levyTransition Pi hPi hsymm).comp continuous_real_toNNReal

/-- The canonical transition family is literally a Markov kernel at every real time,
with negative times clipped to the time-zero marginal. -/
theorem exists_levyTransition_markovKernel (Pi : Measure E)
    (hPi : ∫⁻ x, ENNReal.ofReal (min (‖x‖ ^ 2) 1) ∂Pi ≠ ⊤)
    (hsymm : Measure.map (fun x : E => -x) Pi = Pi) :
    ∃ κ : Kernel ℝ E, IsMarkovKernel κ ∧ ∀ t : ℝ,
      κ t = (levyTransition Pi hPi hsymm t.toNNReal : Measure E) := by
  let κ : Kernel ℝ E :=
    ⟨fun t => (levyTransition Pi hPi hsymm t.toNNReal : Measure E),
      measurable_levyTransition_toNNReal Pi hPi hsymm⟩
  have hκ : IsMarkovKernel κ :=
    ⟨fun t => (levyTransition Pi hPi hsymm t.toNNReal).2⟩
  exact ⟨κ, hκ, fun _ => rfl⟩

/-- The actual `PiOne` positive-time marginals extend to a Markov kernel on all real times. -/
theorem exists_piOneTransition_markovKernel
    (μ : Measure E) [μ.IsAddHaarMeasure] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) :
    ∃ κ : Kernel ℝ E, IsMarkovKernel κ ∧ ∀ t : ℝ,
      κ t = (piOneTransition μ hα hα2 t.toNNReal : Measure E) := by
  exact exists_levyTransition_markovKernel (PiOne α μ)
    (PiOne_levy_measure μ hα hα2) (PiOne_symm μ α)

/-- The characteristic function of the genuine exponential-time mixture of the canonical
Levy transition laws. Negative real times are clipped to zero and have exponential measure zero. -/
theorem charFun_expOne_bind_levyTransition (Pi : Measure E)
    (hPi : ∫⁻ x, ENNReal.ofReal (min (‖x‖ ^ 2) 1) ∂Pi ≠ ⊤)
    (hsymm : Measure.map (fun x : E => -x) Pi = Pi) (u : E) :
    charFun (expOne.bind (fun t : ℝ =>
      (levyTransition Pi hPi hsymm t.toNNReal : Measure E))) u =
        ((1 + levyPsi Pi u : ℝ) : ℂ)⁻¹ := by
  have hκ := measurable_levyTransition_toNNReal Pi hPi hsymm
  have hstep : charFun (expOne.bind (fun t : ℝ =>
        (levyTransition Pi hPi hsymm t.toNNReal : Measure E))) u =
      ∫ t, charFun (levyTransition Pi hPi hsymm t.toNNReal : Measure E) u ∂expOne := by
    rw [charFun_apply]
    rw [integral_bind_complex_of_bound expOne
      (fun t : ℝ => levyTransition Pi hPi hsymm t.toNNReal) hκ
      (f := fun x : E => Complex.exp (↑(inner ℝ x u) * Complex.I))
      (by fun_prop) (C := 1) ?_]
    · apply integral_congr_ae
      filter_upwards with t
      rw [charFun_apply]
    · intro x
      rw [Complex.norm_exp]
      simp
  rw [hstep]
  simp_rw [charFun_levyTransition]
  rw [integral_expOne]
  have hcombine : ∀ t ∈ Ioi (0 : ℝ),
      (Real.exp (-t) : ℂ) * Complex.exp (-(t.toNNReal : ℂ) * (levyPsi Pi u : ℂ)) =
        ((Real.exp (-((1 + levyPsi Pi u) * t)) : ℝ) : ℂ) := by
    intro t ht
    have htime : (t.toNNReal : ℂ) = (t : ℂ) := by
      exact_mod_cast Real.coe_toNNReal t ht.le
    have hexp : Complex.exp (-(t.toNNReal : ℂ) * (levyPsi Pi u : ℂ)) =
        ((Real.exp (-(t * levyPsi Pi u)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]
      congr 1
      rw [htime]
      push_cast
      ring
    rw [hexp, ← Complex.ofReal_mul, ← Real.exp_add,
      show -t + -(t * levyPsi Pi u) = -((1 + levyPsi Pi u) * t) by ring]
  rw [setIntegral_congr_fun measurableSet_Ioi hcombine]
  have hψ : 0 ≤ levyPsi Pi u := levyPsi_nonneg Pi u
  have hreal : ∫ t in Ioi (0 : ℝ), Real.exp (-((1 + levyPsi Pi u) * t)) =
      (1 + levyPsi Pi u)⁻¹ := by
    rw [show (fun t : ℝ => Real.exp (-((1 + levyPsi Pi u) * t))) =
        fun t : ℝ => Real.exp ((-(1 + levyPsi Pi u)) * t) from by
      funext t
      rw [neg_mul]]
    rw [integral_exp_mul_Ioi (a := -(1 + levyPsi Pi u)) (by linarith) 0,
      mul_zero, Real.exp_zero]
    field_simp
  calc
    (∫ t in Ioi (0 : ℝ), ((Real.exp (-((1 + levyPsi Pi u) * t)) : ℝ) : ℂ)) =
        ((∫ t in Ioi (0 : ℝ), Real.exp (-((1 + levyPsi Pi u) * t)) : ℝ) : ℂ) :=
      integral_ofReal
    _ = (((1 + levyPsi Pi u)⁻¹ : ℝ) : ℂ) := by rw [hreal]
    _ = ((1 + levyPsi Pi u : ℝ) : ℂ)⁻¹ := Complex.ofReal_inv _

/-- Positive-time Haar absolute continuity integrates through the actual exponential-time
mixture. No joint Radon--Nikodym representative is needed. -/
theorem expOne_bind_piOneTransition_absolutelyContinuous
    (μ : Measure E) [μ.IsAddHaarMeasure] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) :
    expOne.bind (fun t : ℝ => (piOneTransition μ hα hα2 t.toNNReal : Measure E)) ≪ μ := by
  have hκ : Measurable (fun t : ℝ =>
      (piOneTransition μ hα hα2 t.toNNReal : Measure E)) :=
    measurable_levyTransition_toNNReal (PiOne α μ)
      (PiOne_levy_measure μ hα hα2) (PiOne_symm μ α)
  refine Measure.AbsolutelyContinuous.mk fun s hs hμs => ?_
  rw [Measure.bind_apply hs hκ.aemeasurable]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [ae_pos_expOne] with t ht
  exact (piOneTransition_absolutelyContinuous_of_pos μ hα hα2
    (Real.toNNReal_pos.mpr ht)) hμs

/-- **Stable branch of Lemma I.5.17.** Every probability measure with the characteristic
function of the `PiOne` exponential-time stopped law is Haar-absolutely-continuous. -/
theorem absolutelyContinuous_of_charFun_levy_PiOne
    (μ : Measure E) [μ.IsAddHaarMeasure] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) {ν : ProbabilityMeasure E}
    (hν : ∀ u : E, charFun (ν : Measure E) u =
      ((1 + levyPsi (PiOne α μ) u : ℝ) : ℂ)⁻¹) :
    (ν : Measure E) ≪ μ := by
  have hκ : Measurable (fun t : ℝ =>
      (piOneTransition μ hα hα2 t.toNNReal : Measure E)) :=
    measurable_levyTransition_toNNReal (PiOne α μ)
      (PiOne_levy_measure μ hα hα2) (PiOne_symm μ α)
  let mix : ProbabilityMeasure E :=
    ⟨expOne.bind (fun t : ℝ => (piOneTransition μ hα hα2 t.toNNReal : Measure E)),
      MeasureTheory.isProbabilityMeasure_bind hκ.aemeasurable
        (ae_of_all _ fun t => (piOneTransition μ hα hα2 t.toNNReal).2)⟩
  have hmix : ∀ u : E, charFun (mix : Measure E) u =
      ((1 + levyPsi (PiOne α μ) u : ℝ) : ℂ)⁻¹ :=
    charFun_expOne_bind_levyTransition (PiOne α μ)
      (PiOne_levy_measure μ hα hα2) (PiOne_symm μ α)
  have heq : ν = mix := eq_of_charFun_levy (PiOne α μ) hν hmix
  rw [heq]
  exact expOne_bind_piOneTransition_absolutelyContinuous μ hα hα2

/-- The stable stopped displacement law produced by `exists_nuDisp` is itself absolutely
continuous, with its symmetry and characteristic-function identity retained. -/
theorem exists_nuDisp_absolutelyContinuous
    (μ : Measure E) [μ.IsAddHaarMeasure] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) :
    ∃ ν : ProbabilityMeasure E,
      (∀ u : E, charFun (ν : Measure E) u =
        ((1 + levyPsi (PiOne α μ) u : ℝ) : ℂ)⁻¹) ∧
      Measure.map (fun x : E => -x) (ν : Measure E) = (ν : Measure E) ∧
      (ν : Measure E) ≪ μ := by
  obtain ⟨ν, hν, hsymm⟩ := exists_nuDisp μ hα hα2
  exact ⟨ν, hν, hsymm, absolutelyContinuous_of_charFun_levy_PiOne μ hα hα2 hν⟩

/-- A measurable Radon--Nikodym density for any actual `PiOne` stopped displacement law. -/
theorem exists_density_of_charFun_levy_PiOne
    (μ : Measure E) [μ.IsAddHaarMeasure] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) {ν : ProbabilityMeasure E}
    (hν : ∀ u : E, charFun (ν : Measure E) u =
      ((1 + levyPsi (PiOne α μ) u : ℝ) : ℂ)⁻¹) :
    ∃ κ : E → ℝ≥0∞, Measurable κ ∧ μ.withDensity κ = (ν : Measure E) := by
  refine ⟨(ν : Measure E).rnDeriv μ, Measure.measurable_rnDeriv _ _, ?_⟩
  exact Measure.withDensity_rnDeriv_eq _ _
    (absolutelyContinuous_of_charFun_levy_PiOne μ hα hα2 hν)


set_option linter.hashCommand false

#print axioms measurable_measure_of_continuous_probabilityMeasure
#print axioms integral_bind_real_of_nonneg_of_bound
#print axioms integrable_integral_real_of_nonneg_of_bound
#print axioms integrable_integral_real_of_bound
#print axioms integral_bind_real_of_bound
#print axioms integral_bind_complex_of_bound
#print axioms continuous_levyTransition
#print axioms measurable_levyTransition_toNNReal
#print axioms exists_levyTransition_markovKernel
#print axioms exists_piOneTransition_markovKernel
#print axioms charFun_expOne_bind_levyTransition
#print axioms expOne_bind_piOneTransition_absolutelyContinuous
#print axioms absolutelyContinuous_of_charFun_levy_PiOne
#print axioms exists_nuDisp_absolutelyContinuous
#print axioms exists_density_of_charFun_levy_PiOne

end PercLib.CriticalLRP.LevyAnalysis
