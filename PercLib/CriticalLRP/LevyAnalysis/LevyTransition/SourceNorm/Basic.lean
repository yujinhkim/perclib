module
public import PercLib.CriticalLRP.LevyAnalysis.LevyTransition.StoppedDensity.Basic
public import PercLib.CriticalLRP.LevyAnalysis.GaussianCovariance.Carrier
public import PercLib.CriticalLRP.Analysis.GyrationMoments.DirectionalCovariance
public import PercLib.CriticalLRP.Orchestration.Data.Defs
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# Absolute continuity from finite symmetric Lévy splittings

This file proves the finite-splitting form of Sato's absolute-continuity argument.  It is
independent of the norm used to define the Lévy density.
-/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.unusedSectionVars false

open MeasureTheory Metric Set Filter ProbabilityTheory
open Module Complex
open scoped ENNReal NNReal Topology Pointwise BigOperators MeasureTheory

@[expose] public section

namespace PercLib.CriticalLRP.LevyAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- The Lévy exponent is additive under a sum of symmetric Lévy measures. -/
theorem levyPsi_add_measure' (ρ η : Measure E)
    (hρ : ∫⁻ x, ENNReal.ofReal (min (‖x‖ ^ 2) 1) ∂ρ ≠ ⊤)
    (hη : ∫⁻ x, ENNReal.ofReal (min (‖x‖ ^ 2) 1) ∂η ≠ ⊤) (u : E) :
    levyPsi (ρ + η) u = levyPsi ρ u + levyPsi η u := by
  exact integral_add_measure (integrable_one_sub_cos_inner ρ hρ u)
    (integrable_one_sub_cos_inner η hη u)

/-- Splitting off a finite symmetric summand gives a compound-Poisson convolution factor. -/
theorem levyTransition_eq_addConv_compoundPoisson_of_split
    (Pi ρ η : Measure E)
    (hPi : ∫⁻ x, ENNReal.ofReal (min (‖x‖ ^ 2) 1) ∂Pi ≠ ⊤)
    (hρ : ∫⁻ x, ENNReal.ofReal (min (‖x‖ ^ 2) 1) ∂ρ ≠ ⊤)
    (hη : ∫⁻ x, ENNReal.ofReal (min (‖x‖ ^ 2) 1) ∂η ≠ ⊤)
    (hsymmPi : Measure.map (fun x : E => -x) Pi = Pi)
    (hsymmρ : Measure.map (fun x : E => -x) ρ = ρ)
    (hsymmη : Measure.map (fun x : E => -x) η = η)
    [IsFiniteMeasure ρ] (hdecomp : ρ + η = Pi) (t : ℝ≥0) :
    (levyTransition Pi hPi hsymmPi t : Measure E) =
      addConv (compoundPoisson t ρ) (levyTransition η hη hsymmη t : Measure E) := by
  apply Measure.ext_of_charFun
  funext u
  rw [charFun_levyTransition, charFun_addConv, charFun_compoundPoisson t ρ hsymmρ,
    charFun_levyTransition, ← Complex.exp_add]
  congr 1
  have hψ := levyPsi_add_measure' ρ η hρ hη u
  rw [hdecomp] at hψ
  rw [hψ]
  push_cast
  ring_nf

/-- `addConv` is definitionally the additive convolution from Mathlib. -/
theorem addConv_eq_conv' (ρ η : Measure E) : addConv ρ η = ρ ∗ η := rfl

/-- Positive-time absolute continuity from finite symmetric Haar-AC splittings of
unbounded mass.  At each stage the zero-jump atom bounds the possible mass of a Haar-null
set; its weight tends to zero. -/
theorem levyTransition_absolutelyContinuous_of_splits
    (μ Pi : Measure E) [μ.IsAddHaarMeasure]
    (hPi : ∫⁻ x, ENNReal.ofReal (min (‖x‖ ^ 2) 1) ∂Pi ≠ ⊤)
    (hsymmPi : Measure.map (fun x : E => -x) Pi = Pi)
    (ρ η : ℕ → Measure E)
    (hfin : ∀ n, IsFiniteMeasure (ρ n))
    (hρ : ∀ n, ∫⁻ x, ENNReal.ofReal (min (‖x‖ ^ 2) 1) ∂(ρ n) ≠ ⊤)
    (hη : ∀ n, ∫⁻ x, ENNReal.ofReal (min (‖x‖ ^ 2) 1) ∂(η n) ≠ ⊤)
    (hsymmρ : ∀ n, Measure.map (fun x : E => -x) (ρ n) = ρ n)
    (hsymmη : ∀ n, Measure.map (fun x : E => -x) (η n) = η n)
    (hdecomp : ∀ n, ρ n + η n = Pi)
    (hmass : Tendsto (fun n => (ρ n Set.univ).toReal) atTop atTop)
    (hAC : ∀ n, ρ n ≪ μ) {t : ℝ≥0} (ht : 0 < t) :
    (levyTransition Pi hPi hsymmPi t : Measure E) ≪ μ := by
  have ht0 : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have harg : Tendsto (fun n => (t : ℝ) * (ρ n Set.univ).toReal) atTop atTop :=
    hmass.const_mul_atTop ht0
  have hexp : Tendsto (fun n => Real.exp (-(t : ℝ) * (ρ n Set.univ).toReal))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_mul] using
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp harg)
  have hp : Tendsto (fun n => ENNReal.ofReal
      (Real.exp (-(t : ℝ) * (ρ n Set.univ).toReal))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hexp
  refine Measure.AbsolutelyContinuous.mk fun A hA hμA => ?_
  have hbound (n : ℕ) :
      (levyTransition Pi hPi hsymmPi t : Measure E) A ≤
        ENNReal.ofReal (Real.exp (-(t : ℝ) * (ρ n Set.univ).toReal)) := by
    let _ : IsFiniteMeasure (ρ n) := hfin n
    let R : Measure E := levyTransition (η n) (hη n) (hsymmη n) t
    let p : ℝ≥0∞ := ENNReal.ofReal
      (Real.exp (-(t : ℝ) * (ρ n).real Set.univ))
    have hcp := compoundPoisson_eq_zeroAtom_add_restrict_compl_zero μ t (ρ n) (hAC n)
    have hac : (compoundPoisson t (ρ n)).restrict ({0}ᶜ : Set E) ≪ μ :=
      compoundPoisson_restrict_compl_zero_absolutelyContinuous μ t (ρ n) (hAC n)
    have hconv : (compoundPoisson t (ρ n)).restrict ({0}ᶜ : Set E) ∗ R ≪ μ := by
      rw [Measure.conv_comm]
      exact Measure.conv_absolutelyContinuous hac
    have hsplit := levyTransition_eq_addConv_compoundPoisson_of_split
      Pi (ρ n) (η n) hPi (hρ n) (hη n) hsymmPi (hsymmρ n) (hsymmη n)
      (hdecomp n) t
    rw [hsplit]
    change (compoundPoisson t (ρ n) ∗ R) A ≤ p
    rw [hcp, Measure.add_conv, Measure.conv_smul_left, Measure.dirac_zero_conv,
      Measure.add_apply, Measure.smul_apply, hconv hμA, add_zero, smul_eq_mul]
    change p * R A ≤ p
    calc
      p * R A ≤ p * 1 :=
        mul_le_mul_of_nonneg_left (prob_le_one (μ := R) (s := A)) bot_le
      _ = p := mul_one p
  have hzero : (levyTransition Pi hPi hsymmPi t : Measure E) A ≤ 0 :=
    ge_of_tendsto hp (Eventually.of_forall hbound)
  exact nonpos_iff_eq_zero.mp hzero

/-- Annular masses tend to infinity whenever the measure is infinite and has no atom at zero. -/
theorem tendsto_toReal_measure_truncSet
    (Pi : Measure E)
    (hPi : ∫⁻ x, ENNReal.ofReal (min (‖x‖ ^ 2) 1) ∂Pi ≠ ⊤)
    (hInf : Pi Set.univ = ⊤) (hzero : Pi {0} = 0) :
    Tendsto (fun n => (Pi (truncSet n)).toReal) atTop atTop := by
  have hset : {x : E | ‖x‖ ≠ 0} = ({0} : Set E)ᶜ := by
    ext x
    simp
  have hcomp : Pi {x : E | ‖x‖ ≠ 0} = ⊤ := by
    have h := measure_add_measure_compl (μ := Pi) (measurableSet_singleton (0 : E))
    rw [hzero, zero_add, hInf] at h
    simpa only [hset] using h
  have hm : Tendsto (fun n => Pi (truncSet n)) atTop (𝓝 ⊤) := by
    rw [← hcomp, ← iUnion_truncSet]
    simpa only [Function.comp_def] using
      (tendsto_measure_iUnion_atTop (μ := Pi) (monotone_truncSet (E := E)))
  rw [Filter.tendsto_atTop]
  intro b
  let c : ℝ := max b 0 + 1
  have hc : 0 < c := by dsimp [c]; positivity
  have hctop : ENNReal.ofReal c < (⊤ : ℝ≥0∞) := ENNReal.ofReal_lt_top
  have hev : ∀ᶠ n in atTop, ENNReal.ofReal c < Pi (truncSet n) :=
    (tendsto_order.1 hm).1 _ hctop
  filter_upwards [hev] with n hn
  have hreal := ENNReal.toReal_mono (truncSet_ne_top Pi hPi n) hn.le
  rw [ENNReal.toReal_ofReal hc.le] at hreal
  have hbc : b ≤ c := by
    dsimp [c]
    have hb : b ≤ max b 0 := le_max_left _ _
    linarith
  exact hbc.trans hreal

/-- Sato's infinite-activity criterion for a symmetric Haar-absolutely-continuous Lévy
measure.  The proof uses the actual positive-time `levyTransition`, including arbitrary
norm-dependent densities satisfying these measure-level hypotheses. -/
theorem levyTransition_absolutelyContinuous_of_infinite_ac
    (μ Pi : Measure E) [μ.IsAddHaarMeasure]
    (hPi : ∫⁻ x, ENNReal.ofReal (min (‖x‖ ^ 2) 1) ∂Pi ≠ ⊤)
    (hsymmPi : Measure.map (fun x : E => -x) Pi = Pi)
    (hInf : Pi Set.univ = ⊤) (hPiAC : Pi ≪ μ) {t : ℝ≥0} (ht : 0 < t) :
    (levyTransition Pi hPi hsymmPi t : Measure E) ≪ μ := by
  have hmreal := tendsto_toReal_measure_truncSet Pi hPi hInf (hPiAC (measure_singleton 0))
  apply levyTransition_absolutelyContinuous_of_splits μ Pi hPi hsymmPi
    (fun n => Pi.restrict (truncSet n))
    (fun n => Pi.restrict (truncSet n)ᶜ)
    (fun n => isFiniteMeasure_restrict_trunc Pi hPi n)
  · intro n
    exact ne_top_of_le_ne_top hPi (lintegral_mono' Measure.restrict_le_self le_rfl)
  · intro n
    exact ne_top_of_le_ne_top hPi (lintegral_mono' Measure.restrict_le_self le_rfl)
  · intro n
    exact map_neg_restrict_of_invariant Pi hsymmPi (measurableSet_truncSet n)
      (truncSet_neg n)
  · intro n
    apply map_neg_restrict_of_invariant Pi hsymmPi (measurableSet_truncSet n).compl
    intro x
    exact not_congr (truncSet_neg n x)
  · intro n
    exact Measure.restrict_add_restrict_compl (measurableSet_truncSet n)
  · simpa only [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter] using hmreal
  · intro n
    exact absolutelyContinuous_restrict_left hPiAC _
  · exact ht

/-! ## The literal source-norm layer-cake density -/

/-- The open ball of an arbitrary homogeneous source radius. -/
def sourceNormBall {E : Type*} (ρ : E → ℝ) (r : ℝ) : Set E := {x | ρ x < r}

/-- The literal density in (I.5.16).  The indicator is implicit in the integral's support. -/
noncomputable def sourceNormPiOneDensity {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (ρ : E → ℝ) (α : ℝ) : E → ℝ≥0∞ :=
  fun x => ENNReal.ofReal α * ∫⁻ s : ℝ,
    if ρ x < s ∧ s ≤ 1 then ENNReal.ofReal (s ^ (-(finrank ℝ E : ℝ) - α - 1)) else 0

/-- The arbitrary-source-norm unit-cutoff Lévy measure. -/
noncomputable def sourceNormPiOne {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] (ρ : E → ℝ)
    (α : ℝ) (μ : Measure E) : Measure E := μ.withDensity (sourceNormPiOneDensity ρ α)

section SourceNormDensity

variable (μ : Measure E) [μ.IsAddHaarMeasure]
variable {ρ : E → ℝ} (hρcont : Continuous ρ)
  (hρhom : ∀ c : ℝ, 0 < c → ∀ x : E, ρ (c • x) = c * ρ x)

include hρcont

/-- Joint measurability of the layer-cake integrand. -/
theorem measurable_sourceNormLayer (α : ℝ) :
    Measurable (Function.uncurry fun x s =>
      if ρ x < s ∧ s ≤ 1 then ENNReal.ofReal (s ^ (-(finrank ℝ E : ℝ) - α - 1))
      else 0 : E × ℝ → ℝ≥0∞) := by
  apply Measurable.ite
  · exact (measurableSet_lt (hρcont.measurable.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const)
  · exact (measurable_rpow_const' _).ennreal_ofReal.comp measurable_snd
  · exact measurable_const

/-- The literal arbitrary-norm density is measurable. -/
theorem measurable_sourceNormPiOneDensity (α : ℝ) :
    Measurable (sourceNormPiOneDensity ρ α) := by
  exact measurable_const.mul (measurable_sourceNormLayer hρcont α).lintegral_prod_right

include hρhom

/-- Scaling change of variables for an open ball of the source radius. -/
theorem lintegral_sourceNormBall_comp_smul (F : E → ℝ≥0∞) (hF : Measurable F)
    {c : ℝ} (hc : 0 < c) :
    ∫⁻ x in sourceNormBall ρ c, F x ∂μ =
      ENNReal.ofReal (c ^ (finrank ℝ E : ℕ)) *
        ∫⁻ y in sourceNormBall ρ 1, F (c • y) ∂μ := by
  let g : E → ℝ≥0∞ := (sourceNormBall ρ 1).indicator (fun y => F (c • y))
  have hBall : MeasurableSet (sourceNormBall ρ (1 : ℝ)) :=
    (isOpen_lt hρcont continuous_const).measurableSet
  have hBallc : MeasurableSet (sourceNormBall ρ c) :=
    (isOpen_lt hρcont continuous_const).measurableSet
  have hg : Measurable g := (hF.comp (measurable_const_smul c)).indicator hBall
  have hmem : ∀ x : E, c⁻¹ • x ∈ sourceNormBall ρ 1 ↔ x ∈ sourceNormBall ρ c := by
    intro x
    simp only [sourceNormBall, Set.mem_ofPred_eq, hρhom c⁻¹ (inv_pos.mpr hc),
      inv_mul_lt_iff₀ hc, mul_one]
  have key : ∫⁻ x in sourceNormBall ρ c, F x ∂μ = ∫⁻ x, g (c⁻¹ • x) ∂μ := by
    rw [← lintegral_indicator hBallc]
    apply lintegral_congr
    intro x
    by_cases hx : x ∈ sourceNormBall ρ c
    · rw [indicator_of_mem hx]
      dsimp [g]
      rw [indicator_of_mem ((hmem x).2 hx), smul_inv_smul₀ hc.ne']
    · rw [indicator_of_notMem hx]
      dsimp [g]
      rw [indicator_of_notMem (fun h => hx ((hmem x).1 h))]
  rw [key, lintegral_inv_smul μ c hc g hg,
    show g = (sourceNormBall ρ 1).indicator (fun y => F (c • y)) from rfl,
    lintegral_indicator hBall]

/-- Scaling of homogeneous integrals over arbitrary source-norm balls. -/
theorem lintegral_sourceNormBall_hom {P : E → ℝ}
    (hPm : Measurable P) {k : ℝ}
    (hhom : ∀ c : ℝ, 0 < c → ∀ x : E, P (c • x) = c ^ k * P x)
    {r : ℝ} (hr : 0 < r) :
    ∫⁻ x in sourceNormBall ρ r, ENNReal.ofReal (P x) ∂μ =
      ENNReal.ofReal (r ^ (k + (finrank ℝ E : ℝ))) *
        ∫⁻ x in sourceNormBall ρ 1, ENNReal.ofReal (P x) ∂μ := by
  have hPt : ∀ y : E, ENNReal.ofReal (P (r • y)) =
      ENNReal.ofReal (r ^ k) * ENNReal.ofReal (P y) := by
    intro y
    rw [hhom r hr y, ENNReal.ofReal_mul (Real.rpow_nonneg hr.le k)]
  have hinner : ∫⁻ y in sourceNormBall ρ 1, ENNReal.ofReal (P (r • y)) ∂μ =
      ENNReal.ofReal (r ^ k) * ∫⁻ y in sourceNormBall ρ 1, ENNReal.ofReal (P y) ∂μ := by
    rw [lintegral_congr hPt]
    exact lintegral_const_mul'' _ hPm.ennreal_ofReal.aemeasurable
  rw [lintegral_sourceNormBall_comp_smul μ hρcont hρhom _ hPm.ennreal_ofReal hr,
    hinner, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    ← Real.rpow_natCast, ← Real.rpow_add hr, add_comm]

/-- Tonelli expansion for every homogeneous test function.  No sign or integrability
assumption on the one-dimensional radial integral is needed. -/
theorem lintegral_sourceNormPiOne_hom_expand
    {P : E → ℝ} (hρnonneg : ∀ x, 0 ≤ ρ x) (hPm : Measurable P) {α k : ℝ}
    (hhom : ∀ c : ℝ, 0 < c → ∀ x : E, P (c • x) = c ^ k * P x) :
    ∫⁻ x, ENNReal.ofReal (P x) ∂(sourceNormPiOne ρ α μ) =
      ENNReal.ofReal α *
        (∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (s ^ (k - α - 1))) *
          ∫⁻ x in sourceNormBall ρ 1, ENNReal.ofReal (P x) ∂μ := by
  let J : ℝ≥0∞ := ∫⁻ x in sourceNormBall ρ 1, ENNReal.ofReal (P x) ∂μ
  let G : E → ℝ → ℝ≥0∞ := fun x s =>
    if ρ x < s ∧ s ≤ 1 then ENNReal.ofReal α *
      (ENNReal.ofReal (s ^ (-(finrank ℝ E : ℝ) - α - 1)) * ENNReal.ofReal (P x)) else 0
  have hG : Measurable (Function.uncurry G) := by
    apply Measurable.ite
    · exact (measurableSet_lt (hρcont.measurable.comp measurable_fst) measurable_snd).inter
        (measurableSet_le measurable_snd measurable_const)
    · exact measurable_const.mul (((measurable_rpow_const' _).ennreal_ofReal.comp
        measurable_snd).mul (hPm.ennreal_ofReal.comp measurable_fst))
    · exact measurable_const
  have hpoint (x : E) : sourceNormPiOneDensity ρ α x * ENNReal.ofReal (P x) =
      ∫⁻ s, G x s := by
    have hs : Measurable (fun s : ℝ =>
        if ρ x < s ∧ s ≤ 1 then ENNReal.ofReal (s ^ (-(finrank ℝ E : ℝ) - α - 1))
        else 0) := (measurable_sourceNormLayer hρcont α).comp
      (Measurable.prodMk measurable_const measurable_id)
    rw [sourceNormPiOneDensity, mul_assoc, ← lintegral_mul_const _ hs,
      ← lintegral_const_mul _ (hs.mul_const _)]
    apply lintegral_congr
    intro s
    by_cases h : ρ x < s ∧ s ≤ 1 <;> simp [G, h]
  rw [sourceNormPiOne, lintegral_withDensity_eq_lintegral_mul μ
    (measurable_sourceNormPiOneDensity hρcont α) hPm.ennreal_ofReal]
  simp only [Pi.mul_apply]
  rw [lintegral_congr hpoint]
  rw [lintegral_lintegral_swap (μ := μ) (ν := volume) hG.aemeasurable]
  have hinner (s : ℝ) : (∫⁻ x, G x s ∂μ) =
      if 0 < s ∧ s ≤ 1 then ENNReal.ofReal α * ENNReal.ofReal
        (s ^ (-(finrank ℝ E : ℝ) - α - 1)) *
          (ENNReal.ofReal (s ^ (k + (finrank ℝ E : ℝ))) * J) else 0 := by
    by_cases hs : 0 < s ∧ s ≤ 1
    · have hfun : (fun x => G x s) = (sourceNormBall ρ s).indicator
          (fun x => ENNReal.ofReal α * ENNReal.ofReal
            (s ^ (-(finrank ℝ E : ℝ) - α - 1)) * ENNReal.ofReal (P x)) := by
        funext x
        by_cases hx : ρ x < s <;> simp [G, sourceNormBall, hx, hs.2, mul_assoc]
      have hBs : MeasurableSet (sourceNormBall ρ s) :=
        (isOpen_lt hρcont continuous_const).measurableSet
      rw [hfun, lintegral_indicator hBs, lintegral_const_mul _ hPm.ennreal_ofReal,
        lintegral_sourceNormBall_hom μ hρcont hρhom hPm hhom hs.1]
      exact (ite_eq_left hs).symm
    · have hzero : ∀ x : E, G x s = 0 := by
        intro x
        by_cases hx : ρ x < s ∧ s ≤ 1
        · have hspos : 0 < s := lt_of_le_of_lt (hρnonneg x) hx.1
          exact absurd ⟨hspos, hx.2⟩ hs
        · simp [G, hx]
      simp [hzero, hs]
  rw [lintegral_congr hinner]
  have h1d (s : ℝ) : (if 0 < s ∧ s ≤ 1 then ENNReal.ofReal α * ENNReal.ofReal
        (s ^ (-(finrank ℝ E : ℝ) - α - 1)) *
          (ENNReal.ofReal (s ^ (k + (finrank ℝ E : ℝ))) * J) else 0) =
      (Ioc (0 : ℝ) 1).indicator (fun s => J * (ENNReal.ofReal α *
        ENNReal.ofReal (s ^ (k - α - 1)))) s := by
    by_cases hs : s ∈ Ioc (0 : ℝ) 1
    · rw [indicator_of_mem hs, ite_eq_left ⟨hs.1, hs.2⟩]
      have hp : ENNReal.ofReal (s ^ (-(finrank ℝ E : ℝ) - α - 1)) *
          ENNReal.ofReal (s ^ (k + (finrank ℝ E : ℝ))) =
          ENNReal.ofReal (s ^ (k - α - 1)) := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hs.1.le _), ← Real.rpow_add hs.1]
        congr 1
        ring_nf
      calc
        _ = J * (ENNReal.ofReal α * (ENNReal.ofReal
            (s ^ (-(finrank ℝ E : ℝ) - α - 1)) *
            ENNReal.ofReal (s ^ (k + (finrank ℝ E : ℝ))))) := by ring_nf
        _ = _ := by rw [hp]
    · rw [indicator_of_notMem hs, ite_eq_right]
      intro h
      exact hs ⟨h.1, h.2⟩
  rw [lintegral_congr h1d, lintegral_indicator measurableSet_Ioc]
  have hmeas : Measurable (fun s : ℝ => ENNReal.ofReal α *
      ENNReal.ofReal (s ^ (k - α - 1))) :=
    measurable_const.mul (measurable_rpow_const' _).ennreal_ofReal
  rw [lintegral_const_mul _ hmeas, lintegral_const_mul _
    (measurable_rpow_const' _).ennreal_ofReal]
  change J * (ENNReal.ofReal α * _) = ENNReal.ofReal α * _ * J
  ring_nf

/-- For $k>\alpha$, the source-norm moment identity has the same constant as in (I.5.17). -/
theorem lintegral_sourceNormPiOne_of_hom
    {P : E → ℝ} (hρnonneg : ∀ x, 0 ≤ ρ x) (hPm : Measurable P) {α k : ℝ}
    (hα : 0 < α) (hk : α < k)
    (hhom : ∀ c : ℝ, 0 < c → ∀ x : E, P (c • x) = c ^ k * P x) :
    ∫⁻ x, ENNReal.ofReal (P x) ∂(sourceNormPiOne ρ α μ) =
      ENNReal.ofReal (α / (k - α)) *
        ∫⁻ x in sourceNormBall ρ 1, ENNReal.ofReal (P x) ∂μ := by
  rw [lintegral_sourceNormPiOne_hom_expand μ hρcont hρhom hρnonneg hPm hhom,
    lintegral_Ioc_zero_rpow (by linarith : -1 < k - α - 1) zero_le_one,
    show k - α - 1 + 1 = k - α by ring_nf, Real.one_rpow,
    ← ENNReal.ofReal_mul hα.le]
  congr 2
  ring_nf

end SourceNormDensity

/-- Powers no smaller than `x⁻¹` have infinite Lebesgue integral at the origin. -/
theorem lintegral_Ioc_zero_rpow_eq_top_of_le_neg_one {q R : ℝ}
    (hq : q ≤ -1) (hR : 0 < R) :
    ∫⁻ t in Ioc (0 : ℝ) R, ENNReal.ofReal (t ^ q) = ∞ := by
  by_contra htop
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) R)] fun t : ℝ => t ^ q := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact Real.rpow_nonneg ht.1.le q
  have hInt : IntegrableOn (fun t : ℝ => t ^ q) (Ioc (0 : ℝ) R) :=
    (lintegral_ofReal_ne_top_iff_integrable
      (measurable_rpow_const' q).aestronglyMeasurable hnn).mp htop
  have hIntoo : IntegrableOn (fun t : ℝ => t ^ q) (Ioo (0 : ℝ) R) :=
    (integrableOn_Ioc_iff_integrableOn_Ioo).mp hInt
  have hfinite := (intervalIntegral.integrableOn_Ioo_rpow_iff hR).mp hIntoo
  linarith

/-- A continuous, positive-definite homogeneous radius is bounded below by the ambient norm. -/
theorem exists_pos_mul_norm_le_sourceRadius {ρ : E → ℝ} (hρzero : ρ 0 = 0)
    (hρcont : Continuous ρ) (hρpos : ∀ x : E, x ≠ 0 → 0 < ρ x)
    (hρhom : ∀ c : ℝ, 0 < c → ∀ x : E, ρ (c • x) = c * ρ x) :
    ∃ m : ℝ, 0 < m ∧ ∀ x : E, m * ‖x‖ ≤ ρ x := by
  have hne : (sphere (0 : E) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  obtain ⟨x₀, hx₀, hmin⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn hne
    hρcont.continuousOn
  have hx₀ne : x₀ ≠ 0 := by
    intro h
    rw [h] at hx₀
    simp at hx₀
  refine ⟨ρ x₀, hρpos x₀ hx₀ne, fun x => ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp [hρzero]
  · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hu : ‖x‖⁻¹ • x ∈ sphere (0 : E) 1 := by
      rw [mem_sphere, dist_zero_right, norm_smul, norm_inv, Real.norm_eq_abs,
        abs_of_pos hxn]
      field_simp
    have hscaled : ρ (‖x‖ • (‖x‖⁻¹ • x)) = ‖x‖ * ρ (‖x‖⁻¹ • x) := by
      rw [hρhom _ hxn]
    rw [smul_smul, mul_inv_cancel₀ hxn.ne', one_smul] at hscaled
    rw [hscaled, mul_comm (ρ x₀) ‖x‖]
    exact mul_le_mul_of_nonneg_left (hmin hu) hxn.le

/-- The quadratic moment over a source-norm unit ball is finite. -/
theorem lintegral_sourceNormBall_norm_sq_ne_top (μ : Measure E) [μ.IsAddHaarMeasure]
    {ρ : E → ℝ} (hρzero : ρ 0 = 0) (hρcont : Continuous ρ)
    (hρpos : ∀ x : E, x ≠ 0 → 0 < ρ x)
    (hρhom : ∀ c : ℝ, 0 < c → ∀ x : E, ρ (c • x) = c * ρ x) :
    (∫⁻ x in sourceNormBall ρ 1, ENNReal.ofReal (‖x‖ ^ 2) ∂μ) ≠ ∞ := by
  obtain ⟨m, hm, hmle⟩ := exists_pos_mul_norm_le_sourceRadius hρzero hρcont hρpos hρhom
  have hsub : sourceNormBall ρ 1 ⊆ ball (0 : E) (1 / m) := by
    intro x hx
    rw [mem_ball, dist_zero_right]
    apply (lt_div_iff₀ hm).2
    exact lt_of_le_of_lt (by simpa [mul_comm] using hmle x) hx
  have hcont : Continuous (fun x : E => ‖x‖ ^ 2) := by fun_prop
  have hInt : IntegrableOn (fun x : E => ‖x‖ ^ 2) (sourceNormBall ρ 1) μ :=
    (hcont.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E) (1 / m))).mono_set
      (hsub.trans ball_subset_closedBall)
  exact hInt.setLIntegral_lt_top.ne

/-- The literal source-norm Lévy measure has infinite total mass for every `α > 0`. -/
theorem sourceNormPiOne_univ_eq_top (μ : Measure E) [μ.IsAddHaarMeasure]
    {ρ : E → ℝ} (hρnonneg : ∀ x, 0 ≤ ρ x)
    (hρcont : Continuous ρ) (hρpos : ∀ x : E, x ≠ 0 → 0 < ρ x)
    (hρhom : ∀ c : ℝ, 0 < c → ∀ x : E, ρ (c • x) = c * ρ x)
    {α : ℝ} (hα : 0 < α) : sourceNormPiOne ρ α μ Set.univ = ∞ := by
  obtain ⟨y, hy⟩ := exists_ne (0 : E)
  have hyρ := hρpos y hy
  let x : E := (2 * ρ y)⁻¹ • y
  have hxρ : ρ x = 1 / 2 := by
    dsimp [x]
    rw [hρhom _ (inv_pos.mpr (by positivity)) y]
    field_simp
  have hx : x ∈ sourceNormBall ρ 1 := by
    change ρ x < 1
    rw [hxρ]
    norm_num
  have hBpos : 0 < μ (sourceNormBall ρ 1) :=
    (isOpen_lt hρcont continuous_const).measure_pos μ ⟨x, hx⟩
  have hexp := lintegral_sourceNormPiOne_hom_expand μ hρcont hρhom
    (P := fun _ : E => 1) hρnonneg measurable_const (α := α) (k := 0)
    (fun c _ x => by simp)
  have hdiv := lintegral_Ioc_zero_rpow_eq_top_of_le_neg_one
    (q := 0 - α - 1) (by linarith) zero_lt_one
  rw [hdiv] at hexp
  simp only [ENNReal.ofReal_one, lintegral_one] at hexp
  have hαe : ENNReal.ofReal α ≠ 0 := (ENNReal.ofReal_pos.mpr hα).ne'
  rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    ENNReal.mul_top hαe, ENNReal.top_mul hBpos.ne'] at hexp
  exact hexp

/-- The arbitrary source-norm measure satisfies the genuine Lévy second-moment bound
when `0 < α < 2`. -/
theorem sourceNormPiOne_levy_measure (μ : Measure E) [μ.IsAddHaarMeasure]
    {ρ : E → ℝ} (hρzero : ρ 0 = 0) (hρnonneg : ∀ x, 0 ≤ ρ x)
    (hρcont : Continuous ρ) (hρpos : ∀ x : E, x ≠ 0 → 0 < ρ x)
    (hρhom : ∀ c : ℝ, 0 < c → ∀ x : E, ρ (c • x) = c * ρ x)
    {α : ℝ} (hα : 0 < α) (hα2 : α < 2) :
    ∫⁻ x, ENNReal.ofReal (min (‖x‖ ^ 2) 1) ∂(sourceNormPiOne ρ α μ) ≠ ∞ := by
  have hmoment := lintegral_sourceNormPiOne_of_hom μ hρcont hρhom
    (P := fun x : E => ‖x‖ ^ 2) hρnonneg (by fun_prop) hα hα2 (fun c hc x => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, mul_pow, ← Real.rpow_natCast]
      norm_num)
  have hJ := lintegral_sourceNormBall_norm_sq_ne_top μ hρzero hρcont hρpos hρhom
  have hfin : (ENNReal.ofReal (α / (2 - α)) *
      ∫⁻ x in sourceNormBall ρ 1, ENNReal.ofReal (‖x‖ ^ 2) ∂μ) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hJ
  rw [← hmoment] at hfin
  refine ne_top_of_le_ne_top hfin ?_
  exact lintegral_mono fun x => ENNReal.ofReal_le_ofReal (min_le_left _ _)

/-- Positive-time Haar absolute continuity integrates through an exponential clock. -/
theorem expOne_bind_levyTransition_absolutelyContinuous_of_pos
    (μ Pi : Measure E) [μ.IsAddHaarMeasure]
    (hPi : ∫⁻ x, ENNReal.ofReal (min (‖x‖ ^ 2) 1) ∂Pi ≠ ∞)
    (hsymm : Measure.map (fun x : E => -x) Pi = Pi)
    (hAC : ∀ t : ℝ≥0, 0 < t → (levyTransition Pi hPi hsymm t : Measure E) ≪ μ) :
    expOne.bind (fun t : ℝ => (levyTransition Pi hPi hsymm t.toNNReal : Measure E)) ≪ μ := by
  have hκ : Measurable (fun t : ℝ =>
      (levyTransition Pi hPi hsymm t.toNNReal : Measure E)) :=
    measurable_levyTransition_toNNReal Pi hPi hsymm
  refine Measure.AbsolutelyContinuous.mk fun s hs hμs => ?_
  rw [Measure.bind_apply hs hκ.aemeasurable]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [ae_pos_expOne] with t ht
  exact (hAC t.toNNReal (Real.toNNReal_pos.mpr ht)) hμs

/-- The literal source density is even whenever the source radius is even. -/
theorem sourceNormPiOneDensity_neg {ρ : E → ℝ} (hρeven : ∀ x : E, ρ (-x) = ρ x)
    (α : ℝ) (x : E) : sourceNormPiOneDensity ρ α (-x) = sourceNormPiOneDensity ρ α x := by
  simp only [sourceNormPiOneDensity, hρeven]

/-- Symmetry of the arbitrary-source-norm unit-cutoff Lévy measure. -/
theorem sourceNormPiOne_symm (μ : Measure E) [μ.IsAddHaarMeasure] {ρ : E → ℝ}
    (hρcont : Continuous ρ) (hρeven : ∀ x : E, ρ (-x) = ρ x) (α : ℝ) :
    Measure.map (fun x : E => -x) (sourceNormPiOne ρ α μ) = sourceNormPiOne ρ α μ := by
  have hρm : Measurable (sourceNormPiOneDensity ρ α) :=
    measurable_sourceNormPiOneDensity hρcont α
  have hρ : ∀ x, sourceNormPiOneDensity ρ α (-x) = sourceNormPiOneDensity ρ α x :=
    sourceNormPiOneDensity_neg hρeven α
  rw [sourceNormPiOne]
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply measurable_neg hs, withDensity_apply _ (measurable_neg hs),
    withDensity_apply _ hs]
  have hstep : ∫⁻ x in (fun x : E => -x) ⁻¹' s, sourceNormPiOneDensity ρ α x ∂μ =
      ∫⁻ x, (s.indicator (sourceNormPiOneDensity ρ α)) (-x) ∂μ := by
    rw [← lintegral_indicator (measurable_neg hs)]
    apply lintegral_congr
    intro x
    by_cases hx : x ∈ (fun x : E => -x) ⁻¹' s
    · have hx' : -x ∈ s := hx
      rw [indicator_of_mem hx, Set.indicator_of_mem hx', hρ]
    · have hx' : -x ∉ s := hx
      rw [indicator_of_notMem hx, Set.indicator_of_notMem hx']
  rw [hstep, ← lintegral_map (f := s.indicator (sourceNormPiOneDensity ρ α))
    (g := fun x : E => -x) (hρm.indicator hs) measurable_neg,
    map_neg_eq_self_haar μ, lintegral_indicator hs]

/-- The arbitrary-source-norm Lévy measure is absolutely continuous by construction. -/
theorem sourceNormPiOne_absolutelyContinuous (μ : Measure E) (ρ : E → ℝ) (α : ℝ) :
    sourceNormPiOne ρ α μ ≪ μ := withDensity_absolutelyContinuous _ _

/-- Fixed positive-time absolute continuity for the actual arbitrary-source-norm `Π₁` law. -/
theorem sourceNormPiOne_levyTransition_absolutelyContinuous_of_pos
    (μ : Measure E) [μ.IsAddHaarMeasure] {ρ : E → ℝ} (hρzero : ρ 0 = 0)
    (hρnonneg : ∀ x, 0 ≤ ρ x) (hρcont : Continuous ρ)
    (hρpos : ∀ x : E, x ≠ 0 → 0 < ρ x)
    (hρhom : ∀ c : ℝ, 0 < c → ∀ x : E, ρ (c • x) = c * ρ x)
    (hρeven : ∀ x : E, ρ (-x) = ρ x) {α : ℝ} (hα : 0 < α) (hα2 : α < 2)
    {t : ℝ≥0} (ht : 0 < t) :
    (levyTransition (sourceNormPiOne ρ α μ)
      (sourceNormPiOne_levy_measure μ hρzero hρnonneg hρcont hρpos hρhom hα hα2)
      (sourceNormPiOne_symm μ hρcont hρeven α) t : Measure E) ≪ μ := by
  exact levyTransition_absolutelyContinuous_of_infinite_ac μ _
    (sourceNormPiOne_levy_measure μ hρzero hρnonneg hρcont hρpos hρhom hα hα2)
    (sourceNormPiOne_symm μ hρcont hρeven α)
    (sourceNormPiOne_univ_eq_top μ hρnonneg hρcont hρpos hρhom hα)
    (sourceNormPiOne_absolutelyContinuous μ ρ α) ht

/-- **Stable branch of Lemma I.5.17 in an arbitrary source norm.**  The exponentially
stopped law of the literal (I.5.16) Lévy measure is Haar-absolutely continuous. -/
theorem expOne_bind_sourceNormPiOne_absolutelyContinuous
    (μ : Measure E) [μ.IsAddHaarMeasure] {ρ : E → ℝ} (hρzero : ρ 0 = 0)
    (hρnonneg : ∀ x, 0 ≤ ρ x) (hρcont : Continuous ρ)
    (hρpos : ∀ x : E, x ≠ 0 → 0 < ρ x)
    (hρhom : ∀ c : ℝ, 0 < c → ∀ x : E, ρ (c • x) = c * ρ x)
    (hρeven : ∀ x : E, ρ (-x) = ρ x) {α : ℝ} (hα : 0 < α) (hα2 : α < 2) :
    expOne.bind (fun t : ℝ =>
      (levyTransition (sourceNormPiOne ρ α μ)
        (sourceNormPiOne_levy_measure μ hρzero hρnonneg hρcont hρpos hρhom hα hα2)
        (sourceNormPiOne_symm μ hρcont hρeven α) t.toNNReal : Measure E)) ≪ μ := by
  apply expOne_bind_levyTransition_absolutelyContinuous_of_pos μ _
  intro t ht
  exact sourceNormPiOne_levyTransition_absolutelyContinuous_of_pos μ hρzero hρnonneg
    hρcont hρpos hρhom hρeven hα hα2 ht

section SourceModelAssembly

open PercLib.CriticalLRP.Orchestration
open scoped Matrix MatrixOrder RealInnerProductSpace

variable (M : SourceModelData)

local instance : Nonempty (Fin M.d) := ⟨⟨0, M.hd⟩⟩

/-- The source radius transported to the Euclidean carrier used by Fourier analysis. -/
noncomputable def sourceModelRadius : EuclideanSpace ℝ (Fin M.d) → ℝ := fun x =>
  M.S.ρ (EuclideanSpace.equiv (Fin M.d) ℝ x)

theorem sourceModelRadius_zero : sourceModelRadius M 0 = 0 := by
  simpa [sourceModelRadius] using M.S.ρ_zero

theorem sourceModelRadius_nonneg (x : EuclideanSpace ℝ (Fin M.d)) :
    0 ≤ sourceModelRadius M x := by
  have h := M.S.ρ_add_le (EuclideanSpace.equiv (Fin M.d) ℝ x)
    (-EuclideanSpace.equiv (Fin M.d) ℝ x)
  rw [add_neg_cancel, M.S.ρ_zero, M.S.ρ_neg] at h
  change 0 ≤ M.S.ρ (EuclideanSpace.equiv (Fin M.d) ℝ x)
  linarith

theorem sourceModelRadius_continuous : Continuous (sourceModelRadius M) := by
  exact M.S.ρ_continuous.comp (EuclideanSpace.equiv (Fin M.d) ℝ).continuous

theorem sourceModelRadius_pos {x : EuclideanSpace ℝ (Fin M.d)} (hx : x ≠ 0) :
    0 < sourceModelRadius M x := by
  apply M.S.ρ_pos
  simpa using (EuclideanSpace.equiv (Fin M.d) ℝ).injective.ne hx

theorem sourceModelRadius_neg (x : EuclideanSpace ℝ (Fin M.d)) :
    sourceModelRadius M (-x) = sourceModelRadius M x := by
  simpa [sourceModelRadius] using M.S.ρ_neg (EuclideanSpace.equiv (Fin M.d) ℝ x)

theorem sourceModelRadius_hom (c : ℝ) (hc : 0 < c)
    (x : EuclideanSpace ℝ (Fin M.d)) :
    sourceModelRadius M (c • x) = c * sourceModelRadius M x := by
  simp only [sourceModelRadius, map_smul, M.S.ρ_smul, abs_of_pos hc]

/-- Nonnegativity follows from the source norm's symmetry and triangle inequality. -/
theorem sourceModelData_rho_nonneg (x : Fin M.d → ℝ) : 0 ≤ M.S.ρ x := by
  have h := M.S.ρ_add_le x (-x)
  rw [add_neg_cancel, M.S.ρ_zero, M.S.ρ_neg] at h
  linarith

/-- Positive scalar homogeneity in the form used by the radial layer-cake proof. -/
theorem sourceModelData_rho_hom (c : ℝ) (hc : 0 < c) (x : Fin M.d → ℝ) :
    M.S.ρ (c • x) = c * M.S.ρ x := by
  rw [M.S.ρ_smul, abs_of_pos hc]

/-- The actual source-model stable displacement law exists, has the correct characteristic
function, and is absolutely continuous with respect to Lebesgue measure. -/
theorem sourceModelData_exists_stable_displacement_ac (hα2 : M.α < 2) :
    ∃ ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin M.d)),
      (∀ u : EuclideanSpace ℝ (Fin M.d),
        charFun (ν : Measure (EuclideanSpace ℝ (Fin M.d))) u =
          ((1 + levyPsi
            (sourceNormPiOne (sourceModelRadius M) M.α volume) u : ℝ) : ℂ)⁻¹) ∧
      (ν : Measure (EuclideanSpace ℝ (Fin M.d))) ≪ volume := by
  let hPi := sourceNormPiOne_levy_measure volume (sourceModelRadius_zero M)
    (sourceModelRadius_nonneg M) (sourceModelRadius_continuous M)
    (fun _ hx => sourceModelRadius_pos M hx) (sourceModelRadius_hom M) M.hα hα2
  let hsymm := sourceNormPiOne_symm volume (sourceModelRadius_continuous M)
    (sourceModelRadius_neg M) M.α
  have hκ : Measurable (fun t : ℝ =>
      (levyTransition (sourceNormPiOne (sourceModelRadius M) M.α volume) hPi hsymm
        t.toNNReal : Measure (EuclideanSpace ℝ (Fin M.d)))) :=
    measurable_levyTransition_toNNReal _ hPi hsymm
  let mix : ProbabilityMeasure (EuclideanSpace ℝ (Fin M.d)) :=
    ⟨expOne.bind (fun t : ℝ =>
      (levyTransition (sourceNormPiOne (sourceModelRadius M) M.α volume) hPi hsymm
        t.toNNReal : Measure (EuclideanSpace ℝ (Fin M.d)))),
      MeasureTheory.isProbabilityMeasure_bind hκ.aemeasurable
        (ae_of_all _ fun t => (levyTransition _ hPi hsymm t.toNNReal).2)⟩
  refine ⟨mix, charFun_expOne_bind_levyTransition _ hPi hsymm, ?_⟩
  apply expOne_bind_levyTransition_absolutelyContinuous_of_pos volume _
  intro t ht
  exact sourceNormPiOne_levyTransition_absolutelyContinuous_of_pos volume
    (sourceModelRadius_zero M) (sourceModelRadius_nonneg M) (sourceModelRadius_continuous M)
    (fun _ hx => sourceModelRadius_pos M hx) (sourceModelRadius_hom M)
    (sourceModelRadius_neg M) M.hα hα2 ht

/-- **Two-branch source displacement carrier for Lemma I.5.17.**  The stable branch transports
`M.S.ρ` by the canonical identity equivalence.  The Gaussian branch keeps the supplied source
covariance; its identification from earlier percolation estimates is outside this lemma. -/
theorem sourceModelData_exists_displacement_ac_two_branch
    {Cov : Matrix (Fin M.d) (Fin M.d) ℝ} (hCov : Cov.PosDef) :
    (M.α < 2 → ∃ ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin M.d)),
      (∀ u : EuclideanSpace ℝ (Fin M.d),
        charFun (ν : Measure (EuclideanSpace ℝ (Fin M.d))) u =
          ((1 + levyPsi
            (sourceNormPiOne (sourceModelRadius M) M.α volume) u : ℝ) : ℂ)⁻¹) ∧
      (ν : Measure (EuclideanSpace ℝ (Fin M.d))) ≪ volume) ∧
    (2 ≤ M.α → ∃ ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin M.d)),
      (∀ u : EuclideanSpace ℝ (Fin M.d),
        charFun (ν : Measure (EuclideanSpace ℝ (Fin M.d))) u =
          (1 + ((inner ℝ
            ((Matrix.toEuclideanCLM (n := Fin M.d) (𝕜 := ℝ) Cov) u) u : ℝ) : ℂ) /
            2)⁻¹) ∧ (ν : Measure (EuclideanSpace ℝ (Fin M.d))) ≪ volume) := by
  exact ⟨fun h => sourceModelData_exists_stable_displacement_ac M h,
    fun _ => exists_laplaceMixture_multivariateGaussian_zero_absolutelyContinuous hCov⟩

end SourceModelAssembly

/-
SOURCE_COMPARISON (Hutchcroft, arXiv:2508.18807v1, (I.5.16), Definition I.5.16,
Lemma I.5.17):

* `sourceNormPiOneDensity` is the literal nonnegative layer-cake density
  `α 1_{ρ≤1} ∫_{ρ}^1 s^{-d-α-1} ds`; the cutoff is encoded by the empty interval when
  `ρ > 1`.  `sourceModelRadius` applies the actual `SourceModelData.S.ρ` after the canonical
  identity equivalence from `EuclideanSpace`; no ellipsoidal or isotropic change of norm occurs.
* `sourceNormPiOne_levyTransition_absolutelyContinuous_of_pos` proves the fixed positive-time
  statement for `0 < α < 2`.  `expOne_bind_sourceNormPiOne_absolutelyContinuous` proves the
  corresponding exponentially stopped statement.  Time zero is excluded: its law is `dirac 0`.
* `sourceModelData_exists_displacement_ac_two_branch` takes an actual `SourceModelData M`
  and a `PosDef` matrix `Cov`.  If `M.α < 2`, it returns the actual stopped source-`Π₁` law,
  its characteristic-function identity, and `ν ≪ volume`.  If `2 ≤ M.α`, it returns the
  exponential-Gaussian law for that same matrix and `ν ≪ volume`.  Positive definiteness is
  required only in the Gaussian branch.  `M.S.unitBall_volume`, `M.K`, and `M.exists_error`
  are not analytic premises of this density-existence lemma; their use would be extraneous.
* The argument is an independently proved Sato-style finite-splitting argument, not a Lean
  formalization of Sato's cited Theorem 27.7.  The homogeneous Tonelli calculation proves both
  infinite total activity and the required second-moment Lévy bound for the literal density.
* Exclusions: this file does not identify `Cov` with the covariance produced by the earlier
  percolation estimates, prove convergence of any cluster law, construct a càdlàg process or
  CRT, or address the separate Brownian covariance-identification task.  No such convergence
  premise is used for absolute continuity.
-/

#print axioms sourceModelData_exists_stable_displacement_ac
#print axioms sourceModelData_exists_displacement_ac_two_branch
#print axioms levyPsi_add_measure'
#print axioms levyTransition_eq_addConv_compoundPoisson_of_split
#print axioms levyTransition_absolutelyContinuous_of_splits
#print axioms tendsto_toReal_measure_truncSet
#print axioms levyTransition_absolutelyContinuous_of_infinite_ac
#print axioms measurable_sourceNormPiOneDensity
#print axioms lintegral_sourceNormBall_hom
#print axioms lintegral_sourceNormPiOne_hom_expand
#print axioms lintegral_sourceNormPiOne_of_hom
#print axioms lintegral_Ioc_zero_rpow_eq_top_of_le_neg_one
#print axioms exists_pos_mul_norm_le_sourceRadius
#print axioms lintegral_sourceNormBall_norm_sq_ne_top
#print axioms sourceNormPiOne_univ_eq_top
#print axioms sourceNormPiOne_levy_measure
#print axioms expOne_bind_levyTransition_absolutelyContinuous_of_pos
#print axioms sourceNormPiOne_symm
#print axioms sourceNormPiOne_absolutelyContinuous
#print axioms sourceNormPiOne_levyTransition_absolutelyContinuous_of_pos
#print axioms expOne_bind_sourceNormPiOne_absolutelyContinuous

end PercLib.CriticalLRP.LevyAnalysis

/-!
# Direct source-law carrier for Lemma I.5.17

The existential stable construction transfers to the source's already named law by
characteristic-function uniqueness. No cluster convergence or covariance identification occurs.
-/

open MeasureTheory ProbabilityTheory
open PercLib.CriticalLRP.Orchestration
open scoped Matrix MatrixOrder RealInnerProductSpace

namespace PercLib.CriticalLRP.LevyAnalysis

/-- Any source-`Π₁` stopped-law carrier is absolutely continuous. This is the direct stable
form of Lemma I.5.17, rather than merely existence of some absolutely continuous law. -/
theorem sourceModelData_absolutelyContinuous_of_stable_charFun
    (M : SourceModelData) (hα2 : M.α < 2)
    (ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin M.d)))
    (hν : ∀ u : EuclideanSpace ℝ (Fin M.d),
      charFun (ν : Measure (EuclideanSpace ℝ (Fin M.d))) u =
        ((1 + levyPsi
          (sourceNormPiOne (sourceModelRadius M) M.α volume) u : ℝ) : ℂ)⁻¹) :
    (ν : Measure (EuclideanSpace ℝ (Fin M.d))) ≪ volume := by
  obtain ⟨ν₀, hν₀, hν₀ac⟩ := sourceModelData_exists_stable_displacement_ac M hα2
  have heq : (ν : Measure (EuclideanSpace ℝ (Fin M.d))) =
      (ν₀ : Measure (EuclideanSpace ℝ (Fin M.d))) := by
    apply Measure.ext_of_charFun
    funext u
    rw [hν u, hν₀ u]
  rw [heq]
  exact hν₀ac

#print axioms sourceModelData_absolutelyContinuous_of_stable_charFun

end PercLib.CriticalLRP.LevyAnalysis

/-!
# Focused covariance-interface checks

These commands do not add a mathematical declaration. They expose the exact source-covariance
inlet and its axiom dependencies alongside the independently rebuilt arbitrary-norm packet.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix MatrixOrder RealInnerProductSpace
open PercLib.CriticalLRP.Orchestration
open PercLib.CriticalLRP.Orchestration.M2
open PercLib.CriticalLRP.Orchestration.M2.DirectionalCovariance
open PercLib.CriticalLRP.LevyAnalysis

#check sourceModelData_exists_displacement_ac_two_branch
#check sourceModelData_exists_stable_displacement_ac
#check sourceNormPiOne_levy_measure
#check sourceNormPiOne_univ_eq_top
#check sourceNormPiOne_symm
#check sourceNormPiOne_levyTransition_absolutelyContinuous_of_pos
#check expOne_bind_sourceNormPiOne_absolutelyContinuous
#check absolutelyContinuous_of_charFun_multivariateGaussian_zero
#check exists_density_of_charFun_multivariateGaussian_zero
#check posDef_of_tendsto_normalizedCutoffCovariance
#check normalizedSourceBallMatrix_posDef
#check charFun_expGaussianMixture_of_tendsto_normalizedCutoffCovariance
#check expGaussianMixture_absolutelyContinuous_of_tendsto_covariance

#print axioms absolutelyContinuous_of_charFun_multivariateGaussian_zero
#print axioms exists_density_of_charFun_multivariateGaussian_zero
#print axioms posDef_of_tendsto_normalizedCutoffCovariance
#print axioms normalizedSourceBallMatrix_posDef
#print axioms charFun_expGaussianMixture_of_tendsto_normalizedCutoffCovariance
#print axioms expGaussianMixture_absolutelyContinuous_of_tendsto_covariance
