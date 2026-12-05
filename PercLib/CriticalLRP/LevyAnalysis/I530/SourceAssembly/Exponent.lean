/-
Integrated from `.ultramath/smx9u3mr3/m5/I530SourceAssembly/Exponent.lean`.
Production base: 02feb43807cc159ad3ae2fb37bae8b8dfab7a480; Lean 4.35.0.
Imported from the reviewed smx9u3mr3 packet; remaining source inputs stay explicit.
-/

module

public import PercLib.CriticalLRP.LevyAnalysis.I530.SourceAssembly.Defs

/-!
# Layer-cake/Euler differentiation on an arbitrary normed carrier

These lemmas do not use an inner product on the source-norm carrier.  They are
the normed-space form of the displacement-series derivative used in (I.5.43).
-/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.unusedSectionVars false

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter ProbabilityTheory WithLp
open scoped ENNReal NNReal Topology Pointwise BigOperators RealInnerProductSpace MatrixOrder

namespace PercLib.CriticalLRP.LevyAnalysis.I530.SourceAssembly

open PercLib.CriticalLRP.Orchestration
open PercLib.CriticalLRP.LevyAnalysis
open PercLib.CriticalLRP.LevyAnalysis.I535
open PercLib.CriticalLRP.LevyAnalysis.I535.SourceSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

lemma radialBallSeriesTerm_nonneg (μ : Measure E) [μ.IsAddHaarMeasure]
    (ℓ : E →L[ℝ] ℝ) (p : ℕ) : 0 ≤ radialBallSeriesTerm μ ℓ p := by
  unfold radialBallSeriesTerm
  exact div_nonneg (integral_nonneg fun x => pow_of_two_dvd_nonneg ⟨p + 1, by ring⟩)
    (factorial_cast_pos _).le

lemma radialBallSeriesTerm_le (μ : Measure E) [μ.IsAddHaarMeasure]
    (ℓ : E →L[ℝ] ℝ) (p : ℕ) : radialBallSeriesTerm μ ℓ p ≤
      (∫⁻ _y in Metric.ball (0 : E) 1, (1 : ℝ≥0∞) ∂μ).toReal *
        (‖ℓ‖ ^ (2 * p + 2) / ((2 * p + 2).factorial : ℝ)) := by
  have h := integral_pow_le_of_norm_le (E := E) μ ℓ (N := 2 * p + 2) ⟨p + 1, by ring⟩
  unfold radialBallSeriesTerm
  calc
    (∫ x in Metric.ball (0 : E) 1, (ℓ x) ^ (2 * p + 2) ∂μ) /
        ((2 * p + 2).factorial : ℝ) ≤
        (‖ℓ‖ ^ (2 * p + 2) * (∫⁻ _y in Metric.ball (0 : E) 1,
          (1 : ℝ≥0∞) ∂μ).toReal) / ((2 * p + 2).factorial : ℝ) :=
      div_le_div_of_nonneg_right h (factorial_cast_pos _).le
    _ = _ := by ring

lemma summable_radialBallSeriesTerm (μ : Measure E) [μ.IsAddHaarMeasure]
    (ℓ : E →L[ℝ] ℝ) : Summable (radialBallSeriesTerm μ ℓ) := by
  have hc : Summable (fun p : ℕ => ‖ℓ‖ ^ (2 * p + 2) / ((2 * p + 2).factorial : ℝ)) := by
    have h := (summable_nat_add_iff 1).2 (Real.hasSum_cosh ‖ℓ‖).summable
    refine h.congr fun p => ?_
    rw [Nat.mul_succ]
  exact Summable.of_nonneg_of_le (radialBallSeriesTerm_nonneg μ ℓ)
    (radialBallSeriesTerm_le μ ℓ) (hc.mul_left
      ((∫⁻ _y in Metric.ball (0 : E) 1, (1 : ℝ≥0∞) ∂μ).toReal))

/-- The source-ball expansion; no inner-product structure is required. -/
lemma radialBallCoshDefect_eq_tsum (μ : Measure E) [μ.IsAddHaarMeasure]
    (ℓ : E →L[ℝ] ℝ) :
    radialBallCoshDefect μ ℓ = ∑' p, radialBallSeriesTerm μ ℓ p := by
  have hInt : IntegrableOn (fun x => Real.cosh (ℓ x) - 1) (Metric.ball (0 : E) 1) μ := by
    exact (by fun_prop : Continuous fun x => Real.cosh (ℓ x) - 1).continuousOn
      |>.integrableOn_compact (isCompact_closedBall 0 1) |>.mono_set
        Metric.ball_subset_closedBall
  have hnonneg : ∀ᵐ x ∂(μ.restrict (Metric.ball (0 : E) 1)),
      0 ≤ Real.cosh (ℓ x) - 1 := ae_of_all _ fun x => cosh_sub_one_nonneg' _
  have h_eq : ENNReal.ofReal (radialBallCoshDefect μ ℓ) =
      ENNReal.ofReal (∑' p, radialBallSeriesTerm μ ℓ p) := by
    rw [radialBallCoshDefect, ofReal_integral_eq_lintegral_ofReal hInt hnonneg]
    classical
    have hpt : ∀ x : E, ENNReal.ofReal (Real.cosh (ℓ x) - 1) =
        ∑' p : ℕ, ENNReal.ofReal ((ℓ x) ^ (2 * p + 2) /
          ((2 * p + 2).factorial : ℝ)) := by
      intro x
      have hsum : Summable (fun p : ℕ =>
          (ℓ x) ^ (2 * p + 2) / ((2 * p + 2).factorial : ℝ)) := by
        have h := (summable_nat_add_iff 1).2 (Real.hasSum_cosh (ℓ x)).summable
        refine h.congr fun p => ?_
        rw [Nat.mul_succ]
      rw [cosh_sub_one_eq_tsum, ENNReal.ofReal_tsum_of_nonneg
        (fun p => div_nonneg (pow_of_two_dvd_nonneg (x := ℓ x) ⟨p + 1, by ring⟩)
          (factorial_cast_pos _).le) hsum]
    rw [show (fun x : E => ENNReal.ofReal (Real.cosh (ℓ x) - 1)) =
        (fun x : E => ∑' p : ℕ, ENNReal.ofReal ((ℓ x) ^ (2 * p + 2) /
          ((2 * p + 2).factorial : ℝ))) from funext hpt]
    rw [lintegral_tsum (fun p => by fun_prop), ENNReal.ofReal_tsum_of_nonneg
      (radialBallSeriesTerm_nonneg μ ℓ) (summable_radialBallSeriesTerm μ ℓ)]
    refine tsum_congr fun p => ?_
    have hfac : (0 : ℝ) < 1 / ((2 * p + 2).factorial : ℝ) :=
      div_pos one_pos (factorial_cast_pos _)
    have h1 : ∫⁻ x in Metric.ball (0 : E) 1,
        ENNReal.ofReal ((ℓ x) ^ (2 * p + 2) / ((2 * p + 2).factorial : ℝ)) ∂μ =
        ENNReal.ofReal (1 / ((2 * p + 2).factorial : ℝ)) *
          ∫⁻ x in Metric.ball (0 : E) 1, ENNReal.ofReal ((ℓ x) ^ (2 * p + 2)) ∂μ := by
      have hpt' : ∀ x : E, ENNReal.ofReal ((ℓ x) ^ (2 * p + 2) /
            ((2 * p + 2).factorial : ℝ)) =
          ENNReal.ofReal (1 / ((2 * p + 2).factorial : ℝ)) *
            ENNReal.ofReal ((ℓ x) ^ (2 * p + 2)) := by
        intro x
        rw [← ENNReal.ofReal_mul hfac.le]
        congr 1
        ring
      simp_rw [hpt']
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have h2 : ∫⁻ x in Metric.ball (0 : E) 1, ENNReal.ofReal ((ℓ x) ^ (2 * p + 2)) ∂μ =
        ENNReal.ofReal (∫ x in Metric.ball (0 : E) 1, (ℓ x) ^ (2 * p + 2) ∂μ) := by
      have hpow : IntegrableOn (fun x => (ℓ x) ^ (2 * p + 2))
          (Metric.ball (0 : E) 1) μ := by
        exact (by fun_prop : Continuous fun x => (ℓ x) ^ (2 * p + 2)).continuousOn
          |>.integrableOn_compact (isCompact_closedBall 0 1) |>.mono_set
            Metric.ball_subset_closedBall
      exact (ofReal_integral_eq_lintegral_ofReal hpow
        (ae_of_all _ fun x => pow_of_two_dvd_nonneg ⟨p + 1, by ring⟩)).symm
    rw [h1, h2, ← ENNReal.ofReal_mul hfac.le]
    congr 1
    unfold radialBallSeriesTerm
    ring
  exact (ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg fun x => cosh_sub_one_nonneg' _)
    (tsum_nonneg (radialBallSeriesTerm_nonneg μ ℓ))).mp h_eq

/-- The real cutoff exponent is the displacement series on a normed carrier. -/
lemma radialCoshExponent_eq_tsum (μ : Measure E) [μ.IsAddHaarMeasure]
    {α : ℝ} (hα : 0 < α) (hα2 : α < 2) (ℓ : E →L[ℝ] ℝ) :
    radialCoshExponent μ α ℓ = ∑' p, levySeriesTerm μ α ℓ p := by
  have hmain : ENNReal.ofReal (radialCoshExponent μ α ℓ) =
      ENNReal.ofReal (∑' p, levySeriesTerm μ α ℓ p) := by
    rw [radialCoshExponent, ofReal_integral_eq_lintegral_ofReal
      (integrable_cosh_sub_one_PiOne μ hα hα2 ℓ)
      (ae_of_all _ fun x => cosh_sub_one_nonneg' _),
      lintegral_cosh_sub_one_PiOne μ hα hα2 ℓ,
      ENNReal.ofReal_tsum_of_nonneg (levySeriesTerm_nonneg μ hα hα2 ℓ)
        (summable_levySeriesTerm μ hα hα2 ℓ)]
  exact (ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg fun x => cosh_sub_one_nonneg' _)
    (tsum_nonneg (levySeriesTerm_nonneg μ hα hα2 ℓ))).mp hmain

lemma levySeriesTerm_smul_clm (μ : Measure E) (α : ℝ) (ℓ : E →L[ℝ] ℝ)
    (s : ℝ) (p : ℕ) :
    levySeriesTerm μ α (s • ℓ) p = s ^ (2 * p + 2) * levySeriesTerm μ α ℓ p := by
  unfold levySeriesTerm
  simp_rw [smul_apply, smul_eq_mul, mul_pow]
  rw [MeasureTheory.integral_const_mul]
  ring

lemma radial_levySeriesTerm_nat_mul_summable (μ : Measure E) [μ.IsAddHaarMeasure]
    {α : ℝ} (hα : 0 < α) (hα2 : α < 2) (ℓ : E →L[ℝ] ℝ) :
    Summable (fun p : ℕ => ((2 * p + 2 : ℕ) : ℝ) * levySeriesTerm μ α ℓ p) := by
  let C : ℝ := α / (2 - α) * (∫⁻ _y in Metric.ball (0 : E) 1, (1 : ℝ≥0∞) ∂μ).toReal
  have hmajor := (summable_nat_mul_factorial_div ‖ℓ‖).mul_left C
  apply Summable.of_nonneg_of_le (fun p => mul_nonneg (by positivity)
    (levySeriesTerm_nonneg μ hα hα2 ℓ p)) _ hmajor
  intro p
  calc
    ((2 * p + 2 : ℕ) : ℝ) * levySeriesTerm μ α ℓ p ≤
        ((2 * p + 2 : ℕ) : ℝ) *
          ((α / (2 - α) * (∫⁻ _y in Metric.ball (0 : E) 1,
            (1 : ℝ≥0∞) ∂μ).toReal) *
            (‖ℓ‖ ^ (2 * p + 2) / ((2 * p + 2).factorial : ℝ))) :=
      mul_le_mul_of_nonneg_left (levySeriesTerm_le_majorant μ hα hα2 ℓ p) (by positivity)
    _ = C * (((2 * p + 2 : ℕ) : ℝ) *
        (‖ℓ‖ ^ (2 * p + 2) / ((2 * p + 2).factorial : ℝ))) := by
      dsimp [C]
      ring

lemma levySeriesTerm_nat_mul_eq_radial (μ : Measure E) [μ.IsAddHaarMeasure]
    {α : ℝ} (hα : 0 < α) (hα2 : α < 2) (ℓ : E →L[ℝ] ℝ) (p : ℕ) :
    ((2 * p + 2 : ℕ) : ℝ) * levySeriesTerm μ α ℓ p =
      α * (levySeriesTerm μ α ℓ p + radialBallSeriesTerm μ ℓ p) := by
  have hN : (0 : ℝ) < ((2 * p + 2 : ℕ) : ℝ) := by positivity
  have hNa : (0 : ℝ) < ((2 * p + 2 : ℕ) : ℝ) - α := by
    have h2 : (2 : ℝ) ≤ ((2 * p + 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 ≤ 2 * p + 2)
    linarith
  unfold levySeriesTerm radialBallSeriesTerm
  field_simp
  ring

/-- Layer-cake/Euler derivative at cutoff one, on the literal normed carrier. -/
theorem hasDerivAt_radialCoshExponent_smul (μ : Measure E) [μ.IsAddHaarMeasure]
    {α : ℝ} (hα : 0 < α) (hα2 : α < 2) (ℓ : E →L[ℝ] ℝ) :
    HasDerivAt (fun s : ℝ => radialCoshExponent μ α (s • ℓ))
      (α * (radialCoshExponent μ α ℓ + radialBallCoshDefect μ ℓ)) 1 := by
  let A : ℕ → ℝ := levySeriesTerm μ α ℓ
  let g : ℕ → ℝ → ℝ := fun p s => s ^ (2 * p + 2) * A p
  let g' : ℕ → ℝ → ℝ := fun p s => ((2 * p + 2 : ℕ) : ℝ) *
    s ^ (2 * p + 1) * A p
  let C : ℝ := α / (2 - α) * (∫⁻ _y in Metric.ball (0 : E) 1, (1 : ℝ≥0∞) ∂μ).toReal
  let r : ℝ := 2 * ‖ℓ‖
  let M : ℕ → ℝ := fun p => (C / 2) * (((2 * p + 2 : ℕ) : ℝ) *
    (r ^ (2 * p + 2) / ((2 * p + 2).factorial : ℝ)))
  have hM : Summable M := (summable_nat_mul_factorial_div r).mul_left (C / 2)
  have hderiv : ∀ p, ∀ s ∈ Set.Ioo (-1 / 2 : ℝ) (3 / 2),
      HasDerivAt (g p) (g' p s) s := by
    intro p s _hs
    simpa only [g, g', show 2 * p + 2 - 1 = 2 * p + 1 by omega] using
      (hasDerivAt_pow (2 * p + 2) s).mul_const (A p)
  have hbound : ∀ p, ∀ s ∈ Set.Ioo (-1 / 2 : ℝ) (3 / 2), ‖g' p s‖ ≤ M p := by
    intro p s hs
    have hs' : |s| < 2 := by
      rw [abs_lt]
      constructor <;> linarith [hs.1, hs.2]
    have hA0 : 0 ≤ A p := levySeriesTerm_nonneg μ hα hα2 ℓ p
    have hA := levySeriesTerm_le_majorant μ hα hα2 ℓ p
    change ‖((2 * p + 2 : ℕ) : ℝ) * s ^ (2 * p + 1) * A p‖ ≤ M p
    simp only [norm_mul, _root_.norm_natCast, Real.norm_eq_abs, abs_of_nonneg hA0, abs_pow]
    have hspow : |s| ^ (2 * p + 1) ≤ (2 : ℝ) ^ (2 * p + 1) :=
      pow_le_pow_left₀ (abs_nonneg _) hs'.le _
    calc
      ((2 * p + 2 : ℕ) : ℝ) * |s| ^ (2 * p + 1) * A p ≤
          ((2 * p + 2 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * p + 1) *
            (α / (2 - α) * (∫⁻ _y in Metric.ball (0 : E) 1,
              (1 : ℝ≥0∞) ∂μ).toReal) *
              (‖ℓ‖ ^ (2 * p + 2) / ((2 * p + 2).factorial : ℝ)) := by
        have hprod := mul_le_mul hspow hA hA0 (by positivity)
        have hN0 : (0 : ℝ) ≤ ((2 * p + 2 : ℕ) : ℝ) := by positivity
        simpa only [A, mul_assoc] using mul_le_mul_of_nonneg_left hprod hN0
      _ = M p := by
        dsimp [M, C, r]
        rw [mul_pow]
        ring
  have hpoint (s : ℝ) : radialCoshExponent μ α (s • ℓ) = ∑' p, g p s := by
    rw [radialCoshExponent_eq_tsum μ hα hα2]
    exact tsum_congr fun p => levySeriesTerm_smul_clm μ α ℓ s p
  have hsum1 : Summable (fun p => g p 1) := by
    simpa only [g, one_pow, one_mul, A] using summable_levySeriesTerm μ hα hα2 ℓ
  have hmain := hasDerivAt_tsum_of_isPreconnected hM isOpen_Ioo isPreconnected_Ioo
    hderiv hbound (show (1 : ℝ) ∈ Set.Ioo (-1 / 2 : ℝ) (3 / 2) by norm_num)
    hsum1 (show (1 : ℝ) ∈ Set.Ioo (-1 / 2 : ℝ) (3 / 2) by norm_num)
  have hfun : (fun s : ℝ => radialCoshExponent μ α (s • ℓ)) = fun s => ∑' p, g p s :=
    funext hpoint
  rw [hfun]
  convert hmain using 1
  simp only [g', one_pow, mul_one]
  symm
  rw [show (∑' p, ((2 * p + 2 : ℕ) : ℝ) * A p) =
      α * (radialCoshExponent μ α ℓ + radialBallCoshDefect μ ℓ) from by
    rw [radialCoshExponent_eq_tsum μ hα hα2 ℓ, radialBallCoshDefect_eq_tsum]
    rw [← (summable_levySeriesTerm μ hα hα2 ℓ).tsum_add
      (summable_radialBallSeriesTerm μ ℓ), ← tsum_mul_left]
    exact tsum_congr fun p => levySeriesTerm_nat_mul_eq_radial μ hα hα2 ℓ p]

end PercLib.CriticalLRP.LevyAnalysis.I530.SourceAssembly
