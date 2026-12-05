/-
Source-faithful stable components for Proposition I.5.30 of
arXiv:2508.18807v1.  This file differentiates the actual cutoff Levy
exponents and characteristic functions; it does not assert the pointwise
transition-density derivative or the full spatial-tree recurrence.
-/
module

public import PercLib.CriticalLRP.LevyAnalysis.LevyTransition.Scaling
public import PercLib.CriticalLRP.LevyAnalysis.LevyTransition.StoppedDensity.Basic
public import PercLib.CriticalLRP.LevyAnalysis.LevyTransition.PiLamAbsoluteContinuity.Basic
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.LConvolution
public import PercLib.CriticalLRP.LevyAnalysis.I535.Basic
public import PercLib.CriticalLRP.LevyAnalysis.BrownianResolvent.Basic
public import PercLib.CriticalLRP.Analysis.TreeRecurrence.Scaling
public import PercLib.CriticalLRP.LevyAnalysis.DispersionMGF
public import PercLib.CriticalLRP.LevyAnalysis.BrownianStoppedDensity.CovarianceClock.Basic
public import Mathlib.Probability.Moments.IntegrableExpMul
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Stable cutoff differentiation

The proofs use the exact scaling identity `PiLam_eq_smul_map_PiOne`.  In
particular, no Radon--Nikodym representative of a fixed-time transition law
is differentiated and no analytic regularity is added as a hypothesis.
-/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false

@[expose] public section

open MeasureTheory Metric Set Filter ProbabilityTheory
open Module Complex
open scoped ENNReal NNReal Topology Pointwise BigOperators

namespace PercLib.CriticalLRP.LevyAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- The slope of the cutoff Levy exponent at `lam = 1`, before identifying
its equivalent unit-ball integral form. -/
noncomputable def piLamSlope (α : ℝ) (μ : Measure E) (u : E) : ℝ :=
  (∫ x, inner ℝ x u * Real.sin (inner ℝ x u) ∂(PiOne α μ)) -
    α * levyPsi (PiOne α μ) u

/-- The characteristic function of the unnormalized stopped resolvent with
clock rate `lam^(-α)` and generator `PiLam α lam μ`. -/
noncomputable def piLamResolventCharFun (α lam : ℝ) (μ : Measure E) (u : E) : ℂ :=
  (((lam ^ (-α) + levyPsi (PiLam α lam μ) u : ℝ)) : ℂ)⁻¹

/-- The actual unit-cutoff stable law stopped at an independent rate-one
exponential time. -/
noncomputable def piOneStoppedMeasure (μ : Measure E) [μ.IsAddHaarMeasure]
    {α : ℝ} (hα : 0 < α) (hα2 : α < 2) : Measure E :=
  expOne.bind (fun t : ℝ =>
    (piOneTransition μ hα hα2 t.toNNReal : Measure E))

/-- The exponentially stopped unit-cutoff law is a probability measure. -/
instance instIsProbabilityMeasurePiOneStoppedMeasure
    (μ : Measure E) [μ.IsAddHaarMeasure] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) :
    IsProbabilityMeasure (piOneStoppedMeasure μ hα hα2) := by
  unfold piOneStoppedMeasure
  apply isProbabilityMeasure_bind (m := expOne)
  · simpa only [piOneTransition] using
      (measurable_levyTransition_toNNReal (PiOne α μ)
        (PiOne_levy_measure μ hα hα2) (PiOne_symm μ α)).aemeasurable
  · exact ae_of_all _ fun t => (piOneTransition μ hα hα2 t.toNNReal).2

/-- The characteristic function of the actual exponentially stopped stable law. -/
theorem charFun_piOneStoppedMeasure
    (μ : Measure E) [μ.IsAddHaarMeasure] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (u : E) :
    charFun (piOneStoppedMeasure μ hα hα2) u =
      ((1 + levyPsi (PiOne α μ) u : ℝ) : ℂ)⁻¹ := by
  simpa only [piOneStoppedMeasure, piOneTransition] using
    charFun_expOne_bind_levyTransition (PiOne α μ)
      (PiOne_levy_measure μ hα hα2) (PiOne_symm μ α) u

/-- The characteristic function of a Haar unit-volume unit-ball measure is
`1-ψ_B`, by finiteness and reflection symmetry. -/
theorem charFun_restrict_ball_unitVolume
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (hball : μ (Metric.ball (0 : E) 1) = 1) (u : E) :
    charFun (μ.restrict (Metric.ball (0 : E) 1)) u =
      1 - ((show ℝ from ∫ x in Metric.ball (0 : E) 1,
        (1 - Real.cos (inner ℝ x u)) ∂μ) : ℂ) := by
  let ρ : Measure E := μ.restrict (Metric.ball (0 : E) 1)
  let _ : IsFiniteMeasure ρ := ⟨by
    change (μ.restrict (Metric.ball (0 : E) 1)) Set.univ < ⊤
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact measure_ball_lt_top⟩
  have hsymm : Measure.map (fun x : E => -x) ρ = ρ := by
    apply map_neg_restrict_of_invariant μ (map_neg_eq_self_haar μ) measurableSet_ball
    intro x
    simp
  have hreal : ρ.real Set.univ = 1 := by
    dsimp [ρ]
    rw [Measure.real_def, Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter, hball]
    simp
  dsimp [ρ] at hsymm hreal ⊢
  rw [charFun_eq_real_sub _ hsymm u, hreal]
  simp only [Complex.ofReal_one, levyPsi]

/-- Open and closed unit balls restrict additive Haar measure equally, since
their difference is the Haar-null unit sphere. -/
theorem restrict_ball_eq_restrict_closedBall
    (μ : Measure E) [μ.IsAddHaarMeasure] :
    μ.restrict (Metric.ball (0 : E) 1) =
      μ.restrict (Metric.closedBall (0 : E) 1) := by
  apply Measure.restrict_congr_set
  apply ae_eq_of_subset_of_measure_ge Metric.ball_subset_closedBall
  · rw [Measure.addHaar_closedBall_eq_addHaar_ball]
  · exact measurableSet_ball.nullMeasurableSet
  · exact measure_closedBall_lt_top.ne

/-- The truncated real cutoff density is nonnegative. -/
theorem levyRealLam_nonneg {α lam : ℝ} (hα : 0 < α) (x : E) :
    0 ≤ levyRealLam (E := E) α lam x := by
  have hd : (0 : ℝ) < (finrank ℝ E : ℝ) := by
    exact_mod_cast Module.finrank_pos (R := ℝ) (M := E)
  exact mul_nonneg (div_nonneg hα.le (by linarith)) (le_max_right _ _)

/-- The truncated real cutoff density vanishes outside its closed support. -/
theorem levyRealLam_eq_zero_of_le {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    {x : E} (hx : lam ≤ ‖x‖) : levyRealLam (E := E) α lam x = 0 := by
  have hd : (0 : ℝ) < (finrank ℝ E : ℝ) := by
    exact_mod_cast Module.finrank_pos (R := ℝ) (M := E)
  have hpow : ‖x‖ ^ (-(finrank ℝ E : ℝ) - α) ≤ lam ^ (-(finrank ℝ E : ℝ) - α) :=
    Real.rpow_le_rpow_of_nonpos hlam hx (by linarith)
  unfold levyRealLam
  rw [max_eq_right (sub_nonpos.mpr hpow), mul_zero]

/-- The Levy exponent of `PiLam` as an integral of its real density against
additive Haar measure. -/
theorem levyPsi_PiLam_eq_integral (μ : Measure E) [μ.IsAddHaarMeasure]
    {α lam : ℝ} (hα : 0 < α) (u : E) :
    levyPsi (PiLam α lam μ) u =
      ∫ x, (1 - Real.cos (inner ℝ x u)) * levyRealLam α lam x ∂μ := by
  unfold levyPsi PiLam
  rw [integral_withDensity_eq_integral_toReal_smul
    (f := levyDensLam (E := E) α lam)
    (g := fun x : E => 1 - Real.cos (inner ℝ x u))
    (measurable_levyDensLam α lam) (by
      filter_upwards with x
      exact ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards with x
  rw [levyDensLam_eq_ofReal hα,
    ENNReal.toReal_ofReal (levyRealLam_nonneg hα x), smul_eq_mul]
  ring

/-- The cosine test for the unit cutoff is integrable against the real
Haar density.  This is transported from the actual `PiOne` Levy measure. -/
theorem integrable_one_sub_cos_levyRealLam_one
    (μ : Measure E) [μ.IsAddHaarMeasure] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (u : E) :
    Integrable (fun x : E =>
      (1 - Real.cos (inner ℝ x u)) * levyRealLam α 1 x) μ := by
  have hInt := integrable_one_sub_cos_inner (PiOne α μ)
    (PiOne_levy_measure μ hα hα2) u
  have hInt' : Integrable (fun x : E => (levyDensLam α 1 x).toReal •
      (1 - Real.cos (inner ℝ x u))) μ := by
    apply (integrable_withDensity_iff_integrable_smul'
      (f := levyDensLam (E := E) α 1)
      (g := fun x : E => 1 - Real.cos (inner ℝ x u))
      (measurable_levyDensLam α 1) (by
        filter_upwards with x
        exact ENNReal.ofReal_lt_top)).mp
    simpa only [PiOne, PiLam] using hInt
  refine hInt'.congr ?_
  filter_upwards with x
  rw [levyDensLam_eq_ofReal hα,
    ENNReal.toReal_ofReal (levyRealLam_nonneg hα x), smul_eq_mul]
  ring

/-- A uniform local Lipschitz bound for the cutoff density, including its
nondifferentiable moving boundary. -/
theorem lipschitzOnWith_levyRealLam_local {α : ℝ} (hα : 0 < α) (x : E) :
    LipschitzOnWith
      (Real.toNNReal (α * (1 / 2 : ℝ) ^ (-(finrank ℝ E : ℝ) - α - 1)))
      (fun lam : ℝ => levyRealLam α lam x) (Set.Ioo (1 / 2 : ℝ) (3 / 2)) := by
  let q : ℝ := -(finrank ℝ E : ℝ) - α
  let c : ℝ := α / ((finrank ℝ E : ℝ) + α)
  let M : ℝ := (1 / 2 : ℝ) ^ (q - 1)
  have hd : (0 : ℝ) < (finrank ℝ E : ℝ) := by
    exact_mod_cast Module.finrank_pos (R := ℝ) (M := E)
  have hq : q < 0 := by dsimp [q]; linarith
  have hc : 0 ≤ c := div_nonneg hα.le (by linarith)
  have hcq : c * (-q) = α := by
    dsimp [c, q]
    have hden : (finrank ℝ E : ℝ) + α ≠ 0 := by linarith
    field_simp
    ring
  have hrepr (n : ℝ) : levyRealLam (E := E) α n x =
      max (c * (‖x‖ ^ q - n ^ q)) 0 := by
    unfold levyRealLam
    change c * max (‖x‖ ^ q - n ^ q) 0 = _
    rw [mul_max_of_nonneg _ _ hc, mul_zero]
  have hgd : ∀ n ∈ Set.Ioo (1 / 2 : ℝ) (3 / 2),
      HasDerivAt (fun l : ℝ => c * (‖x‖ ^ q - l ^ q))
        (c * (0 - q * n ^ (q - 1))) n := by
    intro n hn
    have hn0 : n ≠ 0 := (lt_trans (by norm_num) hn.1).ne'
    have hr := Real.hasDerivAt_rpow_const (x := n) (p := q) (Or.inl hn0)
    exact ((hasDerivAt_const n (‖x‖ ^ q)).sub hr).const_mul c
  have hgb : ∀ n ∈ Set.Ioo (1 / 2 : ℝ) (3 / 2),
      ‖c * (0 - q * n ^ (q - 1))‖ ≤ α * M := by
    intro n hn
    have hqn : q * n ^ (q - 1) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hq.le
        (Real.rpow_nonneg (by linarith [hn.1]) _)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hc (sub_nonneg.mpr hqn))]
    have hrpow : n ^ (q - 1) ≤ M := by
      dsimp [M]
      exact Real.rpow_le_rpow_of_nonpos (by norm_num) hn.1.le (by linarith)
    have hcq0 : 0 ≤ c * (-q) := mul_nonneg hc (by linarith)
    calc
      c * (0 - q * n ^ (q - 1)) = (c * (-q)) * n ^ (q - 1) := by ring
      _ ≤ (c * (-q)) * M := mul_le_mul_of_nonneg_left hrpow hcq0
      _ = α * M := by rw [hcq]
  apply LipschitzOnWith.of_dist_le'
  intro l hl m hm
  have hraw : ‖c * (‖x‖ ^ q - l ^ q) - c * (‖x‖ ^ q - m ^ q)‖ ≤
      (α * M) * ‖l - m‖ := by
    exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun n : ℝ => c * (‖x‖ ^ q - n ^ q))
      (f' := fun n : ℝ => c * (0 - q * n ^ (q - 1)))
      (fun n hn => (hgd n hn).hasDerivWithinAt) hgb (convex_Ioo _ _) hm hl
  rw [Real.dist_eq, hrepr l, hrepr m]
  calc
    |max (c * (‖x‖ ^ q - l ^ q)) 0 - max (c * (‖x‖ ^ q - m ^ q)) 0| ≤
        max |(c * (‖x‖ ^ q - l ^ q)) - (c * (‖x‖ ^ q - m ^ q))| |0 - 0| :=
      abs_max_sub_max_le_max _ _ _ _
    _ = |c * (‖x‖ ^ q - l ^ q) - c * (‖x‖ ^ q - m ^ q)| := by simp
    _ = ‖c * (‖x‖ ^ q - l ^ q) - c * (‖x‖ ^ q - m ^ q)‖ := by
      rw [Real.norm_eq_abs]
    _ ≤ (α * M) * ‖l - m‖ := hraw
    _ = (α * M) * |l - m| := by rw [Real.norm_eq_abs]

/-- Differentiate the unit-cutoff Levy exponent along a spatial ray.

The local dominant is `2 * ‖u‖² * ‖x‖²`: the estimate `|sin y| ≤ |y>`
cancels the unbounded linear factor in the derivative, and the second
moment of `PiOne` is finite throughout `0 < α < 2`.
-/
theorem hasDerivAt_levyPsi_PiOne_smul_one
    (μ : Measure E) [μ.IsAddHaarMeasure] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (u : E) :
    HasDerivAt (fun lam : ℝ => levyPsi (PiOne α μ) (lam • u))
      (∫ x, inner ℝ x u * Real.sin (inner ℝ x u) ∂(PiOne α μ)) 1 := by
  have hs : Set.Ioo (0 : ℝ) 2 ∈ 𝓝 (1 : ℝ) :=
    Ioo_mem_nhds (by norm_num) (by norm_num)
  have hF_meas : ∀ᶠ lam : ℝ in 𝓝 1, AEStronglyMeasurable
      (fun x : E => 1 - Real.cos (inner ℝ x (lam • u))) (PiOne α μ) := by
    filter_upwards with lam
    fun_prop
  have hF_int : Integrable
      (fun x : E => 1 - Real.cos (inner ℝ x ((1 : ℝ) • u))) (PiOne α μ) := by
    exact integrable_one_sub_cos_inner (PiOne α μ)
      (PiOne_levy_measure μ hα hα2) ((1 : ℝ) • u)
  have hF'_meas : AEStronglyMeasurable
      (fun x : E => inner ℝ x u * Real.sin (inner ℝ x ((1 : ℝ) • u)))
      (PiOne α μ) := by
    fun_prop
  have hbound : ∀ᵐ x ∂(PiOne α μ), ∀ lam ∈ Set.Ioo (0 : ℝ) 2,
      ‖inner ℝ x u * Real.sin (inner ℝ x (lam • u))‖ ≤
        2 * ‖u‖ ^ 2 * ‖x‖ ^ 2 := by
    filter_upwards with x
    intro lam hlam
    rw [inner_smul_right, Real.norm_eq_abs, abs_mul]
    have hsq : (inner ℝ x u) ^ 2 ≤ ‖x‖ ^ 2 * ‖u‖ ^ 2 := by
      have h := abs_real_inner_le_norm x u
      have h' := pow_le_pow_left₀ (abs_nonneg (inner ℝ x u)) h 2
      simpa only [sq_abs, mul_pow] using h'
    calc
      |inner ℝ x u| * |Real.sin (lam * inner ℝ x u)|
          ≤ |inner ℝ x u| * |lam * inner ℝ x u| :=
            mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (abs_nonneg _)
      _ = lam * (inner ℝ x u) ^ 2 := by
            rw [abs_mul, abs_of_pos hlam.1]
            have habs : |inner ℝ x u| * |inner ℝ x u| =
                (inner ℝ x u) ^ 2 := by
              simpa only [pow_two] using (sq_abs (inner ℝ x u))
            calc
              |inner ℝ x u| * (lam * |inner ℝ x u|) =
                  lam * (|inner ℝ x u| * |inner ℝ x u|) := by ring
              _ = lam * (inner ℝ x u) ^ 2 := by rw [habs]
      _ ≤ 2 * (inner ℝ x u) ^ 2 := by
            have hsq0 : 0 ≤ (inner ℝ x u) ^ 2 := sq_nonneg _
            nlinarith [hlam.2]
      _ ≤ 2 * (‖x‖ ^ 2 * ‖u‖ ^ 2) := by
            gcongr
      _ = 2 * ‖u‖ ^ 2 * ‖x‖ ^ 2 := by ring
  have hbound_int : Integrable (fun x : E => 2 * ‖u‖ ^ 2 * ‖x‖ ^ 2)
      (PiOne α μ) := by
    exact (integrable_norm_sq_PiOne μ hα hα2).const_mul (2 * ‖u‖ ^ 2)
  have hdiff : ∀ᵐ x ∂(PiOne α μ), ∀ lam ∈ Set.Ioo (0 : ℝ) 2,
      HasDerivAt (fun l : ℝ => 1 - Real.cos (inner ℝ x (l • u)))
        (inner ℝ x u * Real.sin (inner ℝ x (lam • u))) lam := by
    filter_upwards with x
    intro lam _hlam
    have hlin : HasDerivAt (fun l : ℝ => l * inner ℝ x u)
        (inner ℝ x u) lam := by
      simpa using (hasDerivAt_id lam).mul_const (inner ℝ x u)
    have hcos := (Real.hasDerivAt_cos (lam * inner ℝ x u)).comp lam hlin
    have hsub := (hasDerivAt_const lam (1 : ℝ)).sub hcos
    rw [inner_smul_right]
    convert hsub using 1
    · funext l
      simp only [Pi.sub_apply, Function.comp_apply, inner_smul_right]
    · ring
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun lam x => 1 - Real.cos (inner ℝ x (lam • u)))
    (F' := fun lam x => inner ℝ x u * Real.sin (inner ℝ x (lam • u)))
    hs hF_meas hF_int hF'_meas hbound hbound_int hdiff).2
  simpa only [levyPsi, one_smul] using hmain

/-- Derivative of the actual cutoff Levy exponent at cutoff one.

The formula is the product-rule form of differentiating
`levyPsi (PiLam α lam μ) u = lam^(-α) * levyPsi (PiOne α μ) (lam • u)`.
It makes the negative `-α * ψ₁` contribution explicit.
-/
theorem hasDerivAt_levyPsi_PiLam_one
    (μ : Measure E) [μ.IsAddHaarMeasure] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (u : E) :
    HasDerivAt (fun lam : ℝ => levyPsi (PiLam α lam μ) u)
      ((∫ x, inner ℝ x u * Real.sin (inner ℝ x u) ∂(PiOne α μ)) -
        α * levyPsi (PiOne α μ) u) 1 := by
  have hpow : HasDerivAt (fun lam : ℝ => lam ^ (-α)) (-α) 1 := by
    convert Real.hasDerivAt_rpow_const (x := (1 : ℝ)) (p := -α)
      (Or.inl one_ne_zero) using 1
    norm_num
  have hray := hasDerivAt_levyPsi_PiOne_smul_one μ hα hα2 u
  have hexplicit : HasDerivAt
      (fun lam : ℝ => lam ^ (-α) * levyPsi (PiOne α μ) (lam • u))
      ((∫ x, inner ℝ x u * Real.sin (inner ℝ x u) ∂(PiOne α μ)) -
        α * levyPsi (PiOne α μ) u) 1 := by
    convert hpow.mul hray using 1
    norm_num
    ring
  apply hexplicit.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with lam hlam
  rw [levyPsi_PiLam μ hα hlam u]

/-- The source's unit-ball weak-derivative form of the cutoff Levy exponent.
The moving cutoff is handled by the local Lipschitz estimate, so only the
Haar-null cutoff sphere and the origin are excluded pointwise. -/
theorem hasDerivAt_levyPsi_PiLam_one_unitBall
    (μ : Measure E) [μ.IsAddHaarMeasure] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (u : E) :
    HasDerivAt (fun lam : ℝ => levyPsi (PiLam α lam μ) u)
      (α * ∫ x in Metric.ball (0 : E) 1,
        (1 - Real.cos (inner ℝ x u)) ∂μ) 1 := by
  let K : ℝ := α * (1 / 2 : ℝ) ^ (-(finrank ℝ E : ℝ) - α - 1)
  let bound : E → ℝ := fun x =>
    (2 * K) * (Metric.closedBall (0 : E) 2).indicator (fun _ => (1 : ℝ)) x
  have hK : 0 ≤ K := mul_nonneg hα.le (Real.rpow_nonneg (by norm_num) _)
  have hbound_nonneg (x : E) : 0 ≤ bound x := by
    by_cases hx : x ∈ Metric.closedBall (0 : E) 2
    · simp [bound, Set.indicator_of_mem hx, hK]
    · simp [bound, Set.indicator_of_notMem hx]
  have hs : Set.Ioo (1 / 2 : ℝ) (3 / 2) ∈ 𝓝 (1 : ℝ) :=
    Ioo_mem_nhds (by norm_num) (by norm_num)
  have hinner : Measurable (fun x : E => inner ℝ x u) := by fun_prop
  have hcos : Measurable (fun x : E => 1 - Real.cos (inner ℝ x u)) :=
    measurable_const.sub hinner.cos
  have hF_meas : ∀ᶠ lam : ℝ in 𝓝 1, AEStronglyMeasurable
      (fun x : E => (1 - Real.cos (inner ℝ x u)) * levyRealLam α lam x) μ := by
    filter_upwards with lam
    exact (hcos.mul (measurable_levyRealLam α lam)).aestronglyMeasurable
  have hF_int : Integrable
      (fun x : E => (1 - Real.cos (inner ℝ x u)) * levyRealLam α 1 x) μ :=
    integrable_one_sub_cos_levyRealLam_one μ hα hα2 u
  have hF'_meas : AEStronglyMeasurable (fun x : E =>
      (1 - Real.cos (inner ℝ x u)) *
        (Metric.ball (0 : E) 1).indicator (fun _ => α) x) μ := by
    exact (hcos.mul (measurable_const.indicator measurableSet_ball)).aestronglyMeasurable
  have h_lipsch : ∀ᵐ x ∂μ, LipschitzOnWith (Real.nnabs (bound x))
      (fun lam : ℝ => (1 - Real.cos (inner ℝ x u)) * levyRealLam α lam x)
      (Set.Ioo (1 / 2 : ℝ) (3 / 2)) := by
    filter_upwards with x
    rw [Real.nnabs_of_nonneg (hbound_nonneg x)]
    apply LipschitzOnWith.of_dist_le'
    intro l hl m hm
    by_cases hx : x ∈ Metric.closedBall (0 : E) 2
    · have hlipx := (lipschitzOnWith_levyRealLam_local hα x).dist_le_mul l hl m hm
      have hKcoe : ((Real.toNNReal K : ℝ≥0) : ℝ) = K := Real.coe_toNNReal K hK
      rw [hKcoe] at hlipx
      have hw0 : 0 ≤ 1 - Real.cos (inner ℝ x u) := one_sub_cos_nonneg _
      have hw2 : 1 - Real.cos (inner ℝ x u) ≤ 2 := one_sub_cos_le_two _
      simp only [bound, Set.indicator_of_mem hx, mul_one]
      calc
        dist ((1 - Real.cos (inner ℝ x u)) * levyRealLam α l x)
            ((1 - Real.cos (inner ℝ x u)) * levyRealLam α m x) =
            (1 - Real.cos (inner ℝ x u)) *
              dist (levyRealLam α l x) (levyRealLam α m x) := by
          rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg hw0]
        _ ≤ (1 - Real.cos (inner ℝ x u)) * (K * dist l m) :=
          mul_le_mul_of_nonneg_left hlipx hw0
        _ ≤ 2 * (K * dist l m) :=
          mul_le_mul_of_nonneg_right hw2 (mul_nonneg hK dist_nonneg)
        _ = (2 * K) * dist l m := by ring
    · have hxnorm : 2 < ‖x‖ := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hx
      have hzero (n : ℝ) (hn : n ∈ Set.Ioo (1 / 2 : ℝ) (3 / 2)) :
          levyRealLam (E := E) α n x = 0 := by
        apply levyRealLam_eq_zero_of_le hα (by linarith [hn.1])
        linarith [hn.2]
      simp [bound, Set.indicator_of_notMem hx, hzero l hl, hzero m hm]
  have hbound_int : Integrable bound μ := by
    dsimp [bound]
    exact ((integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const (hs := measure_closedBall_lt_top.ne) :
        IntegrableOn (fun _ : E => (1 : ℝ))
          (Metric.closedBall (0 : E) 2) μ)).const_mul (2 * K)
  have hdiff : ∀ᵐ x ∂μ, HasDerivAt
      (fun lam : ℝ => (1 - Real.cos (inner ℝ x u)) * levyRealLam α lam x)
      ((1 - Real.cos (inner ℝ x u)) *
        (Metric.ball (0 : E) 1).indicator (fun _ => α) x) 1 := by
    have hsphere : ∀ᵐ x ∂μ, ‖x‖ ≠ (1 : ℝ) := by
      rw [ae_iff]
      have hset : {x : E | ¬‖x‖ ≠ (1 : ℝ)} = Metric.sphere (0 : E) 1 := by
        ext x
        simp
      rw [hset]
      exact Measure.addHaar_sphere μ 0 1
    filter_upwards [ae_ne_zero μ, hsphere] with x hx0 hx1
    by_cases hxlt : ‖x‖ < (1 : ℝ)
    · have hd := hasDerivAt_levyRealLam_of_lt hα hx0 (by simpa using hxlt)
      have hmem : x ∈ Metric.ball (0 : E) 1 := by
        simpa [Metric.mem_ball, dist_zero_right] using hxlt
      simpa only [Set.indicator_of_mem hmem, Real.one_rpow, mul_one] using
        hd.const_mul (1 - Real.cos (inner ℝ x u))
    · have hxle : (1 : ℝ) ≤ ‖x‖ := le_of_not_gt hxlt
      have hxgt : (1 : ℝ) < ‖x‖ := lt_of_le_of_ne hxle (Ne.symm hx1)
      have hd := hasDerivAt_levyRealLam_of_gt hα one_pos hxgt
      have hnot : x ∉ Metric.ball (0 : E) 1 := by
        simpa [Metric.mem_ball, dist_zero_right] using hxle
      simpa only [Set.indicator_of_notMem hnot, mul_zero] using
        hd.const_mul (1 - Real.cos (inner ℝ x u))
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_lip
    (F := fun lam x => (1 - Real.cos (inner ℝ x u)) * levyRealLam α lam x)
    (F' := fun x => (1 - Real.cos (inner ℝ x u)) *
      (Metric.ball (0 : E) 1).indicator (fun _ => α) x)
    hs hF_meas hF_int hF'_meas h_lipsch hbound_int hdiff).2
  have hval : (∫ x, (1 - Real.cos (inner ℝ x u)) *
      (Metric.ball (0 : E) 1).indicator (fun _ => α) x ∂μ) =
      α * ∫ x in Metric.ball (0 : E) 1, (1 - Real.cos (inner ℝ x u)) ∂μ := by
    calc
      _ = ∫ x, (Metric.ball (0 : E) 1).indicator
          (fun y => (1 - Real.cos (inner ℝ y u)) * α) x ∂μ := by
        apply integral_congr_ae
        filter_upwards with x
        by_cases hx : x ∈ Metric.ball (0 : E) 1 <;>
          simp [Set.indicator_of_mem, Set.indicator_of_notMem, hx]
      _ = ∫ x in Metric.ball (0 : E) 1,
          (1 - Real.cos (inner ℝ x u)) * α ∂μ := integral_indicator measurableSet_ball
      _ = (∫ x in Metric.ball (0 : E) 1,
          (1 - Real.cos (inner ℝ x u)) ∂μ) * α := by rw [integral_mul_const]
      _ = _ := by ring
  rw [hval] at hmain
  apply hmain.congr_of_eventuallyEq
  filter_upwards with lam
  rw [levyPsi_PiLam_eq_integral μ hα u]

/-- The two calculations of the cutoff exponent derivative agree, identifying
its sine-integral form with the printed unit-ball integral. -/
theorem piLamSlope_eq_unitBall
    (μ : Measure E) [μ.IsAddHaarMeasure] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (u : E) :
    piLamSlope α μ u = α * ∫ x in Metric.ball (0 : E) 1,
      (1 - Real.cos (inner ℝ x u)) ∂μ := by
  unfold piLamSlope
  exact (hasDerivAt_levyPsi_PiLam_one μ hα hα2 u).unique
    (hasDerivAt_levyPsi_PiLam_one_unitBall μ hα hα2 u)

/-- Fixed-time characteristic-function derivative for the source's stable family.

This is the Fourier form of the `Pi_lam` differentiation in the proof of
(I.5.43).  No pointwise transition density or weak-derivative representative
is needed for this statement.
-/
theorem hasDerivAt_charFun_piLamTransition_one
    (μ : Measure E) [μ.IsAddHaarMeasure] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (t : ℝ≥0) (u : E) :
    HasDerivAt
      (fun lam : ℝ => charFun
        (piLamTransition μ hα hα2 lam t : Measure E) u)
      (Complex.exp (-(t : ℂ) * (levyPsi (PiLam α 1 μ) u : ℂ)) *
        (-(t : ℂ) * ((show ℝ from (∫ x,
          inner ℝ x u * Real.sin (inner ℝ x u) ∂(PiOne α μ)) -
          α * levyPsi (PiOne α μ) u) : ℂ))) 1 := by
  have hψ := hasDerivAt_levyPsi_PiLam_one μ hα hα2 u
  have hexp := (hψ.ofReal_comp.const_mul (-(t : ℂ))).cexp
  apply hexp.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with lam hlam
  rw [charFun_piLamTransition μ hα hα2 hlam]

/-- The exact time-integrated characteristic function of the unnormalized
stable resolvent.  The clock density is not normalized to mass one. -/
theorem charFun_piLamTransition_timeResolvent
    (μ : Measure E) [μ.IsAddHaarMeasure] {α lam : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (hlam : 0 < lam) (u : E) :
    (∫ s in Set.Ioi (0 : ℝ), (Real.exp (-(lam ^ (-α)) * s) : ℂ) *
      charFun (piLamTransition μ hα hα2 lam s.toNNReal : Measure E) u) =
      piLamResolventCharFun α lam μ u := by
  have hcombine : ∀ s ∈ Set.Ioi (0 : ℝ),
      (Real.exp (-(lam ^ (-α)) * s) : ℂ) *
        charFun (piLamTransition μ hα hα2 lam s.toNNReal : Measure E) u =
        ((Real.exp (-((lam ^ (-α) + levyPsi (PiLam α lam μ) u) * s)) : ℝ) : ℂ) := by
    intro s hs
    rw [charFun_piLamTransition μ hα hα2 hlam]
    have htime : (s.toNNReal : ℂ) = (s : ℂ) := by
      exact_mod_cast Real.coe_toNNReal s hs.le
    have hexp : Complex.exp (-(s.toNNReal : ℂ) *
        (levyPsi (PiLam α lam μ) u : ℂ)) =
        ((Real.exp (-(s * levyPsi (PiLam α lam μ) u)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]
      congr 1
      rw [htime]
      push_cast
      ring
    rw [hexp, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 2
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcombine]
  have hrate : 0 < lam ^ (-α) := Real.rpow_pos_of_pos hlam _
  have hsum : 0 < lam ^ (-α) + levyPsi (PiLam α lam μ) u :=
    add_pos_of_pos_of_nonneg hrate (levyPsi_nonneg _ _)
  have hreal : ∫ s in Set.Ioi (0 : ℝ),
      Real.exp (-((lam ^ (-α) + levyPsi (PiLam α lam μ) u) * s)) =
      (lam ^ (-α) + levyPsi (PiLam α lam μ) u)⁻¹ := by
    rw [show (fun s : ℝ =>
        Real.exp (-((lam ^ (-α) + levyPsi (PiLam α lam μ) u) * s))) =
        fun s : ℝ => Real.exp ((-(lam ^ (-α) +
          levyPsi (PiLam α lam μ) u)) * s) from by
      funext s
      rw [neg_mul]]
    rw [integral_exp_mul_Ioi (a := -(lam ^ (-α) +
      levyPsi (PiLam α lam μ) u)) (by linarith) 0, mul_zero, Real.exp_zero]
    field_simp
  unfold piLamResolventCharFun
  calc
    (∫ s in Set.Ioi (0 : ℝ),
        ((Real.exp (-((lam ^ (-α) + levyPsi (PiLam α lam μ) u) * s)) : ℝ) : ℂ)) =
        ((∫ s in Set.Ioi (0 : ℝ),
          Real.exp (-((lam ^ (-α) + levyPsi (PiLam α lam μ) u) * s)) : ℝ) : ℂ) :=
      integral_ofReal
    _ = (((lam ^ (-α) + levyPsi (PiLam α lam μ) u)⁻¹ : ℝ) : ℂ) := by rw [hreal]
    _ = (((lam ^ (-α) + levyPsi (PiLam α lam μ) u : ℝ)) : ℂ)⁻¹ :=
      Complex.ofReal_inv _

/-- Derivative of the exact stable resolvent characteristic function,
including both the cutoff derivative and the `lam^(-α)` clock. -/
theorem hasDerivAt_piLamResolventCharFun_one
    (μ : Measure E) [μ.IsAddHaarMeasure] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (u : E) :
    HasDerivAt (fun lam : ℝ => piLamResolventCharFun α lam μ u)
      (((α - piLamSlope α μ u : ℝ) : ℂ) /
        (((1 + levyPsi (PiOne α μ) u : ℝ) : ℂ) ^ 2)) 1 := by
  have hpow : HasDerivAt (fun lam : ℝ => lam ^ (-α)) (-α) 1 := by
    convert Real.hasDerivAt_rpow_const (x := (1 : ℝ)) (p := -α)
      (Or.inl one_ne_zero) using 1
    norm_num
  have hψ := hasDerivAt_levyPsi_PiLam_one μ hα hα2 u
  have hsum := hpow.add hψ
  have hpos : 0 < (1 : ℝ) ^ (-α) + levyPsi (PiLam α 1 μ) u := by
    rw [Real.one_rpow]
    exact add_pos_of_pos_of_nonneg one_pos (levyPsi_nonneg _ _)
  have hne : ((((1 : ℝ) ^ (-α) + levyPsi (PiLam α 1 μ) u : ℝ)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hpos.ne'
  have hinv := hsum.ofReal_comp.inv hne
  unfold piLamResolventCharFun piLamSlope
  convert hinv using 1
  push_cast
  norm_num [PiOne]
  ring

/-- The Fourier and Gamma-clock component of the stable part of (I.5.43),
proved on the actual positive-time transition characteristic functions. -/
theorem hasDerivAt_charFun_piLamTransition_timeResolvent
    (μ : Measure E) [μ.IsAddHaarMeasure] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (u : E) :
    HasDerivAt
      (fun lam : ℝ => ∫ s in Set.Ioi (0 : ℝ),
        (Real.exp (-(lam ^ (-α)) * s) : ℂ) *
          charFun (piLamTransition μ hα hα2 lam s.toNNReal : Measure E) u)
      (((α - piLamSlope α μ u : ℝ) : ℂ) /
        (((1 + levyPsi (PiOne α μ) u : ℝ) : ℂ) ^ 2)) 1 := by
  have h := hasDerivAt_piLamResolventCharFun_one μ hα hα2 u
  apply h.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with lam hlam
  rw [charFun_piLamTransition_timeResolvent μ hα hα2 hlam]

/-- Unit-ball form of the derivative of the unnormalized stable resolvent. -/
theorem hasDerivAt_piLamResolventCharFun_one_unitBall
    (μ : Measure E) [μ.IsAddHaarMeasure] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (u : E) :
    HasDerivAt (fun lam : ℝ => piLamResolventCharFun α lam μ u)
      (((α - α * (∫ x in Metric.ball (0 : E) 1,
          (1 - Real.cos (inner ℝ x u)) ∂μ) : ℝ) : ℂ) /
        (((1 + levyPsi (PiOne α μ) u : ℝ) : ℂ) ^ 2)) 1 := by
  have h := hasDerivAt_piLamResolventCharFun_one μ hα hα2 u
  rwa [piLamSlope_eq_unitBall μ hα hα2 u] at h

/-- Unit-ball form of the stable Fourier/Gamma-clock derivative on the actual
positive-time transition characteristic functions. -/
theorem hasDerivAt_charFun_piLamTransition_timeResolvent_unitBall
    (μ : Measure E) [μ.IsAddHaarMeasure] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (u : E) :
    HasDerivAt
      (fun lam : ℝ => ∫ s in Set.Ioi (0 : ℝ),
        (Real.exp (-(lam ^ (-α)) * s) : ℂ) *
          charFun (piLamTransition μ hα hα2 lam s.toNNReal : Measure E) u)
      (((α - α * (∫ x in Metric.ball (0 : E) 1,
          (1 - Real.cos (inner ℝ x u)) ∂μ) : ℝ) : ℂ) /
        (((1 + levyPsi (PiOne α μ) u : ℝ) : ℂ) ^ 2)) 1 := by
  have h := hasDerivAt_charFun_piLamTransition_timeResolvent μ hα hα2 u
  rwa [piLamSlope_eq_unitBall μ hα hα2 u] at h

/-- The stable resolvent derivative numerator is exactly the characteristic
function contribution `α * (κ * 1_B * κ)`. -/
theorem charFun_stable_ball_convolution
    (μ : Measure E) [μ.IsAddHaarMeasure] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2)
    (hball : μ (Metric.ball (0 : E) 1) = 1) (u : E) :
    (α : ℂ) * charFun (addConv
      (addConv (piOneStoppedMeasure μ hα hα2)
        (μ.restrict (Metric.ball (0 : E) 1)))
      (piOneStoppedMeasure μ hα hα2)) u =
      (((α - α * (∫ x in Metric.ball (0 : E) 1,
          (1 - Real.cos (inner ℝ x u)) ∂μ) : ℝ) : ℂ) /
        (((1 + levyPsi (PiOne α μ) u : ℝ) : ℂ) ^ 2)) := by
  let ρ : Measure E := μ.restrict (Metric.ball (0 : E) 1)
  let _ : IsFiniteMeasure ρ := ⟨by
    change (μ.restrict (Metric.ball (0 : E) 1)) Set.univ < ⊤
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact measure_ball_lt_top⟩
  change (α : ℂ) * charFun (addConv
    (addConv (piOneStoppedMeasure μ hα hα2) ρ)
    (piOneStoppedMeasure μ hα hα2)) u = _
  have hzreal : (0 : ℝ) < 1 + levyPsi (PiOne α μ) u :=
    add_pos_of_pos_of_nonneg one_pos (levyPsi_nonneg _ _)
  have hz : (((1 + levyPsi (PiOne α μ) u : ℝ) : ℂ)) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hzreal.ne'
  rw [charFun_addConv, charFun_addConv, charFun_piOneStoppedMeasure,
    show charFun ρ u = _ from charFun_restrict_ball_unitVolume μ hball u]
  push_cast
  field_simp [hz]

/-- Exact Fourier form of the stable half of (I.5.43): the resolvent
clock derivative is `α` times the stopped/stable-unit-ball/stopped
characteristic function. -/
theorem hasDerivAt_charFun_piLamTransition_timeResolvent_stable
    (μ : Measure E) [μ.IsAddHaarMeasure] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2)
    (hball : μ (Metric.ball (0 : E) 1) = 1) (u : E) :
    HasDerivAt
      (fun lam : ℝ => ∫ s in Set.Ioi (0 : ℝ),
        (Real.exp (-(lam ^ (-α)) * s) : ℂ) *
          charFun (piLamTransition μ hα hα2 lam s.toNNReal : Measure E) u)
      ((α : ℂ) * charFun (addConv
        (addConv (piOneStoppedMeasure μ hα hα2)
          (μ.restrict (Metric.ball (0 : E) 1)))
        (piOneStoppedMeasure μ hα hα2)) u) 1 := by
  have h := hasDerivAt_charFun_piLamTransition_timeResolvent_unitBall μ hα hα2 u
  rwa [← charFun_stable_ball_convolution μ hα hα2 hball u] at h

/-- Closed-unit-ball form of `hasDerivAt_charFun_piLamTransition_timeResolvent_stable`,
using the source's set `B = {x | ‖x‖ ≤ 1}`. -/
theorem hasDerivAt_charFun_piLamTransition_timeResolvent_closedBall
    (μ : Measure E) [μ.IsAddHaarMeasure] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2)
    (hball : μ (Metric.closedBall (0 : E) 1) = 1) (u : E) :
    HasDerivAt
      (fun lam : ℝ => ∫ s in Set.Ioi (0 : ℝ),
        (Real.exp (-(lam ^ (-α)) * s) : ℂ) *
          charFun (piLamTransition μ hα hα2 lam s.toNNReal : Measure E) u)
      ((α : ℂ) * charFun (addConv
        (addConv (piOneStoppedMeasure μ hα hα2)
          (μ.restrict (Metric.closedBall (0 : E) 1)))
        (piOneStoppedMeasure μ hα hα2)) u) 1 := by
  have hopen : μ (Metric.ball (0 : E) 1) = 1 := by
    rw [← Measure.addHaar_closedBall_eq_addHaar_ball]
    exact hball
  have h := hasDerivAt_charFun_piLamTransition_timeResolvent_stable
    μ hα hα2 hopen u
  rwa [restrict_ball_eq_restrict_closedBall] at h

#print axioms piLamSlope
#print axioms piLamResolventCharFun
#print axioms piOneStoppedMeasure
#print axioms hasDerivAt_levyPsi_PiOne_smul_one
#print axioms hasDerivAt_levyPsi_PiLam_one
#print axioms hasDerivAt_charFun_piLamTransition_one
#print axioms charFun_piLamTransition_timeResolvent
#print axioms hasDerivAt_piLamResolventCharFun_one
#print axioms hasDerivAt_charFun_piLamTransition_timeResolvent
#print axioms levyRealLam_nonneg
#print axioms levyRealLam_eq_zero_of_le
#print axioms levyPsi_PiLam_eq_integral
#print axioms integrable_one_sub_cos_levyRealLam_one
#print axioms lipschitzOnWith_levyRealLam_local
#print axioms hasDerivAt_levyPsi_PiLam_one_unitBall
#print axioms piLamSlope_eq_unitBall
#print axioms hasDerivAt_piLamResolventCharFun_one_unitBall
#print axioms hasDerivAt_charFun_piLamTransition_timeResolvent_unitBall
#print axioms instIsProbabilityMeasurePiOneStoppedMeasure
#print axioms charFun_piOneStoppedMeasure
#print axioms charFun_restrict_ball_unitVolume
#print axioms charFun_stable_ball_convolution
#print axioms hasDerivAt_charFun_piLamTransition_timeResolvent_stable
#print axioms restrict_ball_eq_restrict_closedBall
#print axioms hasDerivAt_charFun_piLamTransition_timeResolvent_closedBall

end PercLib.CriticalLRP.LevyAnalysis


/-! New pointwise Fourier-density work for Proposition I.5.30. -/
namespace PercLib.CriticalLRP.LevyAnalysis

open scoped FourierTransform RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- The cutoff Levy measure is dominated by the full stable Levy measure. -/
theorem piLam_le_piInf_pointwise (μ : Measure E) [μ.IsAddHaarMeasure] {α lam : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) : PiLam α lam μ ≤ PiInf α μ := by
  apply withDensity_mono
  exact ae_of_all _ (levyDensLam_le_levyDensInf hα hlam)

/-- Levy integrability of every positive cutoff, inherited from `PiInf`. -/
theorem piLam_levy_measure_pointwise (μ : Measure E) [μ.IsAddHaarMeasure]
    {α lam : ℝ} (hα : 0 < α) (hα2 : α < 2) (hlam : 0 < lam) :
    ∫⁻ x, ENNReal.ofReal (min (‖x‖ ^ 2) 1) ∂(PiLam α lam μ) ≠ ⊤ := by
  exact ne_top_of_le_ne_top (PiInf_levy_measure μ hα hα2)
    (lintegral_mono' (piLam_le_piInf_pointwise μ hα hlam) le_rfl)

/-- Cosine tests are integrable against every positive-cutoff real Levy density. -/
theorem integrable_one_sub_cos_levyRealLam (μ : Measure E) [μ.IsAddHaarMeasure]
    {α lam : ℝ} (hα : 0 < α) (hα2 : α < 2) (hlam : 0 < lam) (u : E) :
    Integrable (fun x : E =>
      (1 - Real.cos (inner ℝ x u)) * levyRealLam α lam x) μ := by
  have hInt := integrable_one_sub_cos_inner (PiLam α lam μ)
    (piLam_levy_measure_pointwise μ hα hα2 hlam) u
  have hInt' : Integrable (fun x : E => (levyDensLam α lam x).toReal •
      (1 - Real.cos (inner ℝ x u))) μ := by
    apply (integrable_withDensity_iff_integrable_smul'
      (f := levyDensLam (E := E) α lam)
      (g := fun x : E => 1 - Real.cos (inner ℝ x u))
      (measurable_levyDensLam α lam) (by
        filter_upwards with x
        exact ENNReal.ofReal_lt_top)).mp
    simpa only [PiLam] using hInt
  refine hInt'.congr ?_
  filter_upwards with x
  rw [levyDensLam_eq_ofReal hα,
    ENNReal.toReal_ofReal (levyRealLam_nonneg hα x), smul_eq_mul]
  ring

end PercLib.CriticalLRP.LevyAnalysis

namespace PercLib.CriticalLRP.LevyAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- The cutoff exponent is locally Lipschitz with one constant for all frequencies.
The constant is obtained by integrating the explicit compactly supported cutoff-density
bound, not by assuming differentiability of a transition density. -/
theorem exists_levyPsi_PiLam_lipschitz_local (μ : Measure E) [μ.IsAddHaarMeasure]
    {α : ℝ} (hα : 0 < α) (hα2 : α < 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : E, LipschitzOnWith (Real.toNNReal C)
      (fun lam : ℝ => levyPsi (PiLam α lam μ) u) (Set.Ioo (1 / 2 : ℝ) (3 / 2)) := by
  let K : ℝ := α * (1 / 2 : ℝ) ^ (-(finrank ℝ E : ℝ) - α - 1)
  let bound : E → ℝ := fun x =>
    (2 * K) * (Metric.closedBall (0 : E) 2).indicator (fun _ => (1 : ℝ)) x
  have hK : 0 ≤ K := mul_nonneg hα.le (Real.rpow_nonneg (by norm_num) _)
  have hbound_nonneg (x : E) : 0 ≤ bound x := by
    by_cases hx : x ∈ Metric.closedBall (0 : E) 2
    · simp [bound, Set.indicator_of_mem hx, hK]
    · simp [bound, Set.indicator_of_notMem hx]
  have hbound_int : Integrable bound μ := by
    dsimp [bound]
    exact ((integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const (hs := measure_closedBall_lt_top.ne) :
        IntegrableOn (fun _ : E => (1 : ℝ))
          (Metric.closedBall (0 : E) 2) μ)).const_mul (2 * K)
  have hpoint (u : E) (x : E) {l m : ℝ}
      (hl : l ∈ Set.Ioo (1 / 2 : ℝ) (3 / 2))
      (hm : m ∈ Set.Ioo (1 / 2 : ℝ) (3 / 2)) :
      ‖((1 - Real.cos (inner ℝ x u)) * levyRealLam α l x) -
        (1 - Real.cos (inner ℝ x u)) * levyRealLam α m x‖ ≤
          bound x * dist l m := by
    have hw0 : 0 ≤ 1 - Real.cos (inner ℝ x u) := one_sub_cos_nonneg _
    have hw2 : 1 - Real.cos (inner ℝ x u) ≤ 2 := one_sub_cos_le_two _
    by_cases hx : x ∈ Metric.closedBall (0 : E) 2
    · have hlipx := (lipschitzOnWith_levyRealLam_local hα x).dist_le_mul l hl m hm
      have hKcoe : ((Real.toNNReal K : ℝ≥0) : ℝ) = K := Real.coe_toNNReal K hK
      rw [hKcoe] at hlipx
      simp only [bound, Set.indicator_of_mem hx, mul_one]
      rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg hw0]
      calc
        (1 - Real.cos (inner ℝ x u)) * |levyRealLam α l x - levyRealLam α m x| =
            (1 - Real.cos (inner ℝ x u)) * dist (levyRealLam α l x)
              (levyRealLam α m x) := by rw [Real.dist_eq]
        _ ≤ (1 - Real.cos (inner ℝ x u)) * (K * dist l m) :=
          mul_le_mul_of_nonneg_left hlipx hw0
        _ ≤ 2 * (K * dist l m) :=
          mul_le_mul_of_nonneg_right hw2 (mul_nonneg hK dist_nonneg)
        _ = 2 * K * dist l m := by ring
    · have hxnorm : 2 < ‖x‖ := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hx
      have hzero (n : ℝ) (hn : n ∈ Set.Ioo (1 / 2 : ℝ) (3 / 2)) :
          levyRealLam (E := E) α n x = 0 := by
        apply levyRealLam_eq_zero_of_le hα (by linarith [hn.1])
        linarith [hn.2]
      simp [bound, Set.indicator_of_notMem hx, hzero l hl, hzero m hm]
  refine ⟨∫ x, bound x ∂μ, integral_nonneg hbound_nonneg, fun u => ?_⟩
  apply LipschitzOnWith.of_dist_le'
  intro l hl m hm
  have hl0 : 0 < l := by linarith [hl.1]
  have hm0 : 0 < m := by linarith [hm.1]
  have hFl := integrable_one_sub_cos_levyRealLam μ hα hα2 hl0 u
  have hFm := integrable_one_sub_cos_levyRealLam μ hα hα2 hm0 u
  rw [levyPsi_PiLam_eq_integral μ hα, levyPsi_PiLam_eq_integral μ hα,
    dist_eq_norm, ← integral_sub hFl hFm]
  calc
    ‖∫ x, ((1 - Real.cos (inner ℝ x u)) * levyRealLam α l x -
      (1 - Real.cos (inner ℝ x u)) * levyRealLam α m x) ∂μ‖ ≤
        ∫ x, ‖(1 - Real.cos (inner ℝ x u)) * levyRealLam α l x -
          (1 - Real.cos (inner ℝ x u)) * levyRealLam α m x‖ ∂μ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ x, bound x * dist l m ∂μ := by
      apply integral_mono_ae ((hFl.sub hFm).norm) (hbound_int.mul_const (dist l m))
      exact ae_of_all _ fun x => hpoint u x hl hm
    _ = (∫ x, bound x ∂μ) * dist l m := by rw [integral_mul_const]

end PercLib.CriticalLRP.LevyAnalysis

namespace PercLib.CriticalLRP.LevyAnalysis

open scoped FourierTransform RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- Spatial dilation preserves the explicit high-frequency coercivity constant. -/
theorem levyPsi_PiLam_coercive_uniform (μ : Measure E) [μ.IsAddHaarMeasure]
    {α lam : ℝ} (hα : 0 < α) (hα2 : α < 2) (hlam : 0 < lam) {u : E}
    (hu : 2 ≤ ‖lam • u‖) :
    ((2 / Real.pi ^ 2) * (α / ((finrank ℝ E : ℝ) + α) / 2) *
      ((2 + (finrank ℝ E : ℝ)) / (2 - α)) * ‖u‖ ^ α) *
        (piOneAngularMoment μ).toReal ≤ levyPsi (PiLam α lam μ) u := by
  have h := levyPsi_PiOne_coercive_uniform μ hα hα2 hu
  have hnorm : ‖lam • u‖ = lam * ‖u‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hlam]
  rw [hnorm, Real.mul_rpow hlam.le (norm_nonneg u)] at h
  have hpow : lam ^ (-α) * lam ^ α = 1 := by
    rw [← Real.rpow_add hlam]
    simp
  rw [levyPsi_PiLam μ hα hlam]
  calc
    ((2 / Real.pi ^ 2) * (α / ((finrank ℝ E : ℝ) + α) / 2) *
      ((2 + (finrank ℝ E : ℝ)) / (2 - α)) * ‖u‖ ^ α) *
        (piOneAngularMoment μ).toReal =
      (lam ^ (-α) * lam ^ α) *
        (((2 / Real.pi ^ 2) * (α / ((finrank ℝ E : ℝ) + α) / 2) *
          ((2 + (finrank ℝ E : ℝ)) / (2 - α)) * ‖u‖ ^ α) *
            (piOneAngularMoment μ).toReal) := by rw [hpow, one_mul]
    _ = lam ^ (-α) * (((2 / Real.pi ^ 2) *
        (α / ((finrank ℝ E : ℝ) + α) / 2) *
        ((2 + (finrank ℝ E : ℝ)) / (2 - α)) * (lam ^ α * ‖u‖ ^ α)) *
          (piOneAngularMoment μ).toReal) := by ring
    _ ≤ lam ^ (-α) * levyPsi (PiOne α μ) (lam • u) :=
      mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hlam.le _)

/-- The fixed-time cutoff characteristic modulus has a uniform exponential
high-frequency bound, independently of the cutoff in a bounded neighbourhood of one. -/
theorem norm_charFun_piLamTransition_coercive (μ : Measure E) [μ.IsAddHaarMeasure]
    {α lam : ℝ} (hα : 0 < α) (hα2 : α < 2) (hlam : 0 < lam)
    (t : ℝ≥0) {u : E} (hu : 2 ≤ ‖lam • u‖) :
    ‖charFun (piLamTransition μ hα hα2 lam t : Measure E) u‖ ≤
      Real.exp (-(t : ℝ) * (((2 / Real.pi ^ 2) *
        (α / ((finrank ℝ E : ℝ) + α) / 2) *
        ((2 + (finrank ℝ E : ℝ)) / (2 - α)) * ‖u‖ ^ α) *
          (piOneAngularMoment μ).toReal)) := by
  have hnorm : ‖charFun (piLamTransition μ hα hα2 lam t : Measure E) u‖ =
      Real.exp (-(t : ℝ) * levyPsi (PiLam α lam μ) u) := by
    rw [charFun_piLamTransition μ hα hα2 hlam, Complex.norm_exp]
    simp
  rw [hnorm]
  apply Real.exp_le_exp.mpr
  have hψ := levyPsi_PiLam_coercive_uniform μ hα hα2 hlam hu
  have ht := mul_le_mul_of_nonneg_left hψ t.coe_nonneg
  linarith

end PercLib.CriticalLRP.LevyAnalysis

namespace PercLib.CriticalLRP.LevyAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- A local difference estimate for fixed-time characteristic functions.  The
factor `‖charFun ... m u‖` is retained so that the spatial coercivity theorem can
supply an integrable Fourier dominant. -/
theorem dist_charFun_piLamTransition_le (μ : Measure E) [μ.IsAddHaarMeasure]
    {α : ℝ} (hα : 0 < α) (hα2 : α < 2) (t : ℝ≥0) {C : ℝ} (hC : 0 ≤ C)
    (hψ : ∀ u : E, LipschitzOnWith (Real.toNNReal C)
      (fun lam : ℝ => levyPsi (PiLam α lam μ) u) (Set.Ioo (1 / 2 : ℝ) (3 / 2)))
    {l m : ℝ}
    (hl : l ∈ Set.Ioo (1 / 2 : ℝ) (3 / 2))
    (hm : m ∈ Set.Ioo (1 / 2 : ℝ) (3 / 2))
    (hlδ : dist l 1 < (2 * ((t : ℝ) * C + 1))⁻¹)
    (hmδ : dist m 1 < (2 * ((t : ℝ) * C + 1))⁻¹) (u : E) :
    dist (charFun (piLamTransition μ hα hα2 l t : Measure E) u)
      (charFun (piLamTransition μ hα hα2 m t : Measure E) u) ≤
        2 * ‖charFun (piLamTransition μ hα hα2 m t : Measure E) u‖ *
          ((t : ℝ) * C) * dist l m := by
  have hl0 : 0 < l := by linarith [hl.1]
  have hm0 : 0 < m := by linarith [hm.1]
  have hψdist := (hψ u).dist_le_mul l hl m hm
  rw [Real.coe_toNNReal _ hC] at hψdist
  have hnormdiff : ‖(-(t : ℂ) * (levyPsi (PiLam α l μ) u : ℂ)) -
      (-(t : ℂ) * (levyPsi (PiLam α m μ) u : ℂ))‖ ≤
        (t : ℝ) * (C * dist l m) := by
    calc
      ‖(-(t : ℂ) * (levyPsi (PiLam α l μ) u : ℂ)) -
        (-(t : ℂ) * (levyPsi (PiLam α m μ) u : ℂ))‖ =
          ‖(-(t : ℂ)) * (((levyPsi (PiLam α l μ) u -
            levyPsi (PiLam α m μ) u : ℝ) : ℂ))‖ := by
        congr 1
        push_cast
        ring
      _ = (t : ℝ) * ‖(levyPsi (PiLam α l μ) u -
            levyPsi (PiLam α m μ) u : ℝ)‖ := by
        rw [norm_mul]
        simp only [norm_neg, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg t.coe_nonneg]
      _ = (t : ℝ) * dist (levyPsi (PiLam α l μ) u)
            (levyPsi (PiLam α m μ) u) := by rw [Real.dist_eq, Real.norm_eq_abs]
      _ ≤ (t : ℝ) * (C * dist l m) :=
        mul_le_mul_of_nonneg_left hψdist t.coe_nonneg
  have hlm : dist l m < (((t : ℝ) * C + 1))⁻¹ := by
    calc
      dist l m ≤ dist l 1 + dist 1 m := dist_triangle _ _ _
      _ = dist l 1 + dist m 1 := by rw [dist_comm 1 m]
      _ < (2 * ((t : ℝ) * C + 1))⁻¹ + (2 * ((t : ℝ) * C + 1))⁻¹ :=
        add_lt_add hlδ hmδ
      _ = (((t : ℝ) * C + 1))⁻¹ := by
        have hA : (0 : ℝ) < (t : ℝ) * C + 1 :=
          add_pos_of_nonneg_of_pos (mul_nonneg t.coe_nonneg hC) one_pos
        field_simp
        norm_num
  have hsmall : (t : ℝ) * (C * dist l m) < 1 := by
    by_cases hzero : (t : ℝ) * C = 0
    · have hz : (t : ℝ) * (C * dist l m) = 0 := by
        calc
          (t : ℝ) * (C * dist l m) = ((t : ℝ) * C) * dist l m := by ring
          _ = 0 := by rw [hzero, zero_mul]
      rw [hz]
      norm_num
    · have hpos : 0 < (t : ℝ) * C := lt_of_le_of_ne (mul_nonneg t.coe_nonneg hC)
        (Ne.symm hzero)
      calc
        (t : ℝ) * (C * dist l m) = ((t : ℝ) * C) * dist l m := by ring
        _ < ((t : ℝ) * C) * (((t : ℝ) * C + 1))⁻¹ :=
          mul_lt_mul_of_pos_left hlm hpos
        _ < 1 := by
          rw [← div_eq_mul_inv]
          exact (div_lt_one (add_pos_of_nonneg_of_pos
            (mul_nonneg t.coe_nonneg hC) one_pos)).mpr (by linarith)
  have hexp := Complex.locally_lipschitz_exp (r := (1 : ℝ)) zero_le_one le_rfl
    (-(t : ℂ) * (levyPsi (PiLam α m μ) u : ℂ))
    (-(t : ℂ) * (levyPsi (PiLam α l μ) u : ℂ))
    (hnormdiff.trans_lt hsmall)
  rw [dist_eq_norm, charFun_piLamTransition μ hα hα2 hl0,
    charFun_piLamTransition μ hα hα2 hm0]
  calc
    ‖Complex.exp (-(t : ℂ) * (levyPsi (PiLam α l μ) u : ℂ)) -
      Complex.exp (-(t : ℂ) * (levyPsi (PiLam α m μ) u : ℂ))‖ ≤
        (1 + 1) * ‖Complex.exp (-(t : ℂ) *
          (levyPsi (PiLam α m μ) u : ℂ))‖ *
          ‖(-(t : ℂ) * (levyPsi (PiLam α l μ) u : ℂ)) -
            (-(t : ℂ) * (levyPsi (PiLam α m μ) u : ℂ))‖ := hexp
    _ ≤ (1 + 1) * ‖Complex.exp (-(t : ℂ) *
          (levyPsi (PiLam α m μ) u : ℂ))‖ * ((t : ℝ) * (C * dist l m)) := by
      apply mul_le_mul_of_nonneg_left hnormdiff
      positivity
    _ = 2 * ‖Complex.exp (-(t : ℂ) * (levyPsi (PiLam α m μ) u : ℂ))‖ *
          ((t : ℝ) * C) * dist l m := by ring

end PercLib.CriticalLRP.LevyAnalysis

namespace PercLib.CriticalLRP.LevyAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- The unit-ball form of the cutoff slope is continuous in frequency. -/
theorem continuous_piLamSlope (μ : Measure E) [μ.IsAddHaarMeasure]
    {α : ℝ} (hα : 0 < α) (hα2 : α < 2) : Continuous (piLamSlope α μ) := by
  have hcont : Continuous (fun u : E => ∫ x in Metric.ball (0 : E) 1,
      (1 - Real.cos (inner ℝ x u)) ∂μ) := by
    apply continuous_of_dominated
      (F := fun (u : E) (x : E) => 1 - Real.cos (inner ℝ x u))
      (bound := fun _ : E => (2 : ℝ))
    · intro u
      exact (measurable_const.sub (by fun_prop : Measurable (fun x : E =>
        Real.cos (inner ℝ x u)))).aestronglyMeasurable
    · intro u
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_nonneg (one_sub_cos_nonneg _)]
      exact one_sub_cos_le_two _
    · exact integrableOn_const (hs := measure_ball_lt_top.ne)
    · filter_upwards with x
      fun_prop
  have heq : piLamSlope α μ = fun u : E => α * ∫ x in Metric.ball (0 : E) 1,
      (1 - Real.cos (inner ℝ x u)) ∂μ := by
    funext u
    exact piLamSlope_eq_unitBall μ hα hα2 u
  rw [heq]
  exact hcont.const_mul α

end PercLib.CriticalLRP.LevyAnalysis

namespace PercLib.CriticalLRP.LevyAnalysis

open scoped FourierTransform RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- **Pointwise fixed-time transition-density derivative.**  The canonical
continuous Fourier-inverse representative is differentiated at every spatial
point.  The derivative is the inverse Fourier transform of the already proved
cutoff characteristic-function derivative; no density differentiability or
absolute-continuity hypothesis is added. -/
theorem hasDerivAt_fourierCandidateDensity_piLamTransition
    (μ : Measure E) [μ.IsAddHaarMeasure] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) {t : ℝ≥0} (ht : 0 < t) (x : E) :
    HasDerivAt
      (fun lam : ℝ => fourierCandidateDensity
        (piLamTransition μ hα hα2 lam t : Measure E) x)
      (∫ u : E, 𝐞 (-inner ℝ u x) •
        (charFun (piLamTransition μ hα hα2 1 t : Measure E) ((2 * Real.pi) • u) *
          (-(t : ℂ) * (piLamSlope α μ ((2 * Real.pi) • u) : ℂ)))) 1 := by
  obtain ⟨C, hC, hψ⟩ := exists_levyPsi_PiLam_lipschitz_local μ hα hα2
  let A : ℝ := (2 / Real.pi ^ 2) * (α / ((finrank ℝ E : ℝ) + α) / 2) *
    ((2 + (finrank ℝ E : ℝ)) / (2 - α)) * (piOneAngularMoment μ).toReal
  let c : ℝ := (t : ℝ) * A
  let e : E → ℝ := fun u => Real.exp (-c * ‖u‖ ^ α)
  let v : E → E := fun u => (2 * Real.pi) • u
  let low : E → ℝ := fun u =>
    (Metric.closedBall (0 : E) 4).indicator (fun _ => (1 : ℝ)) u
  let B : E → ℝ := fun u => 2 * (t : ℝ) * C * (low (v u) + e (v u))
  let F : ℝ → E → ℂ := fun lam u => 𝐞 (-inner ℝ u x) •
    fourierRescaledCharFun (piLamTransition μ hα hα2 lam t : Measure E) u
  let F' : E → ℂ := fun u => 𝐞 (-inner ℝ u x) •
    (charFun (piLamTransition μ hα hα2 1 t : Measure E) (v u) *
      (-(t : ℂ) * (piLamSlope α μ (v u) : ℂ)))
  let s : Set ℝ := Set.Ioo (1 / 2 : ℝ) (3 / 2) ∩
    Metric.ball 1 (2 * ((t : ℝ) * C + 1))⁻¹
  have hd : (0 : ℝ) < finrank ℝ E := by exact_mod_cast Module.finrank_pos (R := ℝ) (M := E)
  have hJ : 0 < (piOneAngularMoment μ).toReal :=
    ENNReal.toReal_pos (piOneAngularMoment_pos μ).ne' (piOneAngularMoment_ne_top μ)
  have hA : 0 < A := by dsimp [A]; positivity
  have hc : 0 < c := mul_pos (by exact_mod_cast ht) hA
  have hs : s ∈ 𝓝 (1 : ℝ) := by
    apply inter_mem
    · exact Ioo_mem_nhds (by norm_num) (by norm_num)
    · apply Metric.ball_mem_nhds
      apply inv_pos.mpr
      exact mul_pos (by norm_num) (add_pos_of_nonneg_of_pos
        (mul_nonneg t.coe_nonneg hC) one_pos)
  have he_int : Integrable e volume := by
    exact integrable_exp_neg_mul_norm_rpow volume hc hα
  have hlow_int : Integrable low volume := by
    exact integrable_indicator_iff measurableSet_closedBall |>.2
      (integrableOn_const (hs := measure_closedBall_lt_top.ne))
  have hB_int : Integrable B volume := by
    have hbase : Integrable (fun u => 2 * (t : ℝ) * C * (low u + e u)) volume :=
      (hlow_int.add he_int).const_mul _
    have hcomp := hbase.comp_smul
      (show (2 * Real.pi) ≠ 0 by exact mul_ne_zero (by norm_num) Real.pi_ne_zero)
    simpa only [B, v] using hcomp
  have hB_nonneg (u : E) : 0 ≤ B u := by
    have hlow0 : 0 ≤ low (v u) := by
      by_cases hu : v u ∈ Metric.closedBall (0 : E) 4 <;>
        simp [low, Set.indicator_of_mem, Set.indicator_of_notMem, hu]
    dsimp [B]
    exact mul_nonneg (mul_nonneg (by positivity) hC)
      (add_nonneg hlow0 (Real.exp_pos _).le)
  have hnorm_bound {m : ℝ} (hm : m ∈ Set.Ioo (1 / 2 : ℝ) (3 / 2)) (u : E) :
      ‖charFun (piLamTransition μ hα hα2 m t : Measure E) (v u)‖ ≤
        low (v u) + e (v u) := by
    have hm0 : 0 < m := by linarith [hm.1]
    by_cases hu : v u ∈ Metric.closedBall (0 : E) 4
    · have hone := norm_charFun_le_one
        (μ := (piLamTransition μ hα hα2 m t : Measure E)) (v u)
      simp only [low, Set.indicator_of_mem hu]
      have he0 : 0 ≤ e (v u) := (Real.exp_pos _).le
      exact hone.trans (by linarith)
    · have hv4 : 4 ≤ ‖v u‖ := by
        have : 4 < ‖v u‖ := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hu
        exact this.le
      have hfreq : 2 ≤ ‖m • v u‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hm0]
        calc
          (2 : ℝ) = (1 / 2 : ℝ) * 4 := by norm_num
          _ ≤ m * ‖v u‖ := mul_le_mul hm.1.le hv4 (by norm_num) hm0.le
      have hchar := norm_charFun_piLamTransition_coercive μ hα hα2 hm0 t hfreq
      have heq : -(t : ℝ) * (((2 / Real.pi ^ 2) *
          (α / ((finrank ℝ E : ℝ) + α) / 2) *
          ((2 + (finrank ℝ E : ℝ)) / (2 - α)) * ‖v u‖ ^ α) *
            (piOneAngularMoment μ).toReal) = -c * ‖v u‖ ^ α := by
        dsimp [c, A]
        ring
      rw [heq] at hchar
      simpa only [low, Set.indicator_of_notMem hu, zero_add, e] using hchar
  have hF_meas : ∀ᶠ lam : ℝ in 𝓝 1, AEStronglyMeasurable (F lam) volume := by
    filter_upwards with lam
    have he : Continuous (fun u : E => 𝐞 (-inner ℝ u x)) := by fun_prop
    have hchar : Continuous (fun u : E => charFun
        (piLamTransition μ hα hα2 lam t : Measure E) (v u)) :=
      continuous_charFun.comp (continuous_const_smul _)
    exact (he.smul hchar).aestronglyMeasurable
  have hF_one_meas : AEStronglyMeasurable (F 1) volume := by
    have he : Continuous (fun u : E => 𝐞 (-inner ℝ u x)) := by fun_prop
    have hchar : Continuous (fun u : E => charFun
        (piLamTransition μ hα hα2 1 t : Measure E) (v u)) :=
      continuous_charFun.comp (continuous_const_smul _)
    exact (he.smul hchar).aestronglyMeasurable
  have hF_int : Integrable (F 1) volume := by
    have heq : (piLamTransition μ hα hα2 1 t : Measure E) =
        (piOneTransition μ hα hα2 t : Measure E) := by
      simp [piLamTransition, levyRescaleTime, ProbabilityMeasure.toMeasure_map]
    have hone : Integrable (fun u : E => charFun
        (piLamTransition μ hα hα2 1 t : Measure E) u) volume := by
      rw [heq]
      exact integrable_volume_of_integrable_addHaar μ
        (integrable_charFun_piOneTransition μ hα hα2 ht)
    have hscaled := hone.comp_smul
      (show (2 * Real.pi) ≠ 0 by exact mul_ne_zero (by norm_num) Real.pi_ne_zero)
    apply (integrable_norm_iff hF_one_meas).mp
    simpa only [F, fourierRescaledCharFun, v, Circle.norm_smul] using hscaled.norm
  have hF'_meas : AEStronglyMeasurable F' volume := by
    have he : Continuous (fun u : E => 𝐞 (-inner ℝ u x)) := by fun_prop
    have hchar : Continuous (fun u : E => charFun
        (piLamTransition μ hα hα2 1 t : Measure E) (v u)) :=
      continuous_charFun.comp (continuous_const_smul _)
    have hreal : Continuous (fun u : E => piLamSlope α μ (v u)) :=
      (continuous_piLamSlope μ hα hα2).comp (continuous_const_smul _)
    have hslope : Continuous (fun u : E => (piLamSlope α μ (v u) : ℂ)) :=
      Complex.continuous_ofReal.comp hreal
    exact (he.smul (hchar.mul (continuous_const.mul hslope))).aestronglyMeasurable
  have h_lipsch : ∀ᵐ u : E ∂volume, LipschitzOnWith (Real.nnabs (B u))
      (fun lam => F lam u) s := by
    filter_upwards with u
    rw [Real.nnabs_of_nonneg (hB_nonneg u)]
    apply LipschitzOnWith.of_dist_le'
    intro l hl m hm
    have hd := dist_charFun_piLamTransition_le μ hα hα2 t hC hψ
      hl.1 hm.1 (by exact hl.2) (by exact hm.2) (v u)
    have hfactor (a b : ℂ) : dist (𝐞 (-inner ℝ u x) • a)
        (𝐞 (-inner ℝ u x) • b) = dist a b := by
      rw [dist_eq_norm, dist_eq_norm, ← smul_sub, Circle.norm_smul]
    change dist (𝐞 (-inner ℝ u x) •
      charFun (piLamTransition μ hα hα2 l t : Measure E) (v u))
      (𝐞 (-inner ℝ u x) •
        charFun (piLamTransition μ hα hα2 m t : Measure E) (v u)) ≤ _
    rw [hfactor]
    calc
      dist (charFun (piLamTransition μ hα hα2 l t : Measure E) (v u))
        (charFun (piLamTransition μ hα hα2 m t : Measure E) (v u)) ≤
        2 * ‖charFun (piLamTransition μ hα hα2 m t : Measure E) (v u)‖ *
          ((t : ℝ) * C) * dist l m := hd
      _ ≤ 2 * (low (v u) + e (v u)) * ((t : ℝ) * C) * dist l m := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg t.coe_nonneg hC)
        exact mul_le_mul_of_nonneg_left (hnorm_bound hm.1 u) (by norm_num)
      _ = B u * dist l m := by dsimp [B]; ring
  have hdiff : ∀ᵐ u : E ∂volume,
      HasDerivAt (fun lam => F lam u) (F' u) 1 := by
    filter_upwards with u
    have hd := hasDerivAt_charFun_piLamTransition_one μ hα hα2 t (v u)
    rw [← charFun_piLamTransition μ hα hα2 (by norm_num : (0 : ℝ) < 1)] at hd
    simpa only [F, F', fourierRescaledCharFun, Circle.smul_def, smul_eq_mul,
      piLamSlope, v] using hd.const_mul ((𝐞 (-inner ℝ u x)) : ℂ)
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_lip
    (F := F) (F' := F') (bound := B) hs hF_meas hF_int hF'_meas
    h_lipsch hB_int hdiff).2
  simpa only [fourierCandidateDensity, Real.fourier_eq, F, F',
    fourierRescaledCharFun, v] using hmain

end PercLib.CriticalLRP.LevyAnalysis

namespace PercLib.CriticalLRP.LevyAnalysis

open scoped FourierTransform RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- Positive-time characteristic functions are integrable at every positive cutoff. -/
theorem integrable_charFun_piLamTransition (μ : Measure E) [μ.IsAddHaarMeasure]
    {α lam : ℝ} (hα : 0 < α) (hα2 : α < 2) (hlam : 0 < lam)
    {t : ℝ≥0} (ht : 0 < t) :
    Integrable (fun u : E => charFun
      (piLamTransition μ hα hα2 lam t : Measure E) u) μ := by
  have ht' : 0 < levyRescaleTime α lam (t : ℝ) := by
    apply Real.toNNReal_pos.mpr
    exact mul_pos (Real.rpow_pos_of_pos hlam _) (by exact_mod_cast ht)
  have hbase := integrable_charFun_piOneTransition μ hα hα2 ht'
  have hscaled := hbase.comp_smul hlam.ne'
  apply hscaled.congr
  filter_upwards with u
  rw [piLamTransition, ProbabilityMeasure.toMeasure_map, charFun_map_smul]

/-- The real part of the continuous Fourier-inverse representative of the actual
positive-time cutoff transition law. -/
noncomputable def piLamFourierDensity (μ : Measure E) [μ.IsAddHaarMeasure]
    {α : ℝ} (hα : 0 < α) (hα2 : α < 2) (lam : ℝ) (t : ℝ≥0) (x : E) : ℝ :=
  (fourierCandidateDensity (piLamTransition μ hα hα2 lam t : Measure E) x).re

/-- The real Fourier representative is a genuine density of the actual transition law. -/
theorem withDensity_piLamFourierDensity (μ : Measure E) [μ.IsAddHaarMeasure]
    {α lam : ℝ} (hα : 0 < α) (hα2 : α < 2) (hlam : 0 < lam)
    {t : ℝ≥0} (ht : 0 < t) :
    volume.withDensity (fun x => ENNReal.ofReal (piLamFourierDensity μ hα hα2 lam t x)) =
      (piLamTransition μ hα hα2 lam t : Measure E) := by
  apply withDensity_fourierCandidateDensity_re
  exact integrable_volume_of_integrable_addHaar μ
    (integrable_charFun_piLamTransition μ hα hα2 hlam ht)

/-- The real-valued transition density has the same pointwise cutoff derivative,
with derivative the real part of the explicit inverse-Fourier integral. -/
theorem hasDerivAt_piLamFourierDensity (μ : Measure E) [μ.IsAddHaarMeasure]
    {α : ℝ} (hα : 0 < α) (hα2 : α < 2) {t : ℝ≥0} (ht : 0 < t) (x : E) :
    HasDerivAt (fun lam : ℝ => piLamFourierDensity μ hα hα2 lam t x)
      ((∫ u : E, 𝐞 (-inner ℝ u x) •
        (charFun (piLamTransition μ hα hα2 1 t : Measure E) ((2 * Real.pi) • u) *
          (-(t : ℂ) * (piLamSlope α μ ((2 * Real.pi) • u) : ℂ)))).re) 1 := by
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 1
    (hasDerivAt_fourierCandidateDensity_piLamTransition μ hα hα2 ht x)
  simpa only [piLamFourierDensity, Function.comp_apply, Complex.reCLM_apply] using! h

end PercLib.CriticalLRP.LevyAnalysis

namespace PercLib.CriticalLRP.LevyAnalysis

open scoped FourierTransform RealInnerProductSpace MeasureTheory Convolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- Fourier-inverse densities are uniformly bounded by the frequency `L¹` norm. -/
theorem bddAbove_norm_fourierCandidateDensity_re (ν : Measure E) :
    BddAbove (Set.range fun x : E => ‖(fourierCandidateDensity ν x).re‖) := by
  refine ⟨∫ u : E, ‖fourierRescaledCharFun ν u‖, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact (Complex.abs_re_le_norm _).trans (Real.norm_fourier_le_integral_norm _ _)

/-- **Spatial Tonelli and pointwise convolution for Fourier densities.**  The
left side is the actual real Bochner convolution; the right side is the
continuous Fourier-inverse density of the actual measure convolution. -/
theorem fourierCandidateDensity_re_addConv (ν ρ : Measure E)
    [IsFiniteMeasure ν] [IsFiniteMeasure ρ]
    (hν : Integrable (charFun ν) volume) (hρ : Integrable (charFun ρ) volume) :
    ((fun x : E => (fourierCandidateDensity ν x).re) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
      (fun x : E => (fourierCandidateDensity ρ x).re)) =
      (fun x : E => (fourierCandidateDensity (addConv ν ρ) x).re) := by
  let f : E → ℝ := fun x => (fourierCandidateDensity ν x).re
  let g : E → ℝ := fun x => (fourierCandidateDensity ρ x).re
  let h : E → ℝ := fun x => (fourierCandidateDensity (addConv ν ρ) x).re
  let fe : E → ℝ≥0∞ := fun x => ENNReal.ofReal (f x)
  let ge : E → ℝ≥0∞ := fun x => ENNReal.ofReal (g x)
  let he : E → ℝ≥0∞ := fun x => ENNReal.ofReal (h x)
  let _ : IsFiniteMeasure (addConv ν ρ) := instIsFiniteMeasureAddConv ν ρ
  have hcontν : Continuous (fourierCandidateDensity (E := E) ν) :=
    continuous_fourierCandidateDensity ν hν
  have hcontρ : Continuous (fourierCandidateDensity (E := E) ρ) :=
    continuous_fourierCandidateDensity ρ hρ
  have hf_cont : Continuous f := Complex.continuous_re.comp hcontν
  have hg_cont : Continuous g := Complex.continuous_re.comp hcontρ
  have hf_int : Integrable f volume := integrable_fourierCandidateDensity_re ν hν
  have hg_int : Integrable g volume := integrable_fourierCandidateDensity_re ρ hρ
  have hσ : Integrable (charFun (addConv ν ρ)) volume := by
    have hmul : Integrable (fun u => charFun ν u * charFun ρ u) volume := by
      apply Integrable.mono' (hν.norm.const_mul (ρ.real Set.univ))
        (continuous_charFun.mul continuous_charFun).aestronglyMeasurable
      filter_upwards with u
      change ‖charFun ν u * charFun ρ u‖ ≤ ρ.real Set.univ * ‖charFun ν u‖
      rw [norm_mul]
      calc
        ‖charFun ν u‖ * ‖charFun ρ u‖ ≤ ‖charFun ν u‖ * ρ.real Set.univ :=
          mul_le_mul_of_nonneg_left (norm_charFun_le _) (norm_nonneg _)
        _ = ρ.real Set.univ * ‖charFun ν u‖ := by ring
    apply hmul.congr
    filter_upwards with u
    exact (charFun_addConv ν ρ u).symm
  have hconth : Continuous (fourierCandidateDensity (E := E) (addConv ν ρ)) :=
    continuous_fourierCandidateDensity _ hσ
  have hh_cont : Continuous h := Complex.continuous_re.comp hconth
  have hmeasure : volume.withDensity (fe ⋆ₗ ge) = volume.withDensity he := by
    rw [← conv_withDensity_eq_lconvolution
      (hf_cont.measurable.ennreal_ofReal : Measurable fe)
        (hg_cont.measurable.ennreal_ofReal : Measurable ge)]
    change Measure.conv (volume.withDensity fe) (volume.withDensity ge) =
      volume.withDensity he
    rw [show volume.withDensity fe = ν from withDensity_fourierCandidateDensity_re ν hν,
      show volume.withDensity ge = ρ from withDensity_fourierCandidateDensity_re ρ hρ,
      show volume.withDensity he = addConv ν ρ from
        withDensity_fourierCandidateDensity_re _ hσ]
    rfl
  have hae : (fe ⋆ₗ ge) =ᵐ[volume] he :=
    (withDensity_eq_iff_of_sigmaFinite
      (measurable_lconvolution volume (hf_cont.measurable.ennreal_ofReal : Measurable fe)
        (hg_cont.measurable.ennreal_ofReal : Measurable ge)).aemeasurable
      (hh_cont.measurable.ennreal_ofReal.aemeasurable)).mp hmeasure
  have hconv_int (x : E) : Integrable (fun y => f y * g (x - y)) volume := by
    obtain ⟨C, hC⟩ := bddAbove_norm_fourierCandidateDensity_re ρ
    refine Integrable.mono' (hf_int.norm.const_mul C) ?_ ?_
    · exact (hf_cont.mul (hg_cont.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
    · filter_upwards with y
      rw [norm_mul]
      have hy : ‖g (x - y)‖ ≤ C := hC ⟨x - y, rfl⟩
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left hy (norm_nonneg (f y))
  have hofReal (x : E) : ENNReal.ofReal ((f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] g) x) =
      (fe ⋆ₗ ge) x := by
    rw [convolution_mul, ofReal_integral_eq_lintegral_ofReal]
    · apply lintegral_congr
      intro y
      change ENNReal.ofReal (f y * g (x - y)) = ENNReal.ofReal (f y) * ENNReal.ofReal (g (-y + x))
      rw [ENNReal.ofReal_mul (fourierCandidateDensity_re_nonneg ν hν y)]
      congr 2
      abel
    · simpa only [sub_eq_add_neg, add_comm] using hconv_int x
    · exact ae_of_all _ fun y => mul_nonneg (fourierCandidateDensity_re_nonneg ν hν y)
        (fourierCandidateDensity_re_nonneg ρ hρ (x - y))
  have hrealae : (f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] g) =ᵐ[volume] h := by
    filter_upwards [hae] with x hx
    have hx' := congrArg ENNReal.toReal hx
    rw [← hofReal x] at hx'
    have hnonneg : 0 ≤ (f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] g) x := by
      rw [convolution_mul]
      exact integral_nonneg fun y => mul_nonneg (fourierCandidateDensity_re_nonneg ν hν y)
        (fourierCandidateDensity_re_nonneg ρ hρ (x - y))
    rw [ENNReal.toReal_ofReal hnonneg,
      ENNReal.toReal_ofReal (fourierCandidateDensity_re_nonneg _ hσ x)] at hx'
    exact hx'
  have hfg : (f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] g) = h :=
    Measure.eq_of_ae_eq hrealae
      (BddAbove.continuous_convolution_right_of_integrable
        (ContinuousLinearMap.mul ℝ ℝ) (bddAbove_norm_fourierCandidateDensity_re ρ)
        hf_int hg_cont)
      hh_cont
  simpa only [f, g, h] using hfg

end PercLib.CriticalLRP.LevyAnalysis

namespace PercLib.CriticalLRP.LevyAnalysis

open scoped FourierTransform RealInnerProductSpace MeasureTheory Convolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- A probability convolution factor preserves characteristic-function integrability. -/
theorem integrable_charFun_addConv_left_probability (ρ ν : Measure E)
    [IsProbabilityMeasure ρ] [IsFiniteMeasure ν]
    (hν : Integrable (charFun ν) volume) : Integrable (charFun (addConv ρ ν)) volume := by
  have hmul : Integrable (fun u => charFun ρ u * charFun ν u) volume := by
    apply Integrable.mono' (hν.norm)
      (continuous_charFun.mul continuous_charFun).aestronglyMeasurable
    filter_upwards with u
    change ‖charFun ρ u * charFun ν u‖ ≤ ‖charFun ν u‖
    rw [norm_mul]
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (norm_charFun_le_one (μ := ρ) u) (norm_nonneg (charFun ν u))
  apply hmul.congr
  filter_upwards with u
  exact (charFun_addConv ρ ν u).symm

/-- The real Fourier density of the unit-cutoff transition law. -/
noncomputable def piOneFourierDensity (μ : Measure E) [μ.IsAddHaarMeasure]
    {α : ℝ} (hα : 0 < α) (hα2 : α < 2) (t : ℝ≥0) (x : E) : ℝ :=
  (fourierCandidateDensity (piOneTransition μ hα hα2 t : Measure E) x).re

/-- The real Fourier density of the unit-ball measure convolved with a positive-time
unit-cutoff transition law. -/
noncomputable def piOneBallFourierDensity (μ : Measure E) [μ.IsAddHaarMeasure]
    {α : ℝ} (hα : 0 < α) (hα2 : α < 2) (t : ℝ≥0) (x : E) : ℝ :=
  (fourierCandidateDensity (addConv (μ.restrict (Metric.closedBall 0 1))
    (piOneTransition μ hα hα2 t : Measure E)) x).re

/-- The exact pointwise stable Chapman--Kolmogorov identity for the canonical
Fourier-inverse transition densities. -/
theorem piOneFourierDensity_convolution (μ : Measure E) [μ.IsAddHaarMeasure]
    {α : ℝ} (hα : 0 < α) (hα2 : α < 2) {s t : ℝ≥0} (hs : 0 < s) (ht : 0 < t) :
    (piOneFourierDensity μ hα hα2 s ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
      piOneFourierDensity μ hα hα2 t) = piOneFourierDensity μ hα hα2 (s + t) := by
  have h := fourierCandidateDensity_re_addConv
    (piOneTransition μ hα hα2 s : Measure E) (piOneTransition μ hα hα2 t : Measure E)
    (integrable_volume_of_integrable_addHaar μ (integrable_charFun_piOneTransition μ hα hα2 hs))
    (integrable_volume_of_integrable_addHaar μ (integrable_charFun_piOneTransition μ hα hα2 ht))
  have hsemi : addConv (piOneTransition μ hα hα2 s : Measure E)
      (piOneTransition μ hα hα2 t : Measure E) =
      (piOneTransition μ hα hα2 (s + t) : Measure E) := by
    exact levyTransition_addConv (PiOne α μ) (PiOne_levy_measure μ hα hα2)
      (PiOne_symm μ α) s t
  rw [hsemi] at h
  exact h

/-- Characteristic integrability for the smoothed unit-ball factor and for its
outer convolution with another stable marginal. -/
theorem integrable_charFun_piOneBall (μ : Measure E) [μ.IsAddHaarMeasure]
    {α : ℝ} (hα : 0 < α) (hα2 : α < 2)
    (hball : μ (Metric.closedBall (0 : E) 1) = 1) {t : ℝ≥0} (ht : 0 < t) :
    Integrable (charFun (addConv (μ.restrict (Metric.closedBall 0 1))
      (piOneTransition μ hα hα2 t : Measure E))) volume := by
  let B : Measure E := μ.restrict (Metric.closedBall 0 1)
  let _ : IsProbabilityMeasure B := ⟨by
    dsimp [B]
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, hball]⟩
  exact integrable_charFun_addConv_left_probability B _
    (integrable_volume_of_integrable_addHaar μ (integrable_charFun_piOneTransition μ hα hα2 ht))

/-- Characteristic integrability of the exact outer triple `p_s * (1_B * p_t)`. -/
theorem integrable_charFun_piOne_outerBall (μ : Measure E) [μ.IsAddHaarMeasure]
    {α : ℝ} (hα : 0 < α) (hα2 : α < 2)
    (hball : μ (Metric.closedBall (0 : E) 1) = 1) {s t : ℝ≥0} (_hs : 0 < s) (ht : 0 < t) :
    Integrable (charFun (addConv (piOneTransition μ hα hα2 s : Measure E)
      (addConv (μ.restrict (Metric.closedBall 0 1))
        (piOneTransition μ hα hα2 t : Measure E)))) volume := by
  let B : Measure E := μ.restrict (Metric.closedBall 0 1)
  let _ : IsProbabilityMeasure B := ⟨by
    dsimp [B]
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, hball]⟩
  change Integrable (charFun (addConv (piOneTransition μ hα hα2 s : Measure E)
    (addConv B (piOneTransition μ hα hα2 t : Measure E)))) volume
  exact integrable_charFun_addConv_left_probability _ _
    (integrable_charFun_piOneBall μ hα hα2 hball ht)

/-- The pointwise convolution of a stable density with the smoothed unit-ball
factor is the density of the exact outer triple. -/
theorem piOneFourierDensity_convolution_ball (μ : Measure E) [μ.IsAddHaarMeasure]
    {α : ℝ} (hα : 0 < α) (hα2 : α < 2)
    (hball : μ (Metric.closedBall (0 : E) 1) = 1) {s t : ℝ≥0} (hs : 0 < s) (ht : 0 < t) :
    (piOneFourierDensity μ hα hα2 s ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
      piOneBallFourierDensity μ hα hα2 t) = fun x : E =>
        (fourierCandidateDensity (addConv (piOneTransition μ hα hα2 s : Measure E)
          (addConv (μ.restrict (Metric.closedBall 0 1))
            (piOneTransition μ hα hα2 t : Measure E))) x).re := by
  let B : Measure E := μ.restrict (Metric.closedBall 0 1)
  let _ : IsProbabilityMeasure B := ⟨by
    dsimp [B]
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, hball]⟩
  change (piOneFourierDensity μ hα hα2 s ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
    piOneBallFourierDensity μ hα hα2 t) = fun x : E =>
      (fourierCandidateDensity (addConv (piOneTransition μ hα hα2 s : Measure E)
        (addConv B (piOneTransition μ hα hα2 t : Measure E))) x).re
  exact fourierCandidateDensity_re_addConv _ _
    (integrable_volume_of_integrable_addHaar μ (integrable_charFun_piOneTransition μ hα hα2 hs))
    (integrable_charFun_piOneBall μ hα hα2 hball ht)

/-- Characteristic function of the exact outer stable/unit-ball/stable triple. -/
theorem charFun_piOne_outerBall (μ : Measure E) [μ.IsAddHaarMeasure]
    {α : ℝ} (hα : 0 < α) (hα2 : α < 2) (s t : ℝ≥0) (u : E) :
    charFun (addConv (piOneTransition μ hα hα2 s : Measure E)
      (addConv (μ.restrict (Metric.closedBall 0 1))
        (piOneTransition μ hα hα2 t : Measure E))) u =
      charFun (μ.restrict (Metric.closedBall 0 1)) u *
        charFun (piOneTransition μ hα hα2 (s + t) : Measure E) u := by
  let B : Measure E := μ.restrict (Metric.closedBall 0 1)
  let _ : IsFiniteMeasure B := ⟨by
    dsimp [B]
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact measure_closedBall_lt_top⟩
  change charFun (addConv (piOneTransition μ hα hα2 s : Measure E)
    (addConv B (piOneTransition μ hα hα2 t : Measure E))) u = _
  rw [charFun_addConv, charFun_addConv, charFun_piOneTransition,
    charFun_piOneTransition, charFun_piOneTransition]
  have hExp : Complex.exp (-(s : ℂ) * (levyPsi (PiOne α μ) u : ℂ)) *
      Complex.exp (-(t : ℂ) * (levyPsi (PiOne α μ) u : ℂ)) =
      Complex.exp (-((s + t : ℝ≥0) : ℂ) * (levyPsi (PiOne α μ) u : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  calc
    Complex.exp (-(s : ℂ) * (levyPsi (PiOne α μ) u : ℂ)) *
        (charFun B u * Complex.exp (-(t : ℂ) * (levyPsi (PiOne α μ) u : ℂ))) =
      charFun B u * (Complex.exp (-(s : ℂ) * (levyPsi (PiOne α μ) u : ℂ)) *
        Complex.exp (-(t : ℂ) * (levyPsi (PiOne α μ) u : ℂ))) := by ring
    _ = charFun B u * Complex.exp (-((s + t : ℝ≥0) : ℂ) *
        (levyPsi (PiOne α μ) u : ℂ)) := by rw [hExp]
    _ = _ := rfl

end PercLib.CriticalLRP.LevyAnalysis

namespace PercLib.CriticalLRP.LevyAnalysis

open scoped FourierTransform RealInnerProductSpace MeasureTheory Convolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- The literal outer measure `p_s * (1_B * p_t)` used in the fixed-time formula. -/
noncomputable def piOneOuterBallMeasure (μ : Measure E) [μ.IsAddHaarMeasure]
    {α : ℝ} (hα : 0 < α) (hα2 : α < 2) (s t : ℝ≥0) : Measure E :=
  addConv (piOneTransition μ hα hα2 s : Measure E)
    (addConv (μ.restrict (Metric.closedBall 0 1))
      (piOneTransition μ hα hα2 t : Measure E))

/-- Its continuous real Fourier-inverse density. -/
noncomputable def piOneOuterBallFourierDensity (μ : Measure E) [μ.IsAddHaarMeasure]
    {α : ℝ} (hα : 0 < α) (hα2 : α < 2) (s t : ℝ≥0) (x : E) : ℝ :=
  (fourierCandidateDensity (piOneOuterBallMeasure μ hα hα2 s t) x).re

/-- Fixed-time frequency identity behind the stable transition-density derivative. -/
theorem piOne_charFun_cutoff_derivative_eq_timeIntegral
    (μ : Measure E) [μ.IsAddHaarMeasure] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (hball : μ (Metric.closedBall (0 : E) 1) = 1)
    (t : ℝ≥0) (v : E) :
    charFun (piOneTransition μ hα hα2 t : Measure E) v *
      (-(t : ℂ) * (piLamSlope α μ v : ℂ)) =
    (α : ℂ) * ∫ s in Set.Ioo (0 : ℝ) (t : ℝ),
      (charFun (piOneOuterBallMeasure μ hα hα2 s.toNNReal
        (t - s.toNNReal)) v - charFun (piOneTransition μ hα hα2 t : Measure E) v) := by
  have hopen : μ (Metric.ball (0 : E) 1) = 1 := by
    rw [← Measure.addHaar_closedBall_eq_addHaar_ball]
    exact hball
  have hB : charFun (μ.restrict (Metric.closedBall (0 : E) 1)) v =
      1 - ((show ℝ from ∫ y in Metric.ball (0 : E) 1,
        (1 - Real.cos (inner ℝ y v)) ∂μ) : ℂ) := by
    rw [← restrict_ball_eq_restrict_closedBall]
    exact charFun_restrict_ball_unitVolume μ hopen v
  have hpoint (s : ℝ) (hs : s ∈ Set.Ioo (0 : ℝ) (t : ℝ)) :
      charFun (piOneOuterBallMeasure μ hα hα2 s.toNNReal (t - s.toNNReal)) v -
        charFun (piOneTransition μ hα hα2 t : Measure E) v =
      (1 - ((show ℝ from ∫ y in Metric.ball (0 : E) 1,
          (1 - Real.cos (inner ℝ y v)) ∂μ) : ℂ)) *
        charFun (piOneTransition μ hα hα2 t : Measure E) v -
        charFun (piOneTransition μ hα hα2 t : Measure E) v := by
    have hscoe : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s hs.1.le
    have hsle : s.toNNReal ≤ t := by
      exact_mod_cast (show (s.toNNReal : ℝ) ≤ (t : ℝ) by rw [hscoe]; exact hs.2.le)
    have hsadd : s.toNNReal + (t - s.toNNReal) = t := add_tsub_cancel_of_le hsle
    rw [piOneOuterBallMeasure, charFun_piOne_outerBall μ hα hα2, hsadd, hB]
  rw [setIntegral_congr_fun measurableSet_Ioo hpoint, setIntegral_const,
    Real.volume_real_Ioo_of_le (by exact_mod_cast t.coe_nonneg)]
  rw [piLamSlope_eq_unitBall μ hα hα2]
  simp only [Complex.real_smul, sub_zero]
  push_cast
  ring

end PercLib.CriticalLRP.LevyAnalysis

namespace PercLib.CriticalLRP.LevyAnalysis

open scoped FourierTransform RealInnerProductSpace MeasureTheory Convolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- Inverse-Fourier form of the fixed-time stable derivative, with the time
integral already taken into physical space. -/
theorem piOne_cutoff_derivative_fourier_timeIntegral
    (μ : Measure E) [μ.IsAddHaarMeasure] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (hball : μ (Metric.closedBall (0 : E) 1) = 1)
    {t : ℝ≥0} (ht : 0 < t) (x : E) :
    Integrable (fun s => fourierCandidateDensity
      (piOneOuterBallMeasure μ hα hα2 s.toNNReal (t - s.toNNReal)) x -
        fourierCandidateDensity (piOneTransition μ hα hα2 t : Measure E) x)
      (volume.restrict (Set.Ioo (0 : ℝ) (t : ℝ))) ∧
    (∫ u : E, 𝐞 (-inner ℝ u x) *
      (charFun (piOneTransition μ hα hα2 t : Measure E) ((2 * Real.pi) • u) *
        (-(t : ℂ) * (piLamSlope α μ ((2 * Real.pi) • u) : ℂ)))) =
    (α : ℂ) * ∫ s in Set.Ioo (0 : ℝ) (t : ℝ),
      (fourierCandidateDensity (piOneOuterBallMeasure μ hα hα2 s.toNNReal
        (t - s.toNNReal)) x - fourierCandidateDensity
          (piOneTransition μ hα hα2 t : Measure E) x) := by
  let B : Measure E := μ.restrict (Metric.closedBall 0 1)
  let _ : IsProbabilityMeasure B := ⟨by
    dsimp [B]
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, hball]⟩
  let ν : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) (t : ℝ))
  let _ : IsFiniteMeasure ν := ⟨by
    dsimp [ν]
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top⟩
  let M : ℝ → Measure E := fun s => piOneOuterBallMeasure μ hα hα2 s.toNNReal (t - s.toNNReal)
  let v : E → E := fun u => (2 * Real.pi) • u
  let G : E → ℝ → ℂ := fun u s => 𝐞 (-inner ℝ u x) *
    (charFun (M s) (v u) - charFun (piOneTransition μ hα hα2 t : Measure E) (v u))
  let H : E → ℝ → ℂ := fun u _ => 𝐞 (-inner ℝ u x) *
    (charFun B (v u) * charFun (piOneTransition μ hα hα2 t : Measure E) (v u) -
      charFun (piOneTransition μ hα hα2 t : Measure E) (v u))
  have htime (s : ℝ) (hs : s ∈ Set.Ioo (0 : ℝ) (t : ℝ)) :
      s.toNNReal + (t - s.toNNReal) = t := by
    have hscoe : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s hs.1.le
    have hsle : s.toNNReal ≤ t := by
      exact_mod_cast (show (s.toNNReal : ℝ) ≤ (t : ℝ) by rw [hscoe]; exact hs.2.le)
    exact add_tsub_cancel_of_le hsle
  have hcharM (s : ℝ) (hs : s ∈ Set.Ioo (0 : ℝ) (t : ℝ)) (u : E) :
      charFun (M s) (v u) = charFun B (v u) *
        charFun (piOneTransition μ hα hα2 t : Measure E) (v u) := by
    dsimp [M]
    rw [piOneOuterBallMeasure, charFun_piOne_outerBall μ hα hα2, htime s hs]
  have hGH : Function.uncurry G =ᵐ[volume.prod ν] Function.uncurry H := by
    have hmem : ∀ᵐ z : E × ℝ ∂volume.prod ν, z.2 ∈ Set.Ioo (0 : ℝ) (t : ℝ) := by
      have hmeasure : (volume : Measure E).prod ν =
          ((volume : Measure E).prod (volume : Measure ℝ)).restrict
            (Set.univ ×ˢ Set.Ioo (0 : ℝ) (t : ℝ)) := by
        calc
          (volume : Measure E).prod ν = (volume.restrict Set.univ).prod
              (volume.restrict (Set.Ioo (0 : ℝ) (t : ℝ))) := by simp [ν]
          _ = _ := Measure.prod_restrict (μ := (volume : Measure E))
            (ν := (volume : Measure ℝ)) Set.univ (Set.Ioo (0 : ℝ) (t : ℝ))
      rw [hmeasure]
      exact (ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioo)).mono
        (fun z hz => hz.2)
    filter_upwards [hmem] with z hz
    dsimp [Function.uncurry, G, H]
    rw [hcharM z.2 hz z.1]
  have hcontH : Continuous (Function.uncurry H) := by
    have hphase : Continuous (fun z : E × ℝ => ((𝐞 (-inner ℝ z.1 x)) : ℂ)) := by
      fun_prop
    have hBcont : Continuous (fun z : E × ℝ => charFun B (v z.1)) :=
      continuous_charFun.comp (continuous_const_smul _ |>.comp continuous_fst)
    have hTcont : Continuous (fun z : E × ℝ =>
        charFun (piOneTransition μ hα hα2 t : Measure E) (v z.1)) :=
      continuous_charFun.comp (continuous_const_smul _ |>.comp continuous_fst)
    dsimp only [Function.uncurry, H]
    exact hphase.mul ((hBcont.mul hTcont).sub hTcont)
  have hTint : Integrable (fun u : E => charFun
      (piOneTransition μ hα hα2 t : Measure E) u) volume :=
    integrable_volume_of_integrable_addHaar μ (integrable_charFun_piOneTransition μ hα hα2 ht)
  have hHdom : ∀ᵐ z : E × ℝ ∂volume.prod ν,
      ‖Function.uncurry H z‖ ≤ 2 * ‖charFun
        (piOneTransition μ hα hα2 t : Measure E) (v z.1)‖ := by
    filter_upwards with z
    simp only [Function.uncurry, H, norm_mul]
    have hnormone : ‖(𝐞 (-inner ℝ z.1 x) : ℂ)‖ = 1 := by simp
    calc
      ‖(𝐞 (-inner ℝ z.1 x) : ℂ)‖ *
          ‖charFun B (v z.1) * charFun (piOneTransition μ hα hα2 t : Measure E) (v z.1) -
            charFun (piOneTransition μ hα hα2 t : Measure E) (v z.1)‖ ≤
        ‖charFun B (v z.1) * charFun (piOneTransition μ hα hα2 t : Measure E) (v z.1) -
          charFun (piOneTransition μ hα hα2 t : Measure E) (v z.1)‖ := by
            rw [hnormone, one_mul]
      _ ≤ ‖charFun B (v z.1) * charFun (piOneTransition μ hα hα2 t : Measure E) (v z.1)‖ +
          ‖charFun (piOneTransition μ hα hα2 t : Measure E) (v z.1)‖ := norm_sub_le _ _
      _ ≤ ‖charFun (piOneTransition μ hα hα2 t :Measure E) (v z.1)‖ +
          ‖charFun (piOneTransition μ hα hα2 t : Measure E) (v z.1)‖ := by
        apply add_le_add_left
        rw [norm_mul]
        calc
          ‖charFun B (v z.1)‖ * ‖charFun (piOneTransition μ hα hα2 t : Measure E) (v z.1)‖ ≤
              1 * ‖charFun (piOneTransition μ hα hα2 t : Measure E) (v z.1)‖ :=
            mul_le_mul_of_nonneg_right (norm_charFun_le_one (μ := B) _) (norm_nonneg _)
          _ = ‖charFun (piOneTransition μ hα hα2 t : Measure E) (v z.1)‖ := one_mul _
      _ = 2 * ‖charFun (piOneTransition μ hα hα2 t : Measure E) (v z.1)‖ := by ring
  have hTintV : Integrable (fun u : E => charFun
      (piOneTransition μ hα hα2 t : Measure E) (v u)) volume := by
    exact hTint.comp_smul
      (show (2 * Real.pi) ≠ 0 by exact mul_ne_zero (by norm_num) Real.pi_ne_zero)
  have hHint : Integrable (Function.uncurry H) (volume.prod ν) := by
    have hbase := (hTintV.comp_fst ν).norm.const_mul 2
    exact hbase.mono' hcontH.aestronglyMeasurable hHdom
  have hGint : Integrable (Function.uncurry G) (volume.prod ν) := hHint.congr hGH.symm
  have hrewrite (u : E) :
      𝐞 (-inner ℝ u x) *
        (charFun (piOneTransition μ hα hα2 t : Measure E) (v u) *
          (-(t : ℂ) * (piLamSlope α μ (v u) : ℂ))) =
        (α : ℂ) * ∫ s in Set.Ioo (0 : ℝ) (t : ℝ), G u s := by
    calc
      𝐞 (-inner ℝ u x) *
        (charFun (piOneTransition μ hα hα2 t : Measure E) (v u) *
          (-(t : ℂ) * (piLamSlope α μ (v u) : ℂ))) =
        𝐞 (-inner ℝ u x) * ((α : ℂ) * ∫ s in Set.Ioo (0 : ℝ) (t : ℝ),
          (charFun (M s) (v u) - charFun (piOneTransition μ hα hα2 t : Measure E) (v u))) := by
        rw [piOne_charFun_cutoff_derivative_eq_timeIntegral μ hα hα2 hball]
      _ = (α : ℂ) * (𝐞 (-inner ℝ u x) * ∫ s in Set.Ioo (0 : ℝ) (t : ℝ),
          (charFun (M s) (v u) - charFun (piOneTransition μ hα hα2 t : Measure E) (v u))) := by
        ring
      _ = (α : ℂ) * ∫ s in Set.Ioo (0 : ℝ) (t : ℝ), G u s := by
        simp only [G, integral_const_mul]
  have hinner (s : ℝ) (hs : s ∈ Set.Ioo (0 : ℝ) (t : ℝ)) :
      (∫ u, G u s) = fourierCandidateDensity (M s) x -
        fourierCandidateDensity (piOneTransition μ hα hα2 t : Measure E) x := by
    have hs0 : 0 < s.toNNReal := Real.toNNReal_pos.mpr hs.1
    have hslt : s.toNNReal < t := by
      have hscoe : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s hs.1.le
      exact_mod_cast (show (s.toNNReal : ℝ) < (t : ℝ) by rw [hscoe]; exact hs.2)
    have hsr : 0 < t - s.toNNReal := tsub_pos_of_lt hslt
    have hMint := integrable_charFun_piOne_outerBall μ hα hα2 hball hs0 hsr
    have hMintV : Integrable (fun u : E => charFun (M s) (v u)) volume := by
      exact hMint.comp_smul
        (show (2 * Real.pi) ≠ 0 by exact mul_ne_zero (by norm_num) Real.pi_ne_zero)
    have hchar := hcharM s hs
    calc
      (∫ u, G u s) = ∫ u : E,
        (𝐞 (-inner ℝ u x) * charFun (M s) (v u) -
          𝐞 (-inner ℝ u x) * charFun (piOneTransition μ hα hα2 t : Measure E) (v u)) := by
        apply integral_congr_ae
        filter_upwards with u
        dsimp [G]
        rw [hchar u]
        ring
      _ = (∫ u : E, 𝐞 (-inner ℝ u x) * charFun (M s) (v u)) -
          ∫ u : E, 𝐞 (-inner ℝ u x) *
            charFun (piOneTransition μ hα hα2 t : Measure E) (v u) := by
        apply integral_sub
        · exact (Real.fourierIntegral_convergent_iff x).2 hMintV
        · exact (Real.fourierIntegral_convergent_iff x).2 hTintV
      _ = fourierCandidateDensity (M s) x - fourierCandidateDensity
          (piOneTransition μ hα hα2 t : Measure E) x := by
        simp only [fourierCandidateDensity, Real.fourier_eq, fourierRescaledCharFun,
          Circle.smul_def, ← smul_eq_mul, v]
  refine ⟨?_, ?_⟩
  · have hbase : Integrable (fun s => ∫ u, G u s) ν := hGint.integral_prod_right
    apply hbase.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact hinner s hs
  · calc
    (∫ u : E, 𝐞 (-inner ℝ u x) *
      (charFun (piOneTransition μ hα hα2 t : Measure E) ((2 * Real.pi) • u) *
        (-(t : ℂ) * (piLamSlope α μ ((2 * Real.pi) • u) : ℂ)))) =
      (α : ℂ) * ∫ u, ∫ s in Set.Ioo (0 : ℝ) (t : ℝ), G u s := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with u
      exact hrewrite u
    _ = (α : ℂ) * ∫ s in Set.Ioo (0 : ℝ) (t : ℝ), ∫ u, G u s := by
      exact congrArg (fun z : ℂ => (α : ℂ) * z) (integral_integral_swap hGint)
    _ = (α : ℂ) * ∫ s in Set.Ioo (0 : ℝ) (t : ℝ),
      (fourierCandidateDensity (piOneOuterBallMeasure μ hα hα2 s.toNNReal
        (t - s.toNNReal)) x - fourierCandidateDensity
          (piOneTransition μ hα hα2 t : Measure E) x) := by
      congr 1
      apply setIntegral_congr_fun measurableSet_Ioo
      intro s hs
      exact hinner s hs

end PercLib.CriticalLRP.LevyAnalysis

namespace PercLib.CriticalLRP.LevyAnalysis

open scoped FourierTransform RealInnerProductSpace MeasureTheory Convolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- **Source-shaped fixed-time stable density derivative.**
`piOneBallFourierDensity` is the density of `1_B * p_t`, so the displayed
integrand is literally `p_s * (1_B * p_{t-s})` at every spatial point. -/
theorem hasDerivAt_piLamFourierDensity_source_fixedTime
    (μ : Measure E) [μ.IsAddHaarMeasure] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (hball : μ (Metric.closedBall (0 : E) 1) = 1)
    {t : ℝ≥0} (ht : 0 < t) (x : E) :
    HasDerivAt (fun lam : ℝ => piLamFourierDensity μ hα hα2 lam t x)
      (α * (∫ s in Set.Ioo (0 : ℝ) (t : ℝ),
        (piOneFourierDensity μ hα hα2 s.toNNReal ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
          piOneBallFourierDensity μ hα hα2 (t - s.toNNReal)) x) -
        α * (t : ℝ) * piOneFourierDensity μ hα hα2 t x) 1 := by
  let ν : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) (t : ℝ))
  let _ : IsFiniteMeasure ν := ⟨by
    dsimp [ν]
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top⟩
  let B : Measure E := μ.restrict (Metric.closedBall 0 1)
  let _ : IsProbabilityMeasure B := ⟨by
    dsimp [B]
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, hball]⟩
  let Q : ℝ → ℝ := fun s =>
    (piOneFourierDensity μ hα hα2 s.toNNReal ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
      piOneBallFourierDensity μ hα hα2 (t - s.toNNReal)) x
  let P : ℝ := piOneFourierDensity μ hα hα2 t x
  let D : ℝ → ℂ := fun s => fourierCandidateDensity
    (piOneOuterBallMeasure μ hα hα2 s.toNNReal (t - s.toNNReal)) x -
      fourierCandidateDensity (piOneTransition μ hα hα2 t : Measure E) x
  have hspec := piOne_cutoff_derivative_fourier_timeIntegral μ hα hα2 hball ht x
  change Integrable D ν ∧ _ at hspec
  have hreal :
      (∫ u : E, 𝐞 (-inner ℝ u x) *
        (charFun (piOneTransition μ hα hα2 t : Measure E) ((2 * Real.pi) • u) *
          (-(t : ℂ) * (piLamSlope α μ ((2 * Real.pi) • u) : ℂ)))).re =
        α * ∫ s in Set.Ioo (0 : ℝ) (t : ℝ), (D s).re := by
    have h := congrArg Complex.re hspec.2
    have hI : (∫ s in Set.Ioo (0 : ℝ) (t : ℝ), D s).re =
        ∫ s in Set.Ioo (0 : ℝ) (t : ℝ), (D s).re := by
      change (∫ s, D s ∂ν).re = ∫ s, (D s).re ∂ν
      exact (integral_re hspec.1).symm
    have h' : (∫ u : E, 𝐞 (-inner ℝ u x) *
        (charFun (piOneTransition μ hα hα2 t : Measure E) ((2 * Real.pi) • u) *
          (-(t : ℂ) * (piLamSlope α μ ((2 * Real.pi) • u) : ℂ)))).re =
        α * (∫ s in Set.Ioo (0 : ℝ) (t : ℝ), D s).re := by
      change _ = ((α : ℂ) * ∫ s in Set.Ioo (0 : ℝ) (t : ℝ), D s).re at h
      simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero] using h
    exact h'.trans (congrArg (fun y : ℝ => α * y) hI)
  have hrepr (s : ℝ) (hs : s ∈ Set.Ioo (0 : ℝ) (t : ℝ)) : (D s).re = Q s - P := by
    have hs0 : 0 < s.toNNReal := Real.toNNReal_pos.mpr hs.1
    have hslt : s.toNNReal < t := by
      have hscoe : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s hs.1.le
      exact_mod_cast (show (s.toNNReal : ℝ) < (t : ℝ) by rw [hscoe]; exact hs.2)
    have hsr : 0 < t - s.toNNReal := tsub_pos_of_lt hslt
    have hMint := integrable_charFun_piOne_outerBall μ hα hα2 hball hs0 hsr
    have hTint : Integrable (charFun (piOneTransition μ hα hα2 t : Measure E)) volume :=
      integrable_volume_of_integrable_addHaar μ (integrable_charFun_piOneTransition μ hα hα2 ht)
    dsimp [D, piOneOuterBallMeasure]
    rw [fourierCandidateDensity_eq_ofReal_re _ hMint,
      fourierCandidateDensity_eq_ofReal_re _ hTint]
    simp only [Complex.ofReal_re]
    have hc := piOneFourierDensity_convolution_ball μ hα hα2 hball hs0 hsr
    dsimp [Q, P, piOneFourierDensity]
    rw [hc]
  have hrealQ :
      (∫ u : E, 𝐞 (-inner ℝ u x) *
        (charFun (piOneTransition μ hα hα2 t : Measure E) ((2 * Real.pi) • u) *
          (-(t : ℂ) * (piLamSlope α μ ((2 * Real.pi) • u) : ℂ)))).re =
        α * ∫ s in Set.Ioo (0 : ℝ) (t : ℝ), (Q s - P) := by
    rw [hreal]
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioo
    exact hrepr
  have hDre_int : Integrable (fun s => (D s).re) ν := Complex.reCLM.integrable_comp hspec.1
  have hQdiff_int : Integrable (fun s => Q s - P) ν := by
    apply hDre_int.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact hrepr s hs
  have hP_int : Integrable (fun _ : ℝ => P) ν := integrable_const _
  have hQ_int : Integrable Q ν := by
    have h := hQdiff_int.add hP_int
    exact h.congr (ae_of_all _ fun s => by dsimp; ring)
  have hsource :
      (∫ u : E, 𝐞 (-inner ℝ u x) *
        (charFun (piOneTransition μ hα hα2 t : Measure E) ((2 * Real.pi) • u) *
          (-(t : ℂ) * (piLamSlope α μ ((2 * Real.pi) • u) : ℂ)))).re =
        α * (∫ s in Set.Ioo (0 : ℝ) (t : ℝ), Q s) - α * (t : ℝ) * P := by
    rw [hrealQ, integral_sub hQ_int hP_int, setIntegral_const,
      Real.volume_real_Ioo_of_le (by exact_mod_cast t.coe_nonneg)]
    simp only [smul_eq_mul, sub_zero]
    ring
  have hd := hasDerivAt_piLamFourierDensity μ hα hα2 ht x
  have heq : (piLamTransition μ hα hα2 1 t : Measure E) =
      (piOneTransition μ hα hα2 t : Measure E) := by
    simp [piLamTransition, levyRescaleTime, ProbabilityMeasure.toMeasure_map]
  simp only [heq, Circle.smul_def, smul_eq_mul] at hd
  rw [hsource] at hd
  simpa only [Q, P] using hd

end PercLib.CriticalLRP.LevyAnalysis

namespace PercLib.CriticalLRP.LevyAnalysis

#print axioms piLam_le_piInf_pointwise
#print axioms piLam_levy_measure_pointwise
#print axioms integrable_one_sub_cos_levyRealLam
#print axioms exists_levyPsi_PiLam_lipschitz_local
#print axioms levyPsi_PiLam_coercive_uniform
#print axioms norm_charFun_piLamTransition_coercive
#print axioms dist_charFun_piLamTransition_le
#print axioms continuous_piLamSlope
#print axioms hasDerivAt_fourierCandidateDensity_piLamTransition
#print axioms integrable_charFun_piLamTransition
#print axioms piLamFourierDensity
#print axioms withDensity_piLamFourierDensity
#print axioms hasDerivAt_piLamFourierDensity
#print axioms bddAbove_norm_fourierCandidateDensity_re
#print axioms fourierCandidateDensity_re_addConv
#print axioms integrable_charFun_addConv_left_probability
#print axioms piOneFourierDensity
#print axioms piOneBallFourierDensity
#print axioms piOneFourierDensity_convolution
#print axioms integrable_charFun_piOneBall
#print axioms integrable_charFun_piOne_outerBall
#print axioms piOneFourierDensity_convolution_ball
#print axioms charFun_piOne_outerBall
#print axioms piOneOuterBallMeasure
#print axioms piOneOuterBallFourierDensity
#print axioms piOne_charFun_cutoff_derivative_eq_timeIntegral
#print axioms piOne_cutoff_derivative_fourier_timeIntegral
#print axioms hasDerivAt_piLamFourierDensity_source_fixedTime

end PercLib.CriticalLRP.LevyAnalysis

/-! One-sided strong differentiation for nonnegative density families. -/
namespace PercLib.CriticalLRP.LevyAnalysis

open MeasureTheory Metric Set Filter ProbabilityTheory
open Module Complex
open scoped ENNReal NNReal Topology Pointwise BigOperators

/-- **Scheffé's lemma along a general countably generated filter.**  The negative
part is dominated by the limiting nonnegative function, so convergence of the
pointwise values and of the total masses upgrades to convergence in `L¹`. -/
theorem tendsto_integral_norm_sub_of_nonneg_of_integral_tendsto
    {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {F : ι → X → ℝ} {f : X → ℝ}
    (hF_meas : ∀ᶠ i in l, AEStronglyMeasurable (F i) ν)
    (hF_int : ∀ᶠ i in l, Integrable (F i) ν)
    (hf_int : Integrable f ν)
    (hF_nonneg : ∀ᶠ i in l, ∀ᵐ x ∂ν, 0 ≤ F i x)
    (hf_nonneg : ∀ᵐ x ∂ν, 0 ≤ f x)
    (h_lim : ∀ᵐ x ∂ν, Tendsto (fun i => F i x) l (𝓝 (f x)))
    (h_mass : Tendsto (fun i => ∫ x, F i x ∂ν) l (𝓝 (∫ x, f x ∂ν))) :
    Tendsto (fun i => ∫ x, ‖F i x - f x‖ ∂ν) l (𝓝 0) := by
  let N : ι → X → ℝ := fun i x => max (f x - F i x) 0
  have hN_lim : ∀ᵐ x ∂ν, Tendsto (fun i => N i x) l (𝓝 0) := by
    filter_upwards [h_lim] with x hx
    have hc : Continuous (fun y : ℝ => max (f x - y) 0) := by fun_prop
    have h := (hc.tendsto (f x)).comp hx
    simpa only [N, Function.comp_def, sub_self, max_self] using h
  have hN_bound : ∀ᶠ i in l, ∀ᵐ x ∂ν, ‖N i x‖ ≤ f x := by
    filter_upwards [hF_nonneg] with i hi
    filter_upwards [hi, hf_nonneg] with x hFi hf
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith) hf
  have hN_meas : ∀ᶠ i in l, AEStronglyMeasurable (N i) ν := by
    filter_upwards [hF_meas] with i hi
    exact ((hf_int.aestronglyMeasurable.sub hi).aemeasurable.max
      aemeasurable_const).aestronglyMeasurable
  have hN_int_mass := tendsto_integral_filter_of_dominated_convergence
      (F := N) (f := fun _ => (0 : ℝ)) (l := l) (μ := ν)
      (bound := f) hN_meas hN_bound hf_int hN_lim
  simp only [integral_zero] at hN_int_mass
  have hN_int : ∀ᶠ i in l, Integrable (N i) ν := by
    filter_upwards [hF_int, hN_meas, hN_bound] with i hi hm hb
    exact hf_int.mono' hm hb
  have habs (i : ι) (x : X) : ‖F i x - f x‖ = (F i x - f x) + 2 * N i x := by
    dsimp only [N]
    rw [Real.norm_eq_abs]
    rcases le_total 0 (F i x - f x) with h | h
    · rw [abs_of_nonneg h, max_eq_right (by linarith)]
      ring
    · rw [abs_of_nonpos h, max_eq_left (by linarith)]
      ring
  have heq : ∀ᶠ i in l, (∫ x, ‖F i x - f x‖ ∂ν) =
      (∫ x, F i x ∂ν - ∫ x, f x ∂ν) + 2 * ∫ x, N i x ∂ν := by
    filter_upwards [hF_int, hN_int] with i hi hn
    calc
      (∫ x, ‖F i x - f x‖ ∂ν) = ∫ x, ((F i x - f x) + 2 * N i x) ∂ν := by
        apply integral_congr_ae
        filter_upwards with x
        exact habs i x
      _ = (∫ x, (F i x - f x) ∂ν) + 2 * ∫ x, N i x ∂ν := by
        rw [integral_add (f := fun x => F i x - f x) (g := fun x => 2 * N i x)
          (hi.sub hf_int) (hn.const_mul 2), integral_const_mul]
      _ = _ := by rw [integral_sub hi hf_int]
  have hfirst : Tendsto (fun i => (∫ x, F i x ∂ν - ∫ x, f x ∂ν) + 2 * ∫ x, N i x ∂ν)
      l (𝓝 0) := by
    convert (h_mass.sub tendsto_const_nhds).add (hN_int_mass.const_mul 2) using 1
    norm_num
  apply hfirst.congr'
  filter_upwards [heq] with i hi
  exact hi.symm

end PercLib.CriticalLRP.LevyAnalysis

namespace PercLib.CriticalLRP.LevyAnalysis

open MeasureTheory Metric Set Filter ProbabilityTheory
open Module Complex
open scoped ENNReal NNReal Topology Pointwise BigOperators
open scoped FourierTransform RealInnerProductSpace MeasureTheory Convolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- Positive-time integrability of the canonical real cutoff density. -/
theorem integrable_piLamFourierDensity (μ : Measure E) [μ.IsAddHaarMeasure]
    {α lam : ℝ} (hα : 0 < α) (hα2 : α < 2) (hlam : 0 < lam)
    {t : ℝ≥0} (ht : 0 < t) :
    Integrable (piLamFourierDensity μ hα hα2 lam t) volume :=
  integrable_fourierCandidateDensity_re _
    (integrable_volume_of_integrable_addHaar μ
      (integrable_charFun_piLamTransition μ hα hα2 hlam ht))

/-- The canonical cutoff density is nonnegative at every point of positive time. -/
theorem piLamFourierDensity_nonneg (μ : Measure E) [μ.IsAddHaarMeasure]
    {α lam : ℝ} (hα : 0 < α) (hα2 : α < 2) (hlam : 0 < lam)
    {t : ℝ≥0} (ht : 0 < t) (x : E) :
    0 ≤ piLamFourierDensity μ hα hα2 lam t x :=
  fourierCandidateDensity_re_nonneg _
    (integrable_volume_of_integrable_addHaar μ
      (integrable_charFun_piLamTransition μ hα hα2 hlam ht)) x

/-- The canonical positive-time cutoff density has total mass one. -/
theorem integral_piLamFourierDensity (μ : Measure E) [μ.IsAddHaarMeasure]
    {α lam : ℝ} (hα : 0 < α) (hα2 : α < 2) (hlam : 0 < lam)
    {t : ℝ≥0} (ht : 0 < t) :
    (∫ x, piLamFourierDensity μ hα hα2 lam t x) = 1 := by
  apply ENNReal.ofReal_eq_one.mp
  rw [ofReal_integral_eq_lintegral_ofReal
    (integrable_piLamFourierDensity μ hα hα2 hlam ht)
    (ae_of_all _ (piLamFourierDensity_nonneg μ hα hα2 hlam ht))]
  have h := congrArg (fun m : Measure E => m Set.univ)
    (withDensity_piLamFourierDensity μ hα hα2 hlam ht)
  simpa only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    measure_univ] using h

/-- The real cutoff transition density killed by the exact exponential clock.
The extension by zero at nonpositive times is used only to make the time-space
representative total. -/
noncomputable def killedPiLamFourierDensity (μ : Measure E) [μ.IsAddHaarMeasure]
    {α : ℝ} (hα : 0 < α) (hα2 : α < 2) (lam : ℝ) (t : ℝ) (x : E) : ℝ :=
  if 0 < t then Real.exp (-(lam ^ (-α)) * t) *
    piLamFourierDensity μ hα hα2 lam t.toNNReal x else 0

/-- Positive-time integrability of the killed canonical density. -/
theorem integrable_killedPiLamFourierDensity_left_time (μ : Measure E)
    [μ.IsAddHaarMeasure] {α lam : ℝ} (hα : 0 < α) (hα2 : α < 2)
    (hlam : 0 < lam) {t : ℝ} (ht : 0 < t) :
    Integrable (killedPiLamFourierDensity μ hα hα2 lam t) volume := by
  have htNN : 0 < t.toNNReal := Real.toNNReal_pos.mpr ht
  have h := (integrable_piLamFourierDensity μ hα hα2 hlam htNN).const_mul
    (Real.exp (-(lam ^ (-α)) * t))
  exact h.congr (ae_of_all _ fun x => by simp [killedPiLamFourierDensity, ht])

/-- Exact spatial mass of the killed canonical density. -/
theorem integral_killedPiLamFourierDensity_left_time (μ : Measure E)
    [μ.IsAddHaarMeasure] {α lam : ℝ} (hα : 0 < α) (hα2 : α < 2)
    (hlam : 0 < lam) {t : ℝ} (ht : 0 < t) :
    (∫ x, killedPiLamFourierDensity μ hα hα2 lam t x) =
      Real.exp (-(lam ^ (-α)) * t) := by
  have htNN : 0 < t.toNNReal := Real.toNNReal_pos.mpr ht
  rw [show (fun x => killedPiLamFourierDensity μ hα hα2 lam t x) =
      fun x => Real.exp (-(lam ^ (-α)) * t) *
        piLamFourierDensity μ hα hα2 lam t.toNNReal x from by
    funext x
    simp [killedPiLamFourierDensity, ht]]
  rw [integral_const_mul, integral_piLamFourierDensity μ hα hα2 hlam htNN, mul_one]

/-- Fixed-time derivative of the killed cutoff density.  The clock derivative
exactly cancels the negative diagonal term in the un-killed formula. -/
theorem hasDerivAt_killedPiLamFourierDensity_left_time (μ : Measure E)
    [μ.IsAddHaarMeasure] {α : ℝ} (hα : 0 < α) (hα2 : α < 2)
    (hball : μ (Metric.closedBall (0 : E) 1) = 1) {t : ℝ} (ht : 0 < t) (x : E) :
    HasDerivAt (fun lam : ℝ => killedPiLamFourierDensity μ hα hα2 lam t x)
      (α * Real.exp (-t) * (∫ s in Set.Ioo (0 : ℝ) t,
        (piOneFourierDensity μ hα hα2 s.toNNReal ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
          piOneBallFourierDensity μ hα hα2 (t.toNNReal - s.toNNReal)) x)) 1 := by
  have htNN : 0 < t.toNNReal := Real.toNNReal_pos.mpr ht
  have hp := hasDerivAt_piLamFourierDensity_source_fixedTime
    μ hα hα2 hball htNN x
  have hr : HasDerivAt (fun lam : ℝ => lam ^ (-α)) (-α) 1 := by
    convert Real.hasDerivAt_rpow_const (x := (1 : ℝ)) (p := -α)
      (Or.inl one_ne_zero) using 1
    norm_num
  have hc : HasDerivAt (fun lam : ℝ => Real.exp (-(lam ^ (-α)) * t))
      (Real.exp (-t) * (α * t)) 1 := by
    have h := (hr.neg.mul_const t).exp
    convert h using 1
    norm_num
  have hprod := hc.mul hp
  have heq : piLamFourierDensity μ hα hα2 1 t.toNNReal x =
      piOneFourierDensity μ hα hα2 t.toNNReal x := by
    unfold piLamFourierDensity piOneFourierDensity
    rw [show (piLamTransition μ hα hα2 1 t.toNNReal : Measure E) =
      (piOneTransition μ hα hα2 t.toNNReal : Measure E) from by
        simp [piLamTransition, levyRescaleTime, ProbabilityMeasure.toMeasure_map,
          max_eq_left ht.le]]
  rw [heq] at hprod
  norm_num only [Real.one_rpow, one_mul, neg_one_mul] at hprod
  have hval : Real.exp (-t) * (α * t) * piOneFourierDensity μ hα hα2 t.toNNReal x +
      Real.exp (-t) *
        (α * (∫ s in Set.Ioo (0 : ℝ) (t.toNNReal : ℝ),
          (piOneFourierDensity μ hα hα2 s.toNNReal ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
            piOneBallFourierDensity μ hα hα2 (t.toNNReal - s.toNNReal)) x) -
          α * (t.toNNReal : ℝ) * piOneFourierDensity μ hα hα2 t.toNNReal x) =
      α * Real.exp (-t) * (∫ s in Set.Ioo (0 : ℝ) t,
        (piOneFourierDensity μ hα hα2 s.toNNReal ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
          piOneBallFourierDensity μ hα hα2 (t.toNNReal - s.toNNReal)) x) := by
    rw [Real.coe_toNNReal t ht.le]
    ring
  rw [← hval]
  apply hprod.congr_of_eventuallyEq
  filter_upwards with lam
  simp [killedPiLamFourierDensity, ht]

/-- The unit-increment sequence used for the measurable slope representative. -/
theorem tendsto_one_add_nat_inv_nhdsWithin_ne_one :
    Tendsto (fun n : ℕ => 1 + (n : ℝ)⁻¹) atTop (𝓝[≠] 1) := by
  have hnat : Tendsto (fun n : ℕ => 1 + (n : ℝ)⁻¹) atTop (𝓝 1) := by
    convert tendsto_const_nhds.add (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)) using 1
    simp
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hnat
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hinv : 0 < (n : ℝ)⁻¹ := inv_pos.mpr hnR
  exact ne_of_gt (by linarith)

/-- The canonical derivative is realized as a limit of actual right slopes. -/
noncomputable def killedPiLamFourierDerivative (μ : Measure E) [μ.IsAddHaarMeasure]
    {α : ℝ} (hα : 0 < α) (hα2 : α < 2) (t : ℝ) (x : E) : ℝ :=
  Filter.limUnder Filter.atTop (fun n : ℕ =>
    slope (fun lam : ℝ => killedPiLamFourierDensity μ hα hα2 lam t x)
      1 (1 + (n : ℝ)⁻¹))

/-- At positive time the canonical derivative is the nonnegative clock-killed
triple integral, with no extra diagonal term. -/
theorem killedPiLamFourierDerivative_eq_source (μ : Measure E)
    [μ.IsAddHaarMeasure] {α : ℝ} (hα : 0 < α) (hα2 : α < 2)
    (hball : μ (Metric.closedBall (0 : E) 1) = 1) {t : ℝ} (ht : 0 < t) (x : E) :
    killedPiLamFourierDerivative μ hα hα2 t x =
      α * Real.exp (-t) * (∫ s in Set.Ioo (0 : ℝ) t,
        (piOneFourierDensity μ hα hα2 s.toNNReal ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
          piOneBallFourierDensity μ hα hα2 (t.toNNReal - s.toNNReal)) x) := by
  have hd := (hasDerivAt_killedPiLamFourierDensity_left_time
    μ hα hα2 hball ht x).tendsto_slope
  have hseq := hd.comp tendsto_one_add_nat_inv_nhdsWithin_ne_one
  exact hseq.limUnder_eq

/-- The canonical derivative vanishes by construction at nonpositive times. -/
theorem killedPiLamFourierDerivative_of_nonpos (μ : Measure E)
    [μ.IsAddHaarMeasure] {α : ℝ} (hα : 0 < α) (hα2 : α < 2)
    {t : ℝ} (ht : t ≤ 0) (x : E) :
    killedPiLamFourierDerivative μ hα hα2 t x = 0 := by
  have hk : HasDerivAt (fun lam : ℝ => killedPiLamFourierDensity μ hα hα2 lam t x) 0 1 := by
    apply (hasDerivAt_const (x := (1 : ℝ)) (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards with lam
    simp [killedPiLamFourierDensity, not_lt.mpr ht]
  have hseq := hk.tendsto_slope.comp tendsto_one_add_nat_inv_nhdsWithin_ne_one
  exact hseq.limUnder_eq

end PercLib.CriticalLRP.LevyAnalysis

namespace PercLib.CriticalLRP.LevyAnalysis

open MeasureTheory Metric Set Filter ProbabilityTheory
open Module Complex
open scoped ENNReal NNReal Topology Pointwise BigOperators
open scoped FourierTransform RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- Joint continuity of the canonical Fourier density on positive time and space.
At each point a shrinking time neighbourhood supplies one integrable frequency
majorant; the time-zero Dirac boundary is outside this statement. -/
theorem continuousOn_fourierCandidateDensity_piLamTransition_timeSpace
    (μ : Measure E) [μ.IsAddHaarMeasure] {α lam : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (hlam : 0 < lam) :
    ContinuousOn (fun z : ℝ × E => fourierCandidateDensity
      (piLamTransition μ hα hα2 lam z.1.toNNReal : Measure E) z.2)
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
  let S : Set (ℝ × E) := Set.Ioi (0 : ℝ) ×ˢ Set.univ
  intro z hz
  have hz0 : 0 < z.1 := hz.1
  let A : ℝ := ((2 / Real.pi ^ 2) * (α / ((finrank ℝ E : ℝ) + α) / 2) *
    ((2 + (finrank ℝ E : ℝ)) / (2 - α)) * (piOneAngularMoment μ).toReal)
  let c : ℝ := (z.1 / 2) * A
  let v : E → E := fun u => (2 * Real.pi) • u
  let low : E → ℝ := (Metric.closedBall (0 : E) (2 / lam)).indicator (fun _ => 1)
  let e : E → ℝ := fun u => Real.exp (-c * ‖u‖ ^ α)
  let B : E → ℝ := fun u => low (v u) + e (v u)
  let F : (ℝ × E) → E → ℂ := fun w u => 𝐞 (-inner ℝ u w.2) •
    fourierRescaledCharFun
      (piLamTransition μ hα hα2 lam w.1.toNNReal : Measure E) u
  have hJ : 0 < (piOneAngularMoment μ).toReal :=
    ENNReal.toReal_pos (piOneAngularMoment_pos μ).ne' (piOneAngularMoment_ne_top μ)
  have hA : 0 < A := by dsimp [A]; positivity
  have hc : 0 < c := mul_pos (by linarith) hA
  have he_int : Integrable e volume := by
    exact integrable_exp_neg_mul_norm_rpow volume hc hα
  have hlow_int : Integrable low volume := by
    exact integrable_indicator_iff measurableSet_closedBall |>.2
      (integrableOn_const (hs := measure_closedBall_lt_top.ne))
  have hB_int : Integrable B volume := by
    have hbase : Integrable (fun u => low u + e u) volume := hlow_int.add he_int
    have hcomp := hbase.comp_smul
      (show (2 * Real.pi) ≠ 0 by exact mul_ne_zero (by norm_num) Real.pi_ne_zero)
    simpa only [B, v] using hcomp
  have hF_meas : ∀ᶠ w in 𝓝[S] z, AEStronglyMeasurable (F w) volume := by
    filter_upwards with w
    have he : Continuous (fun u : E => 𝐞 (-inner ℝ u w.2)) := by fun_prop
    have hchar : Continuous (fun u : E => fourierRescaledCharFun
        (piLamTransition μ hα hα2 lam w.1.toNNReal : Measure E) u) :=
      continuous_fourierRescaledCharFun _
    exact (he.smul hchar).aestronglyMeasurable
  have hnear : {w : ℝ × E | z.1 / 2 < w.1} ∈ 𝓝[S] z := by
    apply mem_nhdsWithin_of_mem_nhds
    have hzmem : z ∈ {w : ℝ × E | z.1 / 2 < w.1} := by
      change z.1 / 2 < z.1
      linarith
    exact (isOpen_lt continuous_const continuous_fst).mem_nhds hzmem
  have h_bound : ∀ᶠ w in 𝓝[S] z, ∀ᵐ u ∂volume, ‖F w u‖ ≤ B u := by
    filter_upwards [hnear] with w hw
    filter_upwards with u
    rw [Circle.norm_smul]
    change ‖charFun (piLamTransition μ hα hα2 lam w.1.toNNReal : Measure E) (v u)‖ ≤
      low (v u) + e (v u)
    by_cases hu : v u ∈ Metric.closedBall (0 : E) (2 / lam)
    · have hone := norm_charFun_le_one
        (μ := (piLamTransition μ hα hα2 lam w.1.toNNReal : Measure E)) (v u)
      rw [show low (v u) = 1 from by simp only [low, Set.indicator_of_mem hu]]
      exact hone.trans (le_add_of_nonneg_right (Real.exp_pos _).le)
    · have huv : 2 / lam < ‖v u‖ := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hu
      have hu2 : 2 ≤ ‖lam • v u‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hlam]
        have heq : lam * (2 / lam) = 2 := by field_simp
        exact le_of_lt (by nlinarith [huv])
      have hchar := norm_charFun_piLamTransition_coercive μ hα hα2 hlam
        w.1.toNNReal hu2
      have hw0 : 0 < w.1 := by linarith
      have htime : z.1 / 2 ≤ (w.1.toNNReal : ℝ) := by
        rw [Real.coe_toNNReal _ hw0.le]
        exact hw.le
      have hpow : 0 ≤ ‖v u‖ ^ α := Real.rpow_nonneg (norm_nonneg _) _
      have hmul : c ≤ (w.1.toNNReal : ℝ) * A := by
        dsimp [c]
        exact mul_le_mul_of_nonneg_right htime hA.le
      have hexp : -( (w.1.toNNReal : ℝ) * A) * ‖v u‖ ^ α ≤ -c * ‖v u‖ ^ α := by
        simpa only [neg_mul] using neg_le_neg (mul_le_mul_of_nonneg_right hmul hpow)
      have hchar' : ‖charFun (piLamTransition μ hα hα2 lam w.1.toNNReal : Measure E)
          (v u)‖ ≤ e (v u) := by
        apply hchar.trans
        dsimp only [e]
        apply Real.exp_le_exp.mpr
        convert hexp using 1
        ring
      rw [show low (v u) = 0 from by simp only [low, Set.indicator_of_notMem hu], zero_add]
      exact hchar'
  have h_cont : ∀ᵐ u ∂volume, ContinuousWithinAt (fun w => F w u) S z := by
    filter_upwards with u
    apply Continuous.continuousWithinAt
    dsimp only [F]
    apply Continuous.smul
    · fun_prop
    · unfold fourierRescaledCharFun
      rw [show (fun w : ℝ × E => charFun
          (piLamTransition μ hα hα2 lam w.1.toNNReal : Measure E) (v u)) =
          fun w : ℝ × E => Complex.exp (-(w.1.toNNReal : ℂ) *
            (levyPsi (PiLam α lam μ) (v u) : ℂ)) from by
        funext w
        exact charFun_piLamTransition μ hα hα2 hlam _ _]
      fun_prop
  have hmain := continuousWithinAt_of_dominated (s := S) hF_meas h_bound hB_int h_cont
  simpa only [fourierCandidateDensity, Real.fourier_eq, F] using hmain

/-- The killed real canonical density is jointly measurable in real time and space. -/
theorem measurable_killedPiLamFourierDensity_uncurry (μ : Measure E)
    [μ.IsAddHaarMeasure] {α lam : ℝ} (hα : 0 < α) (hα2 : α < 2) (hlam : 0 < lam) :
    Measurable (Function.uncurry (killedPiLamFourierDensity μ hα hα2 lam)) := by
  let S : Set (ℝ × E) := Set.Ioi (0 : ℝ) ×ˢ Set.univ
  let G : ℝ × E → ℂ := fun z => ((Real.exp (-(lam ^ (-α)) * z.1) : ℝ) : ℂ) *
    fourierCandidateDensity (piLamTransition μ hα hα2 lam z.1.toNNReal : Measure E) z.2
  have hG : ContinuousOn G S := by
    apply ContinuousOn.mul
    · exact Complex.continuous_ofReal.comp_continuousOn
        ((Real.continuous_exp.comp (by fun_prop)).continuousOn)
    · exact continuousOn_fourierCandidateDensity_piLamTransition_timeSpace μ hα hα2 hlam
  have hm : Measurable (S.piecewise G (fun _ => 0)) :=
    hG.measurable_piecewise continuousOn_const (measurableSet_Ioi.prod MeasurableSet.univ)
  have hre : Measurable (fun z => (S.piecewise G (fun _ => 0) z).re) :=
    Complex.continuous_re.measurable.comp hm
  rw [show (Function.uncurry (killedPiLamFourierDensity μ hα hα2 lam)) =
    (fun z => (S.piecewise G (fun _ => 0) z).re) from by
  funext z
  by_cases hz : z ∈ S
  · have ht : 0 < z.1 := hz.1
    simp only [Function.uncurry, killedPiLamFourierDensity, ht, ite_true, S,
      Set.piecewise_eq_of_mem _ _ _ hz, G]
    rw [fourierCandidateDensity_eq_ofReal_re _
      (integrable_volume_of_integrable_addHaar μ
        (integrable_charFun_piLamTransition μ hα hα2 hlam
          (Real.toNNReal_pos.mpr ht)))]
    simp only [piLamFourierDensity, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  · have ht : ¬ 0 < z.1 := fun h => hz ⟨h, Set.mem_univ _⟩
    simp [Function.uncurry, killedPiLamFourierDensity, ht, S]
  ]
  exact hre

/-- The canonical slope representative is jointly strongly measurable. -/
theorem stronglyMeasurable_killedPiLamFourierDerivative_uncurry (μ : Measure E)
    [μ.IsAddHaarMeasure] {α : ℝ} (hα : 0 < α) (hα2 : α < 2) :
    StronglyMeasurable (Function.uncurry (killedPiLamFourierDerivative μ hα hα2)) := by
  apply StronglyMeasurable.limUnder
  intro n
  have hs (lam : ℝ) (hl : 0 < lam) : StronglyMeasurable
      (Function.uncurry (killedPiLamFourierDensity μ hα hα2 lam)) :=
    (measurable_killedPiLamFourierDensity_uncurry μ hα hα2 hl).stronglyMeasurable
  change StronglyMeasurable (fun z : ℝ × E =>
    ((1 + (n : ℝ)⁻¹ - 1)⁻¹) •
      (killedPiLamFourierDensity μ hα hα2 (1 + (n : ℝ)⁻¹) z.1 z.2 -
        killedPiLamFourierDensity μ hα hα2 1 z.1 z.2))
  exact ((hs (1 + (n : ℝ)⁻¹) (by positivity)).sub (hs 1 one_pos)).const_smul
    (1 + (n : ℝ)⁻¹ - 1)⁻¹

end PercLib.CriticalLRP.LevyAnalysis

namespace PercLib.CriticalLRP.LevyAnalysis

open MeasureTheory Metric Set Filter ProbabilityTheory
open Module Complex
open scoped ENNReal NNReal Topology Pointwise BigOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- Nonnegativity of the killed canonical density at every real time. -/
theorem killedPiLamFourierDensity_nonneg (μ : Measure E) [μ.IsAddHaarMeasure]
    {α lam : ℝ} (hα : 0 < α) (hα2 : α < 2) (hlam : 0 < lam) (t : ℝ) (x : E) :
    0 ≤ killedPiLamFourierDensity μ hα hα2 lam t x := by
  by_cases ht : 0 < t
  · rw [show killedPiLamFourierDensity μ hα hα2 lam t x =
      Real.exp (-(lam ^ (-α)) * t) *
        piLamFourierDensity μ hα hα2 lam t.toNNReal x from by
      simp [killedPiLamFourierDensity, ht]]
    exact mul_nonneg (Real.exp_pos _).le
      (piLamFourierDensity_nonneg μ hα hα2 hlam (Real.toNNReal_pos.mpr ht) x)
  · simp [killedPiLamFourierDensity, ht]

/-- The killed density is integrable on positive real time times space. -/
theorem integrable_killedPiLamFourierDensity_timeSpace (μ : Measure E)
    [μ.IsAddHaarMeasure] {α lam : ℝ} (hα : 0 < α) (hα2 : α < 2) (hlam : 0 < lam) :
    Integrable (Function.uncurry (killedPiLamFourierDensity μ hα hα2 lam))
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure E)) := by
  have hm : AEStronglyMeasurable
      (Function.uncurry (killedPiLamFourierDensity μ hα hα2 lam))
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure E)) :=
    (measurable_killedPiLamFourierDensity_uncurry μ hα hα2 hlam).aestronglyMeasurable
  rw [integrable_prod_iff hm]
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact integrable_killedPiLamFourierDensity_left_time μ hα hα2 hlam ht
  · have heq : (fun t => ∫ x, ‖killedPiLamFourierDensity μ hα hα2 lam t x‖) =ᵐ[
        volume.restrict (Set.Ioi (0 : ℝ))] fun t => Real.exp (-(lam ^ (-α)) * t) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      calc
        (∫ x, ‖killedPiLamFourierDensity μ hα hα2 lam t x‖) =
            ∫ x, killedPiLamFourierDensity μ hα hα2 lam t x := by
          apply integral_congr_ae
          filter_upwards with x
          exact Real.norm_of_nonneg (killedPiLamFourierDensity_nonneg μ hα hα2 hlam t x)
        _ = _ := integral_killedPiLamFourierDensity_left_time μ hα hα2 hlam ht
    apply (integrable_congr heq).mpr
    exact integrableOn_exp_mul_Ioi (a := -(lam ^ (-α)))
      (by exact neg_neg_of_pos (Real.rpow_pos_of_pos hlam _)) 0

/-- Total time-space mass of the killed cutoff density. -/
theorem integral_killedPiLamFourierDensity_timeSpace (μ : Measure E)
    [μ.IsAddHaarMeasure] {α lam : ℝ} (hα : 0 < α) (hα2 : α < 2) (hlam : 0 < lam) :
    (∫ z, killedPiLamFourierDensity μ hα hα2 lam z.1 z.2
      ∂(volume.restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure E)) = lam ^ α := by
  have hi := integrable_killedPiLamFourierDensity_timeSpace μ hα hα2 hlam
  change (∫ z, Function.uncurry (killedPiLamFourierDensity μ hα hα2 lam) z
    ∂(volume.restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure E)) = _
  rw [integral_prod _ hi]
  have hinner : (fun t => ∫ x, killedPiLamFourierDensity μ hα hα2 lam t x) =ᵐ[
      volume.restrict (Set.Ioi (0 : ℝ))] fun t => Real.exp (-(lam ^ (-α)) * t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact integral_killedPiLamFourierDensity_left_time μ hα hα2 hlam ht
  change (∫ t in Set.Ioi (0 : ℝ),
    ∫ x, killedPiLamFourierDensity μ hα hα2 lam t x) = _
  rw [integral_congr_ae hinner]
  have hrate : 0 < lam ^ (-α) := Real.rpow_pos_of_pos hlam _
  have hreal : (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam ^ (-α)) * t)) =
      (lam ^ (-α))⁻¹ := by
    rw [show (fun t : ℝ => Real.exp (-(lam ^ (-α)) * t)) =
      fun t => Real.exp ((-(lam ^ (-α))) * t) from by
      funext t
      rw [neg_mul]]
    rw [integral_exp_mul_Ioi (a := -(lam ^ (-α))) (by linarith) 0,
      mul_zero, Real.exp_zero]
    field_simp
  rw [hreal, Real.rpow_neg hlam.le, inv_inv]

end PercLib.CriticalLRP.LevyAnalysis

namespace PercLib.CriticalLRP.LevyAnalysis

open MeasureTheory Metric Set Filter ProbabilityTheory
open Module Complex
open scoped ENNReal NNReal Topology Pointwise BigOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

open PercLib.CriticalLRP.LevyAnalysis.I535

/-- Cutoff Lévy densities are increasing in the cutoff parameter. -/
theorem levyDensLam_mono {α small large : ℝ} (hα : 0 < α)
    (hsmall : 0 < small) (_hlarge : 0 < large) (hsl : small ≤ large) (x : E) :
    levyDensLam (E := E) α small x ≤ levyDensLam α large x := by
  have hd : (0 : ℝ) < (finrank ℝ E : ℝ) := by
    exact_mod_cast Module.finrank_pos (R := ℝ) (M := E)
  let q : ℝ := -(finrank ℝ E : ℝ) - α
  let c : ℝ := α / ((finrank ℝ E : ℝ) + α)
  have hq : q < 0 := by dsimp [q]; linarith
  have hc : 0 ≤ c := div_nonneg hα.le (by linarith)
  have hp : large ^ q ≤ small ^ q :=
    Real.rpow_le_rpow_of_nonpos hsmall hsl (by exact hq.le)
  have hx : levyRealLam (E := E) α small x ≤ levyRealLam α large x := by
    unfold levyRealLam
    change c * max (‖x‖ ^ q - small ^ q) 0 ≤ c * max (‖x‖ ^ q - large ^ q) 0
    apply mul_le_mul_of_nonneg_left _ hc
    exact max_le_max_right 0 (by linarith)
  rw [levyDensLam_eq_ofReal hα, levyDensLam_eq_ofReal hα]
  exact ENNReal.ofReal_le_ofReal hx

/-- The finite Lévy gap between two ordered cutoffs. -/
noncomputable def piLamGap (α large small : ℝ) (μ : Measure E) : Measure E :=
  μ.withDensity (fun x => levyDensLam (E := E) α large x - levyDensLam α small x)

/-- The nested gap and the small-cutoff measure sum to the large-cutoff measure. -/
theorem piLamGap_add_piLam (μ : Measure E) [μ.IsAddHaarMeasure]
    {α small large : ℝ} (hα : 0 < α) (hsmall : 0 < small)
    (hlarge : 0 < large) (hsl : small ≤ large) :
    piLamGap α large small μ + PiLam α small μ = PiLam α large μ := by
  unfold piLamGap PiLam
  rw [← withDensity_add_left
    (f := fun x => levyDensLam (E := E) α large x - levyDensLam α small x)
    (g := levyDensLam α small) ((measurable_levyDensLam α large).sub
    (measurable_levyDensLam α small))]
  apply congrArg (fun ρ : E → ℝ≥0∞ => μ.withDensity ρ)
  funext x
  exact tsub_add_cancel_of_le (levyDensLam_mono hα hsmall hlarge hsl x)

/-- The nested gap and the stable residual above the large cutoff sum to the
stable residual above the small cutoff. -/
theorem piLamGap_add_piGap (μ : Measure E) [μ.IsAddHaarMeasure]
    {α small large : ℝ} (hα : 0 < α) (hsmall : 0 < small)
    (hlarge : 0 < large) (hsl : small ≤ large) :
    piLamGap α large small μ + piGap α large μ = piGap α small μ := by
  unfold piLamGap piGap
  rw [← withDensity_add_left
    (f := fun x => levyDensLam (E := E) α large x - levyDensLam α small x)
    (g := fun x => levyDensInf (E := E) α x - levyDensLam α large x)
    ((measurable_levyDensLam α large).sub (measurable_levyDensLam α small))]
  apply congrArg (fun ρ : E → ℝ≥0∞ => μ.withDensity ρ)
  funext x
  change (levyDensLam (E := E) α large x - levyDensLam α small x) +
    (levyDensInf (E := E) α x - levyDensLam α large x) = _
  rw [add_comm]
  exact tsub_add_tsub_cancel (levyDensLam_le_levyDensInf hα hlarge x)
    (levyDensLam_mono hα hsmall hlarge hsl x)

/-- Every nested cutoff gap is a finite measure. -/
theorem piLamGap_isFiniteMeasure (μ : Measure E) [μ.IsAddHaarMeasure]
    {α small large : ℝ} (hα : 0 < α) (hsmall : 0 < small)
    (hlarge : 0 < large) (hsl : small ≤ large) :
    IsFiniteMeasure (piLamGap α large small μ) := by
  let _ : IsFiniteMeasure (piGap α small μ) := piGap_isFiniteMeasure μ hα hsmall
  apply isFiniteMeasure_of_le (piGap α small μ)
  rw [← piLamGap_add_piGap μ hα hsmall hlarge hsl]
  exact Measure.le_add_right le_rfl

/-- The nested gap is reflection symmetric. -/
theorem piLamGap_symm (μ : Measure E) [μ.IsAddHaarMeasure] (α large small : ℝ) :
    Measure.map (fun x : E => -x) (piLamGap α large small μ) = piLamGap α large small μ := by
  apply map_neg_withDensity_of_even
  · intro x
    simp only [levyDensLam, norm_neg]
  · exact (measurable_levyDensLam α large).sub (measurable_levyDensLam α small)

/-- Lévy integrability of the nested gap, inherited from its finite total mass. -/
theorem piLamGap_levy_measure (μ : Measure E) [μ.IsAddHaarMeasure]
    {α small large : ℝ} (hα : 0 < α) (hsmall : 0 < small)
    (hlarge : 0 < large) (hsl : small ≤ large) :
    ∫⁻ x, ENNReal.ofReal (min (‖x‖ ^ 2) 1) ∂(piLamGap α large small μ) ≠ ⊤ := by
  let _ : IsFiniteMeasure (piLamGap α large small μ) :=
    piLamGap_isFiniteMeasure μ hα hsmall hlarge hsl
  refine ne_top_of_le_ne_top (measure_lt_top (piLamGap α large small μ) Set.univ).ne ?_
  calc
    (∫⁻ x, ENNReal.ofReal (min (‖x‖ ^ 2) 1) ∂(piLamGap α large small μ)) ≤
        ∫⁻ _x, (1 : ℝ≥0∞) ∂(piLamGap α large small μ) := by
      apply lintegral_mono
      intro x
      simpa only [ENNReal.ofReal_one] using
        (ENNReal.ofReal_le_ofReal (min_le_right (‖x‖ ^ 2) (1 : ℝ)))
    _ = piLamGap α large small μ Set.univ := lintegral_one

/-- The large-cutoff law is the convolution of the nested compound-Poisson
extra jumps with the small-cutoff law. -/
theorem piLam_eq_compoundPoisson_addConv_piLam_of_le (μ : Measure E)
    [μ.IsAddHaarMeasure] {α small large : ℝ} (hα : 0 < α) (hα2 : α < 2)
    (hsmall : 0 < small) (hlarge : 0 < large) (hsl : small ≤ large) (t : ℝ≥0) :
    (piLamTransition μ hα hα2 large t : Measure E) =
      addConv (compoundPoisson t (piLamGap α large small μ))
        (piLamTransition μ hα hα2 small t : Measure E) := by
  let _ : IsFiniteMeasure (piLamGap α large small μ) :=
    piLamGap_isFiniteMeasure μ hα hsmall hlarge hsl
  let hL := piLam_levy_measure_pointwise μ hα hα2 hlarge
  let hS := piLam_levy_measure_pointwise μ hα hα2 hsmall
  let hG := piLamGap_levy_measure μ hα hsmall hlarge hsl
  have hcanonical : (levyTransition (PiLam α large μ) hL (PiLam_symm μ α large) t :
      ProbabilityMeasure E) = piLamTransition μ hα hα2 large t := by
    apply eq_piLamTransition_of_charFun μ hα hα2 hlarge t
    intro u
    exact charFun_levyTransition _ _ _ _ _
  have hsmallcan : (levyTransition (PiLam α small μ) hS (PiLam_symm μ α small) t :
      ProbabilityMeasure E) = piLamTransition μ hα hα2 small t := by
    apply eq_piLamTransition_of_charFun μ hα hα2 hsmall t
    intro u
    exact charFun_levyTransition _ _ _ _ _
  rw [← hcanonical, ← hsmallcan]
  exact levyTransition_eq_addConv_compoundPoisson_of_split
    (PiLam α large μ) (piLamGap α large small μ) (PiLam α small μ)
    hL hG hS (PiLam_symm μ α large) (piLamGap_symm μ α large small)
    (PiLam_symm μ α small) (piLamGap_add_piLam μ hα hsmall hlarge hsl) t

/-- The no-extra-jump component of the large-cutoff law contains the corresponding
small-cutoff law. -/
theorem noJump_piLam_le_piLam_of_le (μ : Measure E) [μ.IsAddHaarMeasure]
    {α small large : ℝ} (hα : 0 < α) (hα2 : α < 2)
    (hsmall : 0 < small) (hlarge : 0 < large) (hsl : small ≤ large) (t : ℝ≥0) :
    ENNReal.ofReal (Real.exp (-(t : ℝ) * (piLamGap α large small μ).real Set.univ)) •
        (piLamTransition μ hα hα2 small t : Measure E) ≤
      (piLamTransition μ hα hα2 large t : Measure E) := by
  let _ : IsFiniteMeasure (piLamGap α large small μ) :=
    piLamGap_isFiniteMeasure μ hα hsmall hlarge hsl
  have hsplit := piLam_eq_compoundPoisson_addConv_piLam_of_le
    μ hα hα2 hsmall hlarge hsl t
  have hcp := compoundPoisson_eq_zeroAtom_add_restrict_compl_zero μ t
    (piLamGap α large small μ) (withDensity_absolutelyContinuous μ _)
  rw [hsplit, addConv_eq_conv', hcp, Measure.add_conv, Measure.conv_smul_left,
    Measure.dirac_zero_conv]
  exact Measure.le_add_right le_rfl

/-- Mass bookkeeping for the nested gap, written in the form used to combine
the two exponential killing factors. -/
theorem rateLam_add_piLamGap_real_univ (μ : Measure E) [μ.IsAddHaarMeasure]
    {α small large : ℝ} (hα : 0 < α) (hsmall : 0 < small)
    (hlarge : 0 < large) (hsl : small ≤ large) :
    large ^ (-α) * (μ (Metric.ball (0 : E) 1)).toReal +
      (piLamGap α large small μ).real Set.univ =
        small ^ (-α) * (μ (Metric.ball (0 : E) 1)).toReal := by
  let _ : IsFiniteMeasure (piLamGap α large small μ) :=
    piLamGap_isFiniteMeasure μ hα hsmall hlarge hsl
  let _ : IsFiniteMeasure (piGap α large μ) := piGap_isFiniteMeasure μ hα hlarge
  let _ : IsFiniteMeasure (piGap α small μ) := piGap_isFiniteMeasure μ hα hsmall
  have h := congrArg (fun ν : Measure E => (ν Set.univ).toReal)
    (piLamGap_add_piGap μ hα hsmall hlarge hsl)
  rw [Measure.add_apply, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h
  rw [Measure.real_def]
  rw [piGap_univ μ hα hlarge, piGap_univ μ hα hsmall, ENNReal.toReal_mul, ENNReal.toReal_mul] at h
  have hlr : (ENNReal.ofReal (large ^ (-α))).toReal = large ^ (-α) :=
    ENNReal.toReal_ofReal (Real.rpow_nonneg hlarge.le _)
  have hsr : (ENNReal.ofReal (small ^ (-α))).toReal = small ^ (-α) :=
    ENNReal.toReal_ofReal (Real.rpow_nonneg hsmall.le _)
  rw [hlr, hsr] at h
  linarith

end PercLib.CriticalLRP.LevyAnalysis

namespace PercLib.CriticalLRP.LevyAnalysis

open MeasureTheory Metric Set Filter ProbabilityTheory
open Module Complex
open scoped ENNReal NNReal Topology Pointwise BigOperators
open scoped FourierTransform RealInnerProductSpace
open PercLib.CriticalLRP.LevyAnalysis.I535

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- Spatial measurability of the positive-time canonical real density. -/
theorem measurable_piLamFourierDensity (μ : Measure E) [μ.IsAddHaarMeasure]
    {α lam : ℝ} (hα : 0 < α) (hα2 : α < 2) (hlam : 0 < lam)
    {t : ℝ≥0} (ht : 0 < t) :
    Measurable (piLamFourierDensity μ hα hα2 lam t) := by
  apply Complex.continuous_re.measurable.comp
  exact (continuous_fourierCandidateDensity _
    (integrable_volume_of_integrable_addHaar μ
      (integrable_charFun_piLamTransition μ hα hα2 hlam ht))).measurable

/-- The nested no-jump inequality in canonical-density form. -/
theorem noJump_piLamFourierDensity_le_piLamFourierDensity (μ : Measure E)
    [μ.IsAddHaarMeasure] {α small large : ℝ} (hα : 0 < α) (hα2 : α < 2)
    (hsmall : 0 < small) (hlarge : 0 < large) (hsl : small ≤ large)
    {t : ℝ≥0} (ht : 0 < t) :
    ∀ᵐ (x : E) ∂(volume : Measure E),
      ENNReal.ofReal (Real.exp (-(t : ℝ) * (piLamGap α large small μ).real Set.univ) *
        piLamFourierDensity μ hα hα2 small t x) ≤
      ENNReal.ofReal (piLamFourierDensity μ hα hα2 large t x) := by
  let q : ℝ := Real.exp (-(t : ℝ) * (piLamGap α large small μ).real Set.univ)
  have hl : volume.withDensity (fun x => ENNReal.ofReal (q *
      piLamFourierDensity μ hα hα2 small t x)) =
      ENNReal.ofReal q • (piLamTransition μ hα hα2 small t : Measure E) := by
    have hmeas : Measurable (fun x => ENNReal.ofReal
        (piLamFourierDensity μ hα hα2 small t x)) :=
      (measurable_piLamFourierDensity μ hα hα2 hsmall ht).ennreal_ofReal
    have hf : (fun x => ENNReal.ofReal (q *
        piLamFourierDensity μ hα hα2 small t x)) =
        ENNReal.ofReal q • fun x => ENNReal.ofReal
          (piLamFourierDensity μ hα hα2 small t x) := by
      funext x
      rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
      rfl
    rw [hf, withDensity_smul _ hmeas]
    exact congrArg (fun m : Measure E => ENNReal.ofReal q • m)
      (withDensity_piLamFourierDensity μ hα hα2 hsmall ht)
  have hm := noJump_piLam_le_piLam_of_le μ hα hα2 hsmall hlarge hsl t
  rw [← hl, ← withDensity_piLamFourierDensity μ hα hα2 hlarge ht] at hm
  apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite
    (measurable_const.mul
      (measurable_piLamFourierDensity μ hα hα2 hsmall ht)).ennreal_ofReal
  intro s hs hfin
  exact (withDensity_apply _ hs).symm.trans_le
    ((Measure.le_iff'.mp hm s).trans_eq (withDensity_apply _ hs))

/-- One-sided monotonicity of actual killed canonical densities. -/
theorem killedPiLamFourierDensity_mono_of_le (μ : Measure E) [μ.IsAddHaarMeasure]
    {α small large : ℝ} (hα : 0 < α) (hα2 : α < 2)
    (hball : μ (Metric.closedBall (0 : E) 1) = 1)
    (hsmall : 0 < small) (hlarge : 0 < large) (hsl : small ≤ large)
    {t : ℝ} (ht : 0 < t) :
    ∀ᵐ (x : E) ∂(volume : Measure E),
      killedPiLamFourierDensity μ hα hα2 small t x ≤
        killedPiLamFourierDensity μ hα hα2 large t x := by
  have htNN : 0 < t.toNNReal := Real.toNNReal_pos.mpr ht
  have hopen : μ (Metric.ball (0 : E) 1) = 1 := by
    rw [← Measure.addHaar_closedBall_eq_addHaar_ball]
    exact hball
  have hrate := rateLam_add_piLamGap_real_univ μ hα hsmall hlarge hsl
  rw [hopen] at hrate
  simp only [ENNReal.toReal_one, mul_one] at hrate
  have h := noJump_piLamFourierDensity_le_piLamFourierDensity
    μ hα hα2 hsmall hlarge hsl htNN
  filter_upwards [h] with x hx
  have hp : Real.exp (-(t.toNNReal : ℝ) * (piLamGap α large small μ).real Set.univ) *
      piLamFourierDensity μ hα hα2 small t.toNNReal x ≤
        piLamFourierDensity μ hα hα2 large t.toNNReal x :=
    (ENNReal.ofReal_le_ofReal_iff
      (piLamFourierDensity_nonneg μ hα hα2 hlarge htNN x)).mp hx
  rw [Real.coe_toNNReal t ht.le] at hp
  have hclock : -t * small ^ (-α) =
      -(t * large ^ (-α)) + -(t * (piLamGap α large small μ).real Set.univ) := by
    calc
      -t * small ^ (-α) = -t * (large ^ (-α) +
        (piLamGap α large small μ).real Set.univ) := by rw [← hrate]
      _ = _ := by ring
  have hrewit : killedPiLamFourierDensity μ hα hα2 small t x =
      Real.exp (-(t * large ^ (-α))) *
        (Real.exp (-t * (piLamGap α large small μ).real Set.univ) *
          piLamFourierDensity μ hα hα2 small t.toNNReal x) := by
    simp only [killedPiLamFourierDensity, ht, ↓reduceIte]
    have he : Real.exp (-(small ^ (-α)) * t) =
        Real.exp (-(t * large ^ (-α))) *
          Real.exp (-t * (piLamGap α large small μ).real Set.univ) := by
      rw [← Real.exp_add]
      congr 1
      calc
        -(small ^ (-α)) * t = -t * small ^ (-α) := by ring
        _ = -(t * large ^ (-α)) + -(t * (piLamGap α large small μ).real Set.univ) := hclock
        _ = _ := by ring
    rw [he]
    ring
  rw [hrewit]
  calc
    Real.exp (-(t * large ^ (-α))) *
        (Real.exp (-t * (piLamGap α large small μ).real Set.univ) *
          piLamFourierDensity μ hα hα2 small t.toNNReal x) ≤
      Real.exp (-(t * large ^ (-α))) *
        piLamFourierDensity μ hα hα2 large t.toNNReal x := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      convert hp using 1
    _ = killedPiLamFourierDensity μ hα hα2 large t x := by
      simp only [killedPiLamFourierDensity, ht, ↓reduceIte]
      rw [show -large ^ (-α) * t = -(large ^ (-α) * t) from by ring]
      rw [mul_comm t (large ^ (-α))]

end PercLib.CriticalLRP.LevyAnalysis

namespace PercLib.CriticalLRP.LevyAnalysis

open MeasureTheory Metric Set Filter ProbabilityTheory
open Module Complex
open scoped ENNReal NNReal Topology Pointwise BigOperators
open scoped FourierTransform RealInnerProductSpace MeasureTheory Convolution
open PercLib.CriticalLRP.LevyAnalysis.I535

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- The outer stable/ball/stable measure at total time `t` is independent of
how `t` is split: convolution associativity collapses it to `1_B * p_t`. -/
theorem piOneOuterBallMeasure_eq_closedBall_transition (μ : Measure E)
    [μ.IsAddHaarMeasure] {α : ℝ} (hα : 0 < α) (hα2 : α < 2)
    {s t tot : ℝ≥0} (htot : s + t = tot) :
    piOneOuterBallMeasure μ hα hα2 s t =
      addConv (μ.restrict (Metric.closedBall (0 : E) 1))
        (piOneTransition μ hα hα2 tot : Measure E) := by
  let _ : IsFiniteMeasure (μ.restrict (Metric.closedBall (0 : E) 1)) := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact measure_closedBall_lt_top⟩
  let _ : IsFiniteMeasure (piOneOuterBallMeasure μ hα hα2 s t) := by
    dsimp [piOneOuterBallMeasure]
    infer_instance
  apply Measure.ext_of_charFun
  funext u
  rw [piOneOuterBallMeasure, charFun_piOne_outerBall μ hα hα2, htot,
    charFun_addConv]

/-- Pointwise representative form of the preceding measure identity. -/
theorem piOneFourierDensity_convolution_ball_eq_ball_total (μ : Measure E)
    [μ.IsAddHaarMeasure] {α : ℝ} (hα : 0 < α) (hα2 : α < 2)
    (hball : μ (Metric.closedBall (0 : E) 1) = 1)
    {s t tot : ℝ≥0} (hs : 0 < s) (ht : 0 < t) (htot : s + t = tot) (x : E) :
    (piOneFourierDensity μ hα hα2 s ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
      piOneBallFourierDensity μ hα hα2 t) x =
        piOneBallFourierDensity μ hα hα2 tot x := by
  have h := congrFun (piOneFourierDensity_convolution_ball μ hα hα2 hball hs ht) x
  rw [show (addConv (piOneTransition μ hα hα2 s : Measure E)
    (addConv (μ.restrict (Metric.closedBall (0 : E) 1))
      (piOneTransition μ hα hα2 t : Measure E))) =
      piOneOuterBallMeasure μ hα hα2 s t from rfl] at h
  rw [piOneOuterBallMeasure_eq_closedBall_transition μ hα hα2 htot] at h
  exact h

/-- Positive-time integrability of the smoothed unit-cutoff density. -/
theorem integrable_piOneBallFourierDensity (μ : Measure E) [μ.IsAddHaarMeasure]
    {α : ℝ} (hα : 0 < α) (hα2 : α < 2)
    (hball : μ (Metric.closedBall (0 : E) 1) = 1) {t : ℝ≥0} (ht : 0 < t) :
    Integrable (piOneBallFourierDensity μ hα hα2 t) volume := by
  let _ : IsFiniteMeasure (μ.restrict (Metric.closedBall (0 : E) 1)) := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact measure_closedBall_lt_top⟩
  exact integrable_fourierCandidateDensity_re _
    (integrable_charFun_piOneBall μ hα hα2 hball ht)

/-- Spatial mass one for the smoothed unit-cutoff positive-time density. -/
theorem integral_piOneBallFourierDensity (μ : Measure E) [μ.IsAddHaarMeasure]
    {α : ℝ} (hα : 0 < α) (hα2 : α < 2)
    (hball : μ (Metric.closedBall (0 : E) 1) = 1) {t : ℝ≥0} (ht : 0 < t) :
    (∫ x, piOneBallFourierDensity μ hα hα2 t x) = 1 := by
  let B : Measure E := μ.restrict (Metric.closedBall (0 : E) 1)
  let _ : IsProbabilityMeasure B := ⟨by
    dsimp [B]
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, hball]⟩
  apply ENNReal.ofReal_eq_one.mp
  rw [ofReal_integral_eq_lintegral_ofReal
    (integrable_piOneBallFourierDensity μ hα hα2 hball ht)
    (ae_of_all _ fun x => fourierCandidateDensity_re_nonneg _
      (integrable_charFun_piOneBall μ hα hα2 hball ht) x)]
  have h := congrArg (fun m : Measure E => m Set.univ)
    (withDensity_fourierCandidateDensity_re
      (addConv B (piOneTransition μ hα hα2 t : Measure E))
      (integrable_charFun_piOneBall μ hα hα2 hball ht))
  have hmass : (addConv B (piOneTransition μ hα hα2 t : Measure E)) Set.univ = 1 := by
    rw [addConv_univ]
    simp [B]
  simpa only [B, piOneBallFourierDensity, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, measure_univ, hmass] using h

/-- The open split-time integral in the stable derivative is just total time
multiplied by the smoothed transition density. -/
theorem integral_convolution_ball_time_eq (μ : Measure E) [μ.IsAddHaarMeasure]
    {α : ℝ} (hα : 0 < α) (hα2 : α < 2)
    (hball : μ (Metric.closedBall (0 : E) 1) = 1) {t : ℝ} (ht : 0 < t) (x : E) :
    (∫ s in Set.Ioo (0 : ℝ) t,
      (piOneFourierDensity μ hα hα2 s.toNNReal ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
        piOneBallFourierDensity μ hα hα2 (t.toNNReal - s.toNNReal)) x) =
      t * piOneBallFourierDensity μ hα hα2 t.toNNReal x := by
  have hpt (s : ℝ) (hs : s ∈ Set.Ioo (0 : ℝ) t) :
      (piOneFourierDensity μ hα hα2 s.toNNReal ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
        piOneBallFourierDensity μ hα hα2 (t.toNNReal - s.toNNReal)) x =
          piOneBallFourierDensity μ hα hα2 t.toNNReal x := by
    have hs0 : 0 < s.toNNReal := Real.toNNReal_pos.mpr hs.1
    have hslt : s.toNNReal < t.toNNReal := by
      have hscoe : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s hs.1.le
      have htcoe : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht.le
      exact_mod_cast (show (s.toNNReal : ℝ) < (t.toNNReal : ℝ) from by
        rw [hscoe, htcoe]
        exact hs.2)
    have hsr : 0 < t.toNNReal - s.toNNReal := tsub_pos_of_lt hslt
    apply piOneFourierDensity_convolution_ball_eq_ball_total
      μ hα hα2 hball hs0 hsr (add_tsub_cancel_of_le hslt.le) x
  rw [setIntegral_congr_fun measurableSet_Ioo hpt, setIntegral_const,
    Real.volume_real_Ioo_of_le ht.le]
  simp only [smul_eq_mul, sub_zero]

/-- The canonical derivative at positive time reduces to a scalar multiple of
the smoothed positive-time transition density. -/
theorem killedPiLamFourierDerivative_eq_gamma (μ : Measure E)
    [μ.IsAddHaarMeasure] {α : ℝ} (hα : 0 < α) (hα2 : α < 2)
    (hball : μ (Metric.closedBall (0 : E) 1) = 1) {t : ℝ} (ht : 0 < t) (x : E) :
    killedPiLamFourierDerivative μ hα hα2 t x =
      α * (t * Real.exp (-t)) * piOneBallFourierDensity μ hα hα2 t.toNNReal x := by
  rw [killedPiLamFourierDerivative_eq_source μ hα hα2 hball ht,
    integral_convolution_ball_time_eq μ hα hα2 hball ht]
  ring

/-- Nonnegativity of the canonical time-space derivative everywhere. -/
theorem killedPiLamFourierDerivative_nonneg (μ : Measure E) [μ.IsAddHaarMeasure]
    {α : ℝ} (hα : 0 < α) (hα2 : α < 2)
    (hball : μ (Metric.closedBall (0 : E) 1) = 1) (t : ℝ) (x : E) :
    0 ≤ killedPiLamFourierDerivative μ hα hα2 t x := by
  by_cases ht : 0 < t
  · rw [killedPiLamFourierDerivative_eq_gamma μ hα hα2 hball ht]
    let _ : IsFiniteMeasure (μ.restrict (Metric.closedBall (0 : E) 1)) := ⟨by
      rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
      exact measure_closedBall_lt_top⟩
    exact mul_nonneg (mul_nonneg hα.le (mul_nonneg ht.le (Real.exp_pos _).le))
      (fourierCandidateDensity_re_nonneg _
        (integrable_charFun_piOneBall μ hα hα2 hball (Real.toNNReal_pos.mpr ht)) x)
  · rw [killedPiLamFourierDerivative_of_nonpos μ hα hα2 (not_lt.mp ht)]

end PercLib.CriticalLRP.LevyAnalysis

namespace PercLib.CriticalLRP.LevyAnalysis

open MeasureTheory Metric Set Filter ProbabilityTheory
open Module Complex
open scoped ENNReal NNReal Topology Pointwise BigOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- Positive-time spatial integrability of the canonical derivative fibre. -/
theorem integrable_killedPiLamFourierDerivative_left_time (μ : Measure E)
    [μ.IsAddHaarMeasure] {α : ℝ} (hα : 0 < α) (hα2 : α < 2)
    (hball : μ (Metric.closedBall (0 : E) 1) = 1) {t : ℝ} (ht : 0 < t) :
    Integrable (killedPiLamFourierDerivative μ hα hα2 t) volume := by
  have h := (integrable_piOneBallFourierDensity μ hα hα2 hball
    (Real.toNNReal_pos.mpr ht)).const_mul (α * (t * Real.exp (-t)))
  apply h.congr
  filter_upwards with x
  exact (killedPiLamFourierDerivative_eq_gamma μ hα hα2 hball ht x).symm

/-- Spatial mass of the canonical derivative at a positive time. -/
theorem integral_killedPiLamFourierDerivative_left_time (μ : Measure E)
    [μ.IsAddHaarMeasure] {α : ℝ} (hα : 0 < α) (hα2 : α < 2)
    (hball : μ (Metric.closedBall (0 : E) 1) = 1) {t : ℝ} (ht : 0 < t) :
    (∫ x, killedPiLamFourierDerivative μ hα hα2 t x) = α * (t * Real.exp (-t)) := by
  have heq : (fun x => killedPiLamFourierDerivative μ hα hα2 t x) =
      fun x => α * (t * Real.exp (-t)) *
        piOneBallFourierDensity μ hα hα2 t.toNNReal x := by
    funext x
    exact killedPiLamFourierDerivative_eq_gamma μ hα hα2 hball ht x
  rw [heq, integral_const_mul,
    integral_piOneBallFourierDensity μ hα hα2 hball (Real.toNNReal_pos.mpr ht), mul_one]

/-- The canonical derivative is integrable on positive time times space. -/
theorem integrable_killedPiLamFourierDerivative_timeSpace (μ : Measure E)
    [μ.IsAddHaarMeasure] {α : ℝ} (hα : 0 < α) (hα2 : α < 2)
    (hball : μ (Metric.closedBall (0 : E) 1) = 1) :
    Integrable (Function.uncurry (killedPiLamFourierDerivative μ hα hα2))
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure E)) := by
  have hm : AEStronglyMeasurable
      (Function.uncurry (killedPiLamFourierDerivative μ hα hα2))
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure E)) :=
    (stronglyMeasurable_killedPiLamFourierDerivative_uncurry μ hα hα2).aestronglyMeasurable
  rw [integrable_prod_iff hm]
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact integrable_killedPiLamFourierDerivative_left_time μ hα hα2 hball ht
  · have heq : (fun t => ∫ x, ‖killedPiLamFourierDerivative μ hα hα2 t x‖) =ᵐ[
        volume.restrict (Set.Ioi (0 : ℝ))] fun t => α * (t * Real.exp (-t)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      calc
        (∫ x, ‖killedPiLamFourierDerivative μ hα hα2 t x‖) =
            ∫ x, killedPiLamFourierDerivative μ hα hα2 t x := by
          apply integral_congr_ae
          filter_upwards with x
          exact Real.norm_of_nonneg
            (killedPiLamFourierDerivative_nonneg μ hα hα2 hball t x)
        _ = _ := integral_killedPiLamFourierDerivative_left_time μ hα hα2 hball ht
    apply (integrable_congr heq).mpr
    exact integrableOn_mul_exp_neg.const_mul α

/-- Exact time-space mass of the canonical derivative. -/
theorem integral_killedPiLamFourierDerivative_timeSpace (μ : Measure E)
    [μ.IsAddHaarMeasure] {α : ℝ} (hα : 0 < α) (hα2 : α < 2)
    (hball : μ (Metric.closedBall (0 : E) 1) = 1) :
    (∫ z, killedPiLamFourierDerivative μ hα hα2 z.1 z.2
      ∂(volume.restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure E)) = α := by
  have hi := integrable_killedPiLamFourierDerivative_timeSpace μ hα hα2 hball
  change (∫ z, Function.uncurry (killedPiLamFourierDerivative μ hα hα2) z
    ∂(volume.restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure E)) = _
  rw [integral_prod _ hi]
  have hinner : (fun t => ∫ x, killedPiLamFourierDerivative μ hα hα2 t x) =ᵐ[
      volume.restrict (Set.Ioi (0 : ℝ))] fun t => α * (t * Real.exp (-t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact integral_killedPiLamFourierDerivative_left_time μ hα hα2 hball ht
  change (∫ t in Set.Ioi (0 : ℝ),
    ∫ x, killedPiLamFourierDerivative μ hα hα2 t x) = _
  rw [integral_congr_ae hinner, integral_const_mul, integral_mul_exp_neg, mul_one]

end PercLib.CriticalLRP.LevyAnalysis

namespace PercLib.CriticalLRP.LevyAnalysis

open MeasureTheory Metric Set Filter ProbabilityTheory
open Module Complex
open scoped ENNReal NNReal Topology Pointwise BigOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- The literal cutoff slope of the canonical killed time-space density. -/
noncomputable def killedPiLamFourierSlope (μ : Measure E) [μ.IsAddHaarMeasure]
    {α : ℝ} (hα : 0 < α) (hα2 : α < 2) (lam : ℝ) (t : ℝ) (x : E) : ℝ :=
  slope (fun m : ℝ => killedPiLamFourierDensity μ hα hα2 m t x) 1 lam

/-- Joint strong measurability of every positive-cutoff slope. -/
theorem stronglyMeasurable_killedPiLamFourierSlope_uncurry (μ : Measure E)
    [μ.IsAddHaarMeasure] {α lam : ℝ} (hα : 0 < α) (hα2 : α < 2) (hlam : 0 < lam) :
    StronglyMeasurable (Function.uncurry (killedPiLamFourierSlope μ hα hα2 lam)) := by
  have hl := (measurable_killedPiLamFourierDensity_uncurry μ hα hα2 hlam).stronglyMeasurable
  have hone := (measurable_killedPiLamFourierDensity_uncurry μ hα hα2 one_pos).stronglyMeasurable
  change StronglyMeasurable (fun z : ℝ × E => (lam - 1)⁻¹ •
    (killedPiLamFourierDensity μ hα hα2 lam z.1 z.2 -
      killedPiLamFourierDensity μ hα hα2 1 z.1 z.2))
  exact (hl.sub hone).const_smul (lam - 1)⁻¹

/-- Every positive-cutoff slope is integrable on positive time times space. -/
theorem integrable_killedPiLamFourierSlope_timeSpace (μ : Measure E)
    [μ.IsAddHaarMeasure] {α lam : ℝ} (hα : 0 < α) (hα2 : α < 2) (hlam : 0 < lam) :
    Integrable (Function.uncurry (killedPiLamFourierSlope μ hα hα2 lam))
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure E)) := by
  have hl := integrable_killedPiLamFourierDensity_timeSpace μ hα hα2 hlam
  have hone := integrable_killedPiLamFourierDensity_timeSpace μ hα hα2 one_pos
  change Integrable (fun z : ℝ × E => (lam - 1)⁻¹ *
    (killedPiLamFourierDensity μ hα hα2 lam z.1 z.2 -
      killedPiLamFourierDensity μ hα hα2 1 z.1 z.2)) _
  exact (hl.sub hone).const_mul (lam - 1)⁻¹

/-- Exact total mass of every positive-cutoff slope. -/
theorem integral_killedPiLamFourierSlope_timeSpace (μ : Measure E)
    [μ.IsAddHaarMeasure] {α lam : ℝ} (hα : 0 < α) (hα2 : α < 2) (hlam : 0 < lam) :
    (∫ z, killedPiLamFourierSlope μ hα hα2 lam z.1 z.2
      ∂(volume.restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure E)) =
      (lam ^ α - 1) / (lam - 1) := by
  change (∫ z, (lam - 1)⁻¹ •
    (killedPiLamFourierDensity μ hα hα2 lam z.1 z.2 -
      killedPiLamFourierDensity μ hα hα2 1 z.1 z.2)
    ∂(volume.restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure E)) = _
  rw [integral_smul]
  change (lam - 1)⁻¹ * (∫ z, killedPiLamFourierDensity μ hα hα2 lam z.1 z.2 -
    killedPiLamFourierDensity μ hα hα2 1 z.1 z.2
    ∂(volume.restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure E)) = _
  have hli : Integrable (fun z : ℝ × E =>
      killedPiLamFourierDensity μ hα hα2 lam z.1 z.2)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure E)) :=
    integrable_killedPiLamFourierDensity_timeSpace μ hα hα2 hlam
  have hoi : Integrable (fun z : ℝ × E =>
      killedPiLamFourierDensity μ hα hα2 1 z.1 z.2)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure E)) :=
    integrable_killedPiLamFourierDensity_timeSpace μ hα hα2 one_pos
  rw [integral_sub hli hoi,
    integral_killedPiLamFourierDensity_timeSpace μ hα hα2 hlam,
    integral_killedPiLamFourierDensity_timeSpace μ hα hα2 one_pos]
  simp only [Real.one_rpow, div_eq_inv_mul]

/-- Positivity of actual cutoff slopes almost everywhere in time and space. -/
theorem killedPiLamFourierSlope_nonneg_timeSpace (μ : Measure E)
    [μ.IsAddHaarMeasure] {α lam : ℝ} (hα : 0 < α) (hα2 : α < 2)
    (hball : μ (Metric.closedBall (0 : E) 1) = 1)
    (hlam : 0 < lam) (hne : lam ≠ 1) :
    ∀ᵐ z ∂(volume.restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure E),
      0 ≤ killedPiLamFourierSlope μ hα hα2 lam z.1 z.2 := by
  have hm : MeasurableSet {z : ℝ × E |
      0 ≤ killedPiLamFourierSlope μ hα hα2 lam z.1 z.2} :=
    measurableSet_le measurable_const
      (stronglyMeasurable_killedPiLamFourierSlope_uncurry μ hα hα2 hlam).measurable
  apply (Measure.ae_prod_iff_ae_ae hm).mpr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hineq : (∀ᵐ (x : E) ∂volume, 0 ≤
      killedPiLamFourierSlope μ hα hα2 lam t x) := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmle := killedPiLamFourierDensity_mono_of_le μ hα hα2 hball hlam one_pos hlt.le ht
      filter_upwards [hmle] with x hx
      unfold killedPiLamFourierSlope
      rw [slope_def_field]
      exact div_nonneg_of_nonpos (by linarith) (by linarith)
    · have hmle := killedPiLamFourierDensity_mono_of_le μ hα hα2 hball one_pos hlam hgt.le ht
      filter_upwards [hmle] with x hx
      unfold killedPiLamFourierSlope
      rw [slope_def_field]
      exact div_nonneg (by linarith) (by linarith)
  exact hineq

/-- Sequential pointwise slope convergence to the canonical derivative. -/
theorem ae_tendsto_killedPiLamFourierSlope_seq (μ : Measure E) [μ.IsAddHaarMeasure]
    {α : ℝ} (hα : 0 < α) (hα2 : α < 2)
    (hball : μ (Metric.closedBall (0 : E) 1) = 1) (lam : ℕ → ℝ)
    (hlim : Tendsto lam atTop (𝓝[≠] 1)) (hpos : ∀ n, 0 < lam n) :
    ∀ᵐ z ∂(volume.restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure E),
      Tendsto (fun n => killedPiLamFourierSlope μ hα hα2 (lam n) z.1 z.2)
        atTop (𝓝 (killedPiLamFourierDerivative μ hα hα2 z.1 z.2)) := by
  have hp : ∀ n : ℕ, StronglyMeasurable (fun z : ℝ × E =>
      killedPiLamFourierSlope μ hα hα2 (lam n) z.1 z.2) := by
    intro n
    exact stronglyMeasurable_killedPiLamFourierSlope_uncurry μ hα hα2 (hpos n)
  have hm0 := StronglyMeasurable.measurableSet_exists_tendsto (l := atTop) hp
  let L : (ℝ × E) → ℝ := fun z => Filter.limUnder atTop
    (fun n => killedPiLamFourierSlope μ hα hα2 (lam n) z.1 z.2)
  have hLm : StronglyMeasurable L := StronglyMeasurable.limUnder hp
  have hA : ∀ᵐ z ∂(volume.restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure E),
      ∃ c, Tendsto (fun n => killedPiLamFourierSlope μ hα hα2 (lam n) z.1 z.2)
        atTop (𝓝 c) := by
    apply (Measure.ae_prod_iff_ae_ae hm0).mpr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    filter_upwards with x
    have hd := (hasDerivAt_killedPiLamFourierDensity_left_time
      μ hα hα2 hball ht x).tendsto_slope.comp hlim
    rw [← killedPiLamFourierDerivative_eq_source μ hα hα2 hball ht] at hd
    exact ⟨killedPiLamFourierDerivative μ hα hα2 t x,
      by simpa only [Function.comp_def, killedPiLamFourierSlope] using hd⟩
  have hmB : MeasurableSet {z : ℝ × E |
      L z = killedPiLamFourierDerivative μ hα hα2 z.1 z.2} :=
    measurableSet_eq_fun hLm.measurable
      (stronglyMeasurable_killedPiLamFourierDerivative_uncurry μ hα hα2).measurable
  have hB : ∀ᵐ z ∂(volume.restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure E),
      L z = killedPiLamFourierDerivative μ hα hα2 z.1 z.2 := by
    apply (Measure.ae_prod_iff_ae_ae hmB).mpr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    filter_upwards with x
    have hd0 := (hasDerivAt_killedPiLamFourierDensity_left_time
      μ hα hα2 hball ht x).tendsto_slope.comp hlim
    have hd : Tendsto (fun n => killedPiLamFourierSlope μ hα hα2 (lam n) t x)
        atTop (𝓝 (killedPiLamFourierDerivative μ hα hα2 t x)) := by
      rw [killedPiLamFourierDerivative_eq_source μ hα hα2 hball ht]
      simpa only [Function.comp_def, killedPiLamFourierSlope] using hd0
    exact hd.limUnder_eq
  filter_upwards [hA, hB] with z hzA hzB
  obtain ⟨c, hc⟩ := hzA
  have hcd : c = killedPiLamFourierDerivative μ hα hα2 z.1 z.2 := by
    calc
      c = L z := hc.limUnder_eq.symm
      _ = _ := hzB
  rwa [← hcd]

end PercLib.CriticalLRP.LevyAnalysis

namespace PercLib.CriticalLRP.LevyAnalysis

open MeasureTheory Metric Set Filter ProbabilityTheory
open Module Complex
open scoped ENNReal NNReal Topology Pointwise BigOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- Scheffé convergence of positive-cutoff slope sequences in time-space `L¹`. -/
theorem tendsto_integral_norm_killedPiLamFourierSlope_sub_seq (μ : Measure E)
    [μ.IsAddHaarMeasure] {α : ℝ} (hα : 0 < α) (hα2 : α < 2)
    (hball : μ (Metric.closedBall (0 : E) 1) = 1) (lam : ℕ → ℝ)
    (hlim : Tendsto lam atTop (𝓝[≠] 1)) (hpos : ∀ n, 0 < lam n) :
    Tendsto (fun n => ∫ z, ‖killedPiLamFourierSlope μ hα hα2 (lam n) z.1 z.2 -
        killedPiLamFourierDerivative μ hα hα2 z.1 z.2‖
      ∂(volume.restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure E)) atTop (𝓝 0) := by
  have hder : Tendsto (fun n => ((lam n) ^ α - 1) / (lam n - 1)) atTop (𝓝 α) := by
    have hd := (Real.hasDerivAt_rpow_const (x := (1 : ℝ)) (p := α)
      (Or.inl one_ne_zero)).tendsto_slope.comp hlim
    simpa only [Function.comp_def, slope_def_field, Real.one_rpow, one_mul, mul_one] using hd
  have hmass : Tendsto (fun n => ∫ z, killedPiLamFourierSlope μ hα hα2 (lam n) z.1 z.2
      ∂(volume.restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure E))
      atTop (𝓝 (∫ z, killedPiLamFourierDerivative μ hα hα2 z.1 z.2
        ∂(volume.restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure E))) := by
    rw [integral_killedPiLamFourierDerivative_timeSpace μ hα hα2 hball]
    apply hder.congr'
    filter_upwards with n
    exact (integral_killedPiLamFourierSlope_timeSpace μ hα hα2 (hpos n)).symm
  apply tendsto_integral_norm_sub_of_nonneg_of_integral_tendsto
    (F := fun n z => killedPiLamFourierSlope μ hα hα2 (lam n) z.1 z.2)
    (f := fun z => killedPiLamFourierDerivative μ hα hα2 z.1 z.2)
    (ν := (volume.restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure E))
  · filter_upwards with n
    exact (stronglyMeasurable_killedPiLamFourierSlope_uncurry μ hα hα2
      (hpos n)).aestronglyMeasurable
  · filter_upwards with n
    exact integrable_killedPiLamFourierSlope_timeSpace μ hα hα2 (hpos n)
  · exact integrable_killedPiLamFourierDerivative_timeSpace μ hα hα2 hball
  · have hne : ∀ᶠ n in atTop, lam n ≠ 1 := by
      exact hlim.eventually self_mem_nhdsWithin
    filter_upwards [hne] with n hn
    exact killedPiLamFourierSlope_nonneg_timeSpace μ hα hα2 hball (hpos n) hn
  · filter_upwards with z
    exact killedPiLamFourierDerivative_nonneg μ hα hα2 hball z.1 z.2
  · exact ae_tendsto_killedPiLamFourierSlope_seq μ hα hα2 hball lam hlim hpos
  · exact hmass

/-- **Strong time-space `L¹` derivative of the actual cutoff stopped density.**
The slope of the killed canonical transition density tends in `L¹` on positive
real time times space to the explicit stable/unit-ball/stable derivative. -/
theorem tendsto_integral_norm_killedPiLamFourierSlope_sub (μ : Measure E)
    [μ.IsAddHaarMeasure] {α : ℝ} (hα : 0 < α) (hα2 : α < 2)
    (hball : μ (Metric.closedBall (0 : E) 1) = 1) :
    Tendsto (fun lam => ∫ z, ‖killedPiLamFourierSlope μ hα hα2 lam z.1 z.2 -
        killedPiLamFourierDerivative μ hα hα2 z.1 z.2‖
      ∂(volume.restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure E)) (𝓝[≠] 1) (𝓝 0) := by
  apply tendsto_of_seq_tendsto
  intro lam hlim
  let good : ℕ → ℝ := fun n => if 0 < lam n then lam n else 1
  have hpos : ∀ᶠ n in atTop, 0 < lam n := by
    apply hlim.eventually
    exact mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one)
  have hgood : good =ᶠ[atTop] lam := by
    filter_upwards [hpos] with n hn
    simp only [good, hn, ite_true]
  have hgood_pos : ∀ n, 0 < good n := by
    intro n
    by_cases hn : 0 < lam n
    · simp [good, hn]
    · simp [good, hn]
  have hgood_lim : Tendsto good atTop (𝓝[≠] 1) := hlim.congr' hgood.symm
  have hseq := tendsto_integral_norm_killedPiLamFourierSlope_sub_seq
    μ hα hα2 hball good hgood_lim hgood_pos
  apply hseq.congr'
  filter_upwards [hgood] with n hn
  simp only [Function.comp_apply, hn]

end PercLib.CriticalLRP.LevyAnalysis

#print axioms
  PercLib.CriticalLRP.LevyAnalysis.tendsto_integral_norm_sub_of_nonneg_of_integral_tendsto
#print axioms PercLib.CriticalLRP.LevyAnalysis.hasDerivAt_killedPiLamFourierDensity_left_time
#print axioms
  PercLib.CriticalLRP.LevyAnalysis.continuousOn_fourierCandidateDensity_piLamTransition_timeSpace
#print axioms PercLib.CriticalLRP.LevyAnalysis.measurable_killedPiLamFourierDensity_uncurry
#print axioms
  PercLib.CriticalLRP.LevyAnalysis.stronglyMeasurable_killedPiLamFourierDerivative_uncurry
#print axioms PercLib.CriticalLRP.LevyAnalysis.integral_killedPiLamFourierDensity_timeSpace
#print axioms PercLib.CriticalLRP.LevyAnalysis.levyDensLam_mono
#print axioms PercLib.CriticalLRP.LevyAnalysis.piLamGap_add_piLam
#print axioms PercLib.CriticalLRP.LevyAnalysis.piLamGap_add_piGap
#print axioms PercLib.CriticalLRP.LevyAnalysis.piLam_eq_compoundPoisson_addConv_piLam_of_le
#print axioms PercLib.CriticalLRP.LevyAnalysis.noJump_piLam_le_piLam_of_le
#print axioms PercLib.CriticalLRP.LevyAnalysis.rateLam_add_piLamGap_real_univ
#print axioms PercLib.CriticalLRP.LevyAnalysis.noJump_piLamFourierDensity_le_piLamFourierDensity
#print axioms PercLib.CriticalLRP.LevyAnalysis.killedPiLamFourierDensity_mono_of_le
#print axioms PercLib.CriticalLRP.LevyAnalysis.piOneOuterBallMeasure_eq_closedBall_transition
#print axioms PercLib.CriticalLRP.LevyAnalysis.piOneFourierDensity_convolution_ball_eq_ball_total
#print axioms PercLib.CriticalLRP.LevyAnalysis.integral_convolution_ball_time_eq
#print axioms PercLib.CriticalLRP.LevyAnalysis.killedPiLamFourierDerivative_eq_gamma
#print axioms PercLib.CriticalLRP.LevyAnalysis.killedPiLamFourierDerivative_nonneg
#print axioms PercLib.CriticalLRP.LevyAnalysis.integrable_killedPiLamFourierDerivative_timeSpace
#print axioms PercLib.CriticalLRP.LevyAnalysis.integral_killedPiLamFourierDerivative_timeSpace
#print axioms PercLib.CriticalLRP.LevyAnalysis.killedPiLamFourierSlope_nonneg_timeSpace
#print axioms PercLib.CriticalLRP.LevyAnalysis.integral_killedPiLamFourierSlope_timeSpace
#print axioms PercLib.CriticalLRP.LevyAnalysis.ae_tendsto_killedPiLamFourierSlope_seq
#print axioms PercLib.CriticalLRP.LevyAnalysis.tendsto_integral_norm_killedPiLamFourierSlope_sub_seq
#print axioms PercLib.CriticalLRP.LevyAnalysis.tendsto_integral_norm_killedPiLamFourierSlope_sub


namespace PercLib.CriticalLRP.TreeRecurrence

open MeasureTheory Filter
open scoped Topology

/-- Evaluation of the root-extended assignment as a linear map. -/
def vertexEvalLinearMap {d k : ℕ} (i : Fin (k + 1)) :
    (Fin k → (Fin d → ℝ)) →ₗ[ℝ] (Fin d → ℝ) :=
  Fin.cases 0 (fun j => LinearMap.proj j) i

@[simp] theorem vertexEvalLinearMap_apply {d k : ℕ} (i : Fin (k + 1))
    (x : Fin k → (Fin d → ℝ)) :
    vertexEvalLinearMap i x = rootExtend x i := by
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [vertexEvalLinearMap]

/-- Difference along an oriented pair of vertices, as a linear map. -/
def edgeDifferenceLinearMap {d k : ℕ} (e : Fin (k + 1) × Fin (k + 1)) :
    (Fin k → (Fin d → ℝ)) →ₗ[ℝ] (Fin d → ℝ) :=
  vertexEvalLinearMap e.1 - vertexEvalLinearMap e.2

@[simp] theorem edgeDifferenceLinearMap_apply {d k : ℕ}
    (e : Fin (k + 1) × Fin (k + 1)) (x : Fin k → (Fin d → ℝ)) :
    edgeDifferenceLinearMap e x = rootExtend x e.1 - rootExtend x e.2 := by
  simp [edgeDifferenceLinearMap]

/-- An ordered pair with distinct endpoints has nonzero incidence map. -/
theorem edgeDifferenceLinearMap_ne_zero {d k : ℕ} [Nonempty (Fin d)]
    {e : Fin (k + 1) × Fin (k + 1)} (he : e.1 < e.2) :
    edgeDifferenceLinearMap (d := d) e ≠ 0 := by
  let z : Fin d → ℝ := fun _ => 1
  have hz : z ≠ 0 := by
    intro h
    have hh := congrFun h (Classical.arbitrary (Fin d))
    simp [z] at hh
  intro hzero
  apply hz
  rcases e with ⟨a, b⟩
  simp only at he hzero ⊢
  induction a using Fin.cases with
  | zero =>
      have hb : b ≠ 0 := by
        intro hb
        subst b
        exact (not_lt_bot he)
      let j : Fin k := b.pred hb
      have hbj : j.succ = b := Fin.succ_pred b hb
      let x : Fin k → (Fin d → ℝ) := fun l => if l = j then -z else 0
      have heval := LinearMap.congr_fun hzero x
      rw [← hbj] at heval
      simpa [edgeDifferenceLinearMap_apply, x] using heval
  | succ i =>
      induction b using Fin.cases with
      | zero => simp at he
      | succ j =>
          have hij : i ≠ j := by
            intro hij
            subst j
            exact (lt_irrefl _ he)
          let x : Fin k → (Fin d → ℝ) := fun l => if l = i then z else 0
          have heval := LinearMap.congr_fun hzero x
          simpa [edgeDifferenceLinearMap_apply, x, Ne.symm hij] using heval

/-- The vanishing set of every ordered edge difference is Haar-null. -/
theorem measure_edgeDifference_eq_zero {d k : ℕ} [Nonempty (Fin d)]
    {e : Fin (k + 1) × Fin (k + 1)} (he : e.1 < e.2) :
    piLebesgue d k {x | rootExtend x e.1 - rootExtend x e.2 = 0} = 0 := by
  let _ : (piLebesgue d k).IsAddHaarMeasure := by
    unfold piLebesgue
    exact { lt_top_of_isCompact := fun _ hK => IsCompact.measure_lt_top hK }
  have hker : LinearMap.ker (edgeDifferenceLinearMap (d := d) e) ≠ ⊤ := by
    rw [Ne, LinearMap.ker_eq_top]
    exact edgeDifferenceLinearMap_ne_zero he
  have hnull := Measure.addHaar_submodule (piLebesgue d k)
    (LinearMap.ker (edgeDifferenceLinearMap (d := d) e)) hker
  calc
    piLebesgue d k {x | rootExtend x e.1 - rootExtend x e.2 = 0} =
        piLebesgue d k
          (LinearMap.ker (edgeDifferenceLinearMap (d := d) e) : Set _) := by
      congr 1
      ext x
      simp [LinearMap.mem_ker]
    _ = 0 := hnull

/-- Almost every assignment makes every ordered graph-edge difference nonzero. -/
theorem ae_orderedEdges_difference_ne_zero {d k : ℕ} [Nonempty (Fin d)]
    (G : SimpleGraph (Fin (k + 1))) :
    ∀ᵐ x ∂piLebesgue d k, ∀ e ∈ orderedEdges G,
      rootExtend x e.1 - rootExtend x e.2 ≠ 0 := by
  rw [Finset.eventually_all]
  intro e he
  have hnull := measure_edgeDifference_eq_zero
    (d := d) (k := k) (e := e) (mem_orderedEdges.mp he).1
  rw [ae_iff]
  simpa only [ne_eq, not_not] using hnull

/-- Values of an edge kernel at zero do not affect a spatial diagram. -/
theorem spatialIntegrand_eq_ae_of_ne_zero {d k : ℕ} [Nonempty (Fin d)]
    (G : SimpleGraph (Fin (k + 1))) (κ η : (Fin d → ℝ) → ℝ)
    (P : Fin k → (Fin d → ℝ) → ℝ)
    (hκ : ∀ {z}, z ≠ 0 → κ z = η z) :
    spatialIntegrand G κ P =ᵐ[piLebesgue d k] spatialIntegrand G η P := by
  filter_upwards [ae_orderedEdges_difference_ne_zero G] with x hx
  have hprod : (∏ e ∈ orderedEdges G,
      κ (rootExtend x e.1 - rootExtend x e.2)) =
      ∏ e ∈ orderedEdges G, η (rootExtend x e.1 - rootExtend x e.2) := by
    apply Finset.prod_congr rfl
    intro e he
    exact hκ (hx e he)
  simp only [spatialIntegrand, hprod]

/-- Zero-point conventions are irrelevant for every tree and all spatial monomials. -/
theorem spatialIntegral_eq_of_ne_zero {d k : ℕ} [Nonempty (Fin d)]
    (G : SimpleGraph (Fin (k + 1))) (κ η : (Fin d → ℝ) → ℝ)
    (P : Fin k → (Fin d → ℝ) → ℝ)
    (hκ : ∀ {z}, z ≠ 0 → κ z = η z) :
    spatialIntegral G κ P (piLebesgue d k) =
      spatialIntegral G η P (piLebesgue d k) := by
  exact integral_congr_ae (spatialIntegrand_eq_ae_of_ne_zero G κ η P hκ)

/-- The same zero-point independence holds for each ordered-edge replacement. -/
theorem replacedIntegral_eq_of_ne_zero {d k : ℕ} [Nonempty (Fin d)]
    (G : SimpleGraph (Fin (k + 1))) (κ η R S : (Fin d → ℝ) → ℝ)
    (P : Fin k → (Fin d → ℝ) → ℝ)
    {e₀ : Fin (k + 1) × Fin (k + 1)} (he₀ : e₀ ∈ orderedEdges G)
    (hκ : ∀ {z}, z ≠ 0 → κ z = η z) (hR : ∀ {z}, z ≠ 0 → R z = S z) :
    replacedIntegral G κ R P (piLebesgue d k) e₀ =
      replacedIntegral G η S P (piLebesgue d k) e₀ := by
  apply integral_congr_ae
  filter_upwards [ae_orderedEdges_difference_ne_zero G] with x hx
  have hprod : (∏ e ∈ (orderedEdges G).erase e₀,
      κ (rootExtend x e.1 - rootExtend x e.2)) =
      ∏ e ∈ (orderedEdges G).erase e₀, η (rootExtend x e.1 - rootExtend x e.2) := by
    apply Finset.prod_congr rfl
    intro e he
    exact hκ (hx e (Finset.mem_of_mem_erase he))
  simp only [replacedIntegrand, hR (hx e₀ he₀), hprod]

/-- At a nonzero-edge assignment, edge derivatives away from zero suffice for the
exact ordered-edge product rule. -/
theorem hasDerivAt_parametricIntegrand_at_one_of_ne_zero {d k : ℕ}
    (G : SimpleGraph (Fin (k + 1)))
    (K D : ℝ → (Fin d → ℝ) → ℝ) (P : Fin k → (Fin d → ℝ) → ℝ)
    (x : Fin k → (Fin d → ℝ))
    (hx : ∀ e ∈ orderedEdges G, rootExtend x e.1 - rootExtend x e.2 ≠ 0)
    (hK : ∀ {z}, z ≠ 0 → HasDerivAt (fun s => K s z) (D 1 z) 1) :
    HasDerivAt (fun s => parametricIntegrand G K P s x)
      (∑ e₀ ∈ orderedEdges G, parametricReplacedIntegrand G K D P e₀ 1 x) 1 := by
  classical
  have hprod := HasDerivAt.fun_finsetProd
    (u := orderedEdges G)
    (f := fun e s => K s (rootExtend x e.1 - rootExtend x e.2))
    (f' := fun e => D 1 (rootExtend x e.1 - rootExtend x e.2))
    (fun e he => hK (hx e he))
  unfold parametricIntegrand parametricReplacedIntegrand
  convert hprod.mul_const (∏ i, P i (x i)) using 1
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro e he
  simp only [smul_eq_mul]
  ring

/-- Differentiation at one under a spatial tree integral with a genuine local
Lipschitz dominant.  Only the derivative away from the zero edge-difference
hyperplanes is required. -/
theorem hasDerivAt_parametricIntegral_of_lipschitz_ne_zero {d k : ℕ}
    [Nonempty (Fin d)] (G : SimpleGraph (Fin (k + 1)))
    (K D : ℝ → (Fin d → ℝ) → ℝ) (P : Fin k → (Fin d → ℝ) → ℝ)
    (s : Set ℝ) (hs : s ∈ 𝓝 1) (bound : (Fin k → (Fin d → ℝ)) → ℝ)
    (hF_meas : ∀ᶠ t in 𝓝 1, AEStronglyMeasurable
      (parametricIntegrand G K P t) (piLebesgue d k))
    (hF_int : Integrable (parametricIntegrand G K P 1) (piLebesgue d k))
    (hR_int : ∀ e ∈ orderedEdges G,
      Integrable (parametricReplacedIntegrand G K D P e 1) (piLebesgue d k))
    (h_lipsch : ∀ᵐ x ∂piLebesgue d k,
      LipschitzOnWith (Real.nnabs (bound x))
        (fun t => parametricIntegrand G K P t x) s)
    (h_bound_int : Integrable bound (piLebesgue d k))
    (hK : ∀ {z}, z ≠ 0 → HasDerivAt (fun u => K u z) (D 1 z) 1) :
    HasDerivAt (parametricIntegral G K P (piLebesgue d k))
      (∑ e ∈ orderedEdges G,
        ∫ x, parametricReplacedIntegrand G K D P e 1 x ∂piLebesgue d k) 1 := by
  classical
  have hR_meas : AEStronglyMeasurable
      (fun x => ∑ e ∈ orderedEdges G, parametricReplacedIntegrand G K D P e 1 x)
      (piLebesgue d k) := by
    simpa only [Finset.sum_apply] using
      (integrable_finsetSum (orderedEdges G) hR_int).aestronglyMeasurable
  have hdiff : ∀ᵐ x ∂piLebesgue d k,
      HasDerivAt (fun u => parametricIntegrand G K P u x)
        (∑ e ∈ orderedEdges G, parametricReplacedIntegrand G K D P e 1 x) 1 := by
    filter_upwards [ae_orderedEdges_difference_ne_zero G] with x hx
    exact hasDerivAt_parametricIntegrand_at_one_of_ne_zero G K D P x hx hK
  have h := (hasDerivAt_integral_of_dominated_loc_of_lip
    (F := fun t x => parametricIntegrand G K P t x)
    (F' := fun x => ∑ e ∈ orderedEdges G,
      parametricReplacedIntegrand G K D P e 1 x)
    hs hF_meas hF_int hR_meas h_lipsch h_bound_int hdiff).2
  have hsum := MeasureTheory.integral_finsetSum
    (μ := piLebesgue d k) (orderedEdges G) hR_int
  rw [hsum] at h
  exact h

end PercLib.CriticalLRP.TreeRecurrence


namespace PercLib.CriticalLRP.LevyAnalysis

open MeasureTheory Metric Set Filter ProbabilityTheory
open Module Complex
open scoped ENNReal NNReal Topology Pointwise BigOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- The actual positive-time stopped spatial Fourier density. -/
noncomputable def piLamStoppedFourierDensity (μ : Measure E) [μ.IsAddHaarMeasure]
    {α : ℝ} (hα : 0 < α) (hα2 : α < 2) (lam : ℝ) (x : E) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), killedPiLamFourierDensity μ hα hα2 lam t x

/-- The time-integrated explicit killed derivative. -/
noncomputable def piOneStoppedFourierDerivative (μ : Measure E) [μ.IsAddHaarMeasure]
    {α : ℝ} (hα : 0 < α) (hα2 : α < 2) (x : E) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), killedPiLamFourierDerivative μ hα hα2 t x

/-- The time integral of the literal cutoff slope. -/
noncomputable def piLamStoppedFourierSlope (μ : Measure E) [μ.IsAddHaarMeasure]
    {α : ℝ} (hα : 0 < α) (hα2 : α < 2) (lam : ℝ) (x : E) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), killedPiLamFourierSlope μ hα hα2 lam t x

/-- Every positive-cutoff stopped density is spatially integrable. -/
theorem integrable_piLamStoppedFourierDensity (μ : Measure E)
    [μ.IsAddHaarMeasure] {α lam : ℝ} (hα : 0 < α) (hα2 : α < 2) (hlam : 0 < lam) :
    Integrable (piLamStoppedFourierDensity μ hα hα2 lam) volume := by
  exact (integrable_killedPiLamFourierDensity_timeSpace μ hα hα2 hlam).integral_prod_right

/-- The explicit stopped derivative is spatially integrable. -/
theorem integrable_piOneStoppedFourierDerivative (μ : Measure E)
    [μ.IsAddHaarMeasure] {α : ℝ} (hα : 0 < α) (hα2 : α < 2)
    (hball : μ (Metric.closedBall (0 : E) 1) = 1) :
    Integrable (piOneStoppedFourierDerivative μ hα hα2) volume := by
  exact (integrable_killedPiLamFourierDerivative_timeSpace
    μ hα hα2 hball).integral_prod_right

/-- Every positive-cutoff stopped slope is spatially integrable. -/
theorem integrable_piLamStoppedFourierSlope (μ : Measure E)
    [μ.IsAddHaarMeasure] {α lam : ℝ} (hα : 0 < α) (hα2 : α < 2) (hlam : 0 < lam) :
    Integrable (piLamStoppedFourierSlope μ hα hα2 lam) volume := by
  exact (integrable_killedPiLamFourierSlope_timeSpace μ hα hα2 hlam).integral_prod_right

/-- Time integration preserves the spatial `L¹` error bound for stopped slopes. -/
theorem integral_norm_stoppedSlope_sub_le (μ : Measure E)
    [μ.IsAddHaarMeasure] {α lam : ℝ} (hα : 0 < α) (hα2 : α < 2)
    (hball : μ (Metric.closedBall (0 : E) 1) = 1) (hlam : 0 < lam) :
    (∫ x, ‖piLamStoppedFourierSlope μ hα hα2 lam x -
      piOneStoppedFourierDerivative μ hα hα2 x‖) ≤
    ∫ z, ‖killedPiLamFourierSlope μ hα hα2 lam z.1 z.2 -
      killedPiLamFourierDerivative μ hα hα2 z.1 z.2‖
      ∂(volume.restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure E) := by
  let τ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let F : ℝ × E → ℝ := fun z => killedPiLamFourierSlope μ hα hα2 lam z.1 z.2 -
    killedPiLamFourierDerivative μ hα hα2 z.1 z.2
  have hS := integrable_killedPiLamFourierSlope_timeSpace μ hα hα2 hlam
  have hD := integrable_killedPiLamFourierDerivative_timeSpace μ hα hα2 hball
  have hF : Integrable F (τ.prod volume) := hS.sub hD
  have hswap : (∫ z, ‖F z‖ ∂τ.prod volume) = ∫ x, ∫ t, ‖F (t, x)‖ ∂τ := by
    rw [← integral_prod_swap (fun z => ‖F z‖)]
    exact integral_prod (fun z : E × ℝ => ‖F z.swap‖) hF.norm.swap
  have hleft : Integrable (fun x => ‖∫ t, F (t, x) ∂τ‖) volume :=
    hF.integral_prod_right.norm
  have hright : Integrable (fun x => ∫ t, ‖F (t, x)‖ ∂τ) volume :=
    hF.integral_norm_prod_right
  rw [hswap]
  calc
    (∫ x, ‖piLamStoppedFourierSlope μ hα hα2 lam x -
        piOneStoppedFourierDerivative μ hα hα2 x‖) =
        ∫ x, ‖∫ t, F (t, x) ∂τ‖ := by
      apply integral_congr_ae
      filter_upwards [hS.prod_left_ae, hD.prod_left_ae] with x hxS hxD
      simp only [F, piLamStoppedFourierSlope, piOneStoppedFourierDerivative]
      exact congrArg norm (integral_sub hxS hxD).symm
    _ ≤ ∫ x, ∫ t, ‖F (t, x)‖ ∂τ := by
      apply integral_mono_ae hleft hright
      filter_upwards with x
      exact norm_integral_le_integral_norm _

/-- The stopped slope is the literal spatial difference quotient almost everywhere. -/
theorem piLamStoppedFourierSlope_eq_ratio (μ : Measure E)
    [μ.IsAddHaarMeasure] {α lam : ℝ} (hα : 0 < α) (hα2 : α < 2)
    (hlam : 0 < lam) :
    (fun x => (piLamStoppedFourierDensity μ hα hα2 lam x -
      piLamStoppedFourierDensity μ hα hα2 1 x) / (lam - 1)) =ᵐ[volume]
      piLamStoppedFourierSlope μ hα hα2 lam := by
  have hlamdens := integrable_killedPiLamFourierDensity_timeSpace μ hα hα2 hlam
  have honedens := integrable_killedPiLamFourierDensity_timeSpace μ hα hα2 one_pos
  filter_upwards [hlamdens.prod_left_ae, honedens.prod_left_ae] with x hx hx1
  unfold piLamStoppedFourierDensity piLamStoppedFourierSlope
    killedPiLamFourierSlope
  change _ = ∫ t in Set.Ioi (0 : ℝ), (lam - 1)⁻¹ •
    (killedPiLamFourierDensity μ hα hα2 lam t x -
      killedPiLamFourierDensity μ hα hα2 1 t x)
  have hsub : (∫ t in Set.Ioi (0 : ℝ),
      killedPiLamFourierDensity μ hα hα2 lam t x -
        killedPiLamFourierDensity μ hα hα2 1 t x) =
      (∫ t in Set.Ioi (0 : ℝ), killedPiLamFourierDensity μ hα hα2 lam t x) -
        ∫ t in Set.Ioi (0 : ℝ), killedPiLamFourierDensity μ hα hα2 1 t x := by
    simpa only [Function.uncurry] using integral_sub hx hx1
  rw [integral_smul, hsub]
  simp only [smul_eq_mul, div_eq_inv_mul]

/-- **Strong spatial `L¹` derivative of the actual stopped kernel.** -/
theorem tendsto_integral_norm_piLamStoppedFourierSlope_sub (μ : Measure E)
    [μ.IsAddHaarMeasure] {α : ℝ} (hα : 0 < α) (hα2 : α < 2)
    (hball : μ (Metric.closedBall (0 : E) 1) = 1) :
    Tendsto (fun lam => ∫ x, ‖piLamStoppedFourierSlope μ hα hα2 lam x -
      piOneStoppedFourierDerivative μ hα hα2 x‖) (𝓝[≠] 1) (𝓝 0) := by
  apply squeeze_zero'
    (Eventually.of_forall fun lam => integral_nonneg fun x => norm_nonneg _)
    (g := fun lam => ∫ z, ‖killedPiLamFourierSlope μ hα hα2 lam z.1 z.2 -
      killedPiLamFourierDerivative μ hα hα2 z.1 z.2‖
      ∂(volume.restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure E))
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one)] with lam hlam
    exact integral_norm_stoppedSlope_sub_le μ hα hα2 hball hlam
  · exact tendsto_integral_norm_killedPiLamFourierSlope_sub μ hα hα2 hball

/-- The literal spatial difference quotients of the stopped density converge in
`L¹` to the time-integrated explicit derivative. -/
theorem tendsto_integral_norm_piLamStoppedFourierDensity_ratio_sub (μ : Measure E)
    [μ.IsAddHaarMeasure] {α : ℝ} (hα : 0 < α) (hα2 : α < 2)
    (hball : μ (Metric.closedBall (0 : E) 1) = 1) :
    Tendsto (fun lam => ∫ x, ‖(piLamStoppedFourierDensity μ hα hα2 lam x -
      piLamStoppedFourierDensity μ hα hα2 1 x) / (lam - 1) -
      piOneStoppedFourierDerivative μ hα hα2 x‖) (𝓝[≠] 1) (𝓝 0) := by
  apply (tendsto_integral_norm_piLamStoppedFourierSlope_sub μ hα hα2 hball).congr'
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one)] with lam hlam
  apply integral_congr_ae
  filter_upwards [piLamStoppedFourierSlope_eq_ratio μ hα hα2 hlam] with x hx
  rw [hx]

/-- The actual stopped law has the source's exact MGF on its full domain. -/
theorem integral_exp_inner_piOneStoppedMeasure (μ : Measure E)
    [μ.IsAddHaarMeasure] {α : ℝ} (hα : 0 < α) (hα2 : α < 2)
    {u : E} (hu : levyCoshPsi (PiOne α μ) u < 1) :
    ∫ x, Real.exp (inner ℝ x u) ∂(piOneStoppedMeasure μ hα hα2) =
      (1 - levyCoshPsi (PiOne α μ) u)⁻¹ := by
  let ν : ProbabilityMeasure E := ⟨piOneStoppedMeasure μ hα hα2, inferInstance⟩
  have hν : ∀ u : E, charFun (ν : Measure E) u =
      ((1 + levyPsi (PiOne α μ) u : ℝ) : ℂ)⁻¹ := by
    intro u
    exact charFun_piOneStoppedMeasure μ hα hα2 u
  exact integral_exp_of_charFun_levy μ hα hα2 ν hν u hu

/-- Finiteness of the MGF, as genuine integrability rather than only a finite
Bochner-integral value. -/
theorem integrable_exp_inner_piOneStoppedMeasure (μ : Measure E)
    [μ.IsAddHaarMeasure] {α : ℝ} (hα : 0 < α) (hα2 : α < 2)
    {u : E} (hu : levyCoshPsi (PiOne α μ) u < 1) :
    Integrable (fun x => Real.exp (inner ℝ x u)) (piOneStoppedMeasure μ hα hα2) := by
  apply Integrable.of_integral_ne_zero
  rw [integral_exp_inner_piOneStoppedMeasure μ hα hα2 hu]
  have hnonneg : 0 ≤ levyCoshPsi (PiOne α μ) u := levyCoshPsi_nonneg _ _
  have hpos : 0 < 1 - levyCoshPsi (PiOne α μ) u := by linarith
  exact inv_ne_zero hpos.ne'

/-- Every power of every real inner-product form is integrable against the
actual stopped cutoff law. -/
theorem integrable_inner_pow_piOneStoppedMeasure (μ : Measure E)
    [μ.IsAddHaarMeasure] {α : ℝ} (hα : 0 < α) (hα2 : α < 2)
    (u : E) (n : ℕ) :
    Integrable (fun x => (inner ℝ x u) ^ n) (piOneStoppedMeasure μ hα hα2) := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
    (nhds_setOf_levyCoshPsi_lt_one μ hα hα2)
  let t : ℝ := (ε / 2) / (1 + ‖u‖)
  have hden : 0 < 1 + ‖u‖ := by positivity
  have ht : 0 < t := div_pos (by positivity) hden
  have htu : t * ‖u‖ < ε := by
    have hratio : ‖u‖ / (1 + ‖u‖) ≤ 1 := by
      apply (div_le_one hden).mpr
      linarith [norm_nonneg u]
    calc
      t * ‖u‖ = (ε / 2) * (‖u‖ / (1 + ‖u‖)) := by
        dsimp [t]
        ring
      _ ≤ (ε / 2) * 1 :=
        mul_le_mul_of_nonneg_left hratio (by positivity)
      _ < ε := by linarith
  have hpos : levyCoshPsi (PiOne α μ) (t • u) < 1 := by
    apply hball
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    exact htu
  have hneg : levyCoshPsi (PiOne α μ) ((-t) • u) < 1 := by
    apply hball
    rw [mem_ball_zero_iff, neg_smul, norm_neg, norm_smul,
      Real.norm_eq_abs, abs_of_pos ht]
    exact htu
  have hposInt := integrable_exp_inner_piOneStoppedMeasure μ hα hα2 hpos
  have hnegInt := integrable_exp_inner_piOneStoppedMeasure μ hα hα2 hneg
  apply integrable_pow_of_integrable_exp_mul
    (μ := piOneStoppedMeasure μ hα hα2) (X := fun x => inner ℝ x u) ht.ne'
    (n := n)
  · simpa [inner_smul_right] using hposInt
  · simpa [inner_smul_right] using hnegInt

/-- A natural-power monomial in an inner-product form belongs to every positive
natural `Lᵖ` class. -/
theorem memLp_inner_pow_piOneStoppedMeasure (μ : Measure E)
    [μ.IsAddHaarMeasure] {α : ℝ} (hα : 0 < α) (hα2 : α < 2)
    (u : E) (a N : ℕ) (hN : 0 < N) :
    MemLp (fun x => (inner ℝ x u) ^ a) N (piOneStoppedMeasure μ hα hα2) := by
  apply (integrable_norm_rpow_iff (by fun_prop) (by simp [hN.ne']) (by simp)).mp
  have hInt := (integrable_inner_pow_piOneStoppedMeasure μ hα hα2 u (a * N)).norm
  convert hInt using 1
  ext x
  simp [Real.norm_eq_abs, ← pow_mul]

/-- All finite products of powers of inner-product forms are integrable against
the actual stopped cutoff law. -/
theorem integrable_finset_inner_pow_piOneStoppedMeasure (μ : Measure E)
    [μ.IsAddHaarMeasure] {α : ℝ} (hα : 0 < α) (hα2 : α < 2)
    {ι : Type*} (s : Finset ι) (u : ι → E) (a : ι → ℕ) :
    Integrable (fun x => ∏ i ∈ s, (inner ℝ x (u i)) ^ (a i))
      (piOneStoppedMeasure μ hα hα2) := by
  classical
  by_cases hs : s.Nonempty
  · let N : ℕ := s.card
    have hN : 0 < N := Finset.card_pos.mpr hs
    let p : ι → ℝ≥0∞ := fun _ => N
    have hf : ∀ i ∈ s, MemLp (fun x => (inner ℝ x (u i)) ^ (a i)) (p i)
        (piOneStoppedMeasure μ hα hα2) := by
      intro i hi
      exact memLp_inner_pow_piOneStoppedMeasure μ hα hα2 (u i) (a i) N hN
    have hprod := MemLp.fun_prod hf
    have hexp : (∑ i ∈ s, (p i)⁻¹)⁻¹ = 1 := by
      simp only [p, Finset.sum_const, nsmul_eq_mul]
      dsimp [N]
      rw [ENNReal.mul_inv_cancel, inv_one]
      · exact_mod_cast hN.ne'
      · exact ENNReal.natCast_ne_top _
    rw [hexp, memLp_one_iff_integrable] at hprod
    exact hprod
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
    simp

/-- The stopped spatial Fourier density is exactly the density of the actual
exponentially stopped unit-cutoff law. -/
theorem withDensity_piOneStoppedFourierDensity (μ : Measure E)
    [μ.IsAddHaarMeasure] {α : ℝ} (hα : 0 < α) (hα2 : α < 2) :
    volume.withDensity (fun x => ENNReal.ofReal
      (piLamStoppedFourierDensity μ hα hα2 1 x)) =
      (piOneStoppedMeasure μ hα hα2 : Measure E) := by
  let τ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let ν : ℝ → Measure E := fun t => ENNReal.ofReal (Real.exp (-t)) •
    (piOneTransition μ hα hα2 t.toNNReal : Measure E)
  let f : ℝ → E → ℝ≥0∞ := fun t x => ENNReal.ofReal
    (killedPiLamFourierDensity μ hα hα2 1 t x)
  have hκ : Measurable (fun t : ℝ =>
      (piOneTransition μ hα hα2 t.toNNReal : Measure E)) :=
    measurable_levyTransition_toNNReal (PiOne α μ)
      (PiOne_levy_measure μ hα hα2) (PiOne_symm μ α)
  have hν : AEMeasurable ν τ := by
    apply Measurable.aemeasurable
    apply Measure.measurable_of_measurable_coe
    intro s hs
    simp only [ν, Measure.coe_smul, Pi.smul_apply, smul_eq_mul]
    exact (by fun_prop : Measurable fun t : ℝ => ENNReal.ofReal (Real.exp (-t))) |>.mul
      ((Measure.measurable_coe hs).comp hκ)
  have hf : Measurable (Function.uncurry f) := by
    exact (measurable_killedPiLamFourierDensity_uncurry
      μ hα hα2 one_pos).ennreal_ofReal
  have hrepr : ∀ᵐ t ∂τ, volume.withDensity (f t) = ν t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have htNN : 0 < t.toNNReal := Real.toNNReal_pos.mpr ht
    have hdens := withDensity_piLamFourierDensity μ hα hα2 one_pos htNN
    have ht0 : 0 < t := mem_Ioi.mp ht
    have heq : (piLamTransition μ hα hα2 1 t.toNNReal : Measure E) =
        (piOneTransition μ hα hα2 t.toNNReal : Measure E) := by
      simp [piLamTransition, levyRescaleTime, ProbabilityMeasure.toMeasure_map,
        max_eq_left ht0.le]
    rw [heq] at hdens
    change volume.withDensity (fun x => ENNReal.ofReal
      (killedPiLamFourierDensity μ hα hα2 1 t x)) = ν t
    dsimp [ν]
    simp only [killedPiLamFourierDensity, ht0, ite_true, Real.one_rpow,
      neg_one_mul]
    rw [show (fun x => ENNReal.ofReal (Real.exp (-t) *
        piLamFourierDensity μ hα hα2 1 t.toNNReal x)) =
        ENNReal.ofReal (Real.exp (-t)) • (fun x => ENNReal.ofReal
          (piLamFourierDensity μ hα hα2 1 t.toNNReal x)) from by
      funext x
      simp only [Pi.smul_apply, smul_eq_mul]
      exact ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact (withDensity_smul' _ _
      (by simp : ENNReal.ofReal (Real.exp (-t)) ≠ ⊤) ).trans
        (congrArg (fun m : Measure E => ENNReal.ofReal (Real.exp (-t)) • m) hdens)
  have hbind : τ.bind ν = (piOneStoppedMeasure μ hα hα2 : Measure E) := by
    ext s hs
    rw [Measure.bind_apply hs hν, piOneStoppedMeasure, Measure.bind_apply hs hκ.aemeasurable]
    unfold expOne
    have hmeas : Measurable (fun t : ℝ =>
        (piOneTransition μ hα hα2 t.toNNReal : Measure E) s) :=
      (Measure.measurable_coe hs).comp hκ
    rw [lintegral_withDensity_eq_lintegral_mul _ measurable_expOne_density hmeas]
    apply lintegral_congr_ae
    filter_upwards with t
    simp only [ν, Measure.coe_smul, Pi.smul_apply, smul_eq_mul, Pi.mul_apply]
  rw [← hbind, ← withDensity_mixtureDensity_eq_bind τ volume ν hν f hf hrepr]
  apply withDensity_congr_ae
  have hjoint := (integrable_killedPiLamFourierDensity_timeSpace
    μ hα hα2 one_pos).prod_left_ae
  filter_upwards [hjoint] with x hx
  have hx' : Integrable (fun t => killedPiLamFourierDensity μ hα hα2 1 t x)
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    simpa only [Function.uncurry] using hx
  rw [piLamStoppedFourierDensity, ofReal_integral_eq_lintegral_ofReal hx'
    (ae_of_all _ fun t => killedPiLamFourierDensity_nonneg μ hα hα2 one_pos t x)]
  rfl

/-- The stopped spatial Fourier representative is pointwise nonnegative. -/
theorem piLamStoppedFourierDensity_nonneg (μ : Measure E)
    [μ.IsAddHaarMeasure] {α lam : ℝ} (hα : 0 < α) (hα2 : α < 2)
    (hlam : 0 < lam) (x : E) :
    0 ≤ piLamStoppedFourierDensity μ hα hα2 lam x := by
  exact setIntegral_nonneg measurableSet_Ioi fun t _ht =>
    killedPiLamFourierDensity_nonneg μ hα hα2 hlam t x

/-- Arbitrary finite inner-product monomials are integrable against the actual
stopped spatial Fourier density, not just against the abstract stopped law. -/
theorem integrable_finset_inner_mul_piOneStoppedFourierDensity (μ : Measure E)
    [μ.IsAddHaarMeasure] {α : ℝ} (hα : 0 < α) (hα2 : α < 2)
    {ι : Type*} (s : Finset ι) (u : ι → E) (a : ι → ℕ) :
    Integrable (fun x => piLamStoppedFourierDensity μ hα hα2 1 x *
      ∏ i ∈ s, (inner ℝ x (u i)) ^ (a i)) volume := by
  let F : E → ℝ := fun x => ∏ i ∈ s, (inner ℝ x (u i)) ^ (a i)
  have hm : Integrable F (volume.withDensity (fun x => ENNReal.ofReal
      (piLamStoppedFourierDensity μ hα hα2 1 x))) := by
    rw [withDensity_piOneStoppedFourierDensity]
    exact integrable_finset_inner_pow_piOneStoppedMeasure μ hα hα2 s u a
  have hK : Measurable (piLamStoppedFourierDensity μ hα hα2 1) := by
    have hm : StronglyMeasurable
        (Function.uncurry (killedPiLamFourierDensity μ hα hα2 1)) :=
      (measurable_killedPiLamFourierDensity_uncurry
        μ hα hα2 one_pos).stronglyMeasurable
    exact hm.integral_prod_left'.measurable
  have hout := (integrable_withDensity_iff_integrable_smul'
    (f := fun x => ENNReal.ofReal (piLamStoppedFourierDensity μ hα hα2 1 x))
    (g := F) hK.ennreal_ofReal
    (by filter_upwards with x; exact ENNReal.ofReal_lt_top)).mp hm
  have hto (x : E) : (ENNReal.ofReal
      (piLamStoppedFourierDensity μ hα hα2 1 x)).toReal =
      piLamStoppedFourierDensity μ hα hα2 1 x :=
    ENNReal.toReal_ofReal (piLamStoppedFourierDensity_nonneg μ hα hα2 one_pos x)
  simpa only [hto, smul_eq_mul, F] using hout

end PercLib.CriticalLRP.LevyAnalysis

open PercLib.CriticalLRP.TreeRecurrence
#print axioms PercLib.CriticalLRP.TreeRecurrence.ae_orderedEdges_difference_ne_zero
#print axioms PercLib.CriticalLRP.TreeRecurrence.spatialIntegral_eq_of_ne_zero
#print axioms PercLib.CriticalLRP.TreeRecurrence.replacedIntegral_eq_of_ne_zero
#print axioms PercLib.CriticalLRP.TreeRecurrence.hasDerivAt_parametricIntegral_of_lipschitz_ne_zero
open PercLib.CriticalLRP.LevyAnalysis
#print axioms integrable_piLamStoppedFourierDensity
#print axioms integrable_piOneStoppedFourierDerivative
#print axioms integral_norm_stoppedSlope_sub_le
#print axioms tendsto_integral_norm_piLamStoppedFourierSlope_sub
#print axioms tendsto_integral_norm_piLamStoppedFourierDensity_ratio_sub
#print axioms withDensity_piOneStoppedFourierDensity
#print axioms integrable_inner_pow_piOneStoppedMeasure
#print axioms integrable_finset_inner_pow_piOneStoppedMeasure
#print axioms integrable_finset_inner_mul_piOneStoppedFourierDensity


open WithLp

namespace PercLib.CriticalLRP.LevyAnalysis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- All powers of an inner-product form are moments when exponential moments
are integrable on a neighborhood of zero. -/
theorem integrable_inner_pow_of_mgf_nhd (ν : Measure V) (D : Set V) (hD : D ∈ 𝓝 0)
    (hmgf : ∀ u ∈ D, Integrable (fun x => Real.exp (inner ℝ x u)) ν)
    (u : V) (n : ℕ) : Integrable (fun x => (inner ℝ x u) ^ n) ν := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hD
  let t : ℝ := (ε / 2) / (1 + ‖u‖)
  have hden : 0 < 1 + ‖u‖ := by positivity
  have ht : 0 < t := div_pos (by positivity) hden
  have htu : t * ‖u‖ < ε := by
    have hratio : ‖u‖ / (1 + ‖u‖) ≤ 1 := by
      apply (div_le_one hden).mpr
      linarith [norm_nonneg u]
    calc
      t * ‖u‖ = (ε / 2) * (‖u‖ / (1 + ‖u‖)) := by dsimp [t]; ring
      _ ≤ (ε / 2) * 1 := mul_le_mul_of_nonneg_left hratio (by positivity)
      _ < ε := by linarith
  have hpos : t • u ∈ D := by
    apply hball
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    exact htu
  have hneg : (-t) • u ∈ D := by
    apply hball
    rw [mem_ball_zero_iff, neg_smul, norm_neg, norm_smul,
      Real.norm_eq_abs, abs_of_pos ht]
    exact htu
  apply integrable_pow_of_integrable_exp_mul (μ := ν)
    (X := fun x => inner ℝ x u) ht.ne' (n := n)
  · simpa [inner_smul_right] using hmgf (t • u) hpos
  · simpa [inner_smul_right] using hmgf ((-t) • u) hneg

/-- Natural `Lᵖ` version of the moment conclusion. -/
theorem memLp_inner_pow_of_mgf_nhd (ν : Measure V) (D : Set V) (hD : D ∈ 𝓝 0)
    (hmgf : ∀ u ∈ D, Integrable (fun x => Real.exp (inner ℝ x u)) ν)
    (u : V) (a N : ℕ) (hN : 0 < N) :
    MemLp (fun x => (inner ℝ x u) ^ a) N ν := by
  apply (integrable_norm_rpow_iff (by fun_prop) (by simp [hN.ne']) (by simp)).mp
  have hInt := (integrable_inner_pow_of_mgf_nhd ν D hD hmgf u (a * N)).norm
  convert hInt using 1
  ext x
  simp [Real.norm_eq_abs, ← pow_mul]

/-- Every finite inner-product monomial is integrable from a zero-neighborhood
of exponential moments. -/
theorem integrable_finset_inner_pow_of_mgf_nhd (ν : Measure V) (D : Set V)
    (hD : D ∈ 𝓝 0)
    (hmgf : ∀ u ∈ D, Integrable (fun x => Real.exp (inner ℝ x u)) ν)
    {ι : Type*} (s : Finset ι) (u : ι → V) (a : ι → ℕ) :
    Integrable (fun x => ∏ i ∈ s, (inner ℝ x (u i)) ^ (a i)) ν := by
  classical
  by_cases hs : s.Nonempty
  · let N : ℕ := s.card
    have hN : 0 < N := Finset.card_pos.mpr hs
    let p : ι → ℝ≥0∞ := fun _ => N
    have hf : ∀ i ∈ s, MemLp (fun x => (inner ℝ x (u i)) ^ (a i)) (p i) ν := by
      intro i hi
      exact memLp_inner_pow_of_mgf_nhd ν D hD hmgf (u i) (a i) N hN
    have hprod := MemLp.fun_prod hf
    have hexp : (∑ i ∈ s, (p i)⁻¹)⁻¹ = 1 := by
      simp only [p, Finset.sum_const, nsmul_eq_mul]
      dsimp [N]
      rw [ENNReal.mul_inv_cancel, inv_one]
      · exact_mod_cast hN.ne'
      · exact ENNReal.natCast_ne_top _
    rw [hexp, memLp_one_iff_integrable] at hprod
    exact hprod
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
    simpa using hmgf 0 (mem_of_mem_nhds hD)

/-- The same conclusion for arbitrary continuous linear functionals on a
complete real inner-product space. -/
theorem integrable_finset_clm_pow_of_mgf_nhd [CompleteSpace V]
    (ν : Measure V) (D : Set V) (hD : D ∈ 𝓝 0)
    (hmgf : ∀ u ∈ D, Integrable (fun x => Real.exp (inner ℝ x u)) ν)
    {ι : Type*} (s : Finset ι) (L : ι → StrongDual ℝ V) (a : ι → ℕ) :
    Integrable (fun x => ∏ i ∈ s, (L i x) ^ (a i)) ν := by
  let u : ι → V := fun i => (InnerProductSpace.toDual ℝ V).symm (L i)
  have h := integrable_finset_inner_pow_of_mgf_nhd ν D hD hmgf s u a
  convert h using 1
  ext x
  apply Finset.prod_congr rfl
  intro i hi
  rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]

/-- Finite products of exponential-moment laws again have an exponential-moment
neighborhood, now on the `L²` product carrier. -/
theorem exists_mgf_nhd_measure_pi {ι : Type*} [Fintype ι] {F : ι → Type*}
    [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
    [∀ i, CompleteSpace (F i)] {mF : ∀ i, MeasurableSpace (F i)}
    [∀ i, BorelSpace (F i)] (ν : (i : ι) → Measure (F i))
    (D : (i : ι) → Set (F i)) (hD : ∀ i, D i ∈ 𝓝 0)
    (hmgf : ∀ i, ∀ u ∈ D i, Integrable (fun x => Real.exp (inner ℝ x u)) (ν i)) :
    ∃ Q : Set (PiLp 2 F), Q ∈ 𝓝 0 ∧
      ∀ U ∈ Q, Integrable (fun y : PiLp 2 F => Real.exp (inner ℝ y U))
        (Measure.map (toLp 2) (Measure.pi ν)) := by
  let _ : ∀ i, IsFiniteMeasure (ν i) := fun i => by
    apply (integrable_const_iff_isFiniteMeasure (one_ne_zero : (1 : ℝ) ≠ 0)).mp
    simpa using hmgf i 0 (mem_of_mem_nhds (hD i))
  let Q : Set (PiLp 2 F) := {U | ∀ i, U.ofLp i ∈ D i}
  have hQ : Q ∈ 𝓝 0 := by
    change ∀ᶠ (U : PiLp 2 F) in 𝓝 0, ∀ i, U.ofLp i ∈ D i
    exact Filter.eventually_all.2 fun i =>
      (by fun_prop : ContinuousAt (fun U : PiLp 2 F => U.ofLp i) 0).preimage_mem_nhds
        (hD i)
  refine ⟨Q, hQ, ?_⟩
  intro U hU
  apply (integrable_map_equiv (MeasurableEquiv.toLp 2 ((i : ι) → F i))
    (fun y : PiLp 2 F => Real.exp (inner ℝ y U))).mpr
  have hInt : Integrable (fun x : (i : ι) → F i =>
      ∏ i, Real.exp (inner ℝ (x i) (U.ofLp i))) (Measure.pi ν) :=
    Integrable.fintype_prod_dep (μ := ν)
      (f := fun i (x : F i) => Real.exp (inner ℝ x (U.ofLp i)))
      (fun i => hmgf i (U.ofLp i) (hU i))
  convert hInt using 1
  ext x
  simp [PiLp.inner_apply, Real.exp_sum]

/-- A product of nonnegative marginal densities has an exponential-moment
neighborhood when each weighted exponential is Haar-integrable. -/
theorem exists_mgf_nhd_withDensity_pi {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E]
    (K : E → ℝ) (hK : Measurable K) (hK0 : ∀ x, 0 ≤ K x)
    (D : Set E) (hD : D ∈ 𝓝 0)
    (hmgf : ∀ u ∈ D, Integrable (fun x => K x * Real.exp (inner ℝ x u)) volume)
    {k : ℕ} :
    ∃ Q : Set (PiLp 2 (fun _ : Fin k => E)), Q ∈ 𝓝 0 ∧
      ∀ U ∈ Q, Integrable (fun y : PiLp 2 (fun _ : Fin k => E) =>
        Real.exp (inner ℝ y U))
      (Measure.map (toLp 2) ((Measure.pi (fun _ : Fin k => (volume : Measure E))).withDensity
        (fun x => ∏ i, ENNReal.ofReal (K (x i))))) := by
  let Q : Set (PiLp 2 (fun _ : Fin k => E)) := {U | ∀ i, U.ofLp i ∈ D}
  have hQ : Q ∈ 𝓝 0 := by
    change ∀ᶠ (U : PiLp 2 (fun _ : Fin k => E)) in 𝓝 0, ∀ i, U.ofLp i ∈ D
    exact Filter.eventually_all.2 fun i =>
      (by fun_prop : ContinuousAt (fun U : PiLp 2 (fun _ : Fin k => E) =>
        U.ofLp i) 0).preimage_mem_nhds hD
  refine ⟨Q, hQ, ?_⟩
  intro U hU
  apply (integrable_map_equiv (MeasurableEquiv.toLp 2 (Fin k → E))
    (fun y : PiLp 2 (fun _ : Fin k => E) => Real.exp (inner ℝ y U))).mpr
  apply (integrable_withDensity_iff_integrable_smul'
    (f := fun x : Fin k → E => ∏ i, ENNReal.ofReal (K (x i)))
    (g := fun x : Fin k → E => Real.exp (inner ℝ (toLp 2 x) U))
    (by fun_prop : Measurable (fun x : Fin k → E =>
      ∏ i, ENNReal.ofReal (K (x i))))
    (by filter_upwards with x; exact ENNReal.prod_lt_top fun i hi => ENNReal.ofReal_lt_top)).mpr
  have hInt : Integrable (fun x : Fin k → E =>
      ∏ i, (K (x i) * Real.exp (inner ℝ (x i) (U.ofLp i))))
      (Measure.pi (fun _ : Fin k => (volume : Measure E))) :=
    Integrable.fintype_prod (μ := fun _ : Fin k => (volume : Measure E))
      (f := fun i x => K x * Real.exp (inner ℝ x (U.ofLp i))) 
      (fun i => hmgf (U.ofLp i) (hU i))
  convert hInt using 1
  ext x
  simp only [ENNReal.toReal_prod, ENNReal.toReal_ofReal (hK0 _), PiLp.inner_apply,
    Real.exp_sum, smul_eq_mul]
  rw [Finset.prod_mul_distrib]

/-- Any monomial in continuous linear forms is integrable against the exact
product marginal density on the `L²` product carrier. -/
theorem integrable_clm_pow_withDensity_pi {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E]
    (K : E → ℝ) (hK : Measurable K) (hK0 : ∀ x, 0 ≤ K x)
    (D : Set E) (hD : D ∈ 𝓝 0)
    (hmgf : ∀ u ∈ D, Integrable (fun x => K x * Real.exp (inner ℝ x u)) volume)
    {k : ℕ} {ι : Type*} (s : Finset ι)
    (L : ι → StrongDual ℝ (PiLp 2 (fun _ : Fin k => E))) (a : ι → ℕ) :
    Integrable (fun y : PiLp 2 (fun _ : Fin k => E) => ∏ i ∈ s, (L i y) ^ (a i))
      (Measure.map (toLp 2) ((Measure.pi (fun _ : Fin k => (volume : Measure E))).withDensity
        (fun x => ∏ j, ENNReal.ofReal (K (x j))))) := by
  obtain ⟨Q, hQ, h⟩ := exists_mgf_nhd_withDensity_pi K hK hK0 D hD hmgf (k := k)
  exact integrable_finset_clm_pow_of_mgf_nhd _ Q hQ h s L a

/-- Pull the product-monomial integrability back to the actual Lebesgue-density
integrand on ordinary finite function coordinates. -/
theorem integrable_density_mul_clm_pow_pi {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E]
    (K : E → ℝ) (hK : Measurable K) (hK0 : ∀ x, 0 ≤ K x)
    (D : Set E) (hD : D ∈ 𝓝 0)
    (hmgf : ∀ u ∈ D, Integrable (fun x => K x * Real.exp (inner ℝ x u)) volume)
    {k : ℕ} {ι : Type*} (s : Finset ι)
    (L : ι → StrongDual ℝ (PiLp 2 (fun _ : Fin k => E))) (a : ι → ℕ) :
    Integrable (fun x : Fin k → E => (∏ j, K (x j)) *
      ∏ i ∈ s, (L i (toLp 2 x)) ^ (a i))
      (Measure.pi (fun _ : Fin k => (volume : Measure E))) := by
  have h := integrable_clm_pow_withDensity_pi K hK hK0 D hD hmgf s L a
  have hm : Integrable (fun x : Fin k → E => ∏ i ∈ s, (L i (toLp 2 x)) ^ (a i))
      ((Measure.pi (fun _ : Fin k => (volume : Measure E))).withDensity
        (fun x => ∏ j, ENNReal.ofReal (K (x j)))) := by
    exact (integrable_map_equiv (MeasurableEquiv.toLp 2 (Fin k → E))
      (fun y : PiLp 2 (fun _ : Fin k => E) => ∏ i ∈ s, (L i y) ^ (a i))).mp h
  have hout := (integrable_withDensity_iff_integrable_smul'
    (μ := Measure.pi (fun _ : Fin k => (volume : Measure E)))
    (f := fun x : Fin k → E => ∏ j, ENNReal.ofReal (K (x j)))
    (g := fun x : Fin k → E => ∏ i ∈ s, (L i (toLp 2 x)) ^ (a i))
    (by fun_prop : Measurable (fun x : Fin k → E => ∏ j, ENNReal.ofReal (K (x j))))
    (by filter_upwards with x; exact ENNReal.prod_lt_top fun j hj => ENNReal.ofReal_lt_top)).mp hm
  simpa only [ENNReal.toReal_prod, ENNReal.toReal_ofReal (hK0 _), smul_eq_mul] using hout

end PercLib.CriticalLRP.LevyAnalysis


namespace PercLib.CriticalLRP.TreeRecurrence

/-- Root-extended evaluation on an arbitrary real normed vector space. -/
def rootPositionLinearMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} (i : Fin (k + 1)) : (Fin k → E) →ₗ[ℝ] E :=
  Fin.cases 0 (fun j => LinearMap.proj j) i

@[simp] theorem rootPositionLinearMap_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {k : ℕ} (i : Fin (k + 1)) (x : Fin k → E) :
    rootPositionLinearMap i x = rootExtend x i := by
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [rootPositionLinearMap]

/-- Incidence coordinates on an arbitrary real normed vector space. -/
def incidenceLinearMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} (G : SimpleGraph (Fin (k + 1)))
    (e : Fin k ≃ {q // q ∈ orderedEdges G}) : (Fin k → E) →ₗ[ℝ] (Fin k → E) :=
  LinearMap.pi fun j => rootPositionLinearMap (e j).1.1 - rootPositionLinearMap (e j).1.2

@[simp] theorem incidenceLinearMap_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {k : ℕ} (G : SimpleGraph (Fin (k + 1)))
    (e : Fin k ≃ {q // q ∈ orderedEdges G}) (x : Fin k → E) (j : Fin k) :
    incidenceLinearMap G e x j = rootExtend x (e j).1.1 - rootExtend x (e j).1.2 := by
  simp [incidenceLinearMap]

/-- Vertex increments determine all positions on a connected graph. -/
theorem incidenceLinearMap_injective {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {k : ℕ} {G : SimpleGraph (Fin (k + 1))}
    (hG : G.Connected) (e : Fin k ≃ {q // q ∈ orderedEdges G}) :
    Function.Injective (incidenceLinearMap (E := E) G e) := by
  apply LinearMap.ker_eq_bot.mp
  ext x
  simp only [LinearMap.mem_ker, Submodule.mem_bot]
  constructor
  · intro hx
    change incidenceLinearMap G e x = 0 at hx
    have hzero (q : Fin (k + 1) × Fin (k + 1)) (hq : q ∈ orderedEdges G) :
        rootExtend x q.1 = rootExtend x q.2 := by
      have heq := congrFun hx (e.symm ⟨q, hq⟩)
      apply sub_eq_zero.mp
      simpa only [incidenceLinearMap_apply, Equiv.apply_symm_apply, Pi.zero_apply] using heq
    have hAdj {a b : Fin (k + 1)} (hab : G.Adj a b) :
        rootExtend x a = rootExtend x b := by
      rcases lt_trichotomy a b with hlt | heq | hgt
      · exact hzero (a, b) (mem_orderedEdges.mpr ⟨hlt, hab⟩)
      · subst b
        rfl
      · exact (hzero (b, a) (mem_orderedEdges.mpr ⟨hgt, hab.symm⟩)).symm
    have hWalk {a b : Fin (k + 1)} (w : G.Walk a b) :
        rootExtend x a = rootExtend x b := by
      induction w with
      | nil => rfl
      | @cons u v w huv w ih => exact (hAdj huv).trans ih
    have hroot (i : Fin (k + 1)) : rootExtend x 0 = rootExtend x i := by
      exact (hG.preconnected 0 i).elim (fun w => hWalk w)
    funext i
    simpa using (hroot i.succ).symm
  · intro hx
    rw [hx, map_zero]

/-- The position/increment linear equivalence for a connected graph. -/
noncomputable def incidenceLinearEquiv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {k : ℕ}
    {G : SimpleGraph (Fin (k + 1))} (hG : G.Connected)
    (e : Fin k ≃ {q // q ∈ orderedEdges G}) : (Fin k → E) ≃ₗ[ℝ] (Fin k → E) := by
  have hi := incidenceLinearMap_injective (E := E) hG e
  exact LinearEquiv.ofBijective (incidenceLinearMap G e)
    ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩

@[simp] theorem incidenceLinearEquiv_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {k : ℕ}
    {G : SimpleGraph (Fin (k + 1))} (hG : G.Connected)
    (e : Fin k ≃ {q // q ∈ orderedEdges G}) (x : Fin k → E) (j : Fin k) :
    incidenceLinearEquiv hG e x j =
      rootExtend x (e j).1.1 - rootExtend x (e j).1.2 := by
  change incidenceLinearMap G e x j = rootExtend x (e j).1.1 - rootExtend x (e j).1.2
  exact incidenceLinearMap_apply G e x j

/-- A tree's ordered edges can be indexed by `Fin k`. -/
noncomputable def orderedEdgesFinEquiv {k : ℕ} {G : SimpleGraph (Fin (k + 1))}
    (hG : G.IsTree) : Fin k ≃ {q // q ∈ orderedEdges G} := by
  have hcard : Fintype.card {q // q ∈ orderedEdges G} = k := by
    simpa using card_orderedEdges_of_isTree hG
  exact (Fintype.equivFinOfCardEq hcard).symm

end PercLib.CriticalLRP.TreeRecurrence

namespace PercLib.CriticalLRP.LevyAnalysis

open PercLib.CriticalLRP.TreeRecurrence

/-- Arbitrary inner-product monomials have integrable tree diagrams whenever
all marginal weighted exponentials are Haar-integrable on a neighborhood. -/
theorem integrable_tree_diagram_of_mgf {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E]
    (K : E → ℝ) (hK : Measurable K) (hK0 : ∀ x, 0 ≤ K x)
    (D : Set E) (hD : D ∈ 𝓝 0)
    (hmgf : ∀ u ∈ D, Integrable (fun x => K x * Real.exp (inner ℝ x u)) volume)
    {k : ℕ} {G : SimpleGraph (Fin (k + 1))} (hG : G.IsTree)
    (e : Fin k ≃ {q // q ∈ orderedEdges G})
    {ι : Type*} (s : Finset ι) (v : ι → Fin k) (u : ι → E) (a : ι → ℕ) :
    Integrable (fun x : Fin k → E =>
      (∏ q ∈ orderedEdges G, K (rootExtend x q.1 - rootExtend x q.2)) *
        ∏ q ∈ s, (inner ℝ (u q) (x (v q))) ^ (a q))
      (Measure.pi (fun _ : Fin k => (volume : Measure E))) := by
  let V := Fin k → E
  let J : V ≃ₗ[ℝ] V := incidenceLinearEquiv hG.connected e
  let Jc : V ≃L[ℝ] V := J.toContinuousLinearEquiv
  let C : PiLp 2 (fun _ : Fin k => E) ≃L[ℝ] V :=
    PiLp.continuousLinearEquiv 2 ℝ _
  let L : ι → StrongDual ℝ (PiLp 2 (fun _ : Fin k => E)) := fun q =>
    (innerSL ℝ (u q)).comp (((ContinuousLinearMap.proj (v q) : V →L[ℝ] E)).comp
      ((C.trans J.symm.toContinuousLinearEquiv).toContinuousLinearMap))
  let F : V → ℝ := fun x =>
    (∏ q ∈ orderedEdges G, K (rootExtend x q.1 - rootExtend x q.2)) *
      ∏ q ∈ s, (inner ℝ (u q) (x (v q))) ^ (a q)
  let H : V → ℝ := fun z => (∏ j, K (z j)) *
    ∏ q ∈ s, (L q (toLp 2 z)) ^ (a q)
  have hInc : Integrable H (Measure.pi (fun _ : Fin k => (volume : Measure E))) := by
    exact integrable_density_mul_clm_pow_pi K hK hK0 D hD hmgf s L a
  have hprod (z : V) :
      (∏ q ∈ orderedEdges G, K (rootExtend (J.symm z) q.1 - rootExtend (J.symm z) q.2)) =
        ∏ j, K (z j) := by
    let f : {q // q ∈ orderedEdges G} → ℝ := fun q =>
      K (rootExtend (J.symm z) q.1.1 - rootExtend (J.symm z) q.1.2)
    have h := e.prod_comp f
    dsimp [f] at h
    have hatt :
        (∏ q ∈ orderedEdges G,
          K (rootExtend (J.symm z) q.1 - rootExtend (J.symm z) q.2)) =
          ∏ q ∈ (orderedEdges G).attach, f q := by
      simpa only [f] using (Finset.prod_attach (orderedEdges G)
        (fun q => K (rootExtend (J.symm z) q.1 - rootExtend (J.symm z) q.2))).symm
    rw [hatt, ← h]
    apply Finset.prod_congr rfl
    intro j hj
    apply congrArg K
    calc
      rootExtend (J.symm z) (e j).1.1 - rootExtend (J.symm z) (e j).1.2 =
          J (J.symm z) j := (incidenceLinearEquiv_apply hG.connected e (J.symm z) j).symm
      _ = z j := congrFun (J.apply_symm_apply z) j
  have hL (q : ι) (z : V) :
      L q (toLp 2 z) = inner ℝ (u q) ((J.symm z) (v q)) := by
    change inner ℝ (u q) ((J.symm (C (toLp 2 z))) (v q)) =
      inner ℝ (u q) ((J.symm z) (v q))
    rfl
  have hFJ : F ∘ J.symm = H := by
    funext z
    dsimp [F, H]
    rw [hprod z]
    apply congrArg ((∏ j, K (z j)) * ·)
    apply Finset.prod_congr rfl
    intro q hq
    rw [hL q z]
  have hmain : Integrable F
      (Measure.map Jc.symm.toHomeomorph.toMeasurableEquiv
        (Measure.pi (fun _ : Fin k => (volume : Measure E)))) := by
    apply (integrable_map_equiv Jc.symm.toHomeomorph.toMeasurableEquiv F).mpr
    change Integrable (F ∘ J.symm) (Measure.pi (fun _ : Fin k => (volume : Measure E)))
    rw [hFJ]
    exact hInc
  let ρ : Measure V := Measure.pi (fun _ : Fin k => (volume : Measure E))
  let _ : ρ.IsAddHaarMeasure := by
    unfold ρ
    exact { lt_top_of_isCompact := fun _ hK => IsCompact.measure_lt_top hK }
  have hdet : LinearMap.det (J.symm : V →ₗ[ℝ] V) ≠ 0 := J.symm.isUnit_det'.ne_zero
  have hmap : Measure.map (J.symm : V →ₗ[ℝ] V) ρ =
      ENNReal.ofReal |(LinearMap.det (J.symm : V →ₗ[ℝ] V))⁻¹| • ρ :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar ρ hdet
  change Integrable F ρ
  change Integrable F (Measure.map (J.symm : V →ₗ[ℝ] V) ρ) at hmain
  rw [hmap] at hmain
  exact (integrable_smul_measure
    (ne_of_gt (ENNReal.ofReal_pos.mpr (abs_pos.mpr (inv_ne_zero hdet))))
    ENNReal.ofReal_ne_top).mp hmain

end PercLib.CriticalLRP.LevyAnalysis

namespace PercLib.CriticalLRP.LevyAnalysis

open PercLib.CriticalLRP.TreeRecurrence

/-- Joint measurability descends to the stopped spatial representative. -/
theorem measurable_piLamStoppedFourierDensity {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {α lam : ℝ} (hα : 0 < α) (hα2 : α < 2) (hlam : 0 < lam) :
    Measurable (piLamStoppedFourierDensity μ hα hα2 lam) := by
  have hm : StronglyMeasurable
      (Function.uncurry (killedPiLamFourierDensity μ hα hα2 lam)) :=
    (measurable_killedPiLamFourierDensity_uncurry μ hα hα2 hlam).stronglyMeasurable
  exact hm.integral_prod_left'.measurable

/-- The actual stopped density has integrable exponentials on the source's MGF
neighborhood, weighted by its Haar density rather than only by the stopped law. -/
theorem integrable_exp_mul_piOneStoppedFourierDensity {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {α : ℝ} (hα : 0 < α) (hα2 : α < 2)
    {u : E} (hu : levyCoshPsi (PiOne α μ) u < 1) :
    Integrable (fun x => piLamStoppedFourierDensity μ hα hα2 1 x *
      Real.exp (inner ℝ x u)) volume := by
  have hm : Integrable (fun x => Real.exp (inner ℝ x u))
      (volume.withDensity (fun x => ENNReal.ofReal
        (piLamStoppedFourierDensity μ hα hα2 1 x))) := by
    rw [withDensity_piOneStoppedFourierDensity]
    exact integrable_exp_inner_piOneStoppedMeasure μ hα hα2 hu
  have hout := (integrable_withDensity_iff_integrable_smul'
    (f := fun x => ENNReal.ofReal (piLamStoppedFourierDensity μ hα hα2 1 x))
    (g := fun x => Real.exp (inner ℝ x u))
    (measurable_piLamStoppedFourierDensity μ hα hα2 one_pos).ennreal_ofReal
    (by filter_upwards with x; exact ENNReal.ofReal_lt_top)).mp hm
  have hto (x : E) : (ENNReal.ofReal
      (piLamStoppedFourierDensity μ hα hα2 1 x)).toReal =
      piLamStoppedFourierDensity μ hα hα2 1 x :=
    ENNReal.toReal_ofReal (piLamStoppedFourierDensity_nonneg μ hα hα2 one_pos x)
  simpa only [hto, smul_eq_mul] using hout

/-- **All-tree/all-inner-product-monomial integrability for the actual stable stopped
kernel.** This is the original untruncated spatial integral, not a finite window. -/
theorem integrable_piOneStoppedFourierDensity_tree_diagram {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {α : ℝ} (hα : 0 < α) (hα2 : α < 2)
    {k : ℕ} {G : SimpleGraph (Fin (k + 1))} (hG : G.IsTree)
    {ι : Type*} (s : Finset ι) (v : ι → Fin k) (u : ι → E) (a : ι → ℕ) :
    Integrable (fun x : Fin k → E =>
      (∏ q ∈ orderedEdges G,
        piLamStoppedFourierDensity μ hα hα2 1 (rootExtend x q.1 - rootExtend x q.2)) *
        ∏ q ∈ s, (inner ℝ (u q) (x (v q))) ^ (a q))
      (Measure.pi (fun _ : Fin k => (volume : Measure E))) := by
  refine integrable_tree_diagram_of_mgf
    (K := piLamStoppedFourierDensity μ hα hα2 1)
    (measurable_piLamStoppedFourierDensity μ hα hα2 one_pos)
    (piLamStoppedFourierDensity_nonneg μ hα hα2 one_pos)
    (D := {w | levyCoshPsi (PiOne α μ) w < 1})
    (nhds_setOf_levyCoshPsi_lt_one μ hα hα2) ?_ hG (orderedEdgesFinEquiv hG)
    s v u a
  intro w hw
  exact integrable_exp_mul_piOneStoppedFourierDensity μ hα hα2 hw

/-- The same result in the production `spatialIntegrand` syntax, with each
vertex monomial factored into arbitrary continuous inner-product atoms. -/
theorem integrable_piOneStoppedFourierDensity_spatialIntegrand {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {α : ℝ} (hα : 0 < α) (hα2 : α < 2)
    {k : ℕ} {G : SimpleGraph (Fin (k + 1))} (hG : G.IsTree)
    {ι : Type*} (s : Finset ι) (v : ι → Fin k) (u : ι → E) (a : ι → ℕ) :
    Integrable (spatialIntegrand G (piLamStoppedFourierDensity μ hα hα2 1)
      (fun i x => ∏ q ∈ s with v q = i, (inner ℝ (u q) x) ^ (a q)))
      (Measure.pi (fun _ : Fin k => (volume : Measure E))) := by
  let P : Fin k → E → ℝ := fun i x =>
    ∏ q ∈ s with v q = i, (inner ℝ (u q) x) ^ (a q)
  have h := integrable_piOneStoppedFourierDensity_tree_diagram
    μ hα hα2 hG s v u a
  change Integrable (spatialIntegrand G (piLamStoppedFourierDensity μ hα hα2 1) P)
    (Measure.pi (fun _ : Fin k => (volume : Measure E)))
  convert h using 1
  ext x
  simp only [spatialIntegrand, P]
  apply congrArg ((∏ q ∈ orderedEdges G,
    piLamStoppedFourierDensity μ hα hα2 1 (rootExtend x q.1 - rootExtend x q.2)) * ·)
  calc
    (∏ j, ∏ q ∈ s with v q = j, (inner ℝ (u q) (x j)) ^ (a q)) =
        ∏ j, ∏ q ∈ s with v q = j, (inner ℝ (u q) (x (v q))) ^ (a q) := by
      apply Finset.prod_congr rfl
      intro j hj
      apply Finset.prod_congr rfl
      intro q hq
      rw [(Finset.mem_filter.mp hq).2]
    _ = _ := Finset.prod_fiberwise s v (fun q => inner ℝ (u q) (x (v q)) ^ (a q))

end PercLib.CriticalLRP.LevyAnalysis

open PercLib.CriticalLRP.TreeRecurrence
#print axioms PercLib.CriticalLRP.TreeRecurrence.incidenceLinearMap_injective
#print axioms PercLib.CriticalLRP.TreeRecurrence.incidenceLinearEquiv
open PercLib.CriticalLRP.LevyAnalysis
#print axioms integrable_inner_pow_of_mgf_nhd
#print axioms integrable_finset_clm_pow_of_mgf_nhd
#print axioms exists_mgf_nhd_measure_pi
#print axioms exists_mgf_nhd_withDensity_pi
#print axioms integrable_tree_diagram_of_mgf
#print axioms integrable_exp_mul_piOneStoppedFourierDensity
#print axioms integrable_piOneStoppedFourierDensity_tree_diagram
#print axioms integrable_piOneStoppedFourierDensity_spatialIntegrand
