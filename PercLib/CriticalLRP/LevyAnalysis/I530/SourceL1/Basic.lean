/-
Integration source:
`.ultramath/smx9xhkmx/m6/src/PercLib/CriticalLRP/LevyAnalysis/I530/SourceL1/Basic.lean`.
Production base: 02feb43807cc159ad3ae2fb37bae8b8dfab7a480; Lean 4.35.0.
Remaining source/maths inputs stay explicit at their conditional scope.
-/

module

public import PercLib.CriticalLRP.LevyAnalysis.I530.SourceAssembly.Replacement

/-!
# Spatial `L¹` consequences for the arbitrary-source stable kernel

The theorems here use the literal `sourceModelRadius` cutoff.  The final
weighted differentiation theorem has exactly two analytic predecessors: the
unweighted spatial `L¹` difference-quotient limit and nonnegativity of the
cutoff difference quotients.  Neither is inferred from the MGF identity.
-/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.unusedSectionVars false

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter ProbabilityTheory WithLp
open scoped ENNReal NNReal Topology Pointwise BigOperators RealInnerProductSpace
open scoped MatrixOrder Convolution

namespace PercLib.CriticalLRP.LevyAnalysis.I530.SourceAssembly

open PercLib.CriticalLRP.Orchestration
open PercLib.CriticalLRP.LevyAnalysis
open PercLib.CriticalLRP.LevyAnalysis.I535
open PercLib.CriticalLRP.LevyAnalysis.I535.SourceSpace
open PercLib.CriticalLRP.TreeRecurrence

section Source

variable (M : SourceModelData) [Nonempty (Fin M.d)]
local notation "E" => EuclideanSpace ℝ (Fin M.d)

/-- The analytic source stopped kernel is nonnegative at every positive cutoff. -/
theorem stableScaledKappaEReal_nonneg (hα2 : M.α < 2) (lam : ℝ) (x : E) :
    0 ≤ stableScaledKappaEReal M.S M.hα hα2 lam x := by
  exact ENNReal.toReal_nonneg

/-- The literal source-ball replacement is nonnegative. -/
theorem sourceStableReplacement_nonneg (hα2 : M.α < 2) (x : E) :
    0 ≤ sourceStableReplacement M hα2 x := by
  apply conv_nonneg
  · apply conv_nonneg
    · intro y
      exact stableScaledKappaEReal_nonneg M hα2 1 y
    · intro y
      unfold sourceBallIndicator
      split_ifs <;> norm_num
  · intro y
    exact stableScaledKappaEReal_nonneg M hα2 1 y

/-- Exponentially weighted integrability at every positive cutoff in the
actual scaled MGF domain. -/
theorem integrable_exp_mul_stableScaledKappaEReal (hα2 : M.α < 2)
    {lam : ℝ} (hlam : 0 < lam) (u : E)
    (hu : levyCoshPsi (sourceModelPiOne M) (lam • u) < 1) :
    Integrable (fun x => stableScaledKappaEReal M.S M.hα hα2 lam x *
      Real.exp (inner ℝ x u)) := by
  apply integrable_of_integral_pos
    (c := lam ^ M.α * (1 - levyCoshPsi (sourceModelPiOne M) (lam • u))⁻¹)
  · exact mul_pos (Real.rpow_pos_of_pos hlam _)
      (inv_pos.mpr (by linarith))
  · exact integral_exp_stableScaledKappaEReal M hα2 hlam u hu

/-- Unweighted integrability at every positive cutoff. -/
theorem integrable_stableScaledKappaEReal (hα2 : M.α < 2)
    {lam : ℝ} (hlam : 0 < lam) :
    Integrable (stableScaledKappaEReal M.S M.hα hα2 lam) := by
  have hzero : levyCoshPsi (sourceModelPiOne M) (lam • (0 : E)) < 1 := by
    simp [levyCoshPsi_zero]
  simpa using integrable_exp_mul_stableScaledKappaEReal M hα2 hlam 0 hzero

/-- Exponentially weighted integrability of the literal source replacement. -/
theorem integrable_exp_mul_sourceStableReplacement (hα2 : M.α < 2) {u : E}
    (hu : levyCoshPsi (sourceModelPiOne M) u < 1) :
    Integrable (fun x => sourceStableReplacement M hα2 x *
      Real.exp (inner ℝ x u)) := by
  apply integrable_of_integral_pos
    (c := (1 + sourceBallCoshDefect M (innerSL ℝ u)) *
      (1 - levyCoshPsi (sourceModelPiOne M) u)⁻¹ ^ 2)
  · have hB : 0 ≤ sourceBallCoshDefect M (innerSL ℝ u) := by
      exact integral_nonneg fun _ => cosh_sub_one_nonneg' _
    exact mul_pos (by linarith) (pow_pos (inv_pos.mpr (by linarith)) 2)
  · exact integral_sourceStableReplacement_exp M hα2 hu

/-- Dominated-convergence continuity for the cosh exponent of a measure with
bounded Euclidean support and finite second moment. -/
theorem continuous_integral_cosh_of_bounded_support (Pi : Measure E)
    (hInt : Integrable (fun x : E => ‖x‖ ^ 2) Pi)
    {C : ℝ} (hC : 0 < C) (hsupp : ∀ᵐ x ∂Pi, ‖x‖ ≤ C) :
    Continuous fun u : E => ∫ x, (Real.cosh (inner ℝ x u) - 1) ∂Pi := by
  rw [continuous_iff_continuousAt]
  intro u₀
  let B : ℝ := ‖u₀‖ + 1
  let A : ℝ := C * B
  have hB : 0 < B := by dsimp [B]; positivity
  have hA : 0 < A := mul_pos hC hB
  refine tendsto_integral_filter_of_dominated_convergence
    (bound := fun x : E => (B ^ 2 * Real.exp A) * ‖x‖ ^ 2) ?_ ?_ ?_ ?_
  · filter_upwards with u
    exact (by fun_prop : AEStronglyMeasurable
      (fun x : E => Real.cosh (inner ℝ x u) - 1) Pi)
  · filter_upwards [Metric.ball_mem_nhds u₀ one_pos] with u hu
    have huM : ‖u‖ ≤ B := by
      have h1 : ‖u - u₀‖ < 1 := by simpa [dist_eq_norm] using hu
      calc
        ‖u‖ = ‖u₀ + (u - u₀)‖ := by rw [add_sub_cancel]
        _ ≤ ‖u₀‖ + ‖u - u₀‖ := norm_add_le _ _
        _ ≤ B := by dsimp [B]; linarith
    filter_upwards [hsupp] with x hx
    have hinner : |inner ℝ x u| ≤ A := by
      calc
        |inner ℝ x u| ≤ ‖x‖ * ‖u‖ := abs_real_inner_le_norm x u
        _ ≤ C * B := mul_le_mul hx huM (norm_nonneg _) hC.le
        _ = A := rfl
    have h1 : Real.cosh (inner ℝ x u) - 1 ≤
        (inner ℝ x u) ^ 2 * Real.exp |inner ℝ x u| := cosh_sub_one_le_sq_mul_exp _
    have h2 : Real.exp |inner ℝ x u| ≤ Real.exp A := Real.exp_le_exp.mpr hinner
    have h3 : (inner ℝ x u) ^ 2 ≤ B ^ 2 * ‖x‖ ^ 2 := by
      have h4 : |inner ℝ x u| ≤ ‖x‖ * ‖u‖ := abs_real_inner_le_norm x u
      have hsq := pow_le_pow_left₀ (abs_nonneg (inner ℝ x u)) h4 2
      have huSq := pow_le_pow_left₀ (norm_nonneg u) huM 2
      calc
        (inner ℝ x u) ^ 2 = |inner ℝ x u| ^ 2 := (sq_abs _).symm
        _ ≤ (‖x‖ * ‖u‖) ^ 2 := hsq
        _ = ‖x‖ ^ 2 * ‖u‖ ^ 2 := by ring
        _ ≤ ‖x‖ ^ 2 * B ^ 2 :=
          mul_le_mul_of_nonneg_left huSq (sq_nonneg _)
        _ = B ^ 2 * ‖x‖ ^ 2 := by ring
    have hnn : (0 : ℝ) ≤ Real.cosh (inner ℝ x u) - 1 := cosh_sub_one_nonneg' _
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    calc
      Real.cosh (inner ℝ x u) - 1 ≤
          (inner ℝ x u) ^ 2 * Real.exp |inner ℝ x u| := h1
      _ ≤ (B ^ 2 * ‖x‖ ^ 2) * Real.exp A := by
        exact mul_le_mul h3 h2 (Real.exp_pos _).le (by positivity)
      _ = (B ^ 2 * Real.exp A) * ‖x‖ ^ 2 := by ring
  · exact hInt.const_mul (B ^ 2 * Real.exp A)
  · filter_upwards with x
    exact (by fun_prop : Continuous fun u : E =>
      Real.cosh (inner ℝ x u) - 1).tendsto u₀

/-- The actual source cosh exponent is continuous on the Euclidean carrier. -/
theorem continuous_levyCoshPsi_sourceModel (hα2 : M.α < 2) :
    Continuous fun u : E => levyCoshPsi (sourceModelPiOne M) u := by
  obtain ⟨C, hC, hsupp⟩ := SourcePositive.exists_sourceModelPiOne_norm_bound M
  have hInt := SourcePositive.integrable_norm_sq_sourceModelPiOne M hα2
  have hEq : (fun u : E => levyCoshPsi (sourceModelPiOne M) u) =
      fun u => ∫ x, (Real.cosh (inner ℝ x u) - 1) ∂(sourceModelPiOne M) := by
    funext u
    exact SourcePositive.CompactSupport.levyCoshPsi_eq_integral
      (sourceModelPiOne M) u
      (SourcePositive.CompactSupport.integrable_cosh_sub_one
        (sourceModelPiOne M) hsupp hInt u)
  rw [hEq]
  exact continuous_integral_cosh_of_bounded_support M (sourceModelPiOne M) hInt hC hsupp

/-- The source MGF domain is a neighbourhood of the origin. -/
theorem nhds_setOf_sourceModel_levyCoshPsi_lt_one (hα2 : M.α < 2) :
    {u : E | levyCoshPsi (sourceModelPiOne M) u < 1} ∈ 𝓝 0 := by
  apply (isOpen_lt (continuous_levyCoshPsi_sourceModel M hα2)
    continuous_const).mem_nhds
  simp [levyCoshPsi_zero]

/-- The scaled MGF domain is a neighbourhood of unit cutoff along every ray. -/
theorem eventually_levyCoshPsi_sourceModel_smul_lt_one (hα2 : M.α < 2) {u : E}
    (hu : levyCoshPsi (sourceModelPiOne M) u < 1) :
    ∀ᶠ lam in 𝓝 (1 : ℝ), levyCoshPsi (sourceModelPiOne M) (lam • u) < 1 := by
  have hc := (hasDerivAt_levyCoshPsi_sourceModel_ray M hα2 u).continuousAt
  exact hc.eventually (isOpen_Iio.mem_nhds (by simpa using hu))

/-- **Weighted spatial differentiation from the two genuine missing spatial
inputs.**  The unweighted `L¹` limit and ratio nonnegativity upgrade the
arbitrary-source MGF derivative to an exponentially weighted `L¹` limit.
No pointwise derivative, neighbourhood dominant, or tree recurrence is
assumed. -/
theorem tendsto_integral_norm_sourceRatio_mul_exp_sub_of_l1
    (hα2 : M.α < 2) {u : E}
    (hu : levyCoshPsi (sourceModelPiOne M) u < 1)
    (hbase : Tendsto (fun lam => ∫ x : E,
      ‖(stableScaledKappaEReal M.S M.hα hα2 lam x -
        stableScaledKappaEReal M.S M.hα hα2 1 x) / (lam - 1) -
        M.α * sourceStableReplacement M hα2 x‖)
      (𝓝[≠] 1) (𝓝 0))
    (hratio : ∀ {lam : ℝ}, 0 < lam → lam ≠ 1 → ∀ᵐ x : E ∂volume,
      0 ≤ (stableScaledKappaEReal M.S M.hα hα2 lam x -
        stableScaledKappaEReal M.S M.hα hα2 1 x) / (lam - 1)) :
    Tendsto (fun lam => ∫ x : E,
      ‖((stableScaledKappaEReal M.S M.hα hα2 lam x -
          stableScaledKappaEReal M.S M.hα hα2 1 x) / (lam - 1)) *
          Real.exp (inner ℝ x u) -
        (M.α * sourceStableReplacement M hα2 x) *
          Real.exp (inner ℝ x u)‖)
      (𝓝[≠] 1) (𝓝 0) := by
  let K : ℝ → E → ℝ := stableScaledKappaEReal M.S M.hα hα2
  let R : E → ℝ := sourceStableReplacement M hα2
  let m : ℝ → ℝ := fun l => ∫ x, K l x * Real.exp (inner ℝ x u)
  let F : ℝ → E → ℝ := fun l x =>
    ((K l x - K 1 x) / (l - 1)) * Real.exp (inner ℝ x u)
  let G : E → ℝ := fun x => (M.α * R x) * Real.exp (inner ℝ x u)
  change Tendsto (fun l => ∫ x, ‖F l x - G x‖) (𝓝[≠] 1) (𝓝 0)
  have hKi (l : ℝ) (hl : 0 < l)
      (hlu : levyCoshPsi (sourceModelPiOne M) (l • u) < 1) :
      Integrable (fun x => K l x * Real.exp (inner ℝ x u)) volume := by
    exact integrable_exp_mul_stableScaledKappaEReal M hα2 hl u hlu
  have hRi : Integrable R volume := by
    have hz : levyCoshPsi (sourceModelPiOne M) (0 : E) < 1 := by
      simp [levyCoshPsi_zero]
    simpa [R] using integrable_exp_mul_sourceStableReplacement M hα2 hz
  have hGui : Integrable (fun x => R x * Real.exp (inner ℝ x u)) volume := by
    exact integrable_exp_mul_sourceStableReplacement M hα2 hu
  have hGi : Integrable G volume := by
    exact (hGui.const_mul M.α).congr (ae_of_all _ fun x => by
      dsimp [G]
      ring)
  have hG0 : ∀ᵐ x : E ∂volume, 0 ≤ G x := by
    filter_upwards with x
    exact mul_nonneg (mul_nonneg M.hα.le (sourceStableReplacement_nonneg M hα2 x))
      (Real.exp_pos _).le
  have hmass : Tendsto (fun l => slope m 1 l) (𝓝[≠] 1) (𝓝 (∫ x, G x)) := by
    have hd := (hasDerivAt_integral_exp_eq_alpha_sourceReplacement M hα2 hu).tendsto_slope
    have hrep := integral_sourceStableReplacement_exp M hα2 hu
    rw [hrep] at hd
    have hGmass : (∫ x, G x) = M.α *
        ((1 + sourceBallCoshDefect M (innerSL ℝ u)) *
          (1 - levyCoshPsi (sourceModelPiOne M) u)⁻¹ ^ 2) := by
      calc
        (∫ x, G x) = M.α * ∫ x, R x * Real.exp (inner ℝ x u) := by
          simp_rw [G, mul_assoc]
          exact integral_const_mul _ _
        _ = _ := by rw [hrep]
    change Tendsto (slope m 1) (𝓝[≠] 1) (𝓝 (∫ x, G x))
    rw [hGmass]
    simpa only [mul_assoc] using hd
  have hbase' : Tendsto (fun l => ∫ x : E,
      ‖(K l x - K 1 x) / (l - 1) - M.α * R x‖) (𝓝[≠] 1) (𝓝 0) := hbase
  apply tendsto_of_seq_tendsto
  intro l hl
  have hpos : ∀ᶠ n in atTop, 0 < l n :=
    hl.eventually (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one))
  have hne : ∀ᶠ n in atTop, l n ≠ 1 := hl.eventually self_mem_nhdsWithin
  have hul : ∀ᶠ n in atTop, levyCoshPsi (sourceModelPiOne M) (l n • u) < 1 :=
    hl.eventually (mem_nhdsWithin_of_mem_nhds
      (eventually_levyCoshPsi_sourceModel_smul_lt_one M hα2 hu))
  have hratio_int : ∀ᶠ n in atTop, Integrable (fun x =>
      (K (l n) x - K 1 x) / (l n - 1)) volume := by
    filter_upwards [hpos] with n hn
    have hsub := (integrable_stableScaledKappaEReal M hα2 hn).sub
      (integrable_stableScaledKappaEReal M hα2 one_pos)
    exact (hsub.const_mul (l n - 1)⁻¹).congr (ae_of_all _ fun x => by
      simp only [Pi.sub_apply, K]
      ring)
  have hmeasure : TendstoInMeasure volume (fun n x =>
      (K (l n) x - K 1 x) / (l n - 1)) atTop (fun x => M.α * R x) := by
    apply tendstoInMeasure_of_integral_norm_sub_tendsto hratio_int (hRi.const_mul M.α)
    exact hbase'.comp hl
  have hmass' : Tendsto (fun n => ∫ x, F (l n) x) atTop (𝓝 (∫ x, G x)) := by
    apply hmass.comp hl |>.congr'
    filter_upwards [hpos, hul] with n hn hnu
    have hKn := integrable_exp_mul_stableScaledKappaEReal M hα2 hn u hnu
    have hK1 := hKi 1 one_pos (by simpa using hu)
    dsimp only [Function.comp_apply]
    change slope m 1 (l n) = ∫ x, F (l n) x
    rw [slope_def_field]
    have hcongr : (fun x => F (l n) x) = fun x =>
        (K (l n) x * Real.exp (inner ℝ x u) - K 1 x * Real.exp (inner ℝ x u)) *
          (l n - 1)⁻¹ := by
      funext x
      dsimp [F]
      ring
    rw [hcongr, integral_mul_const, integral_sub hKn hK1]
    simp only [m, div_eq_mul_inv]
    rfl
  change Tendsto (fun n => ∫ x, ‖F (l n) x - G x‖) atTop (𝓝 0)
  apply tendsto_of_subseq_tendsto
  intro ns hns
  have hmns := hmeasure.comp hns
  obtain ⟨ms, hms, hpoint⟩ := hmns.exists_seq_tendsto_ae
  refine ⟨ms, ?_⟩
  have hFint : ∀ᶠ n in atTop, Integrable (F (l (ns (ms n)))) volume := by
    have hp := hms.tendsto_atTop.eventually (hns.eventually hpos)
    have hu' := hms.tendsto_atTop.eventually (hns.eventually hul)
    filter_upwards [hp, hu'] with n hn hnu
    have h1 := hKi (l (ns (ms n))) hn hnu
    have h2 := hKi 1 one_pos (by simpa using hu)
    exact ((h1.sub h2).const_mul (l (ns (ms n)) - 1)⁻¹).congr
      (ae_of_all _ fun x => by dsimp [F]; ring)
  have hFmeas : ∀ᶠ n in atTop, AEStronglyMeasurable (F (l (ns (ms n)))) volume :=
    hFint.mono fun _ h => h.aestronglyMeasurable
  have hF0 : ∀ᶠ n in atTop, ∀ᵐ x : E ∂volume, 0 ≤ F (l (ns (ms n))) x := by
    have hp := hms.tendsto_atTop.eventually (hns.eventually hpos)
    have hn' := hms.tendsto_atTop.eventually (hns.eventually hne)
    filter_upwards [hp, hn'] with n hn hnn
    filter_upwards [hratio hn hnn] with x hx
    exact mul_nonneg hx (Real.exp_pos _).le
  have hpointW : ∀ᵐ x : E ∂volume, Tendsto (fun n => F (l (ns (ms n))) x)
      atTop (𝓝 (G x)) := by
    filter_upwards [hpoint] with x hx
    exact hx.mul_const (Real.exp (inner ℝ x u))
  have hmassW := (hmass'.comp hns).comp hms.tendsto_atTop
  exact tendsto_integral_norm_sub_of_nonneg_of_integral_tendsto
    hFmeas hFint hGi hF0 hG0 hpointW hmassW


/-- Exponentially weighted `L¹` differentiation of finite independent products.
The only spatial premises are the unweighted one-kernel `L¹` limit and the
nonnegativity of its cutoff ratios. -/
theorem tendsto_integral_norm_sourceIndependentProduct_mul_exp_of_l1
    {n : ℕ} (hα2 : M.α < 2)
    (hL1 : Tendsto (fun lam => ∫ x : E,
      ‖(stableScaledKappaEReal M.S M.hα hα2 lam x -
        stableScaledKappaEReal M.S M.hα hα2 1 x) / (lam - 1) -
        M.α * sourceStableReplacement M hα2 x‖) (𝓝[≠] 1) (𝓝 0))
    (hRatio : ∀ {lam : ℝ}, 0 < lam → lam ≠ 1 → ∀ᵐ x : E ∂volume,
      0 ≤ (stableScaledKappaEReal M.S M.hα hα2 lam x -
        stableScaledKappaEReal M.S M.hα hα2 1 x) / (lam - 1))
    (U : Fin n → E)
    (hU : ∀ i, levyCoshPsi (sourceModelPiOne M) (U i) < 1) :
    let K : ℝ → E → ℝ := stableScaledKappaEReal M.S M.hα hα2
    let R : E → ℝ := sourceStableReplacement M hα2
    Tendsto (fun l => ∫ z : Fin n → E,
      ‖stableIndependentProductSlope K l z * Real.exp (∑ i, inner ℝ (z i) (U i)) -
        stableIndependentProductDerivative (K 1) (fun x => M.α * R x) z *
          Real.exp (∑ i, inner ℝ (z i) (U i))‖ ∂(Measure.pi fun _ : Fin n => volume))
      (𝓝[≠] 1) (𝓝 0) := by
  classical
  dsimp only
  let K : ℝ → E → ℝ := stableScaledKappaEReal M.S M.hα hα2
  let R : E → ℝ := fun x => sourceStableReplacement M hα2 x
  let D : E → ℝ := fun x => M.α * R x
  let e : Fin n → E → ℝ := fun i x => Real.exp (inner ℝ x (U i))
  let W : (Fin n → E) → ℝ := fun z => Real.exp (∑ i, inner ℝ (z i) (U i))
  let m : Fin n → ℝ → ℝ := fun i l => ∫ x, K l x * e i x
  let b : Fin n → ℝ := fun i => M.α * (1 + sourceBallCoshDefect M
    (innerSL ℝ (U i))) * (1 - levyCoshPsi (sourceModelPiOne M) (U i))⁻¹ ^ 2
  let N : ℝ := ∑ j, b j * ∏ i ∈ Finset.univ.erase j, m i 1
  let F : ℝ → (Fin n → E) → ℝ := fun l z => stableIndependentProductSlope K l z * W z
  let G : (Fin n → E) → ℝ := fun z => stableIndependentProductDerivative (K 1) D z * W z
  let Φ : ℝ → ℝ := fun l => ∏ i, m i l
  change Tendsto (fun l => ∫ z, ‖F l z - G z‖ ∂(Measure.pi
      (fun _ : Fin n => volume))) (𝓝[≠] 1) (𝓝 0)
  have hW (z : Fin n → E) : W z = ∏ i, e i (z i) := by
    dsimp [W, e]
    exact Real.exp_sum Finset.univ (fun i => inner ℝ (z i) (U i))
  have hK1w (i : Fin n) : Integrable (fun x => K 1 x * e i x) volume := by
    have hu1 : levyCoshPsi (sourceModelPiOne M) ((1 : ℝ) • U i) < 1 := by
      simpa using hU i
    simpa only [K, e] using
      integrable_exp_mul_stableScaledKappaEReal M hα2 one_pos (U i) hu1
  have hKw (l : ℝ) (hl : 0 < l) (i : Fin n)
      (hlu : levyCoshPsi (sourceModelPiOne M) (l • U i) < 1) :
      Integrable (fun x => K l x * e i x) volume := by
    simpa only [K, e] using integrable_exp_mul_stableScaledKappaEReal M hα2 hl (U i) hlu
  have hDw (i : Fin n) : Integrable (fun x => D x * e i x) volume := by
    have h := integrable_exp_mul_sourceStableReplacement M hα2 (hU i)
    have hαm := h.const_mul M.α
    exact hαm.congr (ae_of_all _ fun x => by dsimp [D, R, e] at *; ring)
  have hDmass (i : Fin n) : (∫ x, D x * e i x) = b i := by
    have hrep := integral_sourceStableReplacement_exp M hα2 (hU i)
    calc
      (∫ x, D x * e i x) = M.α * ∫ x, R x * e i x := by
        simp_rw [D, mul_assoc]
        exact integral_const_mul _ _
      _ = b i := by
        dsimp only [R, e, b, K]
        rw [hrep]
        ring
  have hAint (l : ℝ) (hl : 0 < l)
      (hlU : ∀ i, levyCoshPsi (sourceModelPiOne M) (l • U i) < 1) :
      Integrable (fun z : Fin n → E => ∏ i, K l (z i) * e i (z i)) (Measure.pi
      (fun _ : Fin n => volume)) := by
    exact Integrable.fintype_prod (fun i => hKw l hl i (hlU i))
  have hA1int : Integrable (fun z : Fin n → E => ∏ i, K 1 (z i) * e i (z i)) (Measure.pi
      (fun _ : Fin n => volume)) := by
    exact Integrable.fintype_prod hK1w
  have hratio (l z) : F l z * 1 = F l z := mul_one _
  have hterm (j : Fin n) : (fun z : Fin n → E =>
      (D (z j) * ∏ i ∈ Finset.univ.erase j, K 1 (z i)) * W z) =
      (fun z => ∏ i, if i = j then D (z i) * e i (z i) else K 1 (z i) * e i (z i)) := by
    funext z
    let f : Fin n → ℝ := fun i =>
      if i = j then D (z i) * e i (z i) else K 1 (z i) * e i (z i)
    have hf : (∏ i, f i) = (D (z j) * e j (z j)) *
        ∏ i ∈ Finset.univ.erase j, K 1 (z i) * e i (z i) := by
      rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ j)]
      simp only [f, ite_true]
      congr 1
      apply Finset.prod_congr rfl
      intro i hi
      have hij : i ≠ j := Finset.ne_of_mem_erase hi
      simp [hij]
    rw [hW]
    change (D (z j) * ∏ i ∈ Finset.univ.erase j, K 1 (z i)) * (∏ i, e i (z i)) = ∏ i, f i
    rw [hf, Finset.prod_mul_distrib,
      ← Finset.mul_prod_erase Finset.univ (fun i => e i (z i)) (Finset.mem_univ j)]
    ring
  have hterm_int (j : Fin n) : Integrable (fun z : Fin n → E =>
      (D (z j) * ∏ i ∈ Finset.univ.erase j, K 1 (z i)) * W z) (Measure.pi
      (fun _ : Fin n => volume)) := by
    rw [hterm j]
    apply Integrable.fintype_prod
      (μ := fun _ : Fin n => (volume : Measure E))
      (f := fun i x => if i = j then D x * e i x else K 1 x * e i x)
    intro i
    by_cases hij : i = j
    · subst i
      simpa using hDw j
    · simpa [hij] using hK1w i
  have hGi : Integrable G (Measure.pi
      (fun _ : Fin n => volume)) := by
    change Integrable (fun z => stableIndependentProductDerivative (K 1) D z * W z) (Measure.pi
      (fun _ : Fin n => volume))
    simp only [stableIndependentProductDerivative, Finset.sum_mul]
    exact integrable_finsetSum Finset.univ (fun j _ => hterm_int j)
  have hG0 : ∀ᵐ z ∂(Measure.pi
      (fun _ : Fin n => volume)), 0 ≤ G z := by
    filter_upwards with z
    apply mul_nonneg _ (Real.exp_pos _).le
    rw [stableIndependentProductDerivative_eq_sum_prod_ite]
    apply Finset.sum_nonneg
    intro j _hj
    apply Finset.prod_nonneg
    intro i _hi
    by_cases hij : i = j
    · subst i
      simp only [ite_true, D, R]
      exact mul_nonneg M.hα.le (sourceStableReplacement_nonneg M hα2 _)
    · simp only [hij, ite_false, K]
      exact stableScaledKappaEReal_nonneg M hα2 1 _
  have hterm_mass (j : Fin n) :
      (∫ z, (D (z j) * ∏ i ∈ Finset.univ.erase j, K 1 (z i)) * W z ∂(Measure.pi
      (fun _ : Fin n => volume))) =
        b j * ∏ i ∈ Finset.univ.erase j, m i 1 := by
    rw [hterm j, MeasureTheory.integral_fintype_prod_eq_prod
      (μ := fun _ : Fin n => (volume : Measure E))
      (f := fun i x => if i = j then D x * e i x else K 1 x * e i x)]
    let c : Fin n → ℝ := fun i => if i = j then b i else m i 1
    calc
      (∏ i, ∫ x, if i = j then D x * e i x else K 1 x * e i x) = ∏ i, c i := by
        apply Finset.prod_congr rfl
        intro i _hi
        by_cases hij : i = j
        · subst i
          simp only [c, ite_true]
          rw [hDmass]
        · simp only [hij, ite_false, c, m]
      _ = b j * ∏ i ∈ Finset.univ.erase j, m i 1 := by
        rw [← Finset.mul_prod_erase Finset.univ c (Finset.mem_univ j)]
        simp only [c, ite_true]
        congr 1
        apply Finset.prod_congr rfl
        intro i hi
        have hij : i ≠ j := Finset.ne_of_mem_erase hi
        change (if i = j then b i else m i 1) = m i 1
        simp [hij]
  have hGmass : (∫ z, G z ∂(Measure.pi
      (fun _ : Fin n => volume))) = N := by
    change (∫ z, stableIndependentProductDerivative (K 1) D z * W z ∂(Measure.pi
      (fun _ : Fin n => volume))) = N
    simp only [stableIndependentProductDerivative, Finset.sum_mul]
    rw [MeasureTheory.integral_finsetSum (μ := (Measure.pi
      (fun _ : Fin n => volume))) Finset.univ (fun j _ => hterm_int j)]
    dsimp only [N]
    exact Finset.sum_congr rfl fun j _ => hterm_mass j
  have hdb (i : Fin n) : HasDerivAt (m i) (b i) 1 := by
    have hdi := hasDerivAt_integral_exp_eq_alpha_sourceReplacement M hα2 (hU i)
    rw [integral_sourceStableReplacement_exp M hα2 (hU i)] at hdi
    simpa only [m, b, K, e, mul_assoc] using hdi
  have hM : HasDerivAt Φ N 1 := by
    have h := HasDerivAt.fun_finsetProd (u := Finset.univ)
      (f := fun i l => m i l) (f' := b) (fun i _ => hdb i)
    have hcoef : (∑ i, (∏ j ∈ Finset.univ.erase i, m j 1) • b i) = N := by
      dsimp only [N]
      apply Finset.sum_congr rfl
      intro j _hj
      simp only [smul_eq_mul]
      ring
    rw [hcoef] at h
    simpa only [Φ] using h
  have hmass : Tendsto (slope Φ 1) (𝓝[≠] 1) (𝓝 N) := hM.tendsto_slope
  have hpos : ∀ᶠ l in 𝓝[≠] (1 : ℝ), 0 < l :=
    nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)
  have hlU : ∀ᶠ l in 𝓝[≠] (1 : ℝ), ∀ i,
      levyCoshPsi (sourceModelPiOne M) (l • U i) < 1 := by
    apply Filter.eventually_all.2
    intro i
    exact nhdsWithin_le_nhds
      (eventually_levyCoshPsi_sourceModel_smul_lt_one M hα2 (hU i))
  have hraw (l : ℝ) (z : Fin n → E) : F l z =
      ((∏ i, K l (z i) * e i (z i)) - (∏ i, K 1 (z i) * e i (z i))) / (l - 1) := by
    dsimp only [F, stableIndependentProductSlope]
    rw [hW]
    simp_rw [Finset.prod_mul_distrib]
    ring
  have hFint : ∀ᶠ l in 𝓝[≠] (1 : ℝ), Integrable (F l) (Measure.pi
      (fun _ : Fin n => volume)) := by
    filter_upwards [hpos, hlU] with l hl hlUi
    have h := ((hAint l hl hlUi).sub hA1int).mul_const (l - 1)⁻¹
    exact h.congr (ae_of_all _ fun z => by
      rw [hraw]
      simp only [Pi.sub_apply]
      ring)
  have hmass_eq : ∀ᶠ l in 𝓝[≠] (1 : ℝ), (∫ z, F l z ∂(Measure.pi
      (fun _ : Fin n => volume))) = slope Φ 1 l := by
    filter_upwards [hpos, hlU] with l hl hlUi
    have hI := hAint l hl hlUi
    rw [show F l = fun z =>
      ((∏ i, K l (z i) * e i (z i)) - (∏ i, K 1 (z i) * e i (z i))) / (l - 1)
      from funext (hraw l)]
    simp_rw [div_eq_mul_inv]
    rw [MeasureTheory.integral_mul_const, MeasureTheory.integral_sub hI hA1int]
    have hpl : (∫ z, ∏ i, K l (z i) * e i (z i) ∂(Measure.pi
      (fun _ : Fin n => volume))) = ∏ i, m i l := by
      exact MeasureTheory.integral_fintype_prod_eq_prod
        (μ := fun _ : Fin n => (volume : Measure E))
        (f := fun i x => K l x * e i x)
    have hp1 : (∫ z, ∏ i, K 1 (z i) * e i (z i) ∂(Measure.pi
      (fun _ : Fin n => volume))) = ∏ i, m i 1 := by
      exact MeasureTheory.integral_fintype_prod_eq_prod
        (μ := fun _ : Fin n => (volume : Measure E))
        (f := fun i x => K 1 x * e i x)
    rw [hpl, hp1]
    simp only [Φ, m, slope_def_field]
    ring
  have hmass' : Tendsto (fun l => ∫ z, F l z ∂(Measure.pi
      (fun _ : Fin n => volume))) (𝓝[≠] 1) (𝓝 (∫ z, G z ∂(Measure.pi
      (fun _ : Fin n => volume)))) := by
    rw [hGmass]
    apply hmass.congr'
    exact hmass_eq.mono fun _ h => h.symm
  have hbase : Tendsto (fun l => ∫ x : E,
      ‖(K l x - K 1 x) / (l - 1) - D x‖) (𝓝[≠] 1) (𝓝 0) := by
    exact hL1
  have hRi : Integrable R volume := by
    have hC0 : levyCoshPsi (sourceModelPiOne M) (0 : E) < 1 := by
      rw [levyCoshPsi_zero]
      norm_num
    simpa [R] using integrable_exp_mul_sourceStableReplacement M hα2 hC0
  apply tendsto_of_seq_tendsto
  intro l hl
  have hp : ∀ᶠ n in atTop, 0 < l n := hl.eventually hpos
  have hn : ∀ᶠ n in atTop, l n ≠ 1 := hl.eventually self_mem_nhdsWithin
  have hlu : ∀ᶠ n in atTop, ∀ i,
      levyCoshPsi (sourceModelPiOne M) (l n • U i) < 1 := hl.eventually hlU
  have hFseq : ∀ᶠ q in atTop, Integrable (F (l q)) (Measure.pi
      (fun _ : Fin n => volume)) := hl.eventually hFint
  have hratio_int : ∀ᶠ n in atTop, Integrable (fun x =>
      (K (l n) x - K 1 x) / (l n - 1)) volume := by
    filter_upwards [hp] with n hn'
    have hsub := (integrable_stableScaledKappaEReal M hα2 hn').sub
      (integrable_stableScaledKappaEReal M hα2 one_pos)
    exact (hsub.const_mul (l n - 1)⁻¹).congr (ae_of_all _ fun x => by
      simp only [Pi.sub_apply, K]
      ring)
  have hmeasure : TendstoInMeasure volume (fun n x =>
      (K (l n) x - K 1 x) / (l n - 1)) atTop D := by
    apply tendstoInMeasure_of_integral_norm_sub_tendsto hratio_int (hRi.const_mul M.α)
    exact hbase.comp hl
  have hmass_seq : Tendsto (fun q => ∫ z, F (l q) z ∂(Measure.pi
      (fun _ : Fin n => volume))) atTop (𝓝 (∫ z, G z ∂(Measure.pi
      (fun _ : Fin n => volume)))) :=
    hmass'.comp hl
  change Tendsto (fun q => ∫ z, ‖F (l q) z - G z‖ ∂(Measure.pi
      (fun _ : Fin n => volume))) atTop (𝓝 0)
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨ms, hms, hpoint⟩ := (hmeasure.comp hns).exists_seq_tendsto_ae
  refine ⟨ms, ?_⟩
  let L : ℕ → ℝ := fun q => l (ns (ms q))
  have hp' := hms.tendsto_atTop.eventually (hns.eventually hp)
  have hn' := hms.tendsto_atTop.eventually (hns.eventually hn)
  have hlu' := hms.tendsto_atTop.eventually (hns.eventually hlu)
  have hFint' : ∀ᶠ q in atTop, Integrable (F (L q)) (Measure.pi
      (fun _ : Fin n => volume)) := by
    exact hms.tendsto_atTop.eventually (hns.eventually hFseq)
  have hFmeas : ∀ᶠ q in atTop, AEStronglyMeasurable (F (L q)) (Measure.pi
      (fun _ : Fin n => volume)) :=
    hFint'.mono fun _ h => h.aestronglyMeasurable
  have hF0 : ∀ᶠ q in atTop, ∀ᵐ z ∂(Measure.pi
      (fun _ : Fin n => volume)), 0 ≤ F (L q) z := by
    filter_upwards [hp', hn'] with q hln hln1
    have hc : ∀ᵐ z : Fin n → E ∂(Measure.pi
      (fun _ : Fin n => volume)), ∀ i,
        0 ≤ (K (L q) (z i) - K 1 (z i)) / (L q - 1) := by
      apply Filter.eventually_all.2
      intro i
      exact (Measure.tendsto_eval_ae_ae
        (μ := fun _ : Fin n => (volume : Measure E)) (i := i)).eventually
        (hRatio hln hln1)
    filter_upwards [hc] with z hz
    apply mul_nonneg _ (Real.exp_pos _).le
    rw [stableIndependentProductSlope_eq_sum]
    apply Finset.sum_nonneg
    intro j _hj
    apply Finset.prod_nonneg
    intro i _hi
    by_cases hij : i = j
    · subst i
      simp only [ite_true]
      exact hz j
    · by_cases hij' : i < j
      · simp only [hij, hij', ite_false, ite_true, K]
        exact stableScaledKappaEReal_nonneg M hα2 1 _
      · simp only [hij, hij', ite_false, K]
        exact stableScaledKappaEReal_nonneg M hα2 (L q) _
  have hL : Tendsto L atTop (𝓝 1) :=
    ((hl.mono_right nhdsWithin_le_nhds).comp hns).comp hms.tendsto_atTop
  have hpointAll : ∀ᵐ z : Fin n → E ∂(Measure.pi
      (fun _ : Fin n => volume)), ∀ i,
      Tendsto (fun q => (K (L q) (z i) - K 1 (z i)) / (L q - 1)) atTop (𝓝 (D (z i))) := by
    apply Filter.eventually_all.2
    intro i
    exact (Measure.tendsto_eval_ae_ae
      (μ := fun _ : Fin n => (volume : Measure E)) (i := i)).eventually hpoint
  have hpointW : ∀ᵐ z ∂(Measure.pi
      (fun _ : Fin n => volume)), Tendsto (fun q => F (L q) z) atTop (𝓝 (G z)) := by
    filter_upwards [hpointAll] with z hz
    have hKlim (i : Fin n) : Tendsto (fun q => K (L q) (z i)) atTop (𝓝 (K 1 (z i))) := by
      have heq : ∀ᶠ q in atTop, K 1 (z i) + (L q - 1) *
          ((K (L q) (z i) - K 1 (z i)) / (L q - 1)) = K (L q) (z i) := by
        filter_upwards [hn'] with q hn1
        have hn0 : L q - 1 ≠ 0 := sub_ne_zero.mpr hn1
        field_simp [hn0]
        ring
      have ht := (tendsto_const_nhds (x := K 1 (z i))).add ((hL.sub_const 1).mul (hz i))
      have ht' : Tendsto (fun q => K 1 (z i) + (L q - 1) *
          ((K (L q) (z i) - K 1 (z i)) / (L q - 1))) atTop (𝓝 (K 1 (z i))) := by
        simpa using ht
      exact ht'.congr' heq
    have hprod (j : Fin n) : Tendsto (fun q => ∏ i : Fin n,
        (if i = j then (K (L q) (z i) - K 1 (z i)) / (L q - 1)
          else if i < j then K 1 (z i) else K (L q) (z i))) atTop
        (𝓝 (∏ i : Fin n, if i = j then D (z i) else K 1 (z i))) := by
      apply tendsto_finsetProd Finset.univ
      intro i _hi
      by_cases hij : i = j
      · simpa [hij] using hz i
      · by_cases hij' : i < j
        · simp [hij, hij']
        · simpa [hij, hij'] using hKlim i
    have hsum := tendsto_finsetSum Finset.univ (fun j _ => hprod j)
    have hfun : Tendsto (fun q => stableIndependentProductSlope K (L q) z) atTop
        (𝓝 (stableIndependentProductDerivative (K 1) D z)) := by
      simp_rw [stableIndependentProductSlope_eq_sum]
      rw [stableIndependentProductDerivative_eq_sum_prod_ite]
      exact hsum
    exact hfun.mul_const (W z)
  have hmassW := (hmass_seq.comp hns).comp hms.tendsto_atTop
  exact tendsto_integral_norm_sub_of_nonneg_of_integral_tendsto
    hFmeas hFint' hGi hF0 hG0 hpointW hmassW



/-- Spatial measurability at every fixed cutoff. -/
theorem measurable_stableScaledKappaEReal (hα2 : M.α < 2) (lam : ℝ) :
    Measurable (stableScaledKappaEReal M.S M.hα hα2 lam) := by
  unfold stableScaledKappaEReal stableScaledKappaEJointDensity
  exact (measurable_const.mul
    ((measurable_stableKappaEJointDensity M.S M.hα hα2).comp
      (by fun_prop : Measurable fun x : E => lam⁻¹ • x))).ennreal_toReal

/-- Measurability of the source-ball indicator on the Euclidean carrier. -/
theorem measurable_sourceBallIndicator :
    Measurable (sourceBallIndicator M) := by
  unfold sourceBallIndicator
  exact Measurable.ite
    (measurableSet_le (sourceModelRadius_continuous M).measurable measurable_const)
    measurable_const measurable_const

/-- Measurability of the literal source replacement. -/
theorem measurable_sourceStableReplacement (hα2 : M.α < 2) :
    Measurable (sourceStableReplacement M hα2) := by
  apply measurable_conv
  · apply measurable_conv
    · exact measurable_stableScaledKappaEReal M hα2 1
    · exact measurable_sourceBallIndicator M
  · exact measurable_stableScaledKappaEReal M hα2 1


/-- Weighted integrability of the original independent-product difference quotient. -/
theorem integrable_sourceIndependentProductSlope_mul_exp
    {n : ℕ} (hα2 : M.α < 2) {l : ℝ} (hl : 0 < l)
    (U : Fin n → E)
    (hU : ∀ i, levyCoshPsi (sourceModelPiOne M) (U i) < 1)
    (hlU : ∀ i, levyCoshPsi (sourceModelPiOne M) (l • U i) < 1) :
    let K : ℝ → E → ℝ := stableScaledKappaEReal M.S M.hα hα2
    Integrable (fun z : Fin n → E => stableIndependentProductSlope K l z *
      Real.exp (∑ i, inner ℝ (z i) (U i)))
      (Measure.pi fun _ : Fin n => volume) := by
  classical
  dsimp only
  let K : ℝ → E → ℝ := stableScaledKappaEReal M.S M.hα hα2
  let e : Fin n → E → ℝ := fun i x => Real.exp (inner ℝ x (U i))
  let W : (Fin n → E) → ℝ := fun z => Real.exp (∑ i, inner ℝ (z i) (U i))
  have hW (z : Fin n → E) : W z = ∏ i, e i (z i) := by
    dsimp [W, e]
    exact Real.exp_sum Finset.univ (fun i => inner ℝ (z i) (U i))
  have hw (i : Fin n) (t : ℝ) (ht : 0 < t)
      (htU : levyCoshPsi (sourceModelPiOne M) (t • U i) < 1) :
      Integrable (fun x => K t x * e i x) volume := by
    simpa only [K, e] using
      integrable_exp_mul_stableScaledKappaEReal M hα2 ht (U i) htU
  have hAl : Integrable (fun z : Fin n → E => ∏ i, K l (z i) * e i (z i))
      (Measure.pi fun _ : Fin n => volume) := by
    exact Integrable.fintype_prod (fun i => hw i l hl (hlU i))
  have hA1 : Integrable (fun z : Fin n → E => ∏ i, K 1 (z i) * e i (z i))
      (Measure.pi fun _ : Fin n => volume) := by
    apply Integrable.fintype_prod
      (μ := fun _ : Fin n => (volume : Measure E))
      (f := fun i x => K 1 x * e i x)
    intro i
    exact hw i 1 one_pos (by simpa using hU i)
  have hraw (z : Fin n → E) : stableIndependentProductSlope K l z * W z =
      ((∏ i, K l (z i) * e i (z i)) - (∏ i, K 1 (z i) * e i (z i))) / (l - 1) := by
    unfold stableIndependentProductSlope
    rw [hW]
    simp_rw [Finset.prod_mul_distrib]
    ring
  change Integrable (fun z => stableIndependentProductSlope K l z * W z)
    (Measure.pi fun _ : Fin n => volume)
  exact ((hAl.sub hA1).mul_const (l - 1)⁻¹).congr (ae_of_all _ fun z => by
    change ((∏ i, K l (z i) * e i (z i)) - (∏ i, K 1 (z i) * e i (z i))) *
      (l - 1)⁻¹ = stableIndependentProductSlope K l z * W z
    rw [hraw]
    ring)



/-- Weighted integrability of the independent-product replacement sum. -/
theorem integrable_sourceIndependentProductDerivative_mul_exp
    {n : ℕ} (hα2 : M.α < 2)
    (U : Fin n → E) (hU : ∀ i, levyCoshPsi (sourceModelPiOne M) (U i) < 1) :
    let K : ℝ → E → ℝ := stableScaledKappaEReal M.S M.hα hα2
    let R : E → ℝ := sourceStableReplacement M hα2
    Integrable (fun z : Fin n → E =>
      stableIndependentProductDerivative (K 1) (fun x => M.α * R x) z *
        Real.exp (∑ i, inner ℝ (z i) (U i)))
      (Measure.pi fun _ : Fin n => volume) := by
  classical
  dsimp only
  let K : ℝ → E → ℝ := stableScaledKappaEReal M.S M.hα hα2
  let R : E → ℝ := fun x => sourceStableReplacement M hα2 x
  let D : E → ℝ := fun x => M.α * R x
  let e : Fin n → E → ℝ := fun i x => Real.exp (inner ℝ x (U i))
  let W : (Fin n → E) → ℝ := fun z => Real.exp (∑ i, inner ℝ (z i) (U i))
  have hW (z : Fin n → E) : W z = ∏ i, e i (z i) := by
    dsimp [W, e]
    exact Real.exp_sum Finset.univ (fun i => inner ℝ (z i) (U i))
  have hK1w (i : Fin n) : Integrable (fun x => K 1 x * e i x) volume := by
    have hu1 : levyCoshPsi (sourceModelPiOne M) ((1 : ℝ) • U i) < 1 := by
      simpa using hU i
    simpa only [K, e] using
      integrable_exp_mul_stableScaledKappaEReal M hα2 one_pos (U i) hu1
  have hDw (i : Fin n) : Integrable (fun x => D x * e i x) volume := by
    have h := integrable_exp_mul_sourceStableReplacement M hα2 (hU i)
    exact (h.const_mul M.α).congr (ae_of_all _ fun x => by
      dsimp only [D, R]
      ring)
  have hweighted (j : Fin n) (z : Fin n → E) :
      (∏ i, if i = j then D (z i) else K 1 (z i)) * W z =
        ∏ i, if i = j then D (z i) * e i (z i) else K 1 (z i) * e i (z i) := by
    rw [hW]
    calc
      (∏ i, if i = j then D (z i) else K 1 (z i)) * (∏ i, e i (z i)) =
          ∏ i, (if i = j then D (z i) else K 1 (z i)) * e i (z i) :=
        Finset.prod_mul_distrib.symm
      _ = _ := by
        apply Finset.prod_congr rfl
        intro i _hi
        by_cases hij : i = j <;> simp [hij]
  change Integrable (fun z => stableIndependentProductDerivative (K 1) D z * W z)
    (Measure.pi fun _ : Fin n => volume)
  simp_rw [stableIndependentProductDerivative_eq_sum_prod_ite, Finset.sum_mul]
  apply integrable_finsetSum Finset.univ
  intro j _hj
  have hprod : Integrable (fun z : Fin n → E =>
      ∏ i, if i = j then D (z i) * e i (z i) else K 1 (z i) * e i (z i))
      (Measure.pi fun _ : Fin n => volume) := by
    apply Integrable.fintype_prod
      (μ := fun _ : Fin n => (volume : Measure E))
      (f := fun i x => if i = j then D x * e i x else K 1 x * e i x)
    intro i
    by_cases hij : i = j
    · subst i
      simpa using hDw j
    · simpa [hij] using hK1w i
  exact hprod.congr (ae_of_all _ fun z => (hweighted j z).symm)


/-- A common positive scale for every sign-separated source direction. -/
lemma exists_sourceLinearSignDirections_mgf {n : ℕ} {τ : Type*} [DecidableEq τ]
    (hα2 : M.α < 2) (s : Finset τ)
    (w : τ → PiLp 2 (fun _ : Fin n => E)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ s.powerset, ∀ i,
      levyCoshPsi (sourceModelPiOne M)
        ((δ • stableLinearSignDirection s w t).ofLp i) < 1 := by
  classical
  let C : E → ℝ := fun x => levyCoshPsi (sourceModelPiOne M) x
  have hsmall : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ t ∈ s.powerset, ∀ i,
      C ((δ • stableLinearSignDirection s w t).ofLp i) < 1 := by
    rw [Finset.eventually_all]
    intro t _ht
    apply Filter.eventually_all.2
    intro i
    have hcont : ContinuousAt
        (fun δ : ℝ => C ((δ • stableLinearSignDirection s w t).ofLp i)) 0 := by
      exact (continuous_levyCoshPsi_sourceModel M hα2).continuousAt.comp (by fun_prop)
    have hzero : levyCoshPsi (sourceModelPiOne M) (0 : E) < 1 := by
      rw [levyCoshPsi_zero]
      norm_num
    exact hcont.eventually (isOpen_Iio.mem_nhds (by simpa [C] using hzero))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hsmall
  refine ⟨ε / 2, half_pos hε, fun t ht i => (hball ?_) t ht i⟩
  rw [mem_ball_zero_iff, Real.norm_of_nonneg (half_pos hε).le]
  linarith


/-- General continuous-linear-form monomial differentiation of independent
products, from the genuine one-kernel spatial predecessors. -/
theorem tendsto_integral_norm_sourceIndependentProduct_mul_linearMonomial_of_l1
    {n : ℕ} {τ : Type*} (hα2 : M.α < 2)
    (hL1 : Tendsto (fun lam => ∫ x : E,
      ‖(stableScaledKappaEReal M.S M.hα hα2 lam x -
        stableScaledKappaEReal M.S M.hα hα2 1 x) / (lam - 1) -
        M.α * sourceStableReplacement M hα2 x‖) (𝓝[≠] 1) (𝓝 0))
    (hRatio : ∀ {lam : ℝ}, 0 < lam → lam ≠ 1 → ∀ᵐ x : E ∂volume,
      0 ≤ (stableScaledKappaEReal M.S M.hα hα2 lam x -
        stableScaledKappaEReal M.S M.hα hα2 1 x) / (lam - 1))
    (s : Finset τ) (L : τ → StrongDual ℝ (PiLp 2 (fun _ : Fin n => E)))
    (a : τ → ℕ) :
    let K : ℝ → E → ℝ := stableScaledKappaEReal M.S M.hα hα2
    let R : E → ℝ := sourceStableReplacement M hα2
    Tendsto (fun l => ∫ z : Fin n → E,
      ‖(stableIndependentProductSlope K l z -
          stableIndependentProductDerivative (K 1) (fun x => M.α * R x) z) *
        (∏ q ∈ s, (L q (WithLp.toLp 2 z)) ^ (a q))‖
      ∂(Measure.pi fun _ : Fin n => volume)) (𝓝[≠] 1) (𝓝 0) := by
  classical
  dsimp only
  let w : τ → PiLp 2 (fun _ : Fin n => E) := fun q =>
    (InnerProductSpace.toDual ℝ _).symm (L q)
  have hL (q : τ) (z : Fin n → E) :
      L q (WithLp.toLp 2 z) = inner ℝ (w q) (WithLp.toLp 2 z) := by
    exact InnerProductSpace.toDual_symm_apply.symm
  obtain ⟨δ, hδ, hsmall⟩ := exists_sourceLinearSignDirections_mgf M hα2 s w
  let K : ℝ → E → ℝ := stableScaledKappaEReal M.S M.hα hα2
  let R : E → ℝ := fun x => sourceStableReplacement M hα2 x
  let D : E → ℝ := fun x => M.α * R x
  let P : (Fin n → E) → ℝ := fun z =>
    ∏ q ∈ s, (inner ℝ (w q) (WithLp.toLp 2 z)) ^ (a q)
  let H : ℝ → (Fin n → E) → ℝ := fun l z =>
    stableIndependentProductSlope K l z - stableIndependentProductDerivative (K 1) D z
  let V : Finset τ → Fin n → E := fun t i => (δ • stableLinearSignDirection s w t).ofLp i
  let W : Finset τ → (Fin n → E) → ℝ := fun t z => Real.exp (∑ i, inner ℝ (z i) (V t i))
  let C : τ → ℝ := fun q => ((a q : ℝ) / δ) ^ (a q : ℝ)
  let Q : ℝ := ∏ q ∈ s, C q
  let A : ℝ → ℝ := fun l => ∑ t ∈ s.powerset, Q *
    ∫ z, ‖H l z * W t z‖ ∂(Measure.pi fun _ : Fin n => volume)
  simp_rw [hL]
  change Tendsto (fun l => ∫ z, ‖H l z * P z‖ ∂(Measure.pi fun _ : Fin n => volume))
    (𝓝[≠] 1) (𝓝 0)
  have hC (q : τ) : 0 ≤ C q := Real.rpow_nonneg
    (div_nonneg (Nat.cast_nonneg _) hδ.le) _
  have hQ : 0 ≤ Q := Finset.prod_nonneg fun q _ => hC q
  have hexp (t : Finset τ) (ht : t ∈ s.powerset) :
      Tendsto (fun l => ∫ z, ‖H l z * W t z‖ ∂(Measure.pi fun _ : Fin n => volume))
        (𝓝[≠] 1) (𝓝 0) := by
    have h := tendsto_integral_norm_sourceIndependentProduct_mul_exp_of_l1
      M hα2 hL1 hRatio (V t) (hsmall t ht)
    apply h.congr'
    filter_upwards with l
    apply integral_congr_ae
    filter_upwards with z
    congr 1
    dsimp only [H, W]
    ring
  have hA : Tendsto A (𝓝[≠] 1) (𝓝 0) := by
    have hsum := tendsto_finsetSum s.powerset (fun t ht => (hexp t ht).const_mul Q)
    simpa only [A, mul_zero, Finset.sum_const_zero] using hsum
  have hpos : ∀ᶠ l in 𝓝[≠] (1 : ℝ), 0 < l :=
    nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)
  have hlV (t : Finset τ) (ht : t ∈ s.powerset) : ∀ᶠ l in 𝓝[≠] (1 : ℝ), ∀ i,
      levyCoshPsi (sourceModelPiOne M) (l • V t i) < 1 := by
    apply Filter.eventually_all.2
    intro i
    exact nhdsWithin_le_nhds
      (eventually_levyCoshPsi_sourceModel_smul_lt_one M hα2 (hsmall t ht i))
  have hexpInt (l : ℝ) (hl : 0 < l) (t : Finset τ) (ht : t ∈ s.powerset)
      (hlVt : ∀ i, levyCoshPsi (sourceModelPiOne M) (l • V t i) < 1) :
      Integrable (fun z => ‖H l z * W t z‖) (Measure.pi fun _ : Fin n => volume) := by
    have h1 := integrable_sourceIndependentProductSlope_mul_exp M hα2 hl (V t)
      (hsmall t ht) hlVt
    have h2 := integrable_sourceIndependentProductDerivative_mul_exp M hα2 (V t)
      (hsmall t ht)
    exact (h1.sub h2).norm.congr (ae_of_all _ fun z => by
      dsimp only [H, W]
      simp only [Pi.sub_apply, K, R, D]
      congr 1
      ring)
  have hmainMeas (l : ℝ) (hl : 0 < l) :
      AEStronglyMeasurable (fun z => H l z * P z) (Measure.pi fun _ : Fin n => volume) := by
    have hKl : Measurable (K l) := measurable_stableScaledKappaEReal M hα2 l
    have hK1 : Measurable (K 1) := measurable_stableScaledKappaEReal M hα2 1
    have hDm : Measurable D := by
      exact (measurable_sourceStableReplacement M hα2).const_mul M.α
    have hprodK (t : ℝ) (htm : Measurable (K t)) :
        Measurable (fun z : Fin n → E => ∏ i, K t (z i)) := by
      apply Finset.measurable_prod
      intro i _hi
      exact htm.comp (measurable_pi_apply i)
    have hslope : Measurable (fun z : Fin n → E => stableIndependentProductSlope K l z) := by
      unfold stableIndependentProductSlope
      exact ((hprodK l hKl).sub (hprodK 1 hK1)).div_const (l - 1)
    have hderiv : Measurable (fun z : Fin n → E =>
        stableIndependentProductDerivative (K 1) D z) := by
      unfold stableIndependentProductDerivative
      apply Finset.measurable_sum
      intro j _hj
      apply Measurable.mul
      · exact hDm.comp (measurable_pi_apply j)
      · apply Finset.measurable_prod
        intro i _hi
        exact hK1.comp (measurable_pi_apply i)
    apply Measurable.aestronglyMeasurable
    apply Measurable.mul
    · exact hslope.sub hderiv
    · dsimp only [P]
      fun_prop
  have hatom (q : τ) (z : Fin n → E) :
      ‖(inner ℝ (w q) (WithLp.toLp 2 z)) ^ (a q)‖ ≤ C q *
        (Real.exp (δ * inner ℝ (w q) (WithLp.toLp 2 z)) +
          Real.exp (-δ * inner ℝ (w q) (WithLp.toLp 2 z))) := by
    have h := ProbabilityTheory.rpow_abs_le_mul_max_exp_of_pos
      (inner ℝ (w q) (WithLp.toLp 2 z)) (p := (a q : ℝ)) (t := δ) (by positivity) hδ
    rw [Real.rpow_natCast, Real.rpow_natCast] at h
    calc
      ‖(inner ℝ (w q) (WithLp.toLp 2 z)) ^ (a q)‖ =
          |inner ℝ (w q) (WithLp.toLp 2 z)| ^ (a q) := by
        rw [norm_pow, Real.norm_eq_abs]
      _ ≤ C q * max (Real.exp (δ * inner ℝ (w q) (WithLp.toLp 2 z)))
          (Real.exp (-δ * inner ℝ (w q) (WithLp.toLp 2 z))) := by
        simpa only [C, Real.rpow_natCast] using h
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (hC q)
        exact max_le (le_add_of_nonneg_right (Real.exp_pos _).le)
          (le_add_of_nonneg_left (Real.exp_pos _).le)
  have hPbound (z : Fin n → E) : ‖P z‖ ≤ Q * ∑ t ∈ s.powerset, W t z := by
    calc
      ‖P z‖ = ∏ q ∈ s, ‖(inner ℝ (w q) (WithLp.toLp 2 z)) ^ (a q)‖ := by
        dsimp only [P]
        exact norm_prod s (fun q => (inner ℝ (w q) (WithLp.toLp 2 z)) ^ (a q))
      _ ≤ ∏ q ∈ s, C q * (Real.exp (δ * inner ℝ (w q) (WithLp.toLp 2 z)) +
          Real.exp (-δ * inner ℝ (w q) (WithLp.toLp 2 z))) := by
        exact stable_prod_le_prod_of_nonneg s (fun q _ => norm_nonneg _) (fun q _ => hatom q z)
      _ = Q * ∏ q ∈ s, (Real.exp (δ * inner ℝ (w q) (WithLp.toLp 2 z)) +
          Real.exp (-δ * inner ℝ (w q) (WithLp.toLp 2 z))) := by
        dsimp only [Q]
        rw [Finset.prod_mul_distrib]
      _ = Q * ∑ t ∈ s.powerset, W t z := by
        rw [Finset.prod_add]
        congr 1
        apply Finset.sum_congr rfl
        intro t ht
        dsimp only [W, V]
        rw [stable_product_inner_coords]
        exact stableLinearSignDirection_exp s w t δ (WithLp.toLp 2 z)
  have hpoint (l : ℝ) (z : Fin n → E) :
      ‖H l z * P z‖ ≤ ∑ t ∈ s.powerset, Q * ‖H l z * W t z‖ := by
    calc
      ‖H l z * P z‖ = ‖H l z‖ * ‖P z‖ := norm_mul _ _
      _ ≤ ‖H l z‖ * (Q * ∑ t ∈ s.powerset, W t z) :=
        mul_le_mul_of_nonneg_left (hPbound z) (norm_nonneg _)
      _ = Q * ∑ t ∈ s.powerset, ‖H l z‖ * W t z := by
        simp_rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t _ht
        ring
      _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t _ht
        congr 1
        rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hcompare (l : ℝ) (hl : 0 < l)
      (hlAll : ∀ t ∈ s.powerset, ∀ i,
        levyCoshPsi (sourceModelPiOne M) (l • V t i) < 1) :
      (∫ z, ‖H l z * P z‖ ∂(Measure.pi fun _ : Fin n => volume)) ≤ A l := by
    have hmajorInt : Integrable (fun z => ∑ t ∈ s.powerset, Q * ‖H l z * W t z‖)
        (Measure.pi fun _ : Fin n => volume) := by
      apply integrable_finsetSum
      intro t ht
      exact (hexpInt l hl t ht (hlAll t ht)).const_mul Q
    have hmainInt : Integrable (fun z => ‖H l z * P z‖)
        (Measure.pi fun _ : Fin n => volume) := by
      apply hmajorInt.mono' (hmainMeas l hl).norm
      filter_upwards with z
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact hpoint l z
    have hle : (∫ z, ‖H l z * P z‖ ∂(Measure.pi fun _ : Fin n => volume)) ≤
        ∫ z, ∑ t ∈ s.powerset, Q * ‖H l z * W t z‖
          ∂(Measure.pi fun _ : Fin n => volume) :=
      integral_mono hmainInt hmajorInt (hpoint l)
    calc
      (∫ z, ‖H l z * P z‖ ∂(Measure.pi fun _ : Fin n => volume)) ≤
          ∫ z, ∑ t ∈ s.powerset, Q * ‖H l z * W t z‖
            ∂(Measure.pi fun _ : Fin n => volume) := hle
      _ = A l := by
        dsimp only [A]
        rw [MeasureTheory.integral_finsetSum (μ := Measure.pi fun _ : Fin n => volume)
          s.powerset (fun t ht => (hexpInt l hl t ht (hlAll t ht)).const_mul Q)]
        apply Finset.sum_congr rfl
        intro t _ht
        rw [MeasureTheory.integral_const_mul]
  have hlAllEvent : ∀ᶠ l in 𝓝[≠] (1 : ℝ), ∀ t ∈ s.powerset, ∀ i,
      levyCoshPsi (sourceModelPiOne M) (l • V t i) < 1 := by
    rw [Finset.eventually_all]
    intro t ht
    exact hlV t ht
  apply squeeze_zero' (Eventually.of_forall fun l => integral_nonneg fun z => norm_nonneg _)
    _ hA
  filter_upwards [hpos, hlAllEvent] with l hl hlAll
  exact hcompare l hl hlAll


/-- Differentiation of every ordered-tree spatial diagram for the actual
arbitrary-source stable stopped density, conditional only on its one-kernel
unweighted `L¹` limit and ratio nonnegativity. -/
theorem hasDerivAt_parametricIntegral_sourceStable_tree_of_l1
    {k : ℕ} {G : SimpleGraph (Fin (k + 1))} (hG : G.IsTree)
    (hα2 : M.α < 2)
    (hL1 : Tendsto (fun lam => ∫ x : E,
      ‖(stableScaledKappaEReal M.S M.hα hα2 lam x -
        stableScaledKappaEReal M.S M.hα hα2 1 x) / (lam - 1) -
        M.α * sourceStableReplacement M hα2 x‖) (𝓝[≠] 1) (𝓝 0))
    (hRatio : ∀ {lam : ℝ}, 0 < lam → lam ≠ 1 → ∀ᵐ x : E ∂volume,
      0 ≤ (stableScaledKappaEReal M.S M.hα hα2 lam x -
        stableScaledKappaEReal M.S M.hα hα2 1 x) / (lam - 1))
    {τ : Type*} (s : Finset τ) (v : τ → Fin k) (u : τ → E) (a : τ → ℕ) :
    let K : ℝ → E → ℝ := stableScaledKappaEReal M.S M.hα hα2
    let R : E → ℝ := sourceStableReplacement M hα2
    let P : Fin k → E → ℝ := vertexMonomial s v u a
    HasDerivAt (parametricIntegral G K P (Measure.pi fun _ : Fin k => volume))
      (∑ q ∈ orderedEdges G, ∫ x,
        parametricReplacedIntegrand G K (fun _ => fun y => M.α * R y) P q 1 x
          ∂(Measure.pi fun _ : Fin k => volume)) 1 := by
  classical
  dsimp only
  let K : ℝ → E → ℝ := stableScaledKappaEReal M.S M.hα hα2
  let R : E → ℝ := fun x => sourceStableReplacement M hα2 x
  let D : E → ℝ := fun y => M.α * R y
  let P : Fin k → E → ℝ := vertexMonomial s v u a
  let ρ : Measure (Fin k → E) := Measure.pi fun _ => volume
  let e := orderedEdgesFinEquiv hG
  let J : (Fin k → E) ≃ₗ[ℝ] (Fin k → E) := incidenceLinearEquiv hG.connected e
  let Jc : (Fin k → E) ≃L[ℝ] (Fin k → E) := J.toContinuousLinearEquiv
  let L := stableTreeAtomCLM hG v u
  let F : ℝ → (Fin k → E) → ℝ := fun l x => parametricIntegrand G K P l x
  let Gd : (Fin k → E) → ℝ := fun x =>
    ∑ q ∈ orderedEdges G, parametricReplacedIntegrand G K (fun _ => D) P q 1 x
  let H : ℝ → (Fin k → E) → ℝ := fun l x => (F l x - F 1 x) / (l - 1) - Gd x
  let Z : ℝ → (Fin k → E) → ℝ := fun l z =>
    (stableIndependentProductSlope K l z - stableIndependentProductDerivative (K 1) D z) *
      ∏ q ∈ s, (L q (WithLp.toLp 2 z)) ^ (a q)
  have hL (q : τ) (z : Fin k → E) : L q (WithLp.toLp 2 z) = inner ℝ (u q) (J.symm z (v q)) := by
    exact stableTreeAtomCLM_apply hG v u q z
  have hFint (l : ℝ) (hl : 0 < l) : Integrable (F l) ρ := by
    let Dmg : Set E := {w | levyCoshPsi (sourceModelPiOne M) (l • w) < 1}
    have hDmg : Dmg ∈ 𝓝 0 := by
      have hc : ContinuousAt (fun w : E => levyCoshPsi (sourceModelPiOne M) (l • w)) 0 :=
        (continuous_levyCoshPsi_sourceModel M hα2).continuousAt.comp (by fun_prop)
      have hzero : levyCoshPsi (sourceModelPiOne M) (l • (0 : E)) < 1 := by
        simp [levyCoshPsi_zero]
      exact hc (isOpen_Iio.mem_nhds (by simpa [Dmg] using hzero))
    have hfam := integrable_tree_diagram_family hG e (fun _ => K l)
      (fun _ => measurable_stableScaledKappaEReal M hα2 l)
      (fun _ x => stableScaledKappaEReal_nonneg M hα2 l x)
      Dmg hDmg (fun w hw _ =>
        integrable_exp_mul_stableScaledKappaEReal M hα2 hl w hw) s v u a
    refine hfam.congr (ae_of_all _ fun x => ?_)
    dsimp only [F, P]
    unfold parametricIntegrand
    rw [stable_prod_vertexMonomial s v u a x]
  have hRint : ∀ q ∈ orderedEdges G,
      Integrable (parametricReplacedIntegrand G K (fun _ => D) P q 1) ρ := by
    intro q hq
    have h0 := integrable_replacedIntegrand_of_mgf_prod hG
      (measurable_stableScaledKappaEReal M hα2 1)
      (stableScaledKappaEReal_nonneg M hα2 1)
      (measurable_sourceStableReplacement M hα2)
      (sourceStableReplacement_nonneg M hα2)
      {w | levyCoshPsi (sourceModelPiOne M) w < 1}
      (nhds_setOf_sourceModel_levyCoshPsi_lt_one M hα2)
      (fun w hw => integrable_exp_mul_sourceStableKernel M hα2 w hw)
      (fun w hw => integrable_exp_mul_sourceStableReplacement M hα2 hw)
      hq s v u a
    exact (h0.const_mul M.α).congr (ae_of_all _ fun x => by
      dsimp only [D, R, K, P]
      unfold parametricReplacedIntegrand replacedIntegrand vertexMonomial
      ring)
  have hF1 : Integrable (F 1) ρ := hFint 1 one_pos
  have hGd : Integrable Gd ρ := by
    exact integrable_finsetSum (μ := ρ) (orderedEdges G) hRint
  have hZ : Tendsto (fun l => ∫ z, ‖Z l z‖ ∂ρ) (𝓝[≠] 1) (𝓝 0) := by
    simpa only [Z, K, R, D, ρ] using
      tendsto_integral_norm_sourceIndependentProduct_mul_linearMonomial_of_l1
      M hα2 hL1 hRatio s L a
  have hpoint (l : ℝ) (z : Fin k → E) : Z l z = H l (J.symm z) := by
    dsimp only [Z, H, F, Gd, P]
    rw [stableIndependentProductDerivative_comp_incidence hG]
    simp only [stableIndependentProductSlope, parametricIntegrand,
      parametricReplacedIntegrand]
    simp_rw [hL]
    rw [← stable_tree_kernelProduct_comp_incidence hG (K l) z,
      ← stable_tree_kernelProduct_comp_incidence hG (K 1) z,
      ← stable_prod_vertexMonomial s v u a (J.symm z)]
    simp only [e, J]
    ring_nf
    simp only [Finset.sum_mul]
    ring
  let _ : ρ.IsAddHaarMeasure := by
    dsimp only [ρ]
    exact { lt_top_of_isCompact := fun _ hK => IsCompact.measure_lt_top hK }
  let c : ℝ≥0∞ := ENNReal.ofReal |(LinearMap.det (J.symm : (Fin k → E) →ₗ[ℝ]
    (Fin k → E)))⁻¹|
  let cR : ℝ := c.toReal
  have hdet : LinearMap.det (J.symm : (Fin k → E) →ₗ[ℝ] (Fin k → E)) ≠ 0 :=
    J.symm.isUnit_det'.ne_zero
  have hcpos : 0 < c := ENNReal.ofReal_pos.mpr (abs_pos.mpr (inv_ne_zero hdet))
  have hctop : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hcR : cR = |(LinearMap.det (J.symm : (Fin k → E) →ₗ[ℝ]
      (Fin k → E)))⁻¹| := by
    dsimp only [cR, c]
    exact ENNReal.toReal_ofReal (abs_nonneg _)
  have hcR0 : cR ≠ 0 := by
    rw [hcR]
    exact abs_ne_zero.mpr (inv_ne_zero hdet)
  have hmap : Measure.map (Jc.symm : (Fin k → E) → (Fin k → E)) ρ = c • ρ := by
    change Measure.map (J.symm : (Fin k → E) →ₗ[ℝ] (Fin k → E)) ρ = c • ρ
    exact Measure.map_linearMap_addHaar_eq_smul_addHaar ρ hdet
  have hscale {f : (Fin k → E) → ℝ} (hf : Integrable f ρ) : Integrable f (c • ρ) :=
    (integrable_smul_measure hcpos.ne' hctop).mpr hf
  have hIntEq : ∀ᶠ l in 𝓝[≠] (1 : ℝ), (∫ z, ‖Z l z‖ ∂ρ) =
      cR * ∫ x, ‖H l x‖ ∂ρ := by
    have hpos : ∀ᶠ l in 𝓝[≠] (1 : ℝ), 0 < l :=
      nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)
    filter_upwards [hpos] with l hl
    have hFl : Integrable (F l) (c • ρ) := hscale (hFint l hl)
    have hF1c : Integrable (F 1) (c • ρ) := hscale hF1
    have hDc : Integrable Gd (c • ρ) := hscale hGd
    have hdiv : Integrable (fun x => (F l x - F 1 x) / (l - 1)) (c • ρ) := by
      exact ((hFl.sub hF1c).const_mul (l - 1)⁻¹).congr (ae_of_all _ fun x => by
        simp only [Pi.sub_apply]
        ring)
    have hHc : Integrable (H l) (c • ρ) := hdiv.sub hDc
    have hHmc : AEStronglyMeasurable (fun x => ‖H l x‖)
        (Measure.map (Jc.symm : (Fin k → E) → (Fin k → E)) ρ) := by
      rw [hmap]
      exact hHc.norm.aestronglyMeasurable
    have hmapInt := MeasureTheory.integral_map
      (μ := ρ) (φ := (Jc.symm : (Fin k → E) → (Fin k → E)))
      (Jc.symm.continuous.measurable.aemeasurable) hHmc
    calc
      (∫ z, ‖Z l z‖ ∂ρ) = ∫ z, ‖H l (J.symm z)‖ ∂ρ := by
        apply integral_congr_ae
        filter_upwards with z
        rw [hpoint]
      _ = ∫ x, ‖H l x‖ ∂(Measure.map (Jc.symm : (Fin k → E) → (Fin k → E)) ρ) :=
        hmapInt.symm
      _ = ∫ x, ‖H l x‖ ∂(c • ρ) := by rw [hmap]
      _ = cR * ∫ x, ‖H l x‖ ∂ρ := by
        rw [MeasureTheory.integral_smul_measure]
        simp only [cR, smul_eq_mul]
  have hscaled : Tendsto (fun l => cR * ∫ x, ‖H l x‖ ∂ρ) (𝓝[≠] 1) (𝓝 0) := by
    apply hZ.congr'
    exact hIntEq
  have hlim : Tendsto (fun l => ∫ x, ‖H l x‖ ∂ρ) (𝓝[≠] 1) (𝓝 0) := by
    have hdiv := hscaled.const_mul cR⁻¹
    have hdiv0 := hdiv.congr' (by
      filter_upwards with l
      rw [← mul_assoc, inv_mul_cancel₀ hcR0, one_mul])
    simpa using hdiv0
  have hpos : ∀ᶠ l in 𝓝[≠] (1 : ℝ), 0 < l :=
    nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)
  have hFev : ∀ᶠ l in 𝓝[≠] (1 : ℝ), Integrable (F l) ρ := hpos.mono hFint
  have hderiv := hasDerivAt_integral_of_l1_slope ρ F Gd hFev hF1 hGd hlim
  rw [MeasureTheory.integral_finsetSum (μ := ρ) (orderedEdges G) hRint] at hderiv
  change HasDerivAt (fun l => ∫ x, F l x ∂ρ)
    (∑ q ∈ orderedEdges G, ∫ x, parametricReplacedIntegrand G K (fun _ => D) P q 1 x ∂ρ) 1
  exact hderiv


/-- **Conditional arbitrary-source stable recurrence (I.5.39).**  The residual
hypotheses are exactly the unweighted spatial `L¹` cutoff derivative and the
nonnegative cutoff ratios for the literal source kernel. -/
theorem sourceStable_tree_recurrence_of_l1
    {k : ℕ} {G : SimpleGraph (Fin (k + 1))} (hG : G.IsTree)
    (hα2 : M.α < 2)
    (hL1 : Tendsto (fun lam => ∫ x : E,
      ‖(stableScaledKappaEReal M.S M.hα hα2 lam x -
        stableScaledKappaEReal M.S M.hα hα2 1 x) / (lam - 1) -
        M.α * sourceStableReplacement M hα2 x‖) (𝓝[≠] 1) (𝓝 0))
    (hRatio : ∀ {lam : ℝ}, 0 < lam → lam ≠ 1 → ∀ᵐ x : E ∂volume,
      0 ≤ (stableScaledKappaEReal M.S M.hα hα2 lam x -
        stableScaledKappaEReal M.S M.hα hα2 1 x) / (lam - 1))
    {τ : Type*} (s : Finset τ) (v : τ → Fin k) (u : τ → E) (a : τ → ℕ)
    (p : ℕ) (hp : ∑ q ∈ s, a q = p) :
    let K : ℝ → E → ℝ := stableScaledKappaEReal M.S M.hα hα2
    let R : E → ℝ := sourceStableReplacement M hα2
    let P : Fin k → E → ℝ := vertexMonomial s v u a
    let ρ : Measure (Fin k → E) := Measure.pi fun _ => volume
    ((p : ℝ) + M.α * (k : ℝ)) * spatialIntegral G (K 1) P ρ =
      M.α * ∑ q ∈ orderedEdges G, replacedIntegral G (K 1) R P ρ q := by
  classical
  dsimp only
  let K : ℝ → E → ℝ := stableScaledKappaEReal M.S M.hα hα2
  let R : E → ℝ := fun x => sourceStableReplacement M hα2 x
  let D : E → ℝ := fun y => M.α * R y
  let P : Fin k → E → ℝ := vertexMonomial s v u a
  let ρ : Measure (Fin k → E) := Measure.pi fun _ => volume
  have hderiv := hasDerivAt_parametricIntegral_sourceStable_tree_of_l1
    M hG hα2 hL1 hRatio s v u a
  have hone : parametricIntegral G K P ρ 1 = spatialIntegral G (K 1) P ρ :=
    parametricIntegral_one_eq_spatialIntegral G K (K 1) P ρ rfl
  have hedge (q : Fin (k + 1) × Fin (k + 1)) :
      (∫ x, parametricReplacedIntegrand G K (fun _ => D) P q 1 x ∂ρ) =
        M.α * replacedIntegral G (K 1) R P ρ q := by
    apply parametricReplacedIntegral_one_eq G K (fun _ => D) (K 1) R P ρ q M.α rfl
    rfl
  have hsum : (∑ q ∈ orderedEdges G,
      ∫ x, parametricReplacedIntegrand G K (fun _ => D) P q 1 x ∂ρ) =
      M.α * ∑ q ∈ orderedEdges G, replacedIntegral G (K 1) R P ρ q := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => hedge q
  change HasDerivAt (parametricIntegral G K P ρ)
    (∑ q ∈ orderedEdges G,
      ∫ x, parametricReplacedIntegrand G K (fun _ => D) P q 1 x ∂ρ) 1 at hderiv
  rw [hsum] at hderiv
  have hscale : ∀ lam : ℝ, 0 < lam → spatialIntegral G (K 1) P ρ =
      lam ^ (-((p : ℝ) + M.α * (k : ℝ))) * parametricIntegral G K P ρ lam := by
    intro lam hlam
    exact spatialIntegral_stableSource_tree_scaling M.S hG M.hα hα2 s v u a p hp hlam
  rw [← hone] at hscale
  rw [← hone]
  exact recurrence_of_scaled_constant (parametricIntegral G K P ρ) _ _ hderiv hscale

/-- The finite Lévy gap between two ordered literal source cutoffs. -/
noncomputable def sourceLamGap (large small : ℝ) : Measure E :=
  volume.withDensity (fun x => cutoffDensity M.S M.α large x -
    cutoffDensity M.S M.α small x)

/-- Measurability of a source cutoff density. -/
theorem measurable_cutoffDensity (lam : ℝ) :
    Measurable (cutoffDensity M.S M.α lam) := by
  unfold cutoffDensity
  apply Measurable.ennreal_ofReal
  apply Measurable.mul measurable_const
  exact (measurable_rpow_const' _).comp (euclideanRadius_continuous M.S).measurable
    |>.sub measurable_const

/-- Ordered source cutoff densities are pointwise increasing. -/
theorem cutoffDensity_mono {small large : ℝ}
    (hsmall : 0 < small) (hsl : small ≤ large) (x : E) :
    cutoffDensity M.S M.α small x ≤ cutoffDensity M.S M.α large x := by
  have hd : (0 : ℝ) < (M.d : ℝ) := by exact_mod_cast M.hd
  have hα := M.hα
  let q : ℝ := -(M.d : ℝ) - M.α
  let c : ℝ := M.α / ((M.d : ℝ) + M.α)
  have hq : q < 0 := by dsimp [q]; linarith
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hp : large ^ q ≤ small ^ q :=
    Real.rpow_le_rpow_of_nonpos hsmall hsl hq.le
  change ENNReal.ofReal (c * (euclideanRadius M.S x ^ q - small ^ q)) ≤
    ENNReal.ofReal (c * (euclideanRadius M.S x ^ q - large ^ q))
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left hp _) hc

/-- The nested source gap and small cutoff sum to the large cutoff. -/
theorem sourceLamGap_add_piLamE {small large : ℝ}
    (hsmall : 0 < small) (_hlarge : 0 < large) (hsl : small ≤ large) :
    sourceLamGap M large small + piLamE M.S M.α small = piLamE M.S M.α large := by
  rw [piLamE_eq_withDensity M.S M.α small, piLamE_eq_withDensity M.S M.α large]
  unfold sourceLamGap
  rw [← withDensity_add_left
    (f := fun x => cutoffDensity M.S M.α large x - cutoffDensity M.S M.α small x)
    (g := cutoffDensity M.S M.α small)
    ((measurable_cutoffDensity M large).sub (measurable_cutoffDensity M small))]
  apply congrArg (fun f : E → ℝ≥0∞ => volume.withDensity f)
  funext x
  exact tsub_add_cancel_of_le (cutoffDensity_mono M hsmall hsl x)

/-- The nested gap and stable residual above the large cutoff sum to the
stable residual above the small cutoff. -/
theorem sourceLamGap_add_piGapE {small large : ℝ}
    (hsmall : 0 < small) (hlarge : 0 < large) (hsl : small ≤ large) :
    sourceLamGap M large small + piGapE M.S M.α large = piGapE M.S M.α small := by
  rw [piGapE_eq_withDensity M.S M.α small, piGapE_eq_withDensity M.S M.α large]
  unfold sourceLamGap
  rw [← withDensity_add_left
    (f := fun x => cutoffDensity M.S M.α large x - cutoffDensity M.S M.α small x)
    (g := gapDensity M.S M.α large)
    ((measurable_cutoffDensity M large).sub (measurable_cutoffDensity M small))]
  apply congrArg (fun f : E → ℝ≥0∞ => volume.withDensity f)
  funext x
  change (cutoffDensity M.S M.α large x - cutoffDensity M.S M.α small x) +
    (stableDensity M.S M.α x - cutoffDensity M.S M.α large x) = _
  rw [add_comm]
  apply tsub_add_tsub_cancel
  · unfold stableDensity cutoffDensity
    apply ENNReal.ofReal_le_ofReal
    have hd : (0 : ℝ) < (M.d : ℝ) := by exact_mod_cast M.hd
    have hα := M.hα
    have hc : 0 ≤ M.α / ((M.d : ℝ) + M.α) := by positivity
    have hp : large ^ (-(M.d : ℝ) - M.α) ≥ 0 := Real.rpow_nonneg hlarge.le _
    exact mul_le_mul_of_nonneg_left (by linarith) hc
  · exact cutoffDensity_mono M hsmall hsl x

/-- Finiteness of the nested source gap. -/
theorem sourceLamGap_isFiniteMeasure {small large : ℝ}
    (hsmall : 0 < small) (hlarge : 0 < large) (hsl : small ≤ large) :
    IsFiniteMeasure (sourceLamGap M large small) := by
  let _ : IsFiniteMeasure (piGapE M.S M.α small) :=
    piGapE_isFiniteMeasure M.S M.hα hsmall
  apply isFiniteMeasure_of_le (piGapE M.S M.α small)
  rw [← sourceLamGap_add_piGapE M hsmall hlarge hsl]
  exact Measure.le_add_right le_rfl

/-- Reflection symmetry of the nested source gap. -/
theorem sourceLamGap_symm (large small : ℝ) :
    Measure.map (fun x : E => -x) (sourceLamGap M large small) =
      sourceLamGap M large small := by
  apply map_neg_withDensity_even
  · intro x
    simp only [cutoffDensity, euclideanRadius_neg]
  · exact (measurable_cutoffDensity M large).sub (measurable_cutoffDensity M small)

/-- Lévy integrability of the nested gap follows from finite total mass. -/
theorem sourceLamGap_levy_measure {small large : ℝ}
    (hsmall : 0 < small) (hlarge : 0 < large) (hsl : small ≤ large) :
    ∫⁻ x, ENNReal.ofReal (min (‖x‖ ^ 2) 1) ∂(sourceLamGap M large small) ≠ ⊤ := by
  let _ : IsFiniteMeasure (sourceLamGap M large small) :=
    sourceLamGap_isFiniteMeasure M hsmall hlarge hsl
  refine ne_top_of_le_ne_top (measure_lt_top (sourceLamGap M large small) Set.univ).ne ?_
  calc
    (∫⁻ x, ENNReal.ofReal (min (‖x‖ ^ 2) 1) ∂(sourceLamGap M large small)) ≤
        ∫⁻ _x, (1 : ℝ≥0∞) ∂(sourceLamGap M large small) := by
      apply lintegral_mono
      intro x
      simpa only [ENNReal.ofReal_one] using
        ENNReal.ofReal_le_ofReal (min_le_right (‖x‖ ^ 2) (1 : ℝ))
    _ = sourceLamGap M large small Set.univ := lintegral_one

/-- The large-cutoff law is the nested compound-Poisson extra-jump law
convolved with the small-cutoff law. -/
theorem piLamE_eq_compoundPoisson_addConv_sourceLamGap
    (hα2 : M.α < 2) {small large : ℝ}
    (hsmall : 0 < small) (hlarge : 0 < large) (hsl : small ≤ large) (t : ℝ≥0) :
    (piLamETransition M.S M.hα hα2 (lam := large) t : Measure E) =
      addConv (compoundPoisson t (sourceLamGap M large small))
        (piLamETransition M.S M.hα hα2 (lam := small) t : Measure E) := by
  let _ : IsFiniteMeasure (sourceLamGap M large small) :=
    sourceLamGap_isFiniteMeasure M hsmall hlarge hsl
  let hL := piLamE_levy_measure M.S M.hα hα2 hlarge
  let hS := piLamE_levy_measure M.S M.hα hα2 hsmall
  let hG := sourceLamGap_levy_measure M hsmall hlarge hsl
  let canonical : ProbabilityMeasure E :=
    levyTransition (piLamE M.S M.α large) hL (piLamE_symm M.S M.α large) t
  have hcanonical : canonical = piLamETransition M.S M.hα hα2 (lam := large) t := by
    apply eq_piLamETransition_of_charFun M.S M.hα hα2 hlarge t canonical
    intro u
    exact charFun_levyTransition _ _ _ _ _
  have hsmallcan : (levyTransition (piLamE M.S M.α small) hS
      (piLamE_symm M.S M.α small) t : ProbabilityMeasure E) =
      piLamETransition M.S M.hα hα2 (lam := small) t := by
    apply eq_piLamETransition_of_charFun M.S M.hα hα2 hsmall t
    intro u
    exact charFun_levyTransition _ _ _ _ _
  rw [← hcanonical, ← hsmallcan]
  exact levyTransition_eq_addConv_compoundPoisson_of_split
    (piLamE M.S M.α large) (sourceLamGap M large small) (piLamE M.S M.α small)
    hL hG hS (piLamE_symm M.S M.α large) (sourceLamGap_symm M large small)
    (piLamE_symm M.S M.α small) (sourceLamGap_add_piLamE M hsmall hlarge hsl) t

/-- No-extra-jump comparison of ordered source-cutoff laws. -/
theorem noJump_piLamE_le_piLamE_of_le (hα2 : M.α < 2) {small large : ℝ}
    (hsmall : 0 < small) (hlarge : 0 < large) (hsl : small ≤ large) (t : ℝ≥0) :
    ENNReal.ofReal (Real.exp (-(t : ℝ) * (sourceLamGap M large small).real Set.univ)) •
      (piLamETransition M.S M.hα hα2 (lam := small) t : Measure E) ≤
    (piLamETransition M.S M.hα hα2 (lam := large) t : Measure E) := by
  let _ : IsFiniteMeasure (sourceLamGap M large small) :=
    sourceLamGap_isFiniteMeasure M hsmall hlarge hsl
  have hsplit := piLamE_eq_compoundPoisson_addConv_sourceLamGap
    M hα2 hsmall hlarge hsl t
  have hcp := compoundPoisson_eq_zeroAtom_add_restrict_compl_zero
    (volume : Measure E) t (sourceLamGap M large small)
    (withDensity_absolutelyContinuous volume _)
  rw [hsplit, addConv_eq_conv', hcp, Measure.add_conv, Measure.conv_smul_left,
    Measure.dirac_zero_conv]
  exact Measure.le_add_right le_rfl

/-- Exact mass bookkeeping for the nested source cutoff gap. -/
theorem rateLam_add_sourceLamGap_real_univ {small large : ℝ}
    (hsmall : 0 < small) (hlarge : 0 < large) (hsl : small ≤ large) :
    large ^ (-M.α) + (sourceLamGap M large small).real Set.univ = small ^ (-M.α) := by
  change large ^ (-M.α) + (sourceLamGap M large small Set.univ).toReal = small ^ (-M.α)
  let _ : IsFiniteMeasure (sourceLamGap M large small) :=
    sourceLamGap_isFiniteMeasure M hsmall hlarge hsl
  let _ : IsFiniteMeasure (piGapE M.S M.α large) := piGapE_isFiniteMeasure M.S M.hα hlarge
  let _ : IsFiniteMeasure (piGapE M.S M.α small) := piGapE_isFiniteMeasure M.S M.hα hsmall
  have h := congrArg (fun ν : Measure E => (ν Set.univ).toReal)
    (sourceLamGap_add_piGapE M hsmall hlarge hsl)
  rw [Measure.add_apply, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h
  rw [piGapE_univ M.S M.hα hlarge, piGapE_univ M.S M.hα hsmall,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hlarge.le _),
    ENNReal.toReal_ofReal (Real.rpow_nonneg hsmall.le _)] at h
  linarith

/-- Nested no-jump comparison for the jointly measurable source densities. -/
theorem noJump_piLamEJointDensity_le_of_le (hα2 : M.α < 2) {small large : ℝ}
    (hsmall : 0 < small) (hlarge : 0 < large) (hsl : small ≤ large)
    {t : ℝ} (ht : 0 < t) :
    ∀ᵐ x : E ∂volume,
      ENNReal.ofReal (Real.exp (-t * (sourceLamGap M large small).real Set.univ)) *
        piLamEJointDensity M.S M.hα hα2 (lam := small) t x ≤
      piLamEJointDensity M.S M.hα hα2 (lam := large) t x := by
  let q : ℝ := Real.exp (-t * (sourceLamGap M large small).real Set.univ)
  have hmeas := measurable_piLamEJointDensity_section M.S M.hα hα2 (lam := small) t
  have hl : volume.withDensity (fun x => ENNReal.ofReal q *
      piLamEJointDensity M.S M.hα hα2 (lam := small) t x) =
      ENNReal.ofReal q •
        (piLamETransition M.S M.hα hα2 (lam := small) t.toNNReal : Measure E) := by
    rw [show (fun x => ENNReal.ofReal q *
        piLamEJointDensity M.S M.hα hα2 (lam := small) t x) =
        ENNReal.ofReal q • piLamEJointDensity M.S M.hα hα2 (lam := small) t from rfl,
      withDensity_smul _ hmeas]
    exact congrArg (fun ν : Measure E => ENNReal.ofReal q • ν)
      (withDensity_piLamEJointDensity_of_pos M.S M.hα hα2 hsmall ht)
  have hm := noJump_piLamE_le_piLamE_of_le M hα2 hsmall hlarge hsl t.toNNReal
  rw [Real.coe_toNNReal _ ht.le, ← hl,
    ← withDensity_piLamEJointDensity_of_pos M.S M.hα hα2 hlarge ht] at hm
  apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite (measurable_const.mul hmeas)
  intro A hA hfin
  exact (withDensity_apply _ hA).symm.trans_le
    ((Measure.le_iff'.mp hm A).trans_eq (withDensity_apply _ hA))

/-- One-sided monotonicity of the killed source-cutoff joint densities. -/
theorem stableKilledETransitionJointDensity_mono_of_le
    (hα2 : M.α < 2) {small large : ℝ}
    (hsmall : 0 < small) (hlarge : 0 < large) (hsl : small ≤ large)
    {t : ℝ} (ht : 0 < t) :
    ∀ᵐ x : E ∂volume,
      stableKilledETransitionJointDensity M.S M.hα hα2 small t x ≤
        stableKilledETransitionJointDensity M.S M.hα hα2 large t x := by
  have h := noJump_piLamEJointDensity_le_of_le M hα2 hsmall hlarge hsl ht
  have hrate := rateLam_add_sourceLamGap_real_univ M hsmall hlarge hsl
  filter_upwards [h] with x hx
  let qL : ℝ := Real.exp (-(large ^ (-M.α) * t))
  let qG : ℝ := Real.exp (-t * (sourceLamGap M large small).real Set.univ)
  have hq : Real.exp (-(small ^ (-M.α) * t)) = qL * qG := by
    rw [← Real.exp_add]
    congr 1
    linear_combination t * hrate
  unfold stableKilledETransitionJointDensity
  rw [hq, ENNReal.ofReal_mul (Real.exp_pos _).le]
  calc
    (ENNReal.ofReal qL * ENNReal.ofReal qG) *
        piLamEJointDensity M.S M.hα hα2 (lam := small) t x =
        ENNReal.ofReal qL * (ENNReal.ofReal qG *
          piLamEJointDensity M.S M.hα hα2 (lam := small) t x) := by rw [mul_assoc]
    _ ≤ ENNReal.ofReal qL *
        piLamEJointDensity M.S M.hα hα2 (lam := large) t x :=
      mul_le_mul_of_nonneg_left hx (by simp)

/-- Joint measurability of the killed source-cutoff representative. -/
theorem measurable_stableKilledETransitionJointDensity (hα2 : M.α < 2) (lam : ℝ) :
    Measurable (Function.uncurry
      (stableKilledETransitionJointDensity M.S M.hα hα2 lam)) := by
  unfold stableKilledETransitionJointDensity
  exact (Real.continuous_exp.measurable.comp (by fun_prop)).ennreal_ofReal.mul
    (measurable_piLamEJointDensity M.S M.hα hα2)

/-- The normalized stopped source densities are ordered in the cutoff,
almost everywhere, after integration over the exact killed clock. -/
theorem stableScaledKappaEJointDensity_mono_of_le
    (hα2 : M.α < 2) {small large : ℝ}
    (hsmall : 0 < small) (hlarge : 0 < large) (hsl : small ≤ large) :
    ∀ᵐ x : E ∂volume,
      stableScaledKappaEJointDensity M.S M.hα hα2 small x ≤
        stableScaledKappaEJointDensity M.S M.hα hα2 large x := by
  let τ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let A : Set (ℝ × E) := {z |
    stableKilledETransitionJointDensity M.S M.hα hα2 small z.1 z.2 ≤
      stableKilledETransitionJointDensity M.S M.hα hα2 large z.1 z.2}
  have hm : MeasurableSet A := measurableSet_le
    (measurable_stableKilledETransitionJointDensity M hα2 small)
    (measurable_stableKilledETransitionJointDensity M hα2 large)
  have hjoint : ∀ᵐ z ∂τ.prod volume, z ∈ A := by
    apply (Measure.ae_prod_iff_ae_ae hm).2
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact stableKilledETransitionJointDensity_mono_of_le M hα2 hsmall hlarge hsl ht
  have hx : ∀ᵐ x : E ∂volume, ∀ᵐ t ∂τ,
      stableKilledETransitionJointDensity M.S M.hα hα2 small t x ≤
        stableKilledETransitionJointDensity M.S M.hα hα2 large t x :=
    by
      have ht := (Measure.ae_prod_iff_ae_ae hm).mp hjoint
      exact (MeasureTheory.Measure.ae_ae_comm hm).mp ht
  filter_upwards [hx] with x hx
  rw [stableScaledKappaEJointDensity_eq_killedClock M.S M.hα hα2 hsmall,
    stableScaledKappaEJointDensity_eq_killedClock M.S M.hα hα2 hlarge]
  exact lintegral_mono_ae hx

/-- The unit-cutoff source stopped representative is finite almost everywhere. -/
theorem stableKappaEJointDensity_ne_top_ae (hα2 : M.α < 2) :
    ∀ᵐ x : E ∂volume, stableKappaEJointDensity M.S M.hα hα2 x ≠ ∞ := by
  obtain ⟨ν, hν, hνmix⟩ := SourceSpace.sourceStableDisplacementLaw_eq_piOneE_mixture M hα2
  have hmass := congrArg (fun μ : Measure E => μ Set.univ)
    (withDensity_stableKappaEJointDensity M.S M.hα hα2)
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← hνmix, hν] at hmass
  have hfin : (∫⁻ x, stableKappaEJointDensity M.S M.hα hα2 x) ≠ ∞ := by
    rw [hmass]
    exact measure_ne_top _ _
  filter_upwards [ae_lt_top'
    (measurable_stableKappaEJointDensity M.S M.hα hα2).aemeasurable hfin] with x hx
  exact ne_of_lt hx

/-- Every positive-cutoff normalized stopped representative is finite almost everywhere. -/
theorem stableScaledKappaEJointDensity_ne_top_ae (hα2 : M.α < 2)
    {lam : ℝ} (hlam : 0 < lam) :
    ∀ᵐ x : E ∂volume, stableScaledKappaEJointDensity M.S M.hα hα2 lam x ≠ ∞ := by
  have hk := stableKappaEJointDensity_ne_top_ae M hα2
  filter_upwards [(volume.quasiMeasurePreserving_smul
    (inv_ne_zero hlam.ne')).tendsto_ae hk] with x hx
  unfold stableScaledKappaEJointDensity
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hx

/-- Real-valued monotonicity of the arbitrary-source stopped kernel. -/
theorem stableScaledKappaEReal_mono_of_le (hα2 : M.α < 2) {small large : ℝ}
    (hsmall : 0 < small) (hlarge : 0 < large) (hsl : small ≤ large) :
    ∀ᵐ x : E ∂volume,
      stableScaledKappaEReal M.S M.hα hα2 small x ≤
        stableScaledKappaEReal M.S M.hα hα2 large x := by
  filter_upwards [stableScaledKappaEJointDensity_mono_of_le M hα2 hsmall hlarge hsl,
    stableScaledKappaEJointDensity_ne_top_ae M hα2 hlarge] with x hx hfin
  exact ENNReal.toReal_mono hfin hx

/-- **Cutoff-ratio nonnegativity for the actual arbitrary-source kernel.**
This is a consequence of the nested source cutoff coupling, not an added
spatial hypothesis. -/
theorem sourceStableRatio_nonneg_ae (hα2 : M.α < 2) {lam : ℝ}
    (hlam : 0 < lam) (hne : lam ≠ 1) :
    ∀ᵐ x : E ∂volume,
      0 ≤ (stableScaledKappaEReal M.S M.hα hα2 lam x -
        stableScaledKappaEReal M.S M.hα hα2 1 x) / (lam - 1) := by
  rcases lt_trichotomy lam 1 with hlt | heq | hgt
  · have hm := stableScaledKappaEReal_mono_of_le M hα2 hlam one_pos hlt.le
    filter_upwards [hm] with x hx
    have hnon : 0 ≤ (stableScaledKappaEReal M.S M.hα hα2 1 x -
      stableScaledKappaEReal M.S M.hα hα2 lam x) / (1 - lam) :=
      div_nonneg (sub_nonneg.mpr hx) (by linarith)
    have heq : (stableScaledKappaEReal M.S M.hα hα2 lam x -
        stableScaledKappaEReal M.S M.hα hα2 1 x) / (lam - 1) =
        (stableScaledKappaEReal M.S M.hα hα2 1 x -
          stableScaledKappaEReal M.S M.hα hα2 lam x) / (1 - lam) := by
      have h1 : lam - 1 ≠ 0 := sub_ne_zero.mpr hne
      have h2 : 1 - lam ≠ 0 := by linarith
      field_simp [h1, h2]
      ring
    rw [heq]
    exact hnon
  · exact (hne heq).elim
  · have hm := stableScaledKappaEReal_mono_of_le M hα2 one_pos hlam hgt.le
    filter_upwards [hm] with x hx
    exact div_nonneg (sub_nonneg.mpr hx) (by linarith)

/-- The same conditional recurrence, with ratio nonnegativity now discharged
by the actual nested source-cutoff coupling.  Only the unweighted spatial
`L¹` difference-quotient limit remains. -/
theorem sourceStable_tree_recurrence_of_unweighted_l1
    {k : ℕ} {G : SimpleGraph (Fin (k + 1))} (hG : G.IsTree)
    (hα2 : M.α < 2)
    (hL1 : Tendsto (fun lam => ∫ x : E,
      ‖(stableScaledKappaEReal M.S M.hα hα2 lam x -
        stableScaledKappaEReal M.S M.hα hα2 1 x) / (lam - 1) -
        M.α * sourceStableReplacement M hα2 x‖) (𝓝[≠] 1) (𝓝 0))
    {τ : Type*} (s : Finset τ) (v : τ → Fin k) (u : τ → E) (a : τ → ℕ)
    (p : ℕ) (hp : ∑ q ∈ s, a q = p) :
    let K : ℝ → E → ℝ := stableScaledKappaEReal M.S M.hα hα2
    let R : E → ℝ := sourceStableReplacement M hα2
    let P : Fin k → E → ℝ := vertexMonomial s v u a
    let ρ : Measure (Fin k → E) := Measure.pi fun _ => volume
    ((p : ℝ) + M.α * (k : ℝ)) * spatialIntegral G (K 1) P ρ =
      M.α * ∑ q ∈ orderedEdges G, replacedIntegral G (K 1) R P ρ q := by
  exact sourceStable_tree_recurrence_of_l1 M hG hα2 hL1
    (fun hlam hne => sourceStableRatio_nonneg_ae M hα2 hlam hne) s v u a p hp



section AxiomAudit

#print axioms continuous_levyCoshPsi_sourceModel
#print axioms tendsto_integral_norm_sourceRatio_mul_exp_sub_of_l1
#print axioms tendsto_integral_norm_sourceIndependentProduct_mul_exp_of_l1
#print axioms tendsto_integral_norm_sourceIndependentProduct_mul_linearMonomial_of_l1
#print axioms hasDerivAt_parametricIntegral_sourceStable_tree_of_l1
#print axioms sourceStable_tree_recurrence_of_l1
#print axioms piLamE_eq_compoundPoisson_addConv_sourceLamGap
#print axioms stableScaledKappaEJointDensity_mono_of_le
#print axioms sourceStableRatio_nonneg_ae
#print axioms sourceStable_tree_recurrence_of_unweighted_l1

end AxiomAudit

end Source

end PercLib.CriticalLRP.LevyAnalysis.I530.SourceAssembly
