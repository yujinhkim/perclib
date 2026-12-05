/-
Integrated from `.ultramath/smx9el7t1/m1/I115Transport.lean` after
independent strict coordinator compilation at base
02feb43807cc159ad3ae2fb37bae8b8dfab7a480; these are reviewed I.1.15 components.
-/
/-
Scalar Section I.3 transport for Theorem I.1.15.

The file compares the infimum generalized inverse with an arbitrary divergent
right inverse, derives the chi-square limit from the all-order ratio moments,
and assembles the actual source-model uncut tail with named scale inputs.
-/
module

public import PercLib.CriticalLRP.Analysis.ClusterVolumeTail.I17
public import PercLib.CriticalLRP.Analysis.ClusterVolumeTail.I16Assembly.Capstone
public import PercLib.CriticalLRP.Analysis.Cutoff.I42.Cases12
public import PercLib.CriticalLRP.Analysis.RVInversePotter
public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I420.Alternatives.Main

/-!
# Critical-dimension inverse and tail transport

Comparison of exact and generalized inverses and restoration of the actual
uncut critical tail from the named moment/scale inputs.
-/

set_option linter.hashCommand false

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology ENNReal NNReal

namespace PercLib.CriticalLRP.I115Transport

open PercLib.CriticalLRP Analysis Analysis.I32 Anchor Orchestration
open PercLib.CriticalLRP.I17 SwarmM1 SmxM7 VolumeMoments.HigherMoments

/-- A divergent right inverse of a measurable regularly varying function is
asymptotic to the project's infimum-based generalized inverse. Monotonicity,
continuity, and a prescribed rate for the right inverse are not needed. -/
theorem RVPosData.tendsto_genInv_div_of_rightInverse
    {f : ℝ → ℝ} {ρ : ℝ} (D : RVPosData f ρ) {g : ℝ → ℝ}
    (hg : Tendsto g atTop atTop)
    (hfg : ∀ᶠ y in atTop, f (g y) = y) :
    Tendsto (fun y => D.genInv y / g y) atTop (𝓝 1) := by
  have hu : ∀ᶠ y in atTop, D.threshold ≤ D.genInv y :=
    Eventually.of_forall fun y => D.le_genInv y
  have hv : ∀ᶠ y in atTop, D.threshold ≤ g y :=
    hg.eventually (eventually_ge_atTop D.threshold)
  have hw : ∀ᶠ y : ℝ in atTop, 0 < y⁻¹ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    exact inv_pos.mpr hy
  have hfu : Tendsto (fun y : ℝ => y⁻¹ * f (D.genInv y)) atTop (𝓝 1) := by
    simpa only [div_eq_mul_inv, mul_comm] using D.tendsto_comp_genInv
  have hfv : Tendsto (fun y : ℝ => y⁻¹ * f (g y)) atTop (𝓝 1) := by
    refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [hfg, eventually_gt_atTop (0 : ℝ)] with y hy hy0
    rw [hy, inv_mul_cancel₀ hy0.ne']
  have hmain := tendsto_div_of_regularlyVarying
    (f := f) (ρ := ρ) (c₁ := 1) (c₂ := 1) (X := D.threshold)
    (g := fun y : ℝ => y⁻¹) (u := D.genInv) (v := g)
    D.pos_index D.one_le_threshold D.measurable_f D.rv D.pos_above hw
    D.tendsto_genInv_atTop hg hu hv hfu hfv one_pos one_pos
  simpa using hmain

/-- Replace the generalized inverse in an I.3.2 tail denominator by any
divergent right inverse. -/
theorem tendsto_tail_div_of_rightInverse
    {f T : ℝ → ℝ} {ρ C α : ℝ} (D : RVPosData f ρ) {g : ℝ → ℝ}
    (hC : 0 < C)
    (hg : Tendsto g atTop atTop)
    (hfg : ∀ᶠ y in atTop, f (g y) = y)
    (hbase : Tendsto (fun x => T x / (C * (D.genInv x ^ α / x))) atTop (𝓝 1)) :
    Tendsto (fun x => T x / (C * (g x ^ α / x))) atTop (𝓝 1) := by
  have hinv := RVPosData.tendsto_genInv_div_of_rightInverse D hg hfg
  have hrpow : Tendsto (fun y => (D.genInv y / g y) ^ α) atTop (𝓝 1) := by
    have hcont : Tendsto (fun t : ℝ => t ^ α) (𝓝 1) (𝓝 ((1 : ℝ) ^ α)) :=
      (Real.continuousAt_rpow_const 1 α (Or.inl one_ne_zero)).tendsto
    change Tendsto ((fun t : ℝ => t ^ α) ∘ (fun y => D.genInv y / g y)) atTop (𝓝 1)
    simpa only [Real.one_rpow] using hcont.comp hinv
  have hgpos : ∀ᶠ y in atTop, 0 < g y := hg.eventually (eventually_gt_atTop 0)
  have hfactor : Tendsto
      (fun y => (D.genInv y ^ α / y) / (g y ^ α / y)) atTop (𝓝 1) := by
    refine hrpow.congr' ?_
    filter_upwards [hgpos, eventually_gt_atTop (0 : ℝ)] with y hyg hy
    rw [Real.div_rpow (D.genInv_pos y).le hyg.le]
    have hgpow : g y ^ α ≠ 0 := (Real.rpow_pos_of_pos hyg α).ne'
    field_simp
  have hmul := hbase.mul hfactor
  rw [mul_one] at hmul
  refine hmul.congr' ?_
  filter_upwards [hgpos, eventually_gt_atTop (0 : ℝ)] with y hyg hy
  have hgpow : g y ^ α ≠ 0 := (Real.rpow_pos_of_pos hyg α).ne'
  have hupow : D.genInv y ^ α ≠ 0 := (Real.rpow_pos_of_pos (D.genInv_pos y) α).ne'
  field_simp

/-- The exact power in the critical inverse scale. -/
theorem invScaleMap_rpow_div
    {α : ℝ} (hα : 0 < α) (Astar : ℝ → ℝ) {n : ℝ}
    (hA : 0 < Astar n) (hn : 0 < n) :
    invScaleMap α Astar n ^ α / n =
      Astar n ^ (-(1 / 2) : ℝ) * (Real.sqrt n)⁻¹ := by
  have hα0 : α ≠ 0 := hα.ne'
  rw [invScaleMap, Real.mul_rpow (Real.rpow_nonneg hA.le _) (Real.rpow_nonneg hn.le _)]
  rw [← Real.rpow_mul hA.le, ← Real.rpow_mul hn.le]
  have hexpA : -1 / (2 * α) * α = (-(1 / 2) : ℝ) := by
    field_simp
  have hexpn : 1 / (2 * α) * α = (1 / 2 : ℝ) := by
    field_simp
  rw [hexpA, hexpn]
  have hhalf : n ^ ((1 : ℝ) / 2) / n = (Real.sqrt n)⁻¹ := by
    have h1 : n ^ ((1 : ℝ) / 2 - 1) = n ^ ((1 : ℝ) / 2) / n := by
      rw [Real.rpow_sub hn, Real.rpow_one]
    rw [← h1, show (1 : ℝ) / 2 - 1 = -(1 / 2) by norm_num,
      Real.rpow_neg hn.le, ← Real.sqrt_eq_rpow]
  rw [mul_div_assoc, hhalf]

/-- The varying-\(A\) constant is compatible with the `a = 2` chi-squared
constant in Proposition I.3.2. -/
theorem A4chi_one_mul_invScaleMap_rpow_div
    {α κ : ℝ} (hα : 0 < α) (Astar : ℝ → ℝ) {n : ℝ}
    (hA : 0 < Astar n) (hn : 0 < n) :
    A4chi κ 1 * (invScaleMap α Astar n ^ α / n) =
      I17const κ (Astar n) * (1 / Real.sqrt n) := by
  rw [invScaleMap_rpow_div hα Astar hA hn]
  rw [I17const, A4chi_eq κ 1 one_pos, Real.sqrt_one]
  have hAst : Astar n ^ (-(1 / 2) : ℝ) = (Real.sqrt (Astar n))⁻¹ := by
    rw [Real.rpow_neg hA.le, ← Real.sqrt_eq_rpow]
  have hsqrt : Real.sqrt (2 / (Real.pi * Astar n)) =
      Real.sqrt 2 / (Real.sqrt Real.pi * Real.sqrt (Astar n)) := by
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_mul Real.pi_pos.le]
  rw [hAst, hsqrt, one_div]
  have hπ : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hA' : Real.sqrt (Astar n) ≠ 0 := (Real.sqrt_pos.mpr hA).ne'
  field_simp

/-- The all-order ratio asymptotics are precisely the moment asymptotics of the
normalized size-biased laws. -/
theorem tendsto_integral_pow_sizeBiasedLaw_of_ratio_moments
    {mu : ℝ → Measure ℝ} [_hmuProb : ∀ r, IsProbabilityMeasure (mu r)]
    (hmu : ∀ r, mu r (Iio 0) = 0)
    (hMpos : ∀ r, 0 < mean (mu r)) (hSpos : ∀ r, 0 < sbMean (mu r))
    (h420 : ∀ p : ℕ, 1 ≤ p → Tendsto (fun r =>
      (∫ x, x ^ p ∂(mu r)) /
        (dblFact (p - 1) * sbMean (mu r) ^ ((p : ℝ) - 1) * mean (mu r)))
      atTop (𝓝 1)) (k : ℕ) :
    Tendsto (fun r : ℝ => ∫ y, y ^ k ∂(sizeBiasedLaw (mu r))) atTop
      (𝓝 (dblFact k)) := by
  have hk := h420 (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
  have hknat : k + 1 - 1 = k := by omega
  have hkreal : (((k + 1 : ℕ) : ℝ) - 1) = (k : ℝ) := by
    push_cast
    ring
  simp only [hknat, hkreal, Real.rpow_natCast] at hk
  have hmul := hk.mul_const (dblFact k)
  rw [one_mul] at hmul
  refine hmul.congr' ?_
  filter_upwards with r
  rw [SwarmM1.integral_pow_sizeBiasedLaw k (hmu r) (hMpos r) (hSpos r)]
  have hd : dblFact k ≠ 0 := dblFact_ne_zero k
  have hM : mean (mu r) ≠ 0 := (hMpos r).ne'
  have hS : sbMean (mu r) ^ k ≠ 0 := pow_ne_zero k (hSpos r).ne'
  field_simp

/-- Carleman's criterion applies directly to the ratio form of I.4.20. -/
theorem tendsto_sizeBiasedLaw_Qinf_of_ratio_moments
    {mu : ℝ → Measure ℝ} [hmuProb : ∀ r, IsProbabilityMeasure (mu r)]
    (hmu : ∀ r, mu r (Iio 0) = 0)
    (hint : ∀ (r : ℝ) (k : ℕ), Integrable (fun x : ℝ => x ^ k) (mu r))
    (hMpos : ∀ r, 0 < mean (mu r)) (hSpos : ∀ r, 0 < sbMean (mu r))
    (h420 : ∀ p : ℕ, 1 ≤ p → Tendsto (fun r =>
      (∫ x, x ^ p ∂(mu r)) /
        (dblFact (p - 1) * sbMean (mu r) ^ ((p : ℝ) - 1) * mean (mu r)))
      atTop (𝓝 1)) :
    Tendsto (fun r : ℝ => sbProb (mu r) (hmu r)
      (by simpa only [pow_one] using hint r 1) (hMpos r)) atTop
      (𝓝 (Measure.toProbabilityMeasure Qinf)) := by
  exact @SwarmM4.tendsto_toProbabilityMeasure_Qinf (fun r : ℝ => sizeBiasedLaw (mu r))
    (fun r => isProbabilityMeasure_sizeBiasedLaw _ (hmu r)
      (by simpa only [pow_one] using hint r 1) (hMpos r))
    (fun r => sizeBiasedLaw_Iio_zero (hmu r) (hSpos r))
    (fun r k => integrable_pow_sizeBiasedLaw k (hmu r) (hMpos r) (hSpos r)
      (hint r (k + 1)))
    (fun k => tendsto_integral_pow_sizeBiasedLaw_of_ratio_moments
      hmu hMpos hSpos h420 k)

/-- **Critical-dimensional Section I.3 transport.**  The scale and its exact
mutual inverse are explicit analytical inputs; the generalized inverse used by
I.3.2 is proved asymptotic to them.  No tail asymptotic is assumed. -/
theorem tendsto_tail_I115_of_moments
    (mu : ℝ → Measure ℝ) (muinf : Measure ℝ)
    (A Astar : ℝ → ℝ) {α κ C : ℝ}
    (hα : 0 < α) (hκ : 0 < κ) (hC : 0 < C)
    (hmeas : Measurable (scaleMap α A))
    (hrv : RegularlyVaryingAtTop (scaleMap α A) (2 * α))
    (hg : Tendsto (invScaleMap α Astar) atTop atTop)
    (hinv : MutuallyInverse α A Astar)
    (hAstar : ∀ᶠ n in atTop, 0 < Astar n)
    (hmuProb : ∀ r, IsProbabilityMeasure (mu r)) [IsProbabilityMeasure muinf]
    (hmu : ∀ r, mu r (Iio 0) = 0) (hmuinf : muinf (Iio 0) = 0)
    (hint1 : ∀ r, Integrable (fun x : ℝ => x) (mu r))
    (hint2 : ∀ r, Integrable (fun x : ℝ => x ^ 2) (mu r))
    (hEpos : ∀ r, 0 < mean (mu r)) (hSpos : ∀ r, 0 < sbMean (mu r))
    (hprob : ∀ r, IsProbabilityMeasure (sizeBiasedLaw (mu r)))
    (hconv : Tendsto (fun r => Measure.toProbabilityMeasure (sizeBiasedLaw (mu r))) atTop
      (𝓝 (Measure.toProbabilityMeasure Qinf)))
    (hE1 : Tendsto (fun r => mean (mu r) / (κ * r ^ α)) atTop (𝓝 1))
    (hψ2 : Tendsto (fun r => sbMean (mu r) / scaleMap α A r) atTop (𝓝 1))
    (hI35 : ∀ᶠ r in atTop, ∀ h > 0,
      lapDefect (mu r) h ≤ lapDefect muinf h ∧
      lapDefect muinf h ≤ lapDefect (mu r) h +
        C * r ^ (-α) * (∫ x, x * Real.exp (-(h * x)) ∂(mu r)) * lapDefect muinf h) :
    Tendsto (fun n : ℕ => (muinf (Ici (n : ℝ))).toReal /
      (I17const κ (Astar n) * (1 / Real.sqrt (n : ℝ)))) atTop (𝓝 1) := by
  obtain ⟨A3, -, hA3cand, -, htail⟩ :=
    prop_I_3_2_of_restoration (mu := mu) (muinf := muinf) (Qinf := Qinf)
      (f := scaleMap α A) (a := 2) (α := α) (A1 := κ) (A2 := 1) (C := C)
      (by norm_num) hα hκ one_pos hC hmeas hrv hmuProb hmu hmuinf hint1 hint2
      hEpos hSpos hprob Qinf_Iio_zero Qinf_singleton_zero hconv hE1
      (by simpa only [one_mul] using hψ2) hI35
  have hA3eq : A3 = A3chi κ 1 :=
    tendsto_nhds_unique hA3cand (tendsto_A3cand_two_Qinf κ 1 one_pos)
  subst hA3eq
  obtain ⟨D, htail⟩ : ∃ D : RVPosData (scaleMap α A) (2 * α),
      Tendsto (fun x : ℝ => (muinf (Ici x)).toReal /
        ((A3chi κ 1 / Real.Gamma (1 / 2)) * (D.genInv x ^ α / x))) atTop (𝓝 1) :=
    ⟨_, htail⟩
  have hconst : A3chi κ 1 / Real.Gamma (1 / 2) = A4chi κ 1 := rfl
  have hbase : Tendsto (fun x : ℝ => (muinf (Ici x)).toReal /
      (A4chi κ 1 * (D.genInv x ^ α / x))) atTop (𝓝 1) := by
    simpa only [hconst] using htail
  have hright : ∀ᶠ n in atTop, scaleMap α A (invScaleMap α Astar n) = n := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with n hn
    exact hinv.2 n hn
  have hmain := tendsto_tail_div_of_rightInverse D
    (A3chi_pos κ 1 hκ one_pos).2 hg hright hbase
  have hreal : Tendsto (fun x : ℝ => (muinf (Ici x)).toReal /
      (I17const κ (Astar x) * (1 / Real.sqrt x))) atTop (𝓝 1) := by
    refine hmain.congr' ?_
    filter_upwards [hAstar, eventually_gt_atTop (0 : ℝ)] with x hAx hx
    rw [A4chi_one_mul_invScaleMap_rpow_div hα Astar hAx hx]
  exact hreal.comp tendsto_natCast_atTop_atTop

/-- The volume-law first moment is the source model's real cutoff moment. -/
theorem mean_cutVolumeLaw_eq_mom
    (M : Orchestration.SourceModelData) (hnePow : SwarmM1.MomentFinite M) (r : ℝ) :
    mean (volumeLaw (I17.cutProb M r) (0 : M.V)) = SmxM7.mom M 1 r := by
  rw [I17.mean_volumeLaw_eq (I17.cutProb M r) (0 : M.V)
    (by simpa only [pow_one] using hnePow r 1)]
  simp only [SmxM7.mom, SourceModelData.cutMoment, pow_one,
    SourceModelData.cutLaw, longRangeMeasure, I17.cutProb]

/-- The volume-law size-biased mean is the source model's second/first
moment ratio. -/
theorem sbMean_cutVolumeLaw_eq_meanRatio
    (M : Orchestration.SourceModelData) (hnePow : SwarmM1.MomentFinite M) (r : ℝ) :
    sbMean (volumeLaw (I17.cutProb M r) (0 : M.V)) = SmxM7.meanRatio M r := by
  rw [sbMean, I17.secMoment_volumeLaw_eq (I17.cutProb M r) (0 : M.V) (hnePow r 2),
    I17.mean_volumeLaw_eq (I17.cutProb M r) (0 : M.V)
      (by simpa only [pow_one] using hnePow r 1)]
  simp only [SmxM7.meanRatio, SmxM7.mom, SourceModelData.cutMoment, pow_one,
    SourceModelData.cutLaw, longRangeMeasure, I17.cutProb]

/-- The preceding transport at the actual source model.  Critical extinction
`hfin` remains a separate named input; it is used only to identify `tailProb`
with the real volume-law tail. -/
theorem model_tendsto_tail_I115
    (M : Orchestration.SourceModelData) (A Astar : ℝ → ℝ) {C : ℝ}
    (hC : 0 < C) (hβ : 0 < (M.betaCrit : ℝ))
    (hmeas : Measurable (scaleMap M.α A))
    (hrv : RegularlyVaryingAtTop (scaleMap M.α A) (2 * M.α))
    (hg : Tendsto (invScaleMap M.α Astar) atTop atTop)
    (hinv : MutuallyInverse M.α A Astar)
    (hAstar : ∀ᶠ n in atTop, 0 < Astar n)
    (hfin : ∀ᵐ ω ∂M.criticalLaw, clusterVol ω (0 : M.V) ≠ ⊤)
    (hint1 : ∀ r, Integrable (fun x : ℝ => x)
      (volumeLaw (I17.cutProb M r) (0 : M.V)))
    (hint2 : ∀ r, Integrable (fun x : ℝ => x ^ 2)
      (volumeLaw (I17.cutProb M r) (0 : M.V)))
    (hEpos : ∀ r, 0 < mean (volumeLaw (I17.cutProb M r) (0 : M.V)))
    (hSpos : ∀ r, 0 < sbMean (volumeLaw (I17.cutProb M r) (0 : M.V)))
    (hprob : ∀ r, IsProbabilityMeasure
      (sizeBiasedLaw (volumeLaw (I17.cutProb M r) (0 : M.V))))
    (hconv : Tendsto (fun r => Measure.toProbabilityMeasure
      (sizeBiasedLaw (volumeLaw (I17.cutProb M r) (0 : M.V)))) atTop
      (𝓝 (Measure.toProbabilityMeasure Qinf)))
    (hE1 : Tendsto (fun r => mean (volumeLaw (I17.cutProb M r) (0 : M.V)) /
      (M.α / (M.betaCrit : ℝ) * r ^ M.α)) atTop (𝓝 1))
    (hψ2 : Tendsto (fun r => sbMean (volumeLaw (I17.cutProb M r) (0 : M.V)) /
      scaleMap M.α A r) atTop (𝓝 1))
    (hI35 : ∀ᶠ r in atTop, ∀ h > 0,
      lapDefect (volumeLaw (I17.cutProb M r) (0 : M.V)) h
        ≤ lapDefect (volumeLaw (I17.critProb M) (0 : M.V)) h ∧
      lapDefect (volumeLaw (I17.critProb M) (0 : M.V)) h
        ≤ lapDefect (volumeLaw (I17.cutProb M r) (0 : M.V)) h +
          C * r ^ (-M.α) *
            (∫ x, x * Real.exp (-(h * x)) ∂(volumeLaw (I17.cutProb M r) (0 : M.V))) *
            lapDefect (volumeLaw (I17.critProb M) (0 : M.V)) h) :
    Tendsto (fun n : ℕ => M.tailProb n /
      (I17const (M.α / (M.betaCrit : ℝ)) (Astar n) *
        (1 / Real.sqrt (n : ℝ)))) atTop (𝓝 1) := by
  have hmuProb : ∀ r, IsProbabilityMeasure (volumeLaw (I17.cutProb M r) (0 : M.V)) :=
    fun r => isProbabilityMeasure_volumeLaw (I17.cutProb M r) (0 : M.V)
  have hmain := tendsto_tail_I115_of_moments
    (mu := fun r => volumeLaw (I17.cutProb M r) (0 : M.V))
    (muinf := volumeLaw (I17.critProb M) (0 : M.V))
    A Astar M.hα (div_pos M.hα hβ) hC hmeas hrv hg hinv hAstar hmuProb
    (fun r => volumeLaw_Iio_zero (I17.cutProb M r) (0 : M.V))
    (volumeLaw_Iio_zero (I17.critProb M) (0 : M.V))
    hint1 hint2 hEpos hSpos hprob hconv hE1 hψ2 hI35
  refine hmain.congr' ?_
  filter_upwards with n
  rw [I17.tailProb_eq_volumeLaw M hfin]

/-- Tail transport from the actual source propositions I.4.2, I.4.15 in
size-biased form, and I.4.20.  Moment finiteness, the chi-square limit, and
restoration are derived. -/
theorem model_tendsto_tail_I115_of_moment_propositions
    (M : Orchestration.SourceModelData) (A Astar : ℝ → ℝ)
    (hβ : 0 < (M.betaCrit : ℝ)) (hsub : M.SubcriticalFiniteMean)
    (hfin : ∀ᵐ ω ∂M.criticalLaw, clusterVol ω (0 : M.V) ≠ ⊤)
    (hmeas : Measurable (scaleMap M.α A))
    (hrv : RegularlyVaryingAtTop (scaleMap M.α A) (2 * M.α))
    (hg : Tendsto (invScaleMap M.α Astar) atTop atTop)
    (hinv : MutuallyInverse M.α A Astar)
    (hAstar : ∀ᶠ n in atTop, 0 < Astar n)
    (h1 : Tendsto (fun r : ℝ => SmxM7.mom M 1 r /
      ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1))
    (hρ : Tendsto (fun r : ℝ => SmxM7.meanRatio M r / scaleMap M.α A r)
      atTop (𝓝 1))
    (h420 : ∀ p : ℕ, 1 ≤ p → Tendsto (fun r : ℝ => SmxM7.mom M p r /
      mixedMoment p (SmxM7.mom M) r) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => M.tailProb n /
      (I17const (M.α / (M.betaCrit : ℝ)) (Astar n) *
        (1 / Real.sqrt (n : ℝ)))) atTop (𝓝 1) := by
  have hβ0 : 0 < M.betaCrit := by exact_mod_cast hβ
  have hnePow := SmxM7.momentFinite_of_subcritical M hβ0 hsub
  have hint : ∀ (r : ℝ) (k : ℕ), Integrable (fun x : ℝ => x ^ k)
      (volumeLaw (I17.cutProb M r) (0 : M.V)) := fun r k =>
    integrable_pow_volumeLaw (I17.cutProb M r) (0 : M.V) k (hnePow r k)
  have hint1 : ∀ r, Integrable (fun x : ℝ => x)
      (volumeLaw (I17.cutProb M r) (0 : M.V)) := fun r => by
    simpa only [pow_one] using hint r 1
  have hint2 : ∀ r, Integrable (fun x : ℝ => x ^ 2)
      (volumeLaw (I17.cutProb M r) (0 : M.V)) := fun r => hint r 2
  have hEpos : ∀ r, 0 < mean (volumeLaw (I17.cutProb M r) (0 : M.V)) := fun r => by
    have h := one_le_mean_volumeLaw (I17.cutProb M r) (0 : M.V)
      (by simpa only [pow_one] using hnePow r 1)
    linarith
  have hSpos : ∀ r, 0 < sbMean (volumeLaw (I17.cutProb M r) (0 : M.V)) := fun r =>
    sbMean_pos_volumeLaw (I17.cutProb M r) (0 : M.V) (hint1 r) (hint2 r)
      (one_le_mean_volumeLaw (I17.cutProb M r) (0 : M.V)
        (by simpa only [pow_one] using hnePow r 1))
  have hprob : ∀ r, IsProbabilityMeasure
      (sizeBiasedLaw (volumeLaw (I17.cutProb M r) (0 : M.V))) := fun r =>
    isProbabilityMeasure_sizeBiasedLaw _ (volumeLaw_Iio_zero _ _) (hint1 r) (hEpos r)
  have hE1 : Tendsto (fun r => mean (volumeLaw (I17.cutProb M r) (0 : M.V)) /
      (M.α / (M.betaCrit : ℝ) * r ^ M.α)) atTop (𝓝 1) := by
    refine h1.congr' (Eventually.of_forall fun r => ?_)
    simp only [mean_cutVolumeLaw_eq_mom M hnePow r]
  have hψ2 : Tendsto (fun r => sbMean (volumeLaw (I17.cutProb M r) (0 : M.V)) /
      scaleMap M.α A r) atTop (𝓝 1) := by
    refine hρ.congr' (Eventually.of_forall fun r => ?_)
    simp only [sbMean_cutVolumeLaw_eq_meanRatio M hnePow r]
  have hratio : ∀ p : ℕ, 1 ≤ p → Tendsto (fun r =>
      (∫ x, x ^ p ∂(volumeLaw (I17.cutProb M r) (0 : M.V))) /
        (dblFact (p - 1) * sbMean (volumeLaw (I17.cutProb M r) (0 : M.V)) ^
          ((p : ℝ) - 1) * mean (volumeLaw (I17.cutProb M r) (0 : M.V))))
      atTop (𝓝 1) := by
    intro p hp
    refine (h420 p hp).congr' (Eventually.of_forall fun r => ?_)
    dsimp only
    rw [SmxM7.integral_pow_volumeLaw_eq (I17.cutProb M r) (0 : M.V) p (hnePow r p),
      sbMean_cutVolumeLaw_eq_meanRatio M hnePow r, mean_cutVolumeLaw_eq_mom M hnePow r]
    simp only [mixedMoment, momentRatio, SmxM7.meanRatio, SmxM7.mom,
      SourceModelData.cutMoment,
      SourceModelData.cutLaw, longRangeMeasure, I17.cutProb]
  have hconv0 := tendsto_sizeBiasedLaw_Qinf_of_ratio_moments
    (mu := fun r => volumeLaw (I17.cutProb M r) (0 : M.V))
    (hmuProb := fun r => isProbabilityMeasure_volumeLaw (I17.cutProb M r) (0 : M.V))
    (fun r => volumeLaw_Iio_zero (I17.cutProb M r) (0 : M.V))
    hint hEpos hSpos hratio
  have hconv : Tendsto (fun r => Measure.toProbabilityMeasure
      (sizeBiasedLaw (volumeLaw (I17.cutProb M r) (0 : M.V)))) atTop
      (𝓝 (Measure.toProbabilityMeasure Qinf)) := hconv0
  obtain ⟨C, hC, hI35⟩ := SmxM7.exists_restoration_I35 M hβ0 hsub hfin
  exact model_tendsto_tail_I115 M A Astar hC hβ hmeas hrv hg hinv hAstar hfin
    hint1 hint2 hEpos hSpos hprob hconv hE1 hψ2 hI35

/-- Case-2 instantiation: the source's `d = 3α` and Hydro inputs produce the
first-moment and all-order ratio packages.  The only scale identity left to the
cutoff-factor construction is eventual equality with `meanRatio`. -/
theorem model_tendsto_tail_I115_caseTwo
    (M : Orchestration.SourceModelData) (A Astar : ℝ → ℝ)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    (hfin : ∀ᵐ ω ∂M.criticalLaw, clusterVol ω (0 : M.V) ≠ ⊤)
    (hd : (M.d : ℝ) = 3 * M.α) (hH : Hydro M)
    (hmeas : Measurable (scaleMap M.α A))
    (hrv : RegularlyVaryingAtTop (scaleMap M.α A) (2 * M.α))
    (hg : Tendsto (invScaleMap M.α Astar) atTop atTop)
    (hinv : MutuallyInverse M.α A Astar)
    (hAstar : ∀ᶠ n in atTop, 0 < Astar n)
    (hscale : ∀ᶠ r in atTop, scaleMap M.α A r = SmxM7.meanRatio M r) :
    Tendsto (fun n : ℕ => M.tailProb n /
      (I17const (M.α / (M.betaCrit : ℝ)) (Astar n) *
        (1 / Real.sqrt (n : ℝ)))) atTop (𝓝 1) := by
  have hβ : 0 < (M.betaCrit : ℝ) := PowerLawI42.betaCrit_pos_of_uncutMean_eq_top M htop
  have hβ0 : 0 < M.betaCrit := by exact_mod_cast hβ
  have hnePow := SmxM7.momentFinite_of_subcritical M hβ0 hsub
  have h1 : Tendsto (fun r : ℝ => SmxM7.mom M 1 r /
      ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1) := by
    have h := (PropositionI42Source.caseTwo M hsub htop hd hH).2.2
    simpa only [SmxM7.mom, SourceModelData.cutMassReal,
      M.cutMassAt_zero_eq_cutMoment] using h
  have h420 : ∀ p : ℕ, 1 ≤ p → Tendsto (fun r : ℝ => SmxM7.mom M p r /
      mixedMoment p (SmxM7.mom M) r) atTop (𝓝 1) := by
    intro p hp
    have h := (PropositionI420.propositionI420_of_three_alternatives M hsub htop
      (Or.inr (Or.inl ⟨hd, hH⟩)) p hp).1
    refine h.congr' (Eventually.of_forall fun r => ?_)
    simp only [mixedMoment, momentRatio, SmxM7.mom, dblFact]
    ring
  have hMrpos : ∀ r, 0 < SmxM7.meanRatio M r := by
    intro r
    rw [SmxM7.meanRatio]
    apply div_pos
    · have hle : SmxM7.mom M 1 r ≤ SmxM7.mom M 2 r :=
        ENNReal.toReal_mono (hnePow r 2) (M.cutMoment_one_le_cutMoment_two r)
      exact (SmxM7.mom_one_pos M r (hnePow r 1)).trans_le hle
    · exact SmxM7.mom_one_pos M r (hnePow r 1)
  have hρ : Tendsto (fun r : ℝ => SmxM7.meanRatio M r / scaleMap M.α A r)
      atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hscale] with r hr
    rw [hr, div_self (hMrpos r).ne']
  exact model_tendsto_tail_I115_of_moment_propositions M A Astar hβ hsub hfin
    hmeas hrv hg hinv hAstar h1 hρ h420

end PercLib.CriticalLRP.I115Transport

#print axioms PercLib.CriticalLRP.I115Transport.RVPosData.tendsto_genInv_div_of_rightInverse
#print axioms PercLib.CriticalLRP.I115Transport.tendsto_tail_div_of_rightInverse
#print axioms PercLib.CriticalLRP.I115Transport.invScaleMap_rpow_div
#print axioms PercLib.CriticalLRP.I115Transport.A4chi_one_mul_invScaleMap_rpow_div
#print axioms PercLib.CriticalLRP.I115Transport.tendsto_tail_I115_of_moments
#print axioms PercLib.CriticalLRP.I115Transport.model_tendsto_tail_I115
#print axioms PercLib.CriticalLRP.I115Transport.tendsto_integral_pow_sizeBiasedLaw_of_ratio_moments
#print axioms PercLib.CriticalLRP.I115Transport.tendsto_sizeBiasedLaw_Qinf_of_ratio_moments
#print axioms PercLib.CriticalLRP.I115Transport.mean_cutVolumeLaw_eq_mom
#print axioms PercLib.CriticalLRP.I115Transport.sbMean_cutVolumeLaw_eq_meanRatio
#print axioms PercLib.CriticalLRP.I115Transport.model_tendsto_tail_I115_of_moment_propositions
#print axioms PercLib.CriticalLRP.I115Transport.model_tendsto_tail_I115_caseTwo
