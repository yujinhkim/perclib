/-
Copyright (c) 2026 PercLib contributors. Released under Apache 2.0.
-/
module

public import PercLib.CriticalLRP.MomentMonotonicity.ReducedCoefficients.Main
public import PercLib.CriticalLRP.MomentMonotonicity.ReducedCoefficients.ExactPowerLaw

/-!
# Joint intensity and cutoff limits of the first cluster moment

The existing cutoff and intensity limits are one-variable slices.  This file proves the
joint limit on `(𝓝[<] βc) ×ˢ atTop` and instantiates it along the strict reduced
intensities of Definition I.1.5.  All limits are in `ℝ≥0∞`; no moment finiteness is
assumed or inferred.
-/

set_option autoImplicit false
set_option linter.style.haveILetI false

@[expose] public section

noncomputable section

open MeasureTheory Measure Filter Topology Set
open scoped ENNReal NNReal Topology

namespace PercLib.CriticalLRP.Orchestration

open PercLib.CriticalLRP FiniteVolume

namespace SourceModelData

variable (M : SourceModelData)

/-- Left continuity of the uncut first moment in its intensity, with the value `⊤`
allowed.  This is the uncut counterpart of `tendsto_cutMassAtBeta_Iio`. -/
theorem tendsto_uncutMean_Iio {βc : ℝ≥0} (hβc : 0 < βc) :
    Tendsto M.uncutMean (𝓝[<] βc) (𝓝 (M.uncutMean βc)) := by
  have hpos : (0 : ℝ) < (βc : ℝ) := by exact_mod_cast hβc
  have hbase := PercLib.CriticalLRP.tendsto_lintegral_clusterVol_longRangeMeasure
    (J := M.kernel) M.kernel_nonneg (βc := (βc : ℝ)) hpos (0 : M.V)
  have hcoe : Tendsto (fun β : ℝ≥0 => (β : ℝ)) (𝓝[<] βc)
      (𝓝[<] (βc : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact NNReal.continuous_coe.continuousAt.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with β hβ
      exact_mod_cast hβ
  have hcomp := hbase.comp hcoe
  have hfun : ∀ β : ℝ≥0,
      (∫⁻ ω, clusterVol ω (0 : M.V) ∂(longRangeMeasure M.kernel M.kernel_nonneg
        (NNReal.mk (max (β : ℝ) 0) (le_max_right (β : ℝ) 0)))) = M.uncutMean β := by
    intro β
    have hmk : NNReal.mk (max (β : ℝ) 0) (le_max_right (β : ℝ) 0) = β := by
      apply NNReal.eq
      simp
    simp only [SourceModelData.uncutMean, SourceModelData.law]
    rw [hmk]
  have hval :
      (∫⁻ ω, clusterVol ω (0 : M.V) ∂(longRangeMeasure M.kernel M.kernel_nonneg
        (NNReal.mk (max (βc : ℝ) 0) (le_max_right (βc : ℝ) 0)))) =
        M.uncutMean βc := hfun βc
  rw [hval] at hcomp
  exact (tendsto_congr hfun).mp hcomp

/-- **Joint monotone limit in intensity and cutoff radius.**  As `β ↑ βc` and
`r → ∞` independently, the cutoff first moment of the origin converges to its uncut
moment at `βc`.  The hypothesis `β < βc` is built into the source filter, while no upper
bound on `r` or finiteness of either side is imposed. -/
theorem tendsto_cutMassAtBeta_prod_Iio_atTop {βc : ℝ≥0} (hβc : 0 < βc) :
    Tendsto (fun z : ℝ≥0 × ℝ => M.cutMassAtBeta z.1 z.2 0)
      ((𝓝[<] βc) ×ˢ atTop) (𝓝 (M.uncutMean βc)) := by
  have hub : ∀ᶠ z : ℝ≥0 × ℝ in (𝓝[<] βc) ×ˢ atTop,
      M.cutMassAtBeta z.1 z.2 0 ≤ M.uncutMean βc := by
    have hprod : (Set.Iio βc) ×ˢ (Set.univ : Set ℝ) ∈ (𝓝[<] βc) ×ˢ atTop :=
      Filter.prod_mem_prod self_mem_nhdsWithin Filter.univ_mem
    filter_upwards [hprod] with z hz
    calc
      M.cutMassAtBeta z.1 z.2 0 ≤ M.uncutMean z.1 := by
        rw [← M.iSup_cutMassAtBeta_radius_eq z.1]
        exact le_iSup (fun r : ℝ => M.cutMassAtBeta z.1 r 0) z.2
      _ ≤ M.uncutMean βc := M.uncutMean_mono (le_of_lt hz.1)
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro b hb
    rw [← M.iSup_cutMassAtBeta_radius_eq βc] at hb
    obtain ⟨r, hr⟩ := lt_iSup_iff.mp hb
    rw [← M.iSup_cutMassAtBeta_eq hβc r 0] at hr
    obtain ⟨β', hr⟩ := lt_iSup_iff.mp hr
    obtain ⟨hβ', hb'⟩ := lt_iSup_iff.mp hr
    have hleft : Set.Ici β' ∈ 𝓝[<] βc :=
      nhdsWithin_le_nhds (Ici_mem_nhds hβ')
    have hprod : (Set.Ici β') ×ˢ (Set.Ici r) ∈ (𝓝[<] βc) ×ˢ atTop :=
      Filter.prod_mem_prod hleft (Ici_mem_atTop r)
    filter_upwards [hprod] with z hz
    exact lt_of_lt_of_le hb'
      ((M.cutMassAtBeta_mono hz.1 r 0).trans
        (M.cutMassAtBeta_mono_radius z.1 hz.2))
  · intro b hb
    filter_upwards [hub] with z hz
    exact lt_of_le_of_lt hz hb

/-- At fixed intensity, the origin's cutoff means converge to its uncut mean as
the radius tends to infinity.  Both values may be `⊤`. -/
theorem tendsto_cutMassAtBeta_radius_atTop (β : ℝ≥0) :
    Tendsto (fun r : ℝ => M.cutMassAtBeta β r 0) atTop
      (𝓝 (M.uncutMean β)) := by
  rw [← M.iSup_cutMassAtBeta_radius_eq β]
  exact tendsto_atTop_iSup fun _r _r' hrr' =>
    M.cutMassAtBeta_mono_radius β hrr'

/-- The strict reduced coefficient of Definition I.1.5 tends to one as its cutoff
radius tends to infinity. -/
theorem tendsto_cutCoeffNN_atTop {t0 : ℝ} (ht0 : 0 < t0) :
    Tendsto (M.cutCoeffNN t0) atTop (𝓝 1) := by
  have hKt0 : 0 < M.K t0 := M.K_pos ht0
  have hquot : Tendsto (fun r : ℝ => M.K r / (2 * M.K t0)) atTop (𝓝 0) := by
    have h := M.tendsto_K_atTop_zero.div_const (2 * M.K t0)
    simpa using h
  have hmin : Tendsto (fun r : ℝ => min (1 / 2 : ℝ) (M.K r / (2 * M.K t0)))
      atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).min hquot
  have hsub : Tendsto (fun r : ℝ => 1 - min (1 / 2 : ℝ) (M.K r / (2 * M.K t0)))
      atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hmin
  have hreal : Tendsto (M.cutCoeff t0) atTop (𝓝 1) := by
    change Tendsto (fun r : ℝ => min 1 (1 - min (1 / 2 : ℝ) (M.K r / (2 * M.K t0))))
      atTop (𝓝 1)
    simpa only [min_self] using (tendsto_const_nhds (x := (1 : ℝ))).min hsub
  change Tendsto (Real.toNNReal ∘ M.cutCoeff t0) atTop (𝓝 1)
  simpa only [Real.toNNReal_one] using
    (continuous_real_toNNReal.tendsto (1 : ℝ)).comp hreal

/-- Multiplying a fixed positive intensity by the strict cutoff coefficients gives a
family which approaches that intensity strictly from below. -/
theorem tendsto_mul_cutCoeffNN_Iio {βc : ℝ≥0} (hβc : 0 < βc)
    {t0 : ℝ} (ht0 : 0 < t0) :
    Tendsto (fun r : ℝ => βc * M.cutCoeffNN t0 r) atTop (𝓝[<] βc) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa using (tendsto_const_nhds (x := βc)).mul (M.tendsto_cutCoeffNN_atTop ht0)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hc : M.cutCoeffNN t0 r < 1 := M.cutCoeffNN_lt_one ht0 hr
    calc
      βc * M.cutCoeffNN t0 r < βc * 1 := mul_lt_mul_of_pos_left hc hβc
      _ = βc := mul_one βc

/-- **Explicit reduced-intensity diagonal limit.**  Along the same radius used to
form the Definition I.1.5 coefficient, `E_{βc*c_r,r}|K_0|` tends to the uncut moment at
`βc`.  Every approximant has intensity strictly below `βc`; no subcritical finiteness
input or finite endpoint mean is assumed. -/
theorem tendsto_cutMassAtBeta_mul_cutCoeffNN_diagonal {βc : ℝ≥0} (hβc : 0 < βc)
    {t0 : ℝ} (ht0 : 0 < t0) :
    Tendsto (fun r : ℝ => M.cutMassAtBeta (βc * M.cutCoeffNN t0 r) r 0) atTop
      (𝓝 (M.uncutMean βc)) := by
  have hmul := M.tendsto_mul_cutCoeffNN_Iio (βc := βc) hβc ht0
  have hid : Tendsto (fun r : ℝ => r) atTop atTop := tendsto_id
  have hpair : Tendsto (fun r : ℝ => (βc * M.cutCoeffNN t0 r, r)) atTop
      ((𝓝[<] βc) ×ˢ atTop) := hmul.prodMk hid
  have hlim := M.tendsto_cutMassAtBeta_prod_Iio_atTop (βc := βc) hβc
  have hdiag := hlim.comp hpair
  refine (tendsto_congr (fun r : ℝ => ?_)).mp hdiag
  rfl

/-- The uncut means along the Definition I.1.5 reduced intensities approach the
uncut mean at the endpoint in `ℝ≥0∞`. -/
theorem tendsto_uncutMean_mul_cutCoeffNN_atTop {βc : ℝ≥0} (hβc : 0 < βc)
    {t0 : ℝ} (ht0 : 0 < t0) :
    Tendsto (fun r : ℝ => M.uncutMean (βc * M.cutCoeffNN t0 r)) atTop
      (𝓝 (M.uncutMean βc)) :=
  (M.tendsto_uncutMean_Iio hβc).comp (M.tendsto_mul_cutCoeffNN_Iio hβc ht0)

end SourceModelData

namespace Witness

/-- Coercion of the sharp power-law reduced coefficient at radius `R ≥ 2`. -/
theorem coe_sharpReducedCoeff (d : ℕ) (α : ℝ) (hα : 0 < α) {R : ℝ}
    (hR : 2 ≤ R) :
    ((Real.toNNReal (1 - (2 / R) ^ ((d : ℝ) + α)) : ℝ≥0) : ℝ) =
      1 - (2 / R) ^ ((d : ℝ) + α) := by
  apply Real.coe_toNNReal
  have hR0 : (0 : ℝ) < R := lt_of_lt_of_le (by norm_num) hR
  have hp : (0 : ℝ) ≤ (d : ℝ) + α := by positivity
  have hb0 : (0 : ℝ) ≤ 2 / R := by positivity
  have hb1 : 2 / R ≤ 1 := (div_le_one hR0).mpr hR
  have hq : (2 / R) ^ ((d : ℝ) + α) ≤ 1 := Real.rpow_le_one hb0 hb1 hp
  linarith

/-- The sharp power-law coefficient is strictly below one at every `R ≥ 2`. -/
theorem sharpReducedCoeff_lt_one (d : ℕ) (α : ℝ) (hα : 0 < α) {R : ℝ}
    (hR : 2 ≤ R) :
    Real.toNNReal (1 - (2 / R) ^ ((d : ℝ) + α)) < 1 := by
  rw [← NNReal.coe_lt_coe, coe_sharpReducedCoeff d α hα hR, NNReal.coe_one]
  have hR0 : (0 : ℝ) < R := lt_of_lt_of_le (by norm_num) hR
  have hq : 0 < (2 / R) ^ ((d : ℝ) + α) :=
    Real.rpow_pos_of_pos (by positivity) ((d : ℝ) + α)
  linarith

/-- The sharp power-law reduced coefficients approach one as `R → ∞`. -/
theorem tendsto_sharpReducedCoeff_atTop (d : ℕ) (α : ℝ) (hα : 0 < α) :
    Tendsto (fun R : ℝ => Real.toNNReal (1 - (2 / R) ^ ((d : ℝ) + α)))
      atTop (𝓝 1) := by
  have hp : (0 : ℝ) < (d : ℝ) + α := by positivity
  have hpow : Tendsto (fun R : ℝ => (2 / R) ^ ((d : ℝ) + α)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun R : ℝ => R ^ ((d : ℝ) + α)) atTop atTop :=
      tendsto_rpow_atTop hp
    have h2 : Tendsto (fun R : ℝ => 2 ^ ((d : ℝ) + α) / R ^ ((d : ℝ) + α))
        atTop (𝓝 0) := h1.const_div_atTop _
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    rw [Real.div_rpow (by norm_num) hR.le]
  have hreal : Tendsto (fun R : ℝ => 1 - (2 / R) ^ ((d : ℝ) + α))
      atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hpow
  change Tendsto
    (Real.toNNReal ∘ fun R : ℝ => 1 - (2 / R) ^ ((d : ℝ) + α)) atTop (𝓝 1)
  simpa only [Real.toNNReal_one] using
    (continuous_real_toNNReal.tendsto (1 : ℝ)).comp hreal

/-- The intensities obtained from the sharp power-law coefficients approach a
positive endpoint strictly from below. -/
theorem tendsto_mul_sharpReducedCoeff_Iio (d : ℕ) (α : ℝ) (hα : 0 < α)
    {βc : ℝ≥0} (hβc : 0 < βc) :
    Tendsto (fun R : ℝ =>
      βc * Real.toNNReal (1 - (2 / R) ^ ((d : ℝ) + α))) atTop (𝓝[<] βc) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa using
      (tendsto_const_nhds (x := βc)).mul (tendsto_sharpReducedCoeff_atTop d α hα)
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with R hR
    have hc := sharpReducedCoeff_lt_one d α hα hR
    calc
      βc * Real.toNNReal (1 - (2 / R) ^ ((d : ℝ) + α)) < βc * 1 :=
        mul_lt_mul_of_pos_left hc hβc
      _ = βc := mul_one βc

/-- **Canonical power-law reduced diagonal.**  At the literal
`sourceModelWitness`, the cutoff means at the sharp reduced intensities
`βc * (1 - (2/R)^(d+α))` converge to the uncut mean at `βc`. -/
theorem sourceModelWitness_tendsto_cutMassAtBeta_sharpReduced_diagonal
    (d : ℕ) (hd : 1 ≤ d) (α : ℝ) (hα : 0 < α)
    (hβc : 0 < (sourceModelWitness d hd α hα).betaCrit) :
    Tendsto (fun R : ℝ => (sourceModelWitness d hd α hα).cutMassAtBeta
      ((sourceModelWitness d hd α hα).betaCrit *
        Real.toNNReal (1 - (2 / R) ^ ((d : ℝ) + α))) R 0) atTop
      (𝓝 ((sourceModelWitness d hd α hα).uncutMean
        (sourceModelWitness d hd α hα).betaCrit)) := by
  have hmul := tendsto_mul_sharpReducedCoeff_Iio d α hα hβc
  have hid : Tendsto (fun R : ℝ => R) atTop atTop := tendsto_id
  have hpair := hmul.prodMk hid
  have hlim := (sourceModelWitness d hd α hα).tendsto_cutMassAtBeta_prod_Iio_atTop hβc
  have hdiag := hlim.comp hpair
  refine (tendsto_congr (fun R : ℝ => ?_)).mp hdiag
  rfl

/-- The canonical uncut means along the sharp reduced intensities approach the
uncut endpoint mean in `ℝ≥0∞`. -/
theorem sourceModelWitness_tendsto_uncutMean_sharpReduced
    (d : ℕ) (hd : 1 ≤ d) (α : ℝ) (hα : 0 < α)
    (hβc : 0 < (sourceModelWitness d hd α hα).betaCrit) :
    Tendsto (fun R : ℝ => (sourceModelWitness d hd α hα).uncutMean
      ((sourceModelWitness d hd α hα).betaCrit *
        Real.toNNReal (1 - (2 / R) ^ ((d : ℝ) + α)))) atTop
      (𝓝 ((sourceModelWitness d hd α hα).uncutMean
        (sourceModelWitness d hd α hα).betaCrit)) :=
  ((sourceModelWitness d hd α hα).tendsto_uncutMean_Iio hβc).comp
    (tendsto_mul_sharpReducedCoeff_Iio d α hα hβc)

/-- **Exact same-radius comparison at the canonical power law.**  The critical
cutoff mean at `R ≥ 2` is bounded by the uncut mean at the sharp reduced intensity
`βc * (1 - (2/R)^(d+α))`.  No finiteness is asserted for either side. -/
theorem sourceModelWitness_critical_cutoff_le_sharpReduced
    (d : ℕ) (hd : 1 ≤ d) (α : ℝ) (hα : 0 < α) {R : ℝ} (hR : 2 ≤ R) :
    (sourceModelWitness d hd α hα).cutMassAtBeta
      (sourceModelWitness d hd α hα).betaCrit R 0 ≤
    (sourceModelWitness d hd α hα).uncutMean
      ((sourceModelWitness d hd α hα).betaCrit *
        Real.toNNReal (1 - (2 / R) ^ ((d : ℝ) + α))) := by
  have hR0 : (0 : ℝ) < R := lt_of_lt_of_le (by norm_num) hR
  apply (sourceModelWitness d hd α hα).cutMassAtBeta_le_uncutMean_mul
  apply cutKernel_le_of_le_coe d hd α hα hR hR0 le_rfl
  rw [coe_sharpReducedCoeff d α hα hR]

/-- **Canonical two-sided asymptotic interface.**  The critical cutoff mean and
its sharp reduced-intensity majorant have the same extended-real limit, while the
pointwise majorization holds for every `R ≥ 2`.  This is a comparison theorem, not
a proof of subcritical mean finiteness or of a finite critical endpoint. -/
theorem sourceModelWitness_sharpReduced_comparison
    (d : ℕ) (hd : 1 ≤ d) (α : ℝ) (hα : 0 < α)
    (hβc : 0 < (sourceModelWitness d hd α hα).betaCrit) :
    (∀ R : ℝ, 2 ≤ R →
      (sourceModelWitness d hd α hα).cutMassAtBeta
        (sourceModelWitness d hd α hα).betaCrit R 0 ≤
      (sourceModelWitness d hd α hα).uncutMean
        ((sourceModelWitness d hd α hα).betaCrit *
          Real.toNNReal (1 - (2 / R) ^ ((d : ℝ) + α)))) ∧
      Tendsto (fun R : ℝ => (sourceModelWitness d hd α hα).cutMassAtBeta
        (sourceModelWitness d hd α hα).betaCrit R 0) atTop
        (𝓝 ((sourceModelWitness d hd α hα).uncutMean
          (sourceModelWitness d hd α hα).betaCrit)) ∧
      Tendsto (fun R : ℝ => (sourceModelWitness d hd α hα).uncutMean
        ((sourceModelWitness d hd α hα).betaCrit *
          Real.toNNReal (1 - (2 / R) ^ ((d : ℝ) + α)))) atTop
        (𝓝 ((sourceModelWitness d hd α hα).uncutMean
          (sourceModelWitness d hd α hα).betaCrit)) := by
  exact ⟨fun _ hR => sourceModelWitness_critical_cutoff_le_sharpReduced d hd α hα hR,
    (sourceModelWitness d hd α hα).tendsto_cutMassAtBeta_radius_atTop
      (sourceModelWitness d hd α hα).betaCrit,
    sourceModelWitness_tendsto_uncutMean_sharpReduced d hd α hα hβc⟩

end Witness

end PercLib.CriticalLRP.Orchestration

set_option linter.hashCommand false

open PercLib.CriticalLRP.Orchestration

#print axioms SourceModelData.tendsto_uncutMean_Iio
#print axioms SourceModelData.tendsto_cutMassAtBeta_prod_Iio_atTop
#print axioms SourceModelData.tendsto_cutMassAtBeta_radius_atTop
#print axioms SourceModelData.tendsto_cutCoeffNN_atTop
#print axioms SourceModelData.tendsto_mul_cutCoeffNN_Iio
#print axioms SourceModelData.tendsto_cutMassAtBeta_mul_cutCoeffNN_diagonal
#print axioms SourceModelData.tendsto_uncutMean_mul_cutCoeffNN_atTop
#print axioms Witness.coe_sharpReducedCoeff
#print axioms Witness.sharpReducedCoeff_lt_one
#print axioms Witness.tendsto_sharpReducedCoeff_atTop
#print axioms Witness.tendsto_mul_sharpReducedCoeff_Iio
#print axioms Witness.sourceModelWitness_tendsto_cutMassAtBeta_sharpReduced_diagonal
#print axioms Witness.sourceModelWitness_tendsto_uncutMean_sharpReduced
#print axioms Witness.sourceModelWitness_critical_cutoff_le_sharpReduced
#print axioms Witness.sourceModelWitness_sharpReduced_comparison
