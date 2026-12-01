/-
Copyright (c) 2026 PercLib contributors. Released under Apache 2.0.
-/

module

public import PercLib.CriticalLRP.Analysis.NearCritical.AnalyticBound
public import PercLib.CriticalLRP.MomentMonotonicity.ReducedCoefficients.Main
public import PercLib.CriticalLRP.Analysis.SecondMomentCase3.CriticalVolumeTail.CanonicalTail
public import PercLib.CriticalLRP.VolumeMoments.FirstMoment.Divergence

/-!
# Model regularity for the near-critical susceptibility bound

Source: T. Hutchcroft, *Critical long-range percolation I: High effective
dimension*, arXiv:2508.18807v1, Proposition I.4.15, Case 3, and its citation of
Hutchcroft, *On the derivation of mean-field percolation critical exponents
from the triangle condition*, Corollary 1.2.

This file supplies the model-side monotonicity and left-critical divergence used
by `NearCritical.susceptibility_bound_of_derivative_lower_bound`. The monotonicity
uses the actual uncut long-range law. Divergence follows from the already proved
extended-real left continuity of its cluster-volume expectation together with
an explicit infinite critical mean. The lower half of Theorem I.2.14 supplies
the latter as a separate optional specialization.

Subcritical finiteness remains the named `SubcriticalFiniteMean` hypothesis.
It is used only to convert the finite values with `ENNReal.toReal`; it is not
inferred from zero percolation probability, and no finite critical mean is
assumed. The derivative inequality, smooth derivative representative, and
triangle envelope remain explicit hypotheses of the final analytic application.
-/

set_option autoImplicit false
set_option linter.hashCommand false

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace PercLib.CriticalLRP

/-- If an extended-nonnegative function tends to `⊤`, its real conversion tends
 to `atTop` provided its values are eventually finite. The finiteness clause is
 indispensable because `(⊤ : ℝ≥0∞).toReal = 0`. -/
theorem tendsto_toReal_atTop_of_tendsto_nhds_top {ι : Type*}
    {l : Filter ι} {f : ι → ℝ≥0∞}
    (h : Tendsto f l (𝓝 ⊤)) (hfin : ∀ᶠ i in l, f i ≠ ⊤) :
    Tendsto (fun i => (f i).toReal) l atTop := by
  rw [tendsto_atTop]
  intro b
  have hlt : ENNReal.ofReal (max b 0) < (⊤ : ℝ≥0∞) := ENNReal.ofReal_lt_top
  have hev : ∀ᶠ i in l, ENNReal.ofReal (max b 0) < f i :=
    h.eventually (isOpen_Ioi.mem_nhds hlt)
  filter_upwards [hev, hfin] with i h1 h2
  have h3 : ENNReal.ofReal (max b 0) ≤ f i := h1.le
  have h4 : (ENNReal.ofReal (max b 0)).toReal ≤ (f i).toReal :=
    ENNReal.toReal_mono h2 h3
  rw [ENNReal.toReal_ofReal (le_max_right b 0)] at h4
  exact (le_max_left b 0).trans h4

/-- Non-vacuity of the finite conversion above: the values are finite and the
real answers are genuinely unbounded, not a constant or a `⊤ ↦ 0` artifact. -/
example : Tendsto (fun n : ℕ => (n : ℝ≥0∞).toReal) atTop atTop := by
  apply tendsto_toReal_atTop_of_tendsto_nhds_top ENNReal.tendsto_nat_nhds_top
  exact Eventually.of_forall (fun n => ENNReal.natCast_ne_top n)

namespace Orchestration.SourceModelData

open Orchestration

variable (M : SourceModelData)

/-- The uncut susceptibility is left continuous in the intensity in `ℝ≥0∞`,
including when its endpoint value is `⊤`. This is the actual source law, not a
finite-volume or range-truncated substitute. -/
theorem tendsto_lawSusceptibility_Iio {βc : ℝ≥0} (hβc : 0 < βc) :
    Tendsto M.lawSusceptibility (𝓝[<] βc) (𝓝 (M.lawSusceptibility βc)) := by
  have hbase := PercLib.CriticalLRP.tendsto_lintegral_clusterVol_longRangeMeasure
    (J := M.kernel) M.kernel_nonneg (βc := (βc : ℝ)) (by exact_mod_cast hβc) (0 : M.V)
  have hcoe : Tendsto (fun β : ℝ≥0 => (β : ℝ)) (𝓝[<] βc)
      (𝓝[<] (βc : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact NNReal.continuous_coe.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with β hβ
      exact_mod_cast hβ
  have hcomp := hbase.comp hcoe
  have hfun : ∀ β : ℝ≥0,
      (∫⁻ ω, clusterVol ω (0 : M.V) ∂(longRangeMeasure M.kernel M.kernel_nonneg
        (NNReal.mk (max (β : ℝ) 0) (le_max_right (β : ℝ) 0)))) =
        M.lawSusceptibility β := by
    intro β
    have hβ : NNReal.mk (max (β : ℝ) 0) (le_max_right (β : ℝ) 0) = β := by
      apply NNReal.eq
      simp
    change (∫⁻ ω, clusterVol ω (0 : M.V) ∂(longRangeMeasure M.kernel M.kernel_nonneg
      (NNReal.mk (max (β : ℝ) 0) (le_max_right (β : ℝ) 0)))) =
        ∫⁻ ω, clusterVol ω (0 : M.V) ∂(longRangeMeasure M.kernel M.kernel_nonneg β)
    rw [hβ]
  have hval :
      (∫⁻ ω, clusterVol ω (0 : M.V) ∂(longRangeMeasure M.kernel M.kernel_nonneg
        (NNReal.mk (max (βc : ℝ) 0) (le_max_right (βc : ℝ) 0)))) =
        M.lawSusceptibility βc := by
    have hβ : NNReal.mk (max (βc : ℝ) 0) (le_max_right (βc : ℝ) 0) = βc := by
      apply NNReal.eq
      simp
    change (∫⁻ ω, clusterVol ω (0 : M.V) ∂(longRangeMeasure M.kernel M.kernel_nonneg
      (NNReal.mk (max (βc : ℝ) 0) (le_max_right (βc : ℝ) 0)))) =
        ∫⁻ ω, clusterVol ω (0 : M.V) ∂(longRangeMeasure M.kernel M.kernel_nonneg βc)
    rw [hβ]
  rw [hval] at hcomp
  exact (tendsto_congr hfun).mp hcomp

/-- Left-critical divergence in `ℝ≥0∞`. The infinite critical mean is an
explicit model input; no finite endpoint value is fabricated. -/
theorem tendsto_lawSusceptibility_nhds_top
    (hβc : 0 < M.betaCrit) (htop : M.lawSusceptibility M.betaCrit = ⊤) :
    Tendsto M.lawSusceptibility (𝓝[<] M.betaCrit) (𝓝 ⊤) := by
  simpa only [htop] using M.tendsto_lawSusceptibility_Iio hβc

/-- The real susceptibility on nonnegative subcritical intensities diverges as
`β ↑ β_c`, provided the critical mean is infinite and every strictly
subcritical mean is finite. -/
theorem tendsto_lawSusceptibility_toReal_nhdsLT_atTop
    (hβc : 0 < M.betaCrit) (hsub : M.SubcriticalFiniteMean)
    (htop : M.lawSusceptibility M.betaCrit = ⊤) :
    Tendsto (fun β : ℝ≥0 => (M.lawSusceptibility β).toReal)
      (𝓝[<] M.betaCrit) atTop := by
  apply tendsto_toReal_atTop_of_tendsto_nhds_top
    (M.tendsto_lawSusceptibility_nhds_top hβc htop)
  filter_upwards [self_mem_nhdsWithin] with β hβ
  exact hsub β hβ

/-- Real-parameter form of the source's subcritical monotonicity. Finiteness is
needed only at the larger intensity and follows there from `hsub`. -/
theorem monotoneOn_lawSusceptibility_toReal_real {a : ℝ}
    (hβc : 0 < M.betaCrit) (hsub : M.SubcriticalFiniteMean) :
    MonotoneOn (fun β : ℝ => (M.lawSusceptibility β.toNNReal).toReal)
      (Ico a (M.betaCrit : ℝ)) := by
  have hbc : (0 : ℝ) < (M.betaCrit : ℝ) := by exact_mod_cast hβc
  intro x _hx y hy hxy
  apply ENNReal.toReal_mono
  · apply hsub y.toNNReal
    simpa using (Real.toNNReal_lt_toNNReal_iff hbc).2 hy.2
  · exact M.uncutMean_mono (Real.toNNReal_mono hxy)

/-- The real susceptibility is at least one on every strictly subcritical
interval. This is the actual cluster-volume lower bound from the root itself. -/
theorem one_le_lawSusceptibility_toReal_real {a : ℝ}
    (hβc : 0 < M.betaCrit) (hsub : M.SubcriticalFiniteMean) :
    ∀ β ∈ Ico a (M.betaCrit : ℝ),
      1 ≤ (M.lawSusceptibility β.toNNReal).toReal := by
  have hbc : (0 : ℝ) < (M.betaCrit : ℝ) := by exact_mod_cast hβc
  intro β hβ
  have hlt : β.toNNReal < M.betaCrit := by
    simpa using (Real.toNNReal_lt_toNNReal_iff hbc).2 hβ.2
  have hfin : M.lawSusceptibility β.toNNReal ≠ ⊤ := hsub β.toNNReal hlt
  have h := ENNReal.toReal_mono hfin (M.one_le_uncutMean β.toNNReal)
  simpa using h

/-- The real-parameter divergence required by the near-critical analytic bound.
The clamp `β.toNNReal` is inactive on the positive interval `[a, β_c)` used
there; it merely gives the function a total definition on `ℝ`. -/
theorem tendsto_lawSusceptibility_toReal_real_nhdsLT_atTop
    (hβc : 0 < M.betaCrit) (hsub : M.SubcriticalFiniteMean)
    (htop : M.lawSusceptibility M.betaCrit = ⊤) :
    Tendsto (fun β : ℝ => (M.lawSusceptibility β.toNNReal).toReal)
      (𝓝[<] (M.betaCrit : ℝ)) atTop := by
  have hbc : (0 : ℝ) < (M.betaCrit : ℝ) := by exact_mod_cast hβc
  have hNN : Tendsto Real.toNNReal (𝓝[<] (M.betaCrit : ℝ))
      (𝓝[<] M.betaCrit) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · simpa using (continuous_real_toNNReal.tendsto (M.betaCrit : ℝ)).mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with β hβ
      change β.toNNReal < M.betaCrit
      simpa using (Real.toNNReal_lt_toNNReal_iff hbc).2 hβ
  apply tendsto_toReal_atTop_of_tendsto_nhds_top
    ((M.tendsto_lawSusceptibility_nhds_top hβc htop).comp hNN)
  filter_upwards [self_mem_nhdsWithin] with β hβ
  apply hsub
  simpa using (Real.toNNReal_lt_toNNReal_iff hbc).2 hβ

/-- If the pointwise lower half of Theorem I.2.14 is available, it supplies the
infinite critical mean and hence the real left-critical divergence above. The
subcritical sharpness input remains separate. -/
theorem tendsto_lawSusceptibility_toReal_real_nhdsLT_atTop_of_rpow_lower
    (hβc : 0 < M.betaCrit) (hsub : M.SubcriticalFiniteMean)
    {c : ℝ} (hc : 0 < c) (hαd : M.α < (M.d : ℝ))
    (hlow : ∀ x : M.V, x ≠ 0 →
      c * (M.S.dist 0 x) ^ (-(M.d : ℝ) + M.α) ≤ M.twoPoint M.betaCrit 0 x) :
    Tendsto (fun β : ℝ => (M.lawSusceptibility β.toNNReal).toReal)
      (𝓝[<] (M.betaCrit : ℝ)) atTop := by
  apply M.tendsto_lawSusceptibility_toReal_real_nhdsLT_atTop hβc hsub
  exact I42C.uncutFirstMoment_eq_top_of_rpow_lower M hc hαd hlow

/-- The existing near-critical analytic bound, now with its `hχ`, `hmono`, and
`hdiv` inputs proved at the actual uncut source law. The remaining hypotheses
are exactly the derivative/triangle analysis and subcritical/critical model
inputs displayed in the statement. -/
theorem susceptibility_bound_of_derivative_lower_bound_at_source
    {Δ χ' : ℝ → ℝ} {a D β : ℝ}
    (hβc : 0 < M.betaCrit) (hsub : M.SubcriticalFiniteMean)
    (htop : M.lawSusceptibility M.betaCrit = ⊤)
    (ha : 0 < a) (habc : a < (M.betaCrit : ℝ))
    (hβ : β ∈ Ico a (M.betaCrit : ℝ))
    (hΔ : ∀ x ∈ Ico a (M.betaCrit : ℝ), 1 ≤ Δ x ∧ Δ x ≤ D)
    (hderiv : ∀ x ∈ Ico a (M.betaCrit : ℝ),
      HasDerivAt (fun t : ℝ => (M.lawSusceptibility t.toNNReal).toReal) (χ' x) x)
    (hbound : ∀ x ∈ Ico a (M.betaCrit : ℝ),
      (M.lawSusceptibility x.toNNReal).toReal *
          ((M.lawSusceptibility x.toNNReal).toReal - Δ x) /
          (3 * x ^ 2 * (Δ x) ^ 2) ≤ χ' x)
    (hcont : ContinuousOn χ' (Ico a (M.betaCrit : ℝ))) :
    (M.lawSusceptibility β.toNNReal).toReal ≤
      (D ^ 2 * (3 * (M.betaCrit : ℝ) ^ 2 + (M.betaCrit : ℝ))) /
        ((M.betaCrit : ℝ) - β) := by
  exact NearCritical.susceptibility_bound_of_derivative_lower_bound
    (χ := fun t : ℝ => (M.lawSusceptibility t.toNNReal).toReal)
    ha habc hβ
    (M.one_le_lawSusceptibility_toReal_real hβc hsub)
    (M.monotoneOn_lawSusceptibility_toReal_real hβc hsub)
    hΔ hderiv hbound hcont
    (M.tendsto_lawSusceptibility_toReal_real_nhdsLT_atTop hβc hsub htop)

end Orchestration.SourceModelData
end PercLib.CriticalLRP

set_option linter.style.longLine false

#print axioms PercLib.CriticalLRP.tendsto_toReal_atTop_of_tendsto_nhds_top
#print axioms PercLib.CriticalLRP.Orchestration.SourceModelData.tendsto_lawSusceptibility_Iio
#print axioms PercLib.CriticalLRP.Orchestration.SourceModelData.tendsto_lawSusceptibility_nhds_top
#print axioms PercLib.CriticalLRP.Orchestration.SourceModelData.tendsto_lawSusceptibility_toReal_nhdsLT_atTop
#print axioms PercLib.CriticalLRP.Orchestration.SourceModelData.monotoneOn_lawSusceptibility_toReal_real
#print axioms PercLib.CriticalLRP.Orchestration.SourceModelData.one_le_lawSusceptibility_toReal_real
#print axioms PercLib.CriticalLRP.Orchestration.SourceModelData.tendsto_lawSusceptibility_toReal_real_nhdsLT_atTop
#print axioms PercLib.CriticalLRP.Orchestration.SourceModelData.tendsto_lawSusceptibility_toReal_real_nhdsLT_atTop_of_rpow_lower
#print axioms PercLib.CriticalLRP.Orchestration.SourceModelData.susceptibility_bound_of_derivative_lower_bound_at_source
