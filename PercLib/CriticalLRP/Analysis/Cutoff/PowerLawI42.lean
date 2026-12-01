/-
Copyright (c) 2026 PercLib contributors. Released under Apache 2.0.

Hutchcroft, *Critical long-range percolation I: High effective dimension*,
arXiv:2508.18807v1, Proposition I.4.2, Case 3 (triangle condition).

Canonical exact-power-law assembly.  The derivative and absolute-continuity proofs
are off the attained radii; no differentiability is asserted at a corner radius.
-/
module

public import PercLib.CriticalLRP.Analysis.Cutoff.OffCorner.PowerLawContinuity
public import PercLib.CriticalLRP.Analysis.Cutoff.OffCorner.LargeRadiusMoments
public import PercLib.CriticalLRP.Analysis.Cutoff.OffCorner.AeDerivativeHandoff
public import PercLib.CriticalLRP.Analysis.Cutoff.TriangleDifferential
public import PercLib.CriticalLRP.Analysis.Cutoff.CutoffDefect.Limit
public import PercLib.CriticalLRP.Analysis.Cutoff.OffCorner.RadiusMeasurability.Statistics
public import PercLib.CriticalLRP.MomentMonotonicity.ReducedCoefficients.Main
public import PercLib.CriticalLRP.Orchestration.SourceNormTransport

/-!
# The canonical power-law first-moment asymptotic

The off-corner cutoff derivative and compact absolute-continuity proof give
an exact normalized limit in the triangle case, with all remaining source
probabilistic inputs retained explicitly.
-/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.style.longLine false

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Topology

namespace PercLib.CriticalLRP.PowerLawI42

open Orchestration BallAverage PivotFlux CutoffDefect

/-- Critical-mean divergence rules out the zero critical intensity.  At zero intensity
the source law is the point mass at the empty configuration, whose rooted cluster has size one. -/
theorem betaCrit_pos_of_uncutMean_eq_top (M : SourceModelData)
    (htop : M.uncutMean M.betaCrit = ⊤) : 0 < (M.betaCrit : ℝ) := by
  rcases eq_or_lt_of_le (NNReal.coe_nonneg M.betaCrit) with hzero | hpos
  · exfalso
    have hβ0 : M.betaCrit = 0 := NNReal.coe_eq_zero.mp hzero.symm
    have hlaw : M.law 0 = Measure.dirac (∅ : Config M.V) :=
      SourceNormTransport.source_law_zero M
    have hmean : M.uncutMean 0 = 1 := by
      rw [SourceModelData.uncutMean, hlaw]
      rw [lintegral_dirac' (∅ : Config M.V) (measurable_clusterVol _)]
      simp [clusterVol_eq_encard, cluster_empty]
    rw [hβ0, hmean] at htop
    simp at htop
  · exact hpos

/-- The exact power-law cutoff mass has the source ODE (I.4.6) almost everywhere on every
positive tail on which its first cutoff moment is finite. -/
theorem sourceModelWitness_ae_cutMassReal_ode
    (d : ℕ) (hd : 1 ≤ d) (α : ℝ) (hα : 0 < α) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (h1 : ∀ t : ℝ, r₀ ≤ t →
      (Witness.sourceModelWitness d hd α hα).cutMoment 1 t ≠ ⊤) :
    let M := Witness.sourceModelWitness d hd α hα
    ∀ᵐ t ∂(volume.restrict (Set.Ici r₀)),
      HasDerivAt M.cutMassReal
        ((M.betaCrit : ℝ) * (1 - I420Case3.cutError M t) * t ^ (-M.α - 1) *
          (M.cutMassReal t) ^ 2) t := by
  let M := Witness.sourceModelWitness d hd α hα
  change ∀ᵐ t ∂(volume.restrict (Set.Ici r₀)),
    HasDerivAt M.cutMassReal
      ((M.betaCrit : ℝ) * (1 - I420Case3.cutError M t) * t ^ (-M.α - 1) *
        (M.cutMassReal t) ^ 2) t
  filter_upwards [M.ae_notMem_attainedRadii_Ici r₀, ae_restrict_mem measurableSet_Ici]
    with t htoff ht
  have htge : r₀ ≤ t := ht
  have ht0 : 0 < t := hr₀.trans_le htge
  have hoff : t ∉ M.cornerRadii := by
    rwa [← M.attainedRadii_eq_cornerRadii]
  have hderiv := Witness.sourceModelWitness_hasDerivAt_cutMassReal_powerLaw_of_firstMoment
    d hd α hα ht0 (lt_add_one t) hoff (h1 (t + 1) (by linarith [htge]))
  have h2t : M.cutMoment 2 t ≠ ⊤ :=
    Witness.sourceModelWitness_cutMoment_two_ne_top d hd α hα ht0 (h1 t htge)
  have habs : |deriv M.K t| = t ^ (-(d : ℝ) - α - 1) := by
    simpa only [add_zero, one_mul] using
      Witness.abs_deriv_sourceModelWitness_K d hd α hα ht0
  have hflux : (M.betaCrit : ℝ) * t ^ (-(d : ℝ) - α - 1) * M.exclScalar t =
      (M.betaCrit : ℝ) * |deriv M.K t| * (E1Sign.exclMass M t).toReal := by
    rw [habs]
    rfl
  have hode := PowerLawTriangle.cutMass_ODE_at_of_flux M ht0 h2t hflux
  rw [hode] at hderiv
  simpa only [I420Case3.cutError, SourceModelData.cutMassReal,
    mul_comm, mul_left_comm, mul_assoc] using hderiv

/-- Absolute continuity of the exact power-law cutoff mass on compact intervals of a positive
first-moment-finite tail.  The exceptional attained radii are handled as a finite set on each
compact interval, not removed by asserting a derivative at them. -/
theorem sourceModelWitness_cutMassReal_ac_tail
    (d : ℕ) (hd : 1 ≤ d) (α : ℝ) (hα : 0 < α) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (h1 : ∀ t : ℝ, r₀ ≤ t →
      (Witness.sourceModelWitness d hd α hα).cutMoment 1 t ≠ ⊤) :
    let M := Witness.sourceModelWitness d hd α hα
    ∀ R : ℝ, r₀ ≤ R → AbsolutelyContinuousOnInterval M.cutMassReal r₀ R := by
  let M := Witness.sourceModelWitness d hd α hα
  change ∀ R : ℝ, r₀ ≤ R → AbsolutelyContinuousOnInterval M.cutMassReal r₀ R
  intro R hR
  have h1R : M.cutMoment 1 (R + 1) ≠ ⊤ := h1 (R + 1) (by linarith)
  have hfin : M.cutMassAt (R + 1) 0 ≠ ⊤ := by
    rwa [M.cutMassAt_zero_eq_cutMoment]
  have h2R : M.cutMoment 2 R ≠ ⊤ :=
    Witness.sourceModelWitness_cutMoment_two_ne_top d hd α hα (hr₀.trans_le hR) (h1 R hR)
  have hKbound : ∀ r ∈ Set.Icc r₀ R, |deriv M.K r| ≤ r₀ ^ (-(d : ℝ) - α - 1) := by
    intro r hr
    have hr0 : 0 < r := hr₀.trans_le hr.1
    have habs : |deriv M.K r| = r ^ (-(d : ℝ) - α - 1) := by
      simpa only [add_zero, one_mul] using
        Witness.abs_deriv_sourceModelWitness_K d hd α hα hr0
    rw [habs]
    have hnonpos : -(d : ℝ) - α - 1 ≤ 0 := by
      have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      linarith
    exact Real.rpow_le_rpow_of_nonpos hr₀ hr.1 hnonpos
  have hgood : ∀ u ∈ Set.Ioo r₀ R, u ∉ M.cornerRadii →
      DifferentiableAt ℝ M.cutMassReal u ∧ |deriv M.cutMassReal u| ≤
        (M.betaCrit : ℝ) * r₀ ^ (-(d : ℝ) - α - 1) *
          (((M.ball R).ncard : ℝ) * (M.cutMoment 2 R).toReal ^ 2) := by
    intro u hu huoff
    have hu0 : 0 < u := hr₀.trans hu.1
    have hderiv := Witness.sourceModelWitness_hasDerivAt_cutMassReal_powerLaw_of_firstMoment
      d hd α hα hu0 (lt_add_one u) huoff (h1 (u + 1) (by linarith [hu.1]))
    refine ⟨hderiv.differentiableAt, ?_⟩
    have hval : deriv M.cutMassReal u = M.rhsScalar u := by
      rw [hderiv.deriv, Witness.sourceModelWitness_rhsScalar_eq d hd α hα hu0]
    rw [hval]
    exact M.abs_rhsScalar_le_of_window hr₀.le hKbound (by positivity) h2R
      (Nat.cast_nonneg _) u ⟨hu.1.le, hu.2.le⟩
  exact M.cutMassReal_absolutelyContinuousOn_of_finite hr₀ hR (lt_add_one R) hfin
    continuous_const.continuousOn (M.finite_cornerRadii_inter_Ioo r₀ R) hgood

/-- **Proposition I.4.2(a), triangle route, for the canonical exact power-law model.**
The radial-tail prerequisite is retained explicitly; this does not claim to derive it from the
triangle condition alone.

The three remaining probabilistic inputs are kept explicit: finiteness of the critical cutoff
first moment on a tail (the sharpness/finite-cutoff input), the uncut critical triangle and the
vanishing of its radial supremum (the triangle/`Qᵣ` input), and divergence of the uncut critical
mean.  No conclusion-named input, finite-window substitution, or `toReal` infinity convention is
used. -/
theorem sourceModelWitness_first_moment_asymptotic_of_triangle
    (d : ℕ) (hd : 1 ≤ d) (α : ℝ) (hα : 0 < α) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (h1 : ∀ t : ℝ, r₀ ≤ t →
      (Witness.sourceModelWitness d hd α hα).cutMoment 1 t ≠ ⊤)
    (htop : (Witness.sourceModelWitness d hd α hα).uncutMean
      (Witness.sourceModelWitness d hd α hα).betaCrit = ⊤)
    (hTri : TriTail.openTriangleSelf (Witness.sourceModelWitness d hd α hα).kernel
      (Witness.sourceModelWitness d hd α hα).kernel_nonneg
      (Witness.sourceModelWitness d hd α hα).betaCrit 0 < ⊤)
    (htail : Tendsto (fun r => nablaSup (Witness.sourceModelWitness d hd α hα)
      (openTriangleNabla (Witness.sourceModelWitness d hd α hα)) r) atTop (𝓝 0)) :
    Tendsto (fun r => ((Witness.sourceModelWitness d hd α hα).cutMassAt r 0).toReal /
      (α / ((Witness.sourceModelWitness d hd α hα).betaCrit : ℝ) * r ^ α))
      atTop (𝓝 1) := by
  let M := Witness.sourceModelWitness d hd α hα
  change Tendsto (fun r => (M.cutMassAt r 0).toReal /
    (M.α / (M.betaCrit : ℝ) * r ^ M.α)) atTop (𝓝 1)
  have hβ : 0 < (M.betaCrit : ℝ) := betaCrit_pos_of_uncutMean_eq_top M htop
  have h1event : ∀ᶠ r : ℝ in atTop, M.cutMoment 1 r ≠ ⊤ := by
    filter_upwards [eventually_ge_atTop r₀] with r hr
    exact h1 r hr
  have hE1 : Tendsto (fun r => PivotFlux.cutE1 M r) atTop (𝓝 0) :=
    cutE1_tendsto_zero_of_triangleCondition M hTri h1event htail
  have h0 : Tendsto (I420Case3.cutError M) atTop (𝓝 0) := by
    change Tendsto (fun r => 1 - (1 - PivotFlux.cutE0 M r) *
      (1 - PivotFlux.cutE1 M r)) atTop (𝓝 0)
    exact CornerSafe.tendsto_one_sub_mul (PivotFlux.tendsto_cutE0 M) hE1
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 h0) 1 zero_lt_one
  let r₁ := max (r₀ + 1) (N + 1)
  have hr₁ : r₀ < r₁ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hC : ∀ t : ℝ, r₁ ≤ t → |I420Case3.cutError M t| ≤ 1 := by
    intro t ht
    have htN : N ≤ t := le_trans (by dsimp [r₁]; linarith [le_max_right (r₀ + 1) (N + 1)]) ht
    have h := hN t htN
    rw [Real.dist_eq, sub_zero] at h
    exact h.le
  have h1' : ∀ t : ℝ, r₁ ≤ t → M.cutMoment 1 t ≠ ⊤ :=
    fun t ht => h1 t (hr₁.le.trans ht)
  have hinf : Tendsto M.cutMassReal atTop atTop := by
    apply I42C.tendsto_cutMassAt_toReal_atTop M
      (I42C.tendsto_cutMassAt_atTop_nhds_top M htop)
    filter_upwards [eventually_ge_atTop r₁] with t ht
    rw [M.cutMassAt_zero_eq_cutMoment]
    exact h1' t ht
  have hr₁0 : 0 < r₁ := hr₀.trans hr₁
  exact CornerSafe.first_moment_asymptotic_ae hβ M.hα hr₁0
    (sourceModelWitness_cutMassReal_ac_tail d hd α hα hr₁0 h1')
    (fun t ht => by
      have hfin : M.cutMassAt t 0 ≠ ⊤ := by
        rw [M.cutMassAt_zero_eq_cutMoment]
        exact h1' t ht
      have hone : (1 : ℝ) ≤ M.cutMassReal t := by
        have h := ENNReal.toReal_mono hfin (E1Sign.one_le_cutMassAt M t)
        simpa [SourceModelData.cutMassReal] using h
      change 0 < M.cutMassReal t
      linarith)
    hinf
    (sourceModelWitness_ae_cutMassReal_ode d hd α hα hr₁0 h1')
    (E1Sign.measurable_cutError M) hC h0

/-- **Source-input form of Proposition I.4.2(a), triangle route.**  The literal
`SubcriticalFiniteMean` sharpness hypothesis below the uncut critical intensity supplies finite
first moments for every finite positive cutoff through strict subcritical domination.  Together
with the triangle/`Qᵣ` decay and uncut critical-mean divergence, it gives the exact asymptotic
`E_{β_c,r}|K| ∼ (α/β_c) r^α` on the canonical power-law lattice. -/
theorem sourceModelWitness_first_moment_asymptotic_of_sharpness_triangle
    (d : ℕ) (hd : 1 ≤ d) (α : ℝ) (hα : 0 < α) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hsub : (Witness.sourceModelWitness d hd α hα).SubcriticalFiniteMean)
    (htop : (Witness.sourceModelWitness d hd α hα).uncutMean
      (Witness.sourceModelWitness d hd α hα).betaCrit = ⊤)
    (hTri : TriTail.openTriangleSelf (Witness.sourceModelWitness d hd α hα).kernel
      (Witness.sourceModelWitness d hd α hα).kernel_nonneg
      (Witness.sourceModelWitness d hd α hα).betaCrit 0 < ⊤)
    (htail : Tendsto (fun r => nablaSup (Witness.sourceModelWitness d hd α hα)
      (openTriangleNabla (Witness.sourceModelWitness d hd α hα)) r) atTop (𝓝 0)) :
    Tendsto (fun r => ((Witness.sourceModelWitness d hd α hα).cutMassAt r 0).toReal /
      (α / ((Witness.sourceModelWitness d hd α hα).betaCrit : ℝ) * r ^ α))
      atTop (𝓝 1) := by
  let M := Witness.sourceModelWitness d hd α hα
  have hβ : 0 < (M.betaCrit : ℝ) := betaCrit_pos_of_uncutMean_eq_top M htop
  have h1 : ∀ t : ℝ, r₀ ≤ t → M.cutMoment 1 t ≠ ⊤ := by
    intro t ht
    exact M.cutMoment_ne_top_of_subcritical_first hβ hsub (p := 1) (by norm_num)
      (hr₀.trans_le ht)
  exact sourceModelWitness_first_moment_asymptotic_of_triangle d hd α hα hr₀ h1 htop hTri htail

#print axioms PercLib.CriticalLRP.PowerLawI42.betaCrit_pos_of_uncutMean_eq_top
#print axioms PercLib.CriticalLRP.PowerLawI42.sourceModelWitness_ae_cutMassReal_ode
#print axioms PercLib.CriticalLRP.PowerLawI42.sourceModelWitness_cutMassReal_ac_tail
#print axioms PercLib.CriticalLRP.PowerLawI42.sourceModelWitness_first_moment_asymptotic_of_triangle
#print axioms PercLib.CriticalLRP.PowerLawI42.sourceModelWitness_first_moment_asymptotic_of_sharpness_triangle

end PercLib.CriticalLRP.PowerLawI42
