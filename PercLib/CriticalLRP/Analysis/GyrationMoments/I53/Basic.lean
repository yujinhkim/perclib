/-
Integrated from member packet `smx9hs04l/m1` after coordinator source review
and independent strict compilation. Detailed source mappings are retained in
the batch documentation. This is PARTIAL support, not a FULL promotion.
-/
/-
Source-faithful reduction for Proposition I.5.3 of T. Hutchcroft,
*Critical long-range percolation I*, arXiv:2508.18807v1.

The paper's proof first applies Case 4 of Lemma I.5.7 and Lemma I.5.5 to the
squared-displacement moment, and only then uses Proposition I.4.2.  This file
formalizes the second step on the production objects.  The two spatial-moment
conclusions supplied by the first step remain explicit hypotheses; neither the
postponed mixed-window estimate nor a Case-4 moment asymptotic is assumed.
-/
module

public import PercLib.CriticalLRP.Analysis.CriticalDimension.RVFacts
public import PercLib.CriticalLRP.Analysis.GyrationMoments.Defs
public import PercLib.CriticalLRP.Analysis.GyrationReduction
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.Order.Field

/-!
# Proposition I.5.3 after the spatial-moment ODE

Let `F(r)` be `M2.gyrationMoment M r`.  The inputs are exactly the outputs of
the spatial ODE analysis needed in the paper: `F` is regularly varying of index
`2α`, and `F(r) / r^(α+2) → ∞`.  Proposition I.4.2 supplies
`χ(r) ∼ (α/β_c) r^α`.  We prove the regular-variation and divergence clauses
for the literal radius `sqrt (M2.xi2sq M r).toReal`.

This is a reduction, not an unconditional proof of Proposition I.5.3.  In
particular, volume moments alone are not used to manufacture either spatial
hypothesis.  The remaining upstream obligation is Case 4 of Lemma I.5.7,
together with its application of Lemma I.5.5 in the regime `2 + α ≤ 2α`.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Topology

namespace PercLib.CriticalLRP.I53

open PercLib.CriticalLRP Orchestration Analysis
open PercLib.CriticalLRP.Orchestration.HDRegime

set_option autoImplicit false

/-- **The I.5.5 spatial package at the comparison exponent, including equality.**

Unlike the existing convenience lemma `tendsto_driver_div_of_two_lt`, this
result permits `α = 2`.  This is essential for Proposition I.5.3, whose
hypothesis `d = 3α ≥ 6` includes `d = 6, α = 2`.  From the normalized I.5.7
ODE we obtain both regular variation of index `2α` and divergence of
`F(r) / r^(α+2)`. -/
theorem spatialMoment_package_of_gyration_asymptotic
    {F F' : ℝ → ℝ} {α c Q : ℝ}
    (hα2 : 2 ≤ α) (hcQ : 0 < c * Q)
    (hfpos : ∀ x : ℝ, 0 < x → 0 < F x)
    (hderiv : ∀ x : ℝ, 0 < x → HasDerivAt F (F' x) x)
    (hasym : Tendsto
      (fun r => F' r / ((2 * α * F r + Gyration.driver α c Q r) / r))
      atTop (𝓝 1)) :
    RegularlyVaryingAtTop F (2 * α) ∧
      Tendsto (fun r : ℝ => F r / r ^ (α + 2)) atTop atTop := by
  have hb : 0 < 2 + α := by linarith
  have hle : 2 + α ≤ 2 * α := by linarith
  have hdpos : ∀ r : ℝ, 0 < r → 0 < Gyration.driver α c Q r :=
    Gyration.driver_pos hcQ
  have hbase := lemma_I_5_5 (f := F) (f' := F')
    (h := Gyration.driver α c Q) (a := 2 * α) (b := 2 + α)
    (by linarith) hb (Gyration.measurable_driver (by linarith))
    (Gyration.driver_rv hcQ.ne') hdpos hfpos hderiv hasym
  have hrv := hbase.1
  rw [max_eq_left hle] at hrv
  refine ⟨hrv, ?_⟩
  have hd0 := (hbase.2 hle).1
  have hd0gt : Tendsto (fun r => Gyration.driver α c Q r / F r)
      atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hd0
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact div_pos (hdpos r hr) (hfpos r hr)
  have hinv := hd0gt.inv_tendsto_nhdsGT_zero
  have hmul := hinv.const_mul_atTop hcQ
  apply hmul.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hrpow : 0 < r ^ (2 + α) := Real.rpow_pos_of_pos hr (2 + α)
  change c * Q * (Gyration.driver α c Q r / F r)⁻¹ = F r / r ^ (α + 2)
  rw [show α + 2 = 2 + α by ring]
  unfold Gyration.driver
  field_simp [hcQ.ne', (hfpos r hr).ne', hrpow.ne']
  exact div_self hcQ.ne'

/-- **Proposition I.5.3, reduced to its exact spatial-moment inputs.**

The first spatial hypothesis is the regular-variation conclusion of Lemma
I.5.5 applied to Case 4 of Lemma I.5.7.  The second is its equivalent
`r^(α+2) = o(F)` conclusion.  No two-point upper bound from Cases 2 or 3 is
used.  The production Proposition-I.4.2 producer keeps the critical
subcritical-finite-mean and critical-divergence inputs visible. -/
theorem propositionI53_of_spatialMoment
    (M : SourceModelData)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    (hd : (M.d : ℝ) = 3 * M.α) (h6 : 6 ≤ (M.d : ℝ)) (hH : Hydro M)
    (hF : RegularlyVaryingAtTop
      (fun r : ℝ => (M2.gyrationMoment M r).toReal) (2 * M.α))
    (hFtop : Tendsto
      (fun r : ℝ => (M2.gyrationMoment M r).toReal / r ^ (M.α + 2))
      atTop atTop) :
    RegularlyVaryingAtTop
        (fun r : ℝ => Real.sqrt (M2.xi2sq M r).toReal) (M.α / 2) ∧
      Tendsto (fun r : ℝ => Real.sqrt (M2.xi2sq M r).toReal / r)
        atTop atTop := by
  have hα2 : 2 ≤ M.α := by
    rw [hd] at h6
    linarith
  have hαpos : 0 < M.α := by linarith
  have hβpos : 0 < (M.betaCrit : ℝ) :=
    PowerLawI42.betaCrit_pos_of_uncutMean_eq_top M htop
  let c : ℝ := M.α / (M.betaCrit : ℝ)
  have hc : 0 < c := div_pos hαpos hβpos
  have hχ : RegularlyVaryingAtTop
      (fun r : ℝ => (M.cutMoment 1 r).toReal) M.α :=
    cutMoment_one_regularlyVarying_of_caseTwo M hsub htop hd hH
  have hquot := regularlyVaryingAtTop_div hF hχ
  have hidx : 2 * M.α - M.α = M.α := by ring
  rw [hidx] at hquot
  have hxi2rv : RegularlyVaryingAtTop
      (fun r : ℝ => (M2.xi2sq M r).toReal) M.α := by
    simpa only [M2.xi2sq, ENNReal.toReal_div] using hquot
  have hpos : ∀ᶠ r : ℝ in atTop, 0 < (M2.xi2sq M r).toReal := by
    filter_upwards [hxi2rv.1] with r hr
    exact lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hr)
  have hsqrt := hxi2rv.rpow hpos (a := (1 / 2 : ℝ))
  have hsqrtidx : M.α * (1 / 2 : ℝ) = M.α / 2 := by ring
  rw [hsqrtidx] at hsqrt
  have hxirv : RegularlyVaryingAtTop
      (fun r : ℝ => Real.sqrt (M2.xi2sq M r).toReal) (M.α / 2) := by
    simpa only [Real.sqrt_eq_rpow] using hsqrt
  have hP := (PropositionI42Source.caseTwo M hsub htop hd hH).2.2
  change Tendsto (fun r : ℝ => M.cutMassReal r / (c * r ^ M.α))
    atTop (𝓝 1) at hP
  have hPχ : Tendsto (fun r : ℝ => (M.cutMoment 1 r).toReal / (c * r ^ M.α))
      atTop (𝓝 1) := by
    simpa only [SourceModelData.cutMassReal,
      SourceModelData.cutMassAt_zero_eq_cutMoment] using hP
  have hscaled : Tendsto
      (fun r : ℝ => c⁻¹ * ((M.cutMoment 1 r).toReal / (c * r ^ M.α))⁻¹)
      atTop (𝓝 c⁻¹) := by
    simpa using (hPχ.inv₀ one_ne_zero).const_mul c⁻¹
  have hχscale : Tendsto
      (fun r : ℝ => r ^ M.α / (M.cutMoment 1 r).toReal)
      atTop (𝓝 c⁻¹) := by
    apply hscaled.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hrpow : 0 < r ^ M.α := Real.rpow_pos_of_pos hr M.α
    field_simp [hc.ne', hrpow.ne']
  have hprod := hFtop.atTop_mul_pos (inv_pos.mpr hc) hχscale
  have hsqtop : Tendsto
      (fun r : ℝ => (M2.xi2sq M r).toReal / r ^ (2 : ℝ)) atTop atTop := by
    apply hprod.congr'
    filter_upwards [hχ.1, eventually_gt_atTop (0 : ℝ)] with r hχr hr
    have hrα : 0 < r ^ M.α := Real.rpow_pos_of_pos hr M.α
    have hr2 : 0 < r ^ (2 : ℝ) := Real.rpow_pos_of_pos hr (2 : ℝ)
    simp only [M2.xi2sq, ENNReal.toReal_div]
    rw [Real.rpow_add hr]
    field_simp [hχr, hrα.ne', hr2.ne']
  refine ⟨hxirv, ?_⟩
  have hsqrtTop := Real.tendsto_sqrt_atTop.comp hsqtop
  apply hsqrtTop.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  change Real.sqrt ((M2.xi2sq M r).toReal / r ^ (2 : ℝ)) = _
  rw [Real.sqrt_div ENNReal.toReal_nonneg,
    show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    Real.sqrt_sq hr.le]

end PercLib.CriticalLRP.I53

set_option linter.hashCommand false
#print axioms PercLib.CriticalLRP.I53.spatialMoment_package_of_gyration_asymptotic
#print axioms PercLib.CriticalLRP.I53.propositionI53_of_spatialMoment
