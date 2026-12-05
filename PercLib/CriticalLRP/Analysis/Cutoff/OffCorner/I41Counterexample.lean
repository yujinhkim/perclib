/-
Copyright (c) 2026 PercLib contributors. Released under Apache 2.0.
-/
module

public import PercLib.CriticalLRP.Analysis.Cutoff.OffCorner.LargeRadiusMoments
public import PercLib.CriticalLRP.Analysis.Cutoff.OffCorner.RightExcludedMass.Bridge
public import PercLib.CriticalLRP.Analysis.Cutoff.OffCorner.SourceWitnessSmallRadius
public import PercLib.CriticalLRP.Analysis.Cutoff.SecondMoment.SourceWitness.AlmostEverywhere

/-!
# Lemma I.4.1: the attained-radius obstruction and the corrected `p = 1` form

The closed cutoff activates a whole distance shell at an attained radius. This module proves, at
the literal normalized power-law witness and under the source sharpness input, that the left and
right derivatives of the cutoff first moment then differ. In particular, the printed two-sided
`HasDerivAt` quantifier over every positive radius is false already at `p = 1`.

The corrected positive-radius statement has three parts, all proved below:

* off attained radii, the printed closed-window derivative holds;
* at an attained radius, the left derivative uses the strict window and the right derivative uses
  the closed window;
* their difference is the positive coefficient-weighted activation-shell mass.

Almost every positive radius is off-corner, so the off-corner identity also holds almost everywhere.
No finite-window model is used. The only probabilistic inputs are positivity of `betaCrit` and
finite uncut first moments at every strictly subcritical intensity. The latter supplies every
cutoff moment needed by the derivative theorems; no critical finite-moment assumption is made.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.hashCommand false

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Topology

namespace PercLib.CriticalLRP.Orchestration.Witness

open PercLib.CriticalLRP Orchestration

/-- At an attained radius the cutoff first moment has different strict-left and closed-right
one-sided derivatives. The inequality is the positive activation-shell discrepancy. -/
theorem sourceModelWitness_oneSided_cutMassReal_of_attained_of_subcritical
    (d : ℕ) (hd : 1 ≤ d) (α : ℝ) (hα : 0 < α)
    (hβ : 0 < (sourceModelWitness d hd α hα).betaCrit)
    (hsub : ∀ β : ℝ≥0, β < (sourceModelWitness d hd α hα).betaCrit →
      (∫⁻ ω, clusterVol ω (0 : (sourceModelWitness d hd α hα).V)
        ∂((sourceModelWitness d hd α hα).law β)) ≠ ⊤)
    {r0 : ℝ} (hr0 : 0 < r0)
    (hratt : r0 ∈ (sourceModelWitness d hd α hα).attainedRadii) :
    HasDerivWithinAt (sourceModelWitness d hd α hα).cutMassReal
        ((sourceModelWitness d hd α hα).rhsScalarLt r0) (Set.Iic r0) r0 ∧
      HasDerivWithinAt (sourceModelWitness d hd α hα).cutMassReal
        ((sourceModelWitness d hd α hα).rhsScalar r0) (Set.Ici r0) r0 ∧
      (sourceModelWitness d hd α hα).rhsScalarLt r0 <
        (sourceModelWitness d hd α hα).rhsScalar r0 := by
  obtain ⟨ε, hε, hiso⟩ :=
    (sourceModelWitness d hd α hα).exists_gap_at_attainedRadii r0
  let δ := min ε r0
  let a := r0 - δ
  let r1 := r0 + δ
  have hδ : 0 < δ := lt_min hε hr0
  have hδε : δ ≤ ε := min_le_left _ _
  have hδr : δ ≤ r0 := min_le_right _ _
  have ha : a < r0 := by dsimp [a]; linarith
  have ha0 : 0 ≤ a := by dsimp [a]; linarith
  have hr1 : r0 < r1 := by dsimp [r1]; linarith
  have hr1pos : 0 < r1 := lt_trans hr0 hr1
  have hoffLeft : ∀ r ∈ Set.Ioo a r0,
      r ∉ (sourceModelWitness d hd α hα).attainedRadii := by
    intro r hr hr'
    have hbound := hiso r hr' (ne_of_lt hr.2)
    have hlt : |r - r0| < ε := by
      rw [abs_of_neg (by linarith [hr.2])]
      dsimp [a] at hr
      linarith [hr.1]
    exact (not_le_of_gt hlt) hbound
  have hoffRight : ∀ r ∈ Set.Ioo r0 r1,
      r ∉ (sourceModelWitness d hd α hα).attainedRadii := by
    intro r hr hr'
    have hbound := hiso r hr' (ne_of_gt hr.1)
    have hlt : |r - r0| < ε := by
      rw [abs_of_pos (by linarith [hr.1])]
      dsimp [r1] at hr
      linarith [hr.2]
    exact (not_le_of_gt hlt) hbound
  have hdiffLeft : ∀ r ∈ Set.Ioo a r0,
      HasDerivAt (sourceModelWitness d hd α hα).cutMassReal
        ((sourceModelWitness d hd α hα).rhsScalar r) r := by
    intro r hr
    have hrpos : 0 < r := lt_of_le_of_lt ha0 hr.1
    have hoff : r ∉ (sourceModelWitness d hd α hα).cornerRadii := by
      rw [← SourceModelData.attainedRadii_eq_cornerRadii]
      exact hoffLeft r hr
    have h := sourceModelWitness_hasDerivAt_cutMassReal_powerLaw_of_subcritical
      d hd α hα hβ hsub hrpos hoff
    rwa [← sourceModelWitness_rhsScalar_eq d hd α hα hrpos] at h
  have hdiffRight : ∀ r ∈ Set.Ioo r0 r1,
      HasDerivAt (sourceModelWitness d hd α hα).cutMassReal
        ((sourceModelWitness d hd α hα).rhsScalar r) r := by
    intro r hr
    have hrpos : 0 < r := lt_trans hr0 hr.1
    have hoff : r ∉ (sourceModelWitness d hd α hα).cornerRadii := by
      rw [← SourceModelData.attainedRadii_eq_cornerRadii]
      exact hoffRight r hr
    have h := sourceModelWitness_hasDerivAt_cutMassReal_powerLaw_of_subcritical
      d hd α hα hβ hsub hrpos hoff
    rwa [← sourceModelWitness_rhsScalar_eq d hd α hα hrpos] at h
  have h2 : (sourceModelWitness d hd α hα).cutMoment 2 r1 ≠ ⊤ :=
    (sourceModelWitness d hd α hα).cutMoment_ne_top_of_subcritical_first
      hβ hsub (p := 2) (by norm_num) hr1pos
  have h3 : (sourceModelWitness d hd α hα).cutMoment 3 r1 ≠ ⊤ :=
    (sourceModelWitness d hd α hα).cutMoment_ne_top_of_subcritical_first
      hβ hsub (p := 3) (by norm_num) hr1pos
  have h2r0 : (sourceModelWitness d hd α hα).cutMoment 2 r0 ≠ ⊤ :=
    (sourceModelWitness d hd α hα).cutMoment_ne_top_of_le hr1.le 2 h2
  have hfin : (sourceModelWitness d hd α hα).cutMassAt r1 0 ≠ ⊤ :=
    ne_top_of_le_ne_top h2
      (E1Sign.cutMassAt_le_cutMoment_two
        (sourceModelWitness d hd α hα) r1)
  have hleft := SourceModelData.hasDerivWithinAt_cutMassReal_Iic_strict_of_interval_deriv
    (sourceModelWitness d hd α hα) ha hr0 hr1 h2 h3
      (continuousAt_deriv_sourceModelWitness_K d hd α hα hr0) hdiffLeft
  have hright := (sourceModelWitness d hd α hα).hasDerivWithinAt_cutMassReal_rhsScalar_Ici
    hr0 hr1 h2 h3 (continuousAt_deriv_sourceModelWitness_K d hd α hα hr0) hdiffRight hfin
  have hcoeff : 0 < (sourceModelWitness d hd α hα).coeffRHS r0 := by
    rw [sourceModelWitness_coeffRHS_eq d hd α hα hr0]
    exact mul_pos (by exact_mod_cast hβ) (Real.rpow_pos_of_pos hr0 _)
  have hshell : (sourceModelWitness d hd α hα).exclMassShell r0 ≠ 0 :=
    (sourceModelWitness d hd α hα).exclMassShell_ne_zero_of_attained hratt
  have hclosed : E1Sign.exclMass (sourceModelWitness d hd α hα) r0 ≠ ⊤ :=
    (sourceModelWitness d hd α hα).exclMass_ne_top_of_le le_rfl h2r0
  have hshelltop : (sourceModelWitness d hd α hα).exclMassShell r0 ≠ ⊤ := by
    rw [(sourceModelWitness d hd α hα).exclMassShell_eq_exclMass_sub_strict r0 h2r0]
    exact ENNReal.sub_ne_top hclosed
  have hpos : 0 < ((sourceModelWitness d hd α hα).exclMassShell r0).toReal :=
    ENNReal.toReal_pos hshell hshelltop
  have hgap := SourceModelData.rhsScalar_sub_coeffRHS_mul_exclScalarStrict
    (sourceModelWitness d hd α hα) r0 h2r0
  have hmul : 0 < (sourceModelWitness d hd α hα).coeffRHS r0 *
      ((sourceModelWitness d hd α hα).exclMassShell r0).toReal := mul_pos hcoeff hpos
  refine ⟨hleft, hright, ?_⟩
  rw [(sourceModelWitness d hd α hα).rhsScalarLt_eq_coeffRHS_mul_exclScalarStrict]
  linarith

/-- The printed every-positive-radius two-sided differentiability claim fails at every attained
radius of the explicit normalized source model, already for the first cluster moment. -/
theorem sourceModelWitness_not_hasDerivAt_cutMassReal_of_attained_of_subcritical
    (d : ℕ) (hd : 1 ≤ d) (α : ℝ) (hα : 0 < α)
    (hβ : 0 < (sourceModelWitness d hd α hα).betaCrit)
    (hsub : ∀ β : ℝ≥0, β < (sourceModelWitness d hd α hα).betaCrit →
      (∫⁻ ω, clusterVol ω (0 : (sourceModelWitness d hd α hα).V)
        ∂((sourceModelWitness d hd α hα).law β)) ≠ ⊤)
    {r0 : ℝ} (hr0 : 0 < r0)
    (hratt : r0 ∈ (sourceModelWitness d hd α hα).attainedRadii) :
    ¬ ∃ L, HasDerivAt (sourceModelWitness d hd α hα).cutMassReal L r0 := by
  obtain ⟨hleft, hright, hgap⟩ :=
    sourceModelWitness_oneSided_cutMassReal_of_attained_of_subcritical
      d hd α hα hβ hsub hr0 hratt
  rintro ⟨L, hL⟩
  have er : (sourceModelWitness d hd α hα).rhsScalar r0 = L := by
    rw [← hright.derivWithin (uniqueDiffWithinAt_Ici r0)]
    exact hL.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici r0)
  have el : (sourceModelWitness d hd α hα).rhsScalarLt r0 = L := by
    rw [← hleft.derivWithin (uniqueDiffWithinAt_Iic r0)]
    exact hL.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic r0)
  rw [el, er] at hgap
  exact (lt_irrefl L hgap)

/-- Consequently there is no every-positive-radius `p = 1` derivative theorem with the printed
closed-ball convention at this source model. -/
theorem sourceModelWitness_not_forall_hasDerivAt_cutMassReal_of_subcritical
    (d : ℕ) (hd : 1 ≤ d) (α : ℝ) (hα : 0 < α)
    (hβ : 0 < (sourceModelWitness d hd α hα).betaCrit)
    (hsub : ∀ β : ℝ≥0, β < (sourceModelWitness d hd α hα).betaCrit →
      (∫⁻ ω, clusterVol ω (0 : (sourceModelWitness d hd α hα).V)
        ∂((sourceModelWitness d hd α hα).law β)) ≠ ⊤) :
    ¬ (∀ r : ℝ, 0 < r →
      ∃ L, HasDerivAt (sourceModelWitness d hd α hα).cutMassReal L r) := by
  intro h
  obtain ⟨r, hratt⟩ := (sourceModelWitness d hd α hα).S.attainedRadii_nonempty hd
  exact sourceModelWitness_not_hasDerivAt_cutMassReal_of_attained_of_subcritical
    d hd α hα hβ hsub ((sourceModelWitness d hd α hα).attainedRadii_pos hratt) hratt
    (h r ((sourceModelWitness d hd α hα).attainedRadii_pos hratt))

/-- Corrected `p = 1` identity: the printed closed-window derivative holds at almost every positive
radius. The exceptional attained-radius set is Lebesgue-null. -/
theorem sourceModelWitness_ae_hasDerivAt_cutMassReal_of_subcritical
    (d : ℕ) (hd : 1 ≤ d) (α : ℝ) (hα : 0 < α)
    (hβ : 0 < (sourceModelWitness d hd α hα).betaCrit)
    (hsub : ∀ β : ℝ≥0, β < (sourceModelWitness d hd α hα).betaCrit →
      (∫⁻ ω, clusterVol ω (0 : (sourceModelWitness d hd α hα).V)
        ∂((sourceModelWitness d hd α hα).law β)) ≠ ⊤) :
    ∀ᵐ r ∂(volume.restrict (Set.Ioi 0)),
      HasDerivAt (sourceModelWitness d hd α hα).cutMassReal
        ((sourceModelWitness d hd α hα).rhsScalar r) r := by
  rw [ae_restrict_iff' measurableSet_Ioi]
  filter_upwards [(sourceModelWitness d hd α hα).ae_notMem_cornerRadii] with r hoff hr
  have h := sourceModelWitness_hasDerivAt_cutMassReal_powerLaw_of_subcritical
    d hd α hα hβ hsub hr hoff
  rwa [← sourceModelWitness_rhsScalar_eq d hd α hα hr] at h

/-- Corrected `p = 2` identity: the source coefficient and the exact mass-transport/binomial
right-hand side give the derivative at almost every positive radius. -/
theorem sourceModelWitness_ae_hasDerivAt_cutMomentReal_two_of_subcritical
    (d : ℕ) (hd : 1 ≤ d) (α : ℝ) (hα : 0 < α)
    (hβ : 0 < (sourceModelWitness d hd α hα).betaCrit)
    (hsub : ∀ β : ℝ≥0, β < (sourceModelWitness d hd α hα).betaCrit →
      (∫⁻ ω, clusterVol ω (0 : (sourceModelWitness d hd α hα).V)
        ∂((sourceModelWitness d hd α hα).law β)) ≠ ⊤) :
    ∀ᵐ r ∂(volume.restrict (Set.Ioi 0)),
      HasDerivAt (fun ρ => (sourceModelWitness d hd α hα).cutMomentReal 2 ρ)
        (powLawCoeff ((sourceModelWitness d hd α hα).betaCrit : ℝ) d α r *
          ((sourceModelWitness d hd α hα).p2RHS r).toReal) r := by
  rw [ae_restrict_iff' measurableSet_Ioi]
  filter_upwards [(sourceModelWitness d hd α hα).ae_notMem_cornerRadii] with r hoff hr
  obtain ⟨a, b, ha, har, hrb, -, hoffab⟩ :=
    (sourceModelWitness d hd α hα).exists_window_notMem_attainedRadii
      (R := r + 1) hr (by linarith) (by
        rw [SourceModelData.attainedRadii_eq_cornerRadii]
        exact hoff)
  let a' := (a + r) / 2
  let b' := (r + b) / 2
  have ha'pos : 0 < a' := by dsimp [a']; linarith
  have ha'r : a' < r := by dsimp [a']; linarith
  have hrb' : r < b' := by dsimp [b']; linarith
  have hab' : a' < b' := lt_trans ha'r hrb'
  have hwin : (sourceModelWitness d hd α hα).IsOffCornerWindow a' b' := by
    refine ⟨ha'pos, hab'.le, fun ρ hρ => ?_⟩
    rw [← SourceModelData.attainedRadii_eq_cornerRadii]
    apply hoffab ρ
    have ha'a : a < a' := by dsimp [a']; linarith
    have hb'b : b' < b := by dsimp [b']; linarith
    exact ⟨lt_of_lt_of_le ha'a hρ.1, lt_of_le_of_lt hρ.2 hb'b⟩
  have h4 : ∀ t ∈ Set.Ioc a' b',
      (sourceModelWitness d hd α hα).cutMoment 4 t ≠ ⊤ := by
    intro t ht
    exact (sourceModelWitness d hd α hα).cutMoment_ne_top_of_subcritical_first
      hβ hsub (p := 4) (by norm_num) (lt_trans ha'pos ht.1)
  have hsphere : ∀ y : (sourceModelWitness d hd α hα).V,
      (sourceModelWitness d hd α hα).S.ρ (toVec y) ≠ r :=
    SourceModelData.offSphere_iff.mp
      ((SourceModelData.offSphere_iff_notMem_cornerRadii hr).mpr hoff)
  exact hasDerivAt_cutMomentReal_two_sourceModelWitness_offCorner_of_subcritical
    d hd α hα hβ hsub hwin ha'r hrb' hsphere

#print axioms sourceModelWitness_oneSided_cutMassReal_of_attained_of_subcritical
#print axioms sourceModelWitness_not_hasDerivAt_cutMassReal_of_attained_of_subcritical
#print axioms sourceModelWitness_not_forall_hasDerivAt_cutMassReal_of_subcritical
#print axioms sourceModelWitness_ae_hasDerivAt_cutMassReal_of_subcritical
#print axioms sourceModelWitness_ae_hasDerivAt_cutMomentReal_two_of_subcritical

end PercLib.CriticalLRP.Orchestration.Witness

end
