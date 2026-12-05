/-
Integrated from `.ultramath/smx9el7t1/m3/Main.lean` after
independent strict coordinator compilation at base
02feb43807cc159ad3ae2fb37bae8b8dfab7a480; these are reviewed I.1.15 components.
-/
/-
Critical-dimension regularity adapters for Theorem I.1.15.

This file only transports the accepted Case-2 capstones through regular-variation
algebra. It does not assert a sharp second-moment limit, boundedness, an inverse
function, or the uncut volume-tail asymptotic.
-/
module

public import PercLib.CriticalLRP.Orchestration.HDRegime.Defs
public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I420.CaseTwo.Basic
public import PercLib.CriticalLRP.Analysis.MomentRegularVariation

/-!
# Critical-dimension regular-variation adapters

Case-2 regular variation of the actual cutoff moment ratio and its source
scale map. No inverse or uncut-tail asymptotic is asserted.
-/

set_option linter.hashCommand false

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Topology

namespace PercLib.CriticalLRP.Orchestration.HDRegime

open PercLib.CriticalLRP.Analysis

/-- The real first cutoff moment is regularly varying in Case 2. The normalized
first-moment limit is obtained from Proposition I.4.2 with its two named
phase-transition inputs, not assumed separately. -/
theorem cutMoment_one_regularlyVarying_of_caseTwo (M : SourceModelData)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    (hd : (M.d : ℝ) = 3 * M.α) (hH : Hydro M) :
    RegularlyVaryingAtTop (fun r : ℝ => (M.cutMoment 1 r).toReal) M.α := by
  obtain ⟨_, _, hP⟩ := PropositionI42Source.caseTwo M hsub htop hd hH
  have hβ : (M.betaCrit : ℝ) ≠ 0 := M.betaCrit_coe_ne_zero_of_hP hP
  have h := M.cutMassReal_regularlyVarying M.hα hβ hP
  simpa only [SourceModelData.cutMassReal, M.cutMassAt_zero_eq_cutMoment] using h

/-- The actual second/first cutoff-moment ratio has index `2α` in Case 2.
No positive constant limit for its power normalization is asserted. -/
theorem momentRatio_regularlyVarying_of_caseTwo (M : SourceModelData)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    (hd : (M.d : ℝ) = 3 * M.α) (hH : Hydro M) :
    RegularlyVaryingAtTop
      (fun r : ℝ => (M.cutMoment 2 r).toReal / (M.cutMoment 1 r).toReal)
      (2 * M.α) := by
  obtain ⟨_, _, hP⟩ := PropositionI42Source.caseTwo M hsub htop hd hH
  have h1 := cutMoment_one_regularlyVarying_of_caseTwo M hsub htop hd hH
  have h2 := CaseTwo.regularlyVarying_two_of_firstMoment M hP hd hH
  have hquot := regularlyVaryingAtTop_div h2 h1
  have hidx : 3 * M.α - M.α = 2 * M.α := by ring
  rw [hidx] at hquot
  exact hquot

/-- Case-2 inputs specialize `zeta_eta_regularlyVarying`: both source functions
`ζ` and `η` acquire their asserted indices from the accepted moment capstones. -/
theorem zeta_eta_regularlyVarying_of_caseTwo (M : SourceModelData)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    (hd : (M.d : ℝ) = 3 * M.α) (hH : Hydro M) :
    RegularlyVaryingAtTop
        (fun r : ℝ => (1 / 4) * ((M.cutMoment 2 r).toReal / (M.cutMoment 1 r).toReal))
        (2 * M.α) ∧
      RegularlyVaryingAtTop
        (fun r : ℝ => 4 * ((M.cutMoment 1 r).toReal ^ 2 / (M.cutMoment 2 r).toReal))
        (-M.α) := by
  obtain ⟨_, _, hP⟩ := PropositionI42Source.caseTwo M hsub htop hd hH
  have h1 := cutMoment_one_regularlyVarying_of_caseTwo M hsub htop hd hH
  have h2 := CaseTwo.regularlyVarying_two_of_firstMoment M hP hd hH
  exact zeta_eta_regularlyVarying M h1 h2

/-- The raw Theorem-I.1.15 prefactor, defined by the actual moment ratio divided
by `r^(2α)`, is slowly varying. This is an RV(0) statement only; boundedness and
any eventual positive replacement are separate obligations. -/
theorem criticalVolumePrefactor_slowlyVarying_of_caseTwo (M : SourceModelData)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    (hd : (M.d : ℝ) = 3 * M.α) (hH : Hydro M) :
    SlowlyVaryingAtTop (fun r : ℝ =>
      ((M.cutMoment 2 r).toReal / (M.cutMoment 1 r).toReal) / r ^ (2 * M.α)) := by
  exact slowlyVarying_div_rpow (momentRatio_regularlyVarying_of_caseTwo M hsub htop hd hH)

/-- Multiplication by `r^(2α)` exactly undoes the power normalization of the
raw prefactor at every positive radius. -/
theorem scaleMap_criticalVolumePrefactor (M : SourceModelData) {r : ℝ} (hr : 0 < r) :
    scaleMap M.α (fun s : ℝ =>
      ((M.cutMoment 2 s).toReal / (M.cutMoment 1 s).toReal) / s ^ (2 * M.α)) r =
      (M.cutMoment 2 r).toReal / (M.cutMoment 1 r).toReal := by
  unfold scaleMap
  exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos hr (2 * M.α)).ne'

/-- Consequently the scale map built from the raw prefactor is regularly varying
with index `2α`. The proof uses eventual equality to the actual moment ratio. -/
theorem scaleMap_criticalVolumePrefactor_regularlyVarying_of_caseTwo
    (M : SourceModelData)
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤)
    (hd : (M.d : ℝ) = 3 * M.α) (hH : Hydro M) :
    RegularlyVaryingAtTop
      (scaleMap M.α (fun s : ℝ =>
        ((M.cutMoment 2 s).toReal / (M.cutMoment 1 s).toReal) / s ^ (2 * M.α)))
      (2 * M.α) := by
  refine RegularlyVaryingAtTop.congr_of_eventuallyEq
    (momentRatio_regularlyVarying_of_caseTwo M hsub htop hd hH) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  exact (scaleMap_criticalVolumePrefactor M hr).symm

#print axioms cutMoment_one_regularlyVarying_of_caseTwo
#print axioms momentRatio_regularlyVarying_of_caseTwo
#print axioms zeta_eta_regularlyVarying_of_caseTwo
#print axioms criticalVolumePrefactor_slowlyVarying_of_caseTwo
#print axioms scaleMap_criticalVolumePrefactor
#print axioms scaleMap_criticalVolumePrefactor_regularlyVarying_of_caseTwo

end PercLib.CriticalLRP.Orchestration.HDRegime
