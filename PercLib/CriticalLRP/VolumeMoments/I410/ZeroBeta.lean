/- Degenerate zero critical intensity for Lemma I.4.10. -/
module

public import PercLib.CriticalLRP.Analysis.Cutoff.AllSubcritical.Basic
public import PercLib.CriticalLRP.VolumeMoments.I410.Arbitrary

/-!
# Hutchcroft Lemma I.4.10: supporting analysis in ZeroBeta.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Topology Asymptotics

namespace PercLib.CriticalLRP.LemmaI410Model

open Orchestration

/-- At zero critical intensity the cutoff law is concentrated on the empty configuration. -/
theorem cutLaw_eq_dirac_empty_of_betaCrit_eq_zero (M : SourceModelData)
    (hβ : M.betaCrit = 0) (r : ℝ) : M.cutLaw r = Measure.dirac (∅ : Config M.V) := by
  rw [SourceModelData.cutLaw, hβ]
  exact longRangeMeasure_zero (M.cutKernel r) (M.cutKernel_nonneg r)

/-- Every cutoff cluster moment is one at zero intensity. -/
theorem cutMoment_eq_one_of_betaCrit_eq_zero (M : SourceModelData)
    (hβ : M.betaCrit = 0) (p : ℕ) (r : ℝ) : M.cutMoment p r = 1 := by
  rw [SourceModelData.cutMoment, cutLaw_eq_dirac_empty_of_betaCrit_eq_zero M hβ,
    lintegral_dirac' (∅ : Config M.V) ((measurable_clusterVol (0 : M.V)).pow_const p)]
  simp [clusterVol_eq_encard, cluster_empty]

/-- The joint window mass is the ball cardinality at zero intensity. -/
theorem pairMass_eq_ball_ncard_of_betaCrit_eq_zero (M : SourceModelData)
    (hβ : M.betaCrit = 0) (r : ℝ) : E1Sign.pairMass M r = (E1Sign.ballF M r).card := by
  rw [E1Sign.pairMass, cutLaw_eq_dirac_empty_of_betaCrit_eq_zero M hβ,
    lintegral_dirac]
  simp [clusterVol_eq_encard, cluster_empty]

end PercLib.CriticalLRP.LemmaI410Model


namespace PercLib.CriticalLRP.LemmaI410Model

open Orchestration

/-- At zero intensity and nonnegative radius, the connected mass is one. -/
theorem connMass_eq_one_of_betaCrit_eq_zero (M : SourceModelData)
    (hβ : M.betaCrit = 0) {r : ℝ} (hr : 0 ≤ r) : E1Sign.connMass M r = 1 := by
  classical
  rw [E1Sign.connMass, cutLaw_eq_dirac_empty_of_betaCrit_eq_zero M hβ, lintegral_dirac]
  have hzero : (0 : M.V) ∈ E1Sign.ballF M r :=
    (E1Sign.mem_ballF M).mpr (CaseTwo.zero_mem_ball M hr)
  simp [clusterVol_eq_encard, cluster_empty, hzero]

/-- The zero-intensity first-moment defect is exactly the reciprocal ball size. -/
theorem cutE1_eq_inv_ball_ncard_of_betaCrit_eq_zero (M : SourceModelData)
    (hβ : M.betaCrit = 0) {r : ℝ} (hr : 0 < r) :
    PivotFlux.cutE1 M r = 1 / ((M.ball r).ncard : ℝ) := by
  have hb : ((M.ball r).ncard : ℝ) ≠ 0 := by
    exact_mod_cast (M.ball_ncard_pos r hr.le).ne'
  unfold PivotFlux.cutE1 VolumeMoments.cE1
  rw [← M.cutMoment_one_eq_cutMassAt, cutMoment_eq_one_of_betaCrit_eq_zero M hβ,
    pairMass_eq_ball_ncard_of_betaCrit_eq_zero M hβ,
    connMass_eq_one_of_betaCrit_eq_zero M hβ hr.le]
  simp only [E1Sign.card_ballF, ENNReal.toReal_one, ENNReal.toReal_natCast, one_pow,
    mul_one]
  field_simp
  ring

/-- Lemma I.4.10 also holds in the degenerate zero-critical-intensity case. -/
theorem tendsto_cutE1_of_betaCrit_eq_zero (M : SourceModelData)
    (hβ : M.betaCrit = 0) : Tendsto (PivotFlux.cutE1 M) atTop (𝓝 0) := by
  have hEq : (fun r => PivotFlux.cutE1 M r) =ᶠ[atTop]
      fun r => ((M.ball r).ncard : ℝ)⁻¹ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    simpa only [one_div] using cutE1_eq_inv_ball_ncard_of_betaCrit_eq_zero M hβ hr
  have hlim := tendsto_inv_atTop_zero.comp (TriangleAverage.tendsto_ball_ncard M)
  change Tendsto (fun r => ((M.ball r).ncard : ℝ)⁻¹) atTop (𝓝 0) at hlim
  exact hlim.congr' hEq.symm

end PercLib.CriticalLRP.LemmaI410Model
