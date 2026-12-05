/-
Hutchcroft, Lemma I.4.9: arbitrary source-model capstone and its canonical
exact-power-law specialization.
-/
module
public import PercLib.CriticalLRP.Analysis.Cutoff.I49.General

/-!
# The arbitrary-source I.4.9 capstone and canonical specialization.
-/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.style.longLine false

@[expose] public section
noncomputable section

open Filter Set MeasureTheory Topology
open scoped ENNReal NNReal Topology

namespace PercLib.CriticalLRP.PowerLawI42

open _root_.PercLib.CriticalLRP.Orchestration
open PercLib.CriticalLRP.I49AllSubcritical

/-- The canonical exact-power-law specialization of the arbitrary-source-model
Lemma I.4.9 capstone. -/
theorem sourceModelWitness_lemma_I_4_9
    (d : ℕ) (hd : 1 ≤ d) (α : ℝ) (hα : 0 < α)
    (h3α : 3 * α < (d : ℝ))
    (hsub : (Witness.sourceModelWitness d hd α hα).SubcriticalFiniteMean)
    (htop : (Witness.sourceModelWitness d hd α hα).uncutMean
      (Witness.sourceModelWitness d hd α hα).betaCrit = ⊤) :
    let M := Witness.sourceModelWitness d hd α hα
    ∃ R : ℝ, 1 ≤ R ∧
      (∀ r : ℝ, R ≤ r → M.cutMassAt r 0 ≠ ⊤ ∧
        M.cutMassReal r ≤ 2 * α / (M.betaCrit : ℝ) * r ^ α) ∧
      (∀ r : ℝ, R ≤ r → PivotFlux.cutE1 M r ≤
        16 * α ^ 3 / (M.betaCrit : ℝ) ^ 3 * r ^ (3 * α - (d : ℝ))) ∧
      Analysis.IsLogErrorFunction (I420Case3.cutError M) ∧
      Tendsto (fun r : ℝ => M.cutMassReal r / (α / (M.betaCrit : ℝ) * r ^ α))
        atTop (𝓝 1) := by
  let M := Witness.sourceModelWitness d hd α hα
  exact sourceModel_lemma_I_4_9 M h3α hsub htop

end PercLib.CriticalLRP.PowerLawI42

#print axioms PercLib.CriticalLRP.PowerLawI42.sourceModel_lemma_I_4_9
#print axioms PercLib.CriticalLRP.PowerLawI42.sourceModelWitness_lemma_I_4_9
#print axioms PercLib.CriticalLRP.I49AllSubcritical.ac_ae_cutMassRealAt_ode_of_moments
#print axioms PercLib.CriticalLRP.I49AllSubcritical.ac_ae_cutMassRealAt_ode_one_of_subcritical
#print axioms PercLib.CriticalLRP.PowerLawI42.exists_uniform_cutErrorAt_bound
#print axioms PercLib.CriticalLRP.I49AllSubcritical.stdEdgeWeightAt_le_div_cutKernel
#print axioms PercLib.CriticalLRP.I49AllSubcritical.tsum_sMomentInfFluxAt_eq_rhsScalarAt
#print axioms PercLib.CriticalLRP.I49AllSubcritical.integrableOn_abs_deriv_K_Ioi
#print axioms PercLib.CriticalLRP.I49AllSubcritical.continuousAt_cutMassRealAt
#print axioms PercLib.CriticalLRP.I49AllSubcritical.integral_rhsScalarAt_eq_sub_of_cornerRadii_of_absDeriv
#print axioms PercLib.CriticalLRP.E1Sign.cutE1_nonneg_and_le_three_of_finite
