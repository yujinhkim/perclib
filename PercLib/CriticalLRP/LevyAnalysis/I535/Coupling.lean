/-
No-jump coupling and absolute continuity for the arbitrary-source cutoff process.
-/

module

public import PercLib.CriticalLRP.LevyAnalysis.I535.Scaling

/-!
# No-jump coupling and absolute continuity for source cutoff processes.
-/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.unusedSectionVars false

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter ProbabilityTheory
open Module Complex Asymptotics
open scoped ENNReal NNReal Topology Pointwise BigOperators RealInnerProductSpace FourierTransform

namespace PercLib.CriticalLRP.LevyAnalysis.I535

open PercLib.CriticalLRP.Orchestration
open PercLib.CriticalLRP.LevyAnalysis

namespace SourceSpace

variable {d : ℕ} (S : SourceNormData d)

/-- The actual source stable/cutoff compound-Poisson coupling. -/
theorem piInfE_eq_compoundPoisson_addConv_piLamE [Nonempty (Fin d)] {α lam : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (hlam : 0 < lam) (t : ℝ≥0) :
    (piInfETransition S hα hα2 t : Measure (EuclideanSpace ℝ (Fin d))) =
      addConv (compoundPoisson t (piGapE S α lam))
        (piLamETransition S hα hα2 (lam := lam) t :
          Measure (EuclideanSpace ℝ (Fin d))) := by
  let _ : IsFiniteMeasure (piGapE S α lam) := piGapE_isFiniteMeasure S hα hlam
  let hI := piInfE_levy_measure S hα hα2
  let hL := piLamE_levy_measure S hα hα2 hlam
  let hG := piGapE_levy_measure S hα hlam
  let canonical : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) :=
    levyTransition (piLamE S α lam) hL (piLamE_symm S α lam) t
  have hcanonical : canonical = piLamETransition S hα hα2 (lam := lam) t := by
    apply eq_piLamETransition_of_charFun S hα hα2 hlam t canonical
    intro u
    exact charFun_levyTransition _ _ _ _ _
  rw [← hcanonical]
  exact levyTransition_eq_addConv_compoundPoisson_of_split
    (piInfE S α) (piGapE S α lam) (piLamE S α lam) hI hG hL
    (piInfE_symm S α) (piGapE_symm S α lam) (piLamE_symm S α lam)
    (piGapE_add_piLamE S hα hlam) t

/-- The source gap is absolutely continuous with respect to volume. -/
theorem piGapE_absolutelyContinuous [Nonempty (Fin d)] (α lam : ℝ) :
    piGapE S α lam ≪ (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  rw [piGapE_eq_withDensity]
  exact withDensity_absolutelyContinuous _ _

/-- No-jump part of the actual arbitrary-source coupling. -/
theorem noJump_smaller_piInfE [Nonempty (Fin d)] {α lam : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (hlam : 0 < lam) (t : ℝ≥0) :
    ENNReal.ofReal (Real.exp (-(t : ℝ) * (piGapE S α lam).real Set.univ)) •
        (piLamETransition S hα hα2 (lam := lam) t :
          Measure (EuclideanSpace ℝ (Fin d))) ≤
      (piInfETransition S hα hα2 t : Measure (EuclideanSpace ℝ (Fin d))) := by
  let _ : IsFiniteMeasure (piGapE S α lam) := piGapE_isFiniteMeasure S hα hlam
  have hsplit := piInfE_eq_compoundPoisson_addConv_piLamE S hα hα2 hlam t
  have hcp := compoundPoisson_eq_zeroAtom_add_restrict_compl_zero
    (volume : Measure (EuclideanSpace ℝ (Fin d))) t (piGapE S α lam)
    (piGapE_absolutelyContinuous S α lam)
  rw [hsplit, addConv_eq_conv', hcp, Measure.add_conv, Measure.conv_smul_left,
    Measure.dirac_zero_conv]
  exact Measure.le_add_right le_rfl

/-- The positive-time arbitrary-source cutoff law is absolutely continuous.  This follows
from the positive no-jump weight and the already constructed stable Fourier density. -/
theorem piLamETransition_absolutelyContinuous_of_pos [Nonempty (Fin d)] {α lam : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (hlam : 0 < lam) {t : ℝ≥0} (ht : 0 < t) :
    (piLamETransition S hα hα2 (lam := lam) t :
      Measure (EuclideanSpace ℝ (Fin d))) ≪ volume := by
  have hI : (piInfETransition S hα hα2 t : Measure (EuclideanSpace ℝ (Fin d))) ≪ volume := by
    rw [← withDensity_piInfEDensity_of_pos S hα hα2 ht]
    exact withDensity_absolutelyContinuous _ _
  apply Measure.AbsolutelyContinuous.mk
  intro A hA hvol
  have hno := Measure.le_iff'.mp (noJump_smaller_piInfE S hα hα2 hlam t) A
  have hszero : (piInfETransition S hα hα2 t : Measure (EuclideanSpace ℝ (Fin d))) A = 0 :=
    hI hvol
  rw [Measure.smul_apply, hszero] at hno
  have hle : ENNReal.ofReal (Real.exp (-(t : ℝ) * (piGapE S α lam).real Set.univ)) *
      (piLamETransition S hα hα2 (lam := lam) t : Measure (EuclideanSpace ℝ (Fin d))) A ≤ 0 := by
    simpa only [smul_eq_mul, le_zero_iff] using hno
  have hz := nonpos_iff_eq_zero.mp hle
  exact (mul_eq_zero.mp hz).resolve_left (by positivity)

/-- The explicit unit-cutoff law is the cutoff law at cutoff one. -/
theorem piOneETransition_eq_piLamETransition_one [Nonempty (Fin d)] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (t : ℝ≥0) :
    piOneETransition S hα hα2 t = piLamETransition S hα hα2 (lam := 1) t := by
  apply eq_piLamETransition_of_charFun S hα hα2 zero_lt_one t
    (piOneETransition S hα hα2 t)
  intro u
  rw [charFun_piOneETransition]
  rfl

/-- Positive-time absolute continuity of the source unit-cutoff law. -/
theorem piOneETransition_absolutelyContinuous_of_pos [Nonempty (Fin d)] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) {t : ℝ≥0} (ht : 0 < t) :
    (piOneETransition S hα hα2 t : Measure (EuclideanSpace ℝ (Fin d))) ≪ volume := by
  rw [piOneETransition_eq_piLamETransition_one S hα hα2]
  exact piLamETransition_absolutelyContinuous_of_pos S hα hα2 zero_lt_one ht

end SourceSpace

#print axioms SourceSpace.piInfE_eq_compoundPoisson_addConv_piLamE
#print axioms SourceSpace.noJump_smaller_piInfE
#print axioms SourceSpace.piLamETransition_absolutelyContinuous_of_pos
#print axioms SourceSpace.piOneETransition_absolutelyContinuous_of_pos

end PercLib.CriticalLRP.LevyAnalysis.I535
