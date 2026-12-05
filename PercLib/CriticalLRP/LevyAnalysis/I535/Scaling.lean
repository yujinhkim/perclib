/-
Scaling and time-decay for the arbitrary-source stable and cutoff processes.
-/

module

public import PercLib.CriticalLRP.LevyAnalysis.I535.Process

/-!
# Exact transition-density scaling and Green bounds.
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

/-- The unit source cutoff is symmetric. -/
theorem piOneE_symm [Nonempty (Fin d)] (α : ℝ) :
    Measure.map (fun x : EuclideanSpace ℝ (Fin d) => -x) (piOneE S α) = piOneE S α := by
  exact map_neg_transport S (piOne S α) (PiOne_symm (haar S) α)

/-- The unit source cutoff satisfies the Levy moment condition. -/
theorem piOneE_levy_measure [Nonempty (Fin d)] {α : ℝ} (hα : 0 < α) (hα2 : α < 2) :
    ∫⁻ x, ENNReal.ofReal (min (‖x‖ ^ 2) 1) ∂(piOneE S α) ≠ ⊤ := by
  simpa only [piOneE, piLamE, piOne, piLam, PiOne] using
    piLamE_levy_measure S hα hα2 zero_lt_one

/-- The explicitly constructed unit-cutoff fixed-time law. -/
noncomputable def piOneETransition [Nonempty (Fin d)] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (t : ℝ≥0) : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) :=
  levyTransition (piOneE S α) (piOneE_levy_measure S hα hα2) (piOneE_symm S α) t

/-- Characteristic function of the actual source unit-cutoff law. -/
theorem charFun_piOneETransition [Nonempty (Fin d)] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (t : ℝ≥0) (u : EuclideanSpace ℝ (Fin d)) :
    charFun (piOneETransition S hα hα2 t : Measure (EuclideanSpace ℝ (Fin d))) u =
      Complex.exp (-(t : ℂ) * (levyPsi (piOneE S α) u : ℂ)) :=
  charFun_levyTransition _ _ _ _ _

/-- Cutoff dilation transports from source-norm space to the Euclidean Fourier carrier. -/
theorem piLamE_eq_smul_map_piOneE [Nonempty (Fin d)] {α lam : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) :
    piLamE S α lam = ENNReal.ofReal (lam ^ (-α)) •
      Measure.map (fun x : EuclideanSpace ℝ (Fin d) => lam • x) (piOneE S α) := by
  unfold piLamE piOneE
  rw [piLam_eq_smul_map_piOne S hα hlam,
    Measure.map_smul _ (continuousLinearEquivEuclidean S).continuous.aemeasurable,
    Measure.map_map (continuousLinearEquivEuclidean S).continuous.measurable
      (measurable_const_smul lam)]
  congr 1
  rw [Measure.map_map (measurable_const_smul lam)
    (continuousLinearEquivEuclidean S).continuous.measurable]
  apply congrArg (fun f : SourceSpace S → EuclideanSpace ℝ (Fin d) =>
    Measure.map f (piOne S α))
  funext x
  simp

/-- Exact Levy-exponent scaling for the source cutoff. -/
theorem levyPsi_piLamE [Nonempty (Fin d)] {α lam : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (u : EuclideanSpace ℝ (Fin d)) :
    levyPsi (piLamE S α lam) u = lam ^ (-α) * levyPsi (piOneE S α) (lam • u) := by
  rw [piLamE_eq_smul_map_piOneE S hα hlam, levyPsi_smul_measure,
    levyPsi_map_smul, ENNReal.toReal_ofReal (Real.rpow_nonneg hlam.le _)]

/-- The explicit spatially dilated unit-cutoff process. -/
noncomputable def piLamETransition [Nonempty (Fin d)] {α lam : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (t : ℝ≥0) : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) :=
  (piOneETransition S hα hα2 (levyRescaleTime α lam (t : ℝ))).map (fun x => lam • x)

/-- Characteristic function of the explicitly dilated source cutoff process. -/
theorem charFun_piLamETransition [Nonempty (Fin d)] {α lam : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (hlam : 0 < lam) (t : ℝ≥0)
    (u : EuclideanSpace ℝ (Fin d)) :
    charFun (piLamETransition S hα hα2 (lam := lam) t :
      Measure (EuclideanSpace ℝ (Fin d))) u =
        Complex.exp (-(t : ℂ) * (levyPsi (piLamE S α lam) u : ℂ)) := by
  rw [piLamETransition, ProbabilityMeasure.toMeasure_map, charFun_map_smul,
    charFun_piOneETransition]
  have htime : 0 ≤ lam ^ (-α) * (t : ℝ) :=
    mul_nonneg (Real.rpow_nonneg hlam.le _) t.coe_nonneg
  have hcoe : ((levyRescaleTime α lam (t : ℝ) : ℝ≥0) : ℝ) = lam ^ (-α) * (t : ℝ) :=
    Real.coe_toNNReal _ htime
  rw [levyPsi_piLamE S hα hlam]
  congr 1
  have hcoeC : ((levyRescaleTime α lam (t : ℝ) : ℝ≥0) : ℂ) =
      (((lam ^ (-α) * (t : ℝ) : ℝ)) : ℂ) := by rw [← hcoe]
  rw [hcoeC]
  push_cast
  ring

/-- Uniqueness of the canonical source cutoff law with its prescribed exponent. -/
theorem eq_piLamETransition_of_charFun [Nonempty (Fin d)] {α lam : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (hlam : 0 < lam) (t : ℝ≥0)
    (ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
    (hν : ∀ u, charFun (ν : Measure (EuclideanSpace ℝ (Fin d))) u =
      Complex.exp (-(t : ℂ) * (levyPsi (piLamE S α lam) u : ℂ))) :
    ν = piLamETransition S hα hα2 (lam := lam) t := by
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.ext_of_charFun
  funext u
  rw [hν, charFun_piLamETransition S hα hα2 hlam]

/-- Stable spatial scaling after transport to the Euclidean Fourier carrier. -/
theorem map_smul_piInfE [Nonempty (Fin d)] {α c : ℝ} (hα : 0 < α) (hc : 0 < c) :
    Measure.map (fun x : EuclideanSpace ℝ (Fin d) => c • x) (piInfE S α) =
      ENNReal.ofReal (c ^ α) • piInfE S α := by
  unfold piInfE
  rw [Measure.map_map (measurable_const_smul c)
    (continuousLinearEquivEuclidean S).continuous.measurable]
  have hcomm : (fun x : EuclideanSpace ℝ (Fin d) => c • x) ∘
      (continuousLinearEquivEuclidean S) =
      (continuousLinearEquivEuclidean S) ∘ (fun x : SourceSpace S => c • x) := by
    funext x
    simp
  rw [hcomm, ← Measure.map_map (continuousLinearEquivEuclidean S).continuous.measurable
    (measurable_const_smul c), map_smul_piInf S hα hc,
    Measure.map_smul _ (continuousLinearEquivEuclidean S).continuous.aemeasurable]

/-- Exact homogeneity of the arbitrary-source stable Levy exponent. -/
theorem levyPsi_piInfE_smul [Nonempty (Fin d)] {α c : ℝ}
    (hα : 0 < α) (hc : 0 < c) (u : EuclideanSpace ℝ (Fin d)) :
    levyPsi (piInfE S α) (c • u) = c ^ α * levyPsi (piInfE S α) u := by
  have h := congrArg (fun ν : Measure (EuclideanSpace ℝ (Fin d)) => levyPsi ν u)
    (map_smul_piInfE S hα hc)
  rw [levyPsi_map_smul, levyPsi_smul_measure,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hc.le _)] at h
  exact h

/-- Measure-level spatial self-similarity of the actual source-stable process. -/
theorem piInfETransition_map_smul [Nonempty (Fin d)] {α c : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (hc : 0 < c) (t : ℝ≥0) :
    Measure.map (fun x : EuclideanSpace ℝ (Fin d) => c • x)
        (piInfETransition S hα hα2 (levyRescaleTime α c (t : ℝ)) :
          Measure (EuclideanSpace ℝ (Fin d))) =
      (piInfETransition S hα hα2 t : Measure (EuclideanSpace ℝ (Fin d))) := by
  apply Measure.ext_of_charFun
  funext u
  rw [charFun_map_smul, charFun_piInfETransition, charFun_piInfETransition,
    levyPsi_piInfE_smul S hα hc]
  have htime : 0 ≤ c ^ (-α) * (t : ℝ) :=
    mul_nonneg (Real.rpow_nonneg hc.le _) t.coe_nonneg
  have hcoe : ((levyRescaleTime α c (t : ℝ) : ℝ≥0) : ℝ) = c ^ (-α) * (t : ℝ) :=
    Real.coe_toNNReal _ htime
  congr 1
  have hcoeC : ((levyRescaleTime α c (t : ℝ) : ℝ≥0) : ℂ) =
      (((c ^ (-α) * (t : ℝ) : ℝ)) : ℂ) := by rw [← hcoe]
  rw [hcoeC]
  push_cast
  have hpow : c ^ (-α) * c ^ α = 1 := by rw [← Real.rpow_add hc]; simp
  have hpowC : ((c ^ (-α) : ℝ) : ℂ) * ((c ^ α : ℝ) : ℂ) = 1 := by exact_mod_cast hpow
  linear_combination -(t : ℂ) * (levyPsi (piInfE S α) u : ℂ) * hpowC

/-- Stable time homogeneity at the level of the actual source characteristic function. -/
theorem charFun_piInfETransition_eq_time_one_smul [Nonempty (Fin d)] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) {t : ℝ≥0} (ht : 0 < t)
    (u : EuclideanSpace ℝ (Fin d)) :
    charFun (piInfETransition S hα hα2 t : Measure (EuclideanSpace ℝ (Fin d))) u =
      charFun (piInfETransition S hα hα2 1 : Measure (EuclideanSpace ℝ (Fin d)))
        (((t : ℝ) ^ (1 / α)) • u) := by
  have htR : 0 < (t : ℝ) := by exact_mod_cast ht
  let c : ℝ := (t : ℝ) ^ (1 / α)
  have hc : 0 < c := Real.rpow_pos_of_pos htR _
  have hcα : c ^ α = (t : ℝ) := by
    dsimp [c]
    rw [← Real.rpow_mul htR.le]
    convert Real.rpow_one (t : ℝ) using 1
    field_simp
  rw [charFun_piInfETransition, charFun_piInfETransition, levyPsi_piInfE_smul S hα hc]
  have hcαC : ((c ^ α : ℝ) : ℂ) = (t : ℂ) := by exact_mod_cast hcα
  rw [hcα]
  congr 1
  push_cast
  ring

/-- Fourier-side time homogeneity of the arbitrary-source stable law. -/
theorem fourierRescaledCharFun_piInfE_eq_time_one_smul [Nonempty (Fin d)] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) {t : ℝ≥0} (ht : 0 < t)
    (u : EuclideanSpace ℝ (Fin d)) :
    fourierRescaledCharFun (piInfETransition S hα hα2 t :
      Measure (EuclideanSpace ℝ (Fin d))) u =
    fourierRescaledCharFun (piInfETransition S hα hα2 1 :
      Measure (EuclideanSpace ℝ (Fin d))) (((t : ℝ) ^ (1 / α)) • u) := by
  unfold fourierRescaledCharFun
  rw [charFun_piInfETransition_eq_time_one_smul S hα hα2 ht ((2 * Real.pi) • u)]
  simp only [smul_smul, mul_comm]

/-- Exact time scaling of the source-stable Fourier mass. -/
theorem integral_norm_fourierRescaledCharFun_piInfE [Nonempty (Fin d)] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) {t : ℝ≥0} (ht : 0 < t) :
    (∫ u, ‖fourierRescaledCharFun (piInfETransition S hα hα2 t :
      Measure (EuclideanSpace ℝ (Fin d))) u‖ ∂volume) =
      (t : ℝ) ^ (-(d : ℝ) / α) *
        ∫ u, ‖fourierRescaledCharFun (piInfETransition S hα hα2 1 :
          Measure (EuclideanSpace ℝ (Fin d))) u‖ ∂volume := by
  have htR : 0 < (t : ℝ) := by exact_mod_cast ht
  let c : ℝ := (t : ℝ) ^ (1 / α)
  have hc : 0 < c := Real.rpow_pos_of_pos htR _
  have hfun : (fun u => ‖fourierRescaledCharFun
      (piInfETransition S hα hα2 t : Measure (EuclideanSpace ℝ (Fin d))) u‖) = fun u =>
      ‖fourierRescaledCharFun (piInfETransition S hα hα2 1 :
        Measure (EuclideanSpace ℝ (Fin d))) (c • u)‖ := by
    funext u
    rw [fourierRescaledCharFun_piInfE_eq_time_one_smul S hα hα2 ht]
  rw [hfun, Measure.integral_comp_smul_of_nonneg volume
    (fun u : EuclideanSpace ℝ (Fin d) => ‖fourierRescaledCharFun
      (piInfETransition S hα hα2 1 : Measure (EuclideanSpace ℝ (Fin d))) u‖) c
    (hR := hc.le)]
  simp only [smul_eq_mul]
  have hcPow : (c ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) =
      (t : ℝ) ^ ((d : ℝ) / α) := by
    rw [finrank_euclideanSpace_fin, ← Real.rpow_natCast c, ← Real.rpow_mul htR.le]
    congr 1
    ring
  rw [hcPow, ← Real.rpow_neg_one ((t : ℝ) ^ ((d : ℝ) / α)), ← Real.rpow_mul htR.le]
  have he : ((d : ℝ) / α) * (-1) = -(d : ℝ) / α := by ring
  rw [he]

/-- Uniform spatial time-decay for the actual arbitrary-source stable density. -/
theorem abs_piInfEDensity_le_time_rpow [Nonempty (Fin d)] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) {t : ℝ≥0} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin d)) :
    |piInfEDensity S hα hα2 t x| ≤
      (t : ℝ) ^ (-(d : ℝ) / α) *
        ∫ u, ‖fourierRescaledCharFun (piInfETransition S hα hα2 1 :
          Measure (EuclideanSpace ℝ (Fin d))) u‖ ∂volume := by
  have hnorm := VectorFourier.norm_fourierIntegral_le_integral_norm
    Real.fourierChar (volume : Measure (EuclideanSpace ℝ (Fin d)))
    (innerₗ (EuclideanSpace ℝ (Fin d)))
    (fourierRescaledCharFun (piInfETransition S hα hα2 t :
      Measure (EuclideanSpace ℝ (Fin d)))) x
  change ‖fourierCandidateDensity (piInfETransition S hα hα2 t :
    Measure (EuclideanSpace ℝ (Fin d))) x‖ ≤
    ∫ u, ‖fourierRescaledCharFun (piInfETransition S hα hα2 t :
      Measure (EuclideanSpace ℝ (Fin d))) u‖ ∂volume at hnorm
  calc
    |piInfEDensity S hα hα2 t x| ≤ ‖fourierCandidateDensity
        (piInfETransition S hα hα2 t : Measure (EuclideanSpace ℝ (Fin d))) x‖ :=
      Complex.abs_re_le_norm _
    _ ≤ ∫ u, ‖fourierRescaledCharFun (piInfETransition S hα hα2 t :
        Measure (EuclideanSpace ℝ (Fin d))) u‖ ∂volume := hnorm
    _ = (t : ℝ) ^ (-(d : ℝ) / α) * ∫ u, ‖fourierRescaledCharFun
        (piInfETransition S hα hα2 1 : Measure (EuclideanSpace ℝ (Fin d))) u‖ ∂volume :=
      integral_norm_fourierRescaledCharFun_piInfE S hα hα2 ht

end SourceSpace

#print axioms SourceSpace.piOneE_symm
#print axioms SourceSpace.piLamE_eq_smul_map_piOneE
#print axioms SourceSpace.charFun_piLamETransition
#print axioms SourceSpace.eq_piLamETransition_of_charFun
#print axioms SourceSpace.map_smul_piInfE
#print axioms SourceSpace.piInfETransition_map_smul
#print axioms SourceSpace.charFun_piInfETransition_eq_time_one_smul
#print axioms SourceSpace.integral_norm_fourierRescaledCharFun_piInfE
#print axioms SourceSpace.abs_piInfEDensity_le_time_rpow

end PercLib.CriticalLRP.LevyAnalysis.I535
