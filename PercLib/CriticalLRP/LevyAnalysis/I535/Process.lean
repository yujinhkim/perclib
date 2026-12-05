/-
Analytic source-stable process inputs: norm equivalence, Levy control, and Fourier decay.
-/

module

public import PercLib.CriticalLRP.LevyAnalysis.I535.Fourier

/-!
# Coercivity, transition processes, and Fourier decay for arbitrary source norms.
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

/-- Two-sided linear equivalence between the source radius and the Euclidean norm. -/
theorem euclideanRadius_norm_bounds [Nonempty (Fin d)] :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧
      (∀ x : EuclideanSpace ℝ (Fin d), m * ‖x‖ ≤ euclideanRadius S x) ∧
      (∀ x : EuclideanSpace ℝ (Fin d), euclideanRadius S x ≤ M * ‖x‖) := by
  obtain ⟨m, hm, hml⟩ := exists_pos_mul_norm_le_sourceRadius
    (euclideanRadius_zero S) (euclideanRadius_continuous S)
    (fun _ hx => euclideanRadius_pos S hx) (euclideanRadius_hom S)
  let M : ℝ := max 1 ‖(continuousLinearEquivEuclidean S).symm.toContinuousLinearMap‖
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨m, M, hm, hM, hml, fun x => ?_⟩
  have hx := (continuousLinearEquivEuclidean S).symm.toContinuousLinearMap.le_opNorm x
  change euclideanRadius S x ≤
    ‖(continuousLinearEquivEuclidean S).symm.toContinuousLinearMap‖ * ‖x‖ at hx
  exact hx.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg x))

/-- Positive multiple of the isotropic stable measure dominating the source stable measure. -/
theorem piInfE_le_isotropic [Nonempty (Fin d)] {α : ℝ} (hα : 0 < α) :
    ∃ c : ℝ, 0 < c ∧ piInfE S α ≤ ENNReal.ofReal c • PiInf α volume := by
  obtain ⟨m, M, hm, hM, hml, hMu⟩ := euclideanRadius_norm_bounds S
  refine ⟨m ^ (-(d : ℝ) - α), Real.rpow_pos_of_pos hm _, ?_⟩
  rw [piInfE_eq_withDensity, PiInf,
    ← withDensity_smul (f := levyDensInf (E := EuclideanSpace ℝ (Fin d)) α)
    (ENNReal.ofReal (m ^ (-(d : ℝ) - α))) (measurable_levyDensInf α)]
  apply withDensity_mono
  filter_upwards with x
  change stableDensity S α x ≤ ENNReal.ofReal (m ^ (-(d : ℝ) - α)) * levyDensInf α x
  rw [stableDensity, levyDensInf, finrank_euclideanSpace_fin,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hm.le _)]
  apply ENNReal.ofReal_le_ofReal
  have hq : -(d : ℝ) - α < 0 := by
    have hd : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
    linarith
  by_cases hx : x = 0
  · subst x
    simp [euclideanRadius_zero, Real.zero_rpow hq.ne]
  have hxnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hpow : euclideanRadius S x ^ (-(d : ℝ) - α) ≤
      m ^ (-(d : ℝ) - α) * ‖x‖ ^ (-(d : ℝ) - α) := by
    calc
      euclideanRadius S x ^ (-(d : ℝ) - α) ≤ (m * ‖x‖) ^ (-(d : ℝ) - α) :=
        Real.rpow_le_rpow_of_nonpos (mul_pos hm hxnorm) (hml x) hq.le
      _ = m ^ (-(d : ℝ) - α) * ‖x‖ ^ (-(d : ℝ) - α) :=
        Real.mul_rpow hm.le hxnorm.le
  have hK : 0 ≤ α / ((d : ℝ) + α) := by positivity
  calc
    α / ((d : ℝ) + α) * euclideanRadius S x ^ (-(d : ℝ) - α) ≤
        α / ((d : ℝ) + α) * (m ^ (-(d : ℝ) - α) * ‖x‖ ^ (-(d : ℝ) - α)) :=
      mul_le_mul_of_nonneg_left hpow hK
    _ = m ^ (-(d : ℝ) - α) * (α / ((d : ℝ) + α) * ‖x‖ ^ (-(d : ℝ) - α)) := by ring

/-- Positive multiple of the isotropic stable measure dominated by the source stable measure. -/
theorem isotropic_le_piInfE [Nonempty (Fin d)] {α : ℝ} (hα : 0 < α) :
    ∃ c : ℝ, 0 < c ∧ ENNReal.ofReal c • PiInf α volume ≤ piInfE S α := by
  obtain ⟨m, M, hm, hM, hml, hMu⟩ := euclideanRadius_norm_bounds S
  refine ⟨M ^ (-(d : ℝ) - α), Real.rpow_pos_of_pos hM _, ?_⟩
  rw [piInfE_eq_withDensity, PiInf,
    ← withDensity_smul (f := levyDensInf (E := EuclideanSpace ℝ (Fin d)) α)
    (ENNReal.ofReal (M ^ (-(d : ℝ) - α))) (measurable_levyDensInf α)]
  apply withDensity_mono
  filter_upwards with x
  change ENNReal.ofReal (M ^ (-(d : ℝ) - α)) * levyDensInf α x ≤ stableDensity S α x
  rw [stableDensity, levyDensInf, finrank_euclideanSpace_fin,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hM.le _)]
  apply ENNReal.ofReal_le_ofReal
  have hq : -(d : ℝ) - α < 0 := by
    have hd : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
    linarith
  by_cases hx : x = 0
  · subst x
    simp [euclideanRadius_zero, Real.zero_rpow hq.ne]
  have hxnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hxρ : 0 < euclideanRadius S x := euclideanRadius_pos S hx
  have hpow : M ^ (-(d : ℝ) - α) * ‖x‖ ^ (-(d : ℝ) - α) ≤
      euclideanRadius S x ^ (-(d : ℝ) - α) := by
    calc
      M ^ (-(d : ℝ) - α) * ‖x‖ ^ (-(d : ℝ) - α) =
          (M * ‖x‖) ^ (-(d : ℝ) - α) :=
        (Real.mul_rpow hM.le hxnorm.le).symm
      _ ≤ euclideanRadius S x ^ (-(d : ℝ) - α) :=
        Real.rpow_le_rpow_of_nonpos hxρ (hMu x) hq.le
  have hK : 0 ≤ α / ((d : ℝ) + α) := by positivity
  calc
    M ^ (-(d : ℝ) - α) * (α / ((d : ℝ) + α) * ‖x‖ ^ (-(d : ℝ) - α)) =
        α / ((d : ℝ) + α) * (M ^ (-(d : ℝ) - α) * ‖x‖ ^ (-(d : ℝ) - α)) := by ring
    _ ≤ α / ((d : ℝ) + α) * euclideanRadius S x ^ (-(d : ℝ) - α) :=
      mul_le_mul_of_nonneg_left hpow hK

/-- The actual source stable Levy integrability condition on the Fourier carrier. -/
theorem piInfE_levy_measure [Nonempty (Fin d)] {α : ℝ} (hα : 0 < α) (hα2 : α < 2) :
    ∫⁻ x, ENNReal.ofReal (min (‖x‖ ^ 2) 1) ∂(piInfE S α) ≠ ⊤ := by
  obtain ⟨c, hc, hle⟩ := piInfE_le_isotropic S hα
  apply ne_top_of_le_ne_top (b := ∫⁻ x, ENNReal.ofReal (min (‖x‖ ^ 2) 1)
      ∂(ENNReal.ofReal c • PiInf α (volume : Measure (EuclideanSpace ℝ (Fin d)))))
  · rw [lintegral_smul_measure]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (PiInf_levy_measure (volume : Measure (EuclideanSpace ℝ (Fin d))) hα hα2)
  · exact lintegral_mono' hle le_rfl

/-- The source cutoff inherits Levy integrability by domination. -/
theorem piLamE_levy_measure [Nonempty (Fin d)] {α lam : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (hlam : 0 < lam) :
    ∫⁻ x, ENNReal.ofReal (min (‖x‖ ^ 2) 1) ∂(piLamE S α lam) ≠ ⊤ := by
  exact ne_top_of_le_ne_top (piInfE_levy_measure S hα hα2)
    (lintegral_mono' (piLamE_le_piInfE S hα hlam) le_rfl)

/-- The source gap has Levy integrability because it has finite total mass. -/
theorem piGapE_levy_measure [Nonempty (Fin d)] {α lam : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) :
    ∫⁻ x, ENNReal.ofReal (min (‖x‖ ^ 2) 1) ∂(piGapE S α lam) ≠ ⊤ := by
  let _ : IsFiniteMeasure (piGapE S α lam) := piGapE_isFiniteMeasure S hα hlam
  refine ne_top_of_le_ne_top (measure_lt_top (piGapE S α lam) Set.univ).ne ?_
  calc
    (∫⁻ x, ENNReal.ofReal (min (‖x‖ ^ 2) 1) ∂(piGapE S α lam)) ≤
        ∫⁻ _x, (1 : ℝ≥0∞) ∂(piGapE S α lam) := by
      apply lintegral_mono
      intro x
      simpa only [ENNReal.ofReal_one] using
        ENNReal.ofReal_le_ofReal (min_le_right (‖x‖ ^ 2) 1)
    _ = piGapE S α lam Set.univ := lintegral_one


/-- Uniform high-frequency coercivity of the actual arbitrary-source stable exponent. -/
theorem levyPsi_piInfE_coercive [Nonempty (Fin d)] {α : ℝ} (hα : 0 < α) (hα2 : α < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {u : EuclideanSpace ℝ (Fin d)},
      2 ≤ ‖u‖ → C * ‖u‖ ^ α ≤ levyPsi (piInfE S α) u := by
  obtain ⟨c, hc, hle⟩ := isotropic_le_piInfE S hα
  let A : ℝ := (2 / Real.pi ^ 2) * (α / ((d : ℝ) + α) / 2) *
    ((2 + (d : ℝ)) / (2 - α)) * (piOneAngularMoment
      (volume : Measure (EuclideanSpace ℝ (Fin d)))).toReal
  have hJ : 0 < (piOneAngularMoment
      (volume : Measure (EuclideanSpace ℝ (Fin d)))).toReal :=
    ENNReal.toReal_pos (piOneAngularMoment_pos _).ne' (piOneAngularMoment_ne_top _)
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨c * A, mul_pos hc hA, fun {u} hu => ?_⟩
  have hone : levyExp (ENNReal.ofReal c • PiInf α
      (volume : Measure (EuclideanSpace ℝ (Fin d)))) u ≤ levyExp (piInfE S α) u :=
    lintegral_mono' hle le_rfl
  simp only [levyExp, lintegral_smul_measure] at hone
  have ht := ENNReal.toReal_mono (levyExp_ne_top (piInfE S α)
    (piInfE_levy_measure S hα hα2) u) hone
  rw [smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le] at ht
  change c * (levyExp (PiInf α (volume : Measure (EuclideanSpace ℝ (Fin d)))) u).toReal ≤
    (levyExp (piInfE S α) u).toReal at ht
  rw [← levyPsi_eq_levyExp_toReal (PiInf α
      (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (PiInf_levy_measure (volume : Measure (EuclideanSpace ℝ (Fin d))) hα hα2) u,
    ← levyPsi_eq_levyExp_toReal (piInfE S α) (piInfE_levy_measure S hα hα2) u] at ht
  have hiso := levyPsi_PiInf_coercive_uniform
    (volume : Measure (EuclideanSpace ℝ (Fin d))) hα hα2 hu
  rw [finrank_euclideanSpace_fin] at hiso
  have hmul := mul_le_mul_of_nonneg_left hiso hc.le
  calc
    c * A * ‖u‖ ^ α = c * ((2 / Real.pi ^ 2) * (α / ((d : ℝ) + α) / 2) *
      ((2 + (d : ℝ)) / (2 - α)) * ‖u‖ ^ α * (piOneAngularMoment
        (volume : Measure (EuclideanSpace ℝ (Fin d)))).toReal) := by dsimp [A]; ring
    _ ≤ c * levyPsi (PiInf α (volume : Measure (EuclideanSpace ℝ (Fin d)))) u := hmul
    _ ≤ levyPsi (piInfE S α) u := ht

/-- The actual source-stable fixed-time marginal on the Euclidean Fourier carrier. -/
noncomputable def piInfETransition [Nonempty (Fin d)] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (t : ℝ≥0) : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) :=
  levyTransition (piInfE S α) (piInfE_levy_measure S hα hα2) (piInfE_symm S α) t

/-- Characteristic function of the actual source-stable marginal. -/
theorem charFun_piInfETransition [Nonempty (Fin d)] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (t : ℝ≥0) (u : EuclideanSpace ℝ (Fin d)) :
    charFun (piInfETransition S hα hα2 t : Measure (EuclideanSpace ℝ (Fin d))) u =
      Complex.exp (-(t : ℂ) * (levyPsi (piInfE S α) u : ℂ)) :=
  charFun_levyTransition _ _ _ _ _

/-- Exact modulus of the source-stable characteristic function. -/
theorem norm_charFun_piInfETransition [Nonempty (Fin d)] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (t : ℝ≥0) (u : EuclideanSpace ℝ (Fin d)) :
    ‖charFun (piInfETransition S hα hα2 t : Measure (EuclideanSpace ℝ (Fin d))) u‖ =
      Real.exp (-(t : ℝ) * levyPsi (piInfE S α) u) := by
  rw [charFun_piInfETransition, Complex.norm_exp]
  simp

/-- Every positive-time source-stable characteristic function is globally integrable. -/
theorem integrable_norm_charFun_piInfETransition [Nonempty (Fin d)] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) {t : ℝ≥0} (ht : 0 < t) :
    Integrable (fun u : EuclideanSpace ℝ (Fin d) =>
      ‖charFun (piInfETransition S hα hα2 t : Measure (EuclideanSpace ℝ (Fin d))) u‖) volume := by
  obtain ⟨C, hC, hco⟩ := levyPsi_piInfE_coercive S hα hα2
  let c : ℝ := (t : ℝ) * C
  have hc : 0 < c := mul_pos (by exact_mod_cast ht) hC
  have hloc : LocallyIntegrable (fun u : EuclideanSpace ℝ (Fin d) =>
      ‖charFun (piInfETransition S hα hα2 t : Measure (EuclideanSpace ℝ (Fin d))) u‖) volume :=
    continuous_charFun.norm.locallyIntegrable
  apply hloc.integrable_of_isBigO_cocompact
    (g := fun u : EuclideanSpace ℝ (Fin d) => Real.exp (-c * ‖u‖ ^ α)) _
    ((integrable_exp_neg_mul_norm_rpow
      (volume : Measure (EuclideanSpace ℝ (Fin d))) hc hα).integrableAtFilter (cocompact _))
  apply IsBigO.of_bound 1
  filter_upwards [tendsto_norm_cocompact_atTop
    (E := EuclideanSpace ℝ (Fin d)) (eventually_ge_atTop 2)] with u hu
  rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (Real.exp_pos _).le, one_mul,
    norm_charFun_piInfETransition]
  apply Real.exp_le_exp.mpr
  have hψ := hco hu
  have ht0 : 0 ≤ (t : ℝ) := t.coe_nonneg
  dsimp [c]
  nlinarith [mul_le_mul_of_nonneg_left hψ ht0]

/-- Complex positive-time Fourier integrability on the source carrier. -/
theorem integrable_charFun_piInfETransition [Nonempty (Fin d)] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) {t : ℝ≥0} (ht : 0 < t) :
    Integrable (fun u : EuclideanSpace ℝ (Fin d) =>
      charFun (piInfETransition S hα hα2 t : Measure (EuclideanSpace ℝ (Fin d))) u) volume := by
  exact (integrable_norm_iff continuous_charFun.aestronglyMeasurable).mp
    (integrable_norm_charFun_piInfETransition S hα hα2 ht)

/-- Continuous real Fourier representative of the arbitrary-source stable transition density. -/
noncomputable def piInfEDensity [Nonempty (Fin d)] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (fourierCandidateDensity (piInfETransition S hα hα2 t :
    Measure (EuclideanSpace ℝ (Fin d))) x).re

/-- Fourier reconstruction identifies the actual source-stable fixed-time law. -/
theorem withDensity_piInfEDensity_of_pos [Nonempty (Fin d)] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) {t : ℝ≥0} (ht : 0 < t) :
    volume.withDensity (fun x => ENNReal.ofReal (piInfEDensity S hα hα2 t x)) =
      (piInfETransition S hα hα2 t : Measure (EuclideanSpace ℝ (Fin d))) := by
  apply withDensity_fourierCandidateDensity_re
  exact integrable_charFun_piInfETransition S hα hα2 ht

/-- The reconstructed source-stable density is nonnegative and continuous at positive times. -/
theorem piInfEDensity_nonneg_and_continuous [Nonempty (Fin d)] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) {t : ℝ≥0} (ht : 0 < t) :
    (∀ x, 0 ≤ piInfEDensity S hα hα2 t x) ∧ Continuous (piInfEDensity S hα hα2 t) := by
  have hInt := integrable_charFun_piInfETransition S hα hα2 ht
  have h := fourierCandidateDensity_im_eq_zero_and_re_nonneg
    (piInfETransition S hα hα2 t : Measure (EuclideanSpace ℝ (Fin d))) hInt
  exact ⟨fun x => (h x).2,
    Complex.continuous_re.comp (continuous_fourierCandidateDensity _ hInt)⟩

end SourceSpace

#print axioms SourceSpace.euclideanRadius_norm_bounds
#print axioms SourceSpace.piInfE_le_isotropic
#print axioms SourceSpace.isotropic_le_piInfE
#print axioms SourceSpace.piInfE_levy_measure
#print axioms SourceSpace.piLamE_levy_measure
#print axioms SourceSpace.piGapE_levy_measure
#print axioms SourceSpace.levyPsi_piInfE_coercive
#print axioms SourceSpace.withDensity_piInfEDensity_of_pos
#print axioms SourceSpace.piInfEDensity_nonneg_and_continuous

end PercLib.CriticalLRP.LevyAnalysis.I535
