/-
Compact source Green integrability and the exact stopped-clock identity.
-/

module

public import PercLib.CriticalLRP.LevyAnalysis.I535.Joint

/-!
# Compact Green integrability and the stopped-clock density identity.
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

/-- The actual arbitrary-source stable Green density. -/
noncomputable def stableGreenEJointDensity [Nonempty (Fin d)] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
  mixtureDensity (volume.restrict (Ioi (0 : ℝ))) (piInfEJointDensity S hα hα2)

/-- Spatial measurability of the source stable Green potential. -/
theorem measurable_stableGreenEJointDensity [Nonempty (Fin d)] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) : Measurable (stableGreenEJointDensity S hα hα2) := by
  exact measurable_mixtureDensity _ _ (measurable_piInfEJointDensity S hα hα2)

/-- Compact-set finiteness of the actual arbitrary-source stable Green integral. -/
theorem stableGreenEJointDensity_lintegral_compact_ne_top [Nonempty (Fin d)] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (hd : α < (d : ℝ))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsCompact D) :
    (∫⁻ x in D, stableGreenEJointDensity S hα hα2 x ∂volume) ≠ ⊤ := by
  let C : ℝ := ∫ u, ‖fourierRescaledCharFun
    (piInfETransition S hα hα2 1 : Measure (EuclideanSpace ℝ (Fin d))) u‖ ∂volume
  let F : ℝ → ℝ≥0∞ := fun t => ∫⁻ x in D, piInfEJointDensity S hα hα2 t x
  let B : ℝ≥0∞ := ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (t ^ (-(d : ℝ) / α) * C)
  let A : ℝ≥0∞ := B * volume D
  have hC : 0 ≤ C := by dsimp [C]; exact integral_nonneg fun u => norm_nonneg _
  have hswap : (∫⁻ x in D, stableGreenEJointDensity S hα hα2 x ∂volume) =
      ∫⁻ t in Ioi (0 : ℝ), F t := by
    have hm : Measurable (Function.uncurry fun x : EuclideanSpace ℝ (Fin d) =>
        fun t : ℝ => piInfEJointDensity S hα hα2 t x) :=
      (measurable_piInfEJointDensity S hα hα2).comp measurable_swap
    change (∫⁻ x in D, ∫⁻ t in Ioi (0 : ℝ), piInfEJointDensity S hα hα2 t x) =
      ∫⁻ t in Ioi (0 : ℝ), F t
    simpa only [F] using (lintegral_lintegral_swap
      (μ := volume.restrict D) (ν := volume.restrict (Ioi (0 : ℝ)))
      (f := fun x t => piInfEJointDensity S hα hα2 t x) hm.aemeasurable)
  have hmass (t : ℝ) (ht : 0 < t) : F t ≤ 1 := by
    calc
      F t ≤ ∫⁻ x, piInfEJointDensity S hα hα2 t x ∂volume := setLIntegral_le_lintegral _ _
      _ = 1 := lintegral_piInfEJointDensity_of_pos S hα hα2 ht
  have htail (t : ℝ) (ht : 0 < t) :
      F t ≤ ENNReal.ofReal (t ^ (-(d : ℝ) / α) * C) * volume D := by
    have htNN : 0 < t.toNNReal := Real.toNNReal_pos.mpr ht
    have heq := piInfEJointDensity_eq_ofReal_piInfEDensity S hα hα2 ht
    calc
      F t ≤ ∫⁻ _x in D, ENNReal.ofReal (t ^ (-(d : ℝ) / α) * C) ∂volume := by
        apply setLIntegral_mono_ae measurable_const.aemeasurable
        filter_upwards [heq] with x hx
        intro _hxD
        rw [show piInfEJointDensity S hα hα2 t x =
          ENNReal.ofReal (piInfEDensity S hα hα2 t.toNNReal x) from hx]
        apply ENNReal.ofReal_le_ofReal
        calc
          piInfEDensity S hα hα2 t.toNNReal x ≤ |piInfEDensity S hα hα2 t.toNNReal x| :=
            le_abs_self _
          _ ≤ (t.toNNReal : ℝ) ^ (-(d : ℝ) / α) * C :=
            abs_piInfEDensity_le_time_rpow S hα hα2 htNN x
          _ = t ^ (-(d : ℝ) / α) * C := by rw [Real.coe_toNNReal _ ht.le]
      _ = ENNReal.ofReal (t ^ (-(d : ℝ) / α) * C) * volume D :=
        setLIntegral_const _ _
  have hnear : (∫⁻ t in Ioc (0 : ℝ) 1, F t) ≤ 1 := by
    calc
      (∫⁻ t in Ioc (0 : ℝ) 1, F t) ≤ ∫⁻ _t in Ioc (0 : ℝ) 1, (1 : ℝ≥0∞) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact hmass t ht.1
      _ = 1 := by simp
  have hfar : (∫⁻ t in Ioi (1 : ℝ), F t) ≤ A := by
    calc
      (∫⁻ t in Ioi (1 : ℝ), F t) ≤
          ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (t ^ (-(d : ℝ) / α) * C) * volume D := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact htail t (zero_lt_one.trans ht)
      _ = B * volume D := lintegral_mul_const' _ _ hD.measure_lt_top.ne
  have hB : B ≠ ⊤ := by
    have ha : -(d : ℝ) / α < -1 := by
      apply (div_lt_iff₀ hα).mpr
      linarith
    have hint : Integrable (fun t : ℝ => t ^ (-(d : ℝ) / α) * C)
        (volume.restrict (Ioi (1 : ℝ))) :=
      (integrableOn_Ioi_rpow_of_lt ha zero_lt_one).mul_const C
    apply (lintegral_ofReal_ne_top_iff_integrable hint.aestronglyMeasurable ?_).mpr hint
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 ≤ t := (zero_lt_one.trans ht).le
    exact mul_nonneg (Real.rpow_nonneg ht0 _) hC
  have hA : A ≠ ⊤ := ENNReal.mul_ne_top hB hD.measure_lt_top.ne
  have htime : (∫⁻ t in Ioi (0 : ℝ), F t) ≤ 1 + A := by
    calc
      (∫⁻ t in Ioi (0 : ℝ), F t) = ∫⁻ t in Ioc (0 : ℝ) 1 ∪ Ioi (1 : ℝ), F t := by
        rw [Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1)]
      _ = (∫⁻ t in Ioc (0 : ℝ) 1, F t) + ∫⁻ t in Ioi (1 : ℝ), F t :=
        lintegral_union measurableSet_Ioi (Set.Ioc_disjoint_Ioi le_rfl)
      _ ≤ 1 + A := add_le_add hnear hfar
  rw [hswap]
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, hA⟩) htime

/-- Source unit-cutoff process stopped at an independent rate-one exponential time. -/
noncomputable def stableKappaEJointDensity [Nonempty (Fin d)] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
  mixtureDensity expOne (piOneEJointDensity S hα hα2)

/-- Spatial measurability of the stopped source density. -/
theorem measurable_stableKappaEJointDensity [Nonempty (Fin d)] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) : Measurable (stableKappaEJointDensity S hα hα2) := by
  exact measurable_mixtureDensity _ _ (measurable_piOneEJointDensity S hα hα2)

/-- The stopped source representative has the actual exponential-mixture law. -/
theorem withDensity_stableKappaEJointDensity [Nonempty (Fin d)] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) :
    volume.withDensity (stableKappaEJointDensity S hα hα2) =
      expOne.bind (fun t : ℝ => (piOneETransition S hα hα2 t.toNNReal :
        Measure (EuclideanSpace ℝ (Fin d)))) := by
  change volume.withDensity (mixtureDensity expOne (piOneEJointDensity S hα hα2)) =
    (piOneEKernel S hα hα2) ∘ₘ expOne
  apply withDensity_mixtureDensity_finiteReferenceJointDensity
  filter_upwards [ae_pos_expOne] with t ht
  rw [piOneEKernel_apply]
  exact piOneETransition_absolutelyContinuous_of_pos S hα hα2 (Real.toNNReal_pos.mpr ht)

/-- Spatially normalized stopped kernel in Lemma I.5.35. -/
noncomputable def stableScaledKappaEJointDensity [Nonempty (Fin d)] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ENNReal.ofReal (lam ^ (α - (d : ℝ))) * stableKappaEJointDensity S hα hα2 (lam⁻¹ • x)

/-- The killed source cutoff resolvent on the right side of (I.5.53). -/
noncomputable def stableKilledClockEJointDensity [Nonempty (Fin d)] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(lam ^ (-α) * t))) *
    piLamEJointDensity S hα hα2 (lam := lam) t x

/-- Exact pointwise transition density scaling for arbitrary source data. -/
theorem piOneEJointDensity_eq_scaled_piLamEJointDensity [Nonempty (Fin d)] {α lam : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (hlam : 0 < lam) {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin d)) :
    piOneEJointDensity S hα hα2 t (lam⁻¹ • x) =
      ENNReal.ofReal (lam ^ (d : ℝ)) *
        piLamEJointDensity S hα hα2 (lam := lam) (lam ^ α * t) x := by
  have htime : levyRescaleTime α lam (lam ^ α * t) = t.toNNReal := by
    unfold levyRescaleTime
    rw [← mul_assoc, ← Real.rpow_add hlam]
    simp
  unfold piLamEJointDensity
  rw [htime, Real.coe_toNNReal _ ht.le, ← mul_assoc,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hlam.le _), ← Real.rpow_add hlam]
  simp

/-- Complete arbitrary-source stopped-clock identity (I.5.53). -/
theorem stableScaledKappaEJointDensity_eq_killedClock [Nonempty (Fin d)] {α lam : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (hlam : 0 < lam) (x : EuclideanSpace ℝ (Fin d)) :
    stableScaledKappaEJointDensity S hα hα2 lam x =
      stableKilledClockEJointDensity S hα hα2 lam x := by
  let g : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (Real.exp (-(lam ^ (-α) * t))) *
    piLamEJointDensity S hα hα2 (lam := lam) t x
  have hg : Measurable g := by
    apply Measurable.mul
    · exact (Real.continuous_exp.measurable.comp (by fun_prop)).ennreal_ofReal
    · exact (measurable_piLamEJointDensity S hα hα2).comp
        (measurable_id.prodMk measurable_const)
  have hb : 0 < lam ^ α := Real.rpow_pos_of_pos hlam _
  have hchange := lintegral_comp_mul_left_Ioi_ennreal g hg hb
  have hpow : lam ^ (-α) * lam ^ α = 1 := by
    rw [← Real.rpow_add hlam]
    simp
  have hpoint (t : ℝ) (ht : 0 < t) :
      ENNReal.ofReal (Real.exp (-t)) * piOneEJointDensity S hα hα2 t (lam⁻¹ • x) =
        ENNReal.ofReal (lam ^ (d : ℝ)) * g (lam ^ α * t) := by
    rw [piOneEJointDensity_eq_scaled_piLamEJointDensity S hα hα2 hlam ht]
    dsimp [g]
    rw [show lam ^ (-α) * (lam ^ α * t) = t by rw [← mul_assoc, hpow, one_mul]]
    ac_rfl
  rw [stableScaledKappaEJointDensity, stableKappaEJointDensity, mixtureDensity,
    stableKilledClockEJointDensity, expOne,
    lintegral_withDensity_eq_lintegral_mul _ measurable_expOne_density]
  · have hcongr :
        (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t)) *
          piOneEJointDensity S hα hα2 t (lam⁻¹ • x)) =
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (lam ^ (d : ℝ)) *
          g (lam ^ α * t) :=
      setLIntegral_congr_fun measurableSet_Ioi hpoint
    simp only [Pi.mul_apply]
    rw [hcongr, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hchange]
    rw [← Real.rpow_neg hlam.le]
    rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hlam.le _),
      ← Real.rpow_add hlam, ← ENNReal.ofReal_mul (Real.rpow_nonneg hlam.le _),
      ← Real.rpow_add hlam]
    have he : α - (d : ℝ) + (d : ℝ) + (-α) = 0 := by ring
    rw [he]
    simp [g]
  · exact (measurable_piOneEJointDensity S hα hα2).comp
      (measurable_id.prodMk measurable_const)

end SourceSpace

#print axioms SourceSpace.measurable_stableGreenEJointDensity
#print axioms SourceSpace.stableGreenEJointDensity_lintegral_compact_ne_top
#print axioms SourceSpace.withDensity_stableKappaEJointDensity
#print axioms SourceSpace.piOneEJointDensity_eq_scaled_piLamEJointDensity
#print axioms SourceSpace.stableScaledKappaEJointDensity_eq_killedClock

end PercLib.CriticalLRP.LevyAnalysis.I535
