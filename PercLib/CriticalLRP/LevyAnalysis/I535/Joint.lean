/-
Joint time-space source-stable and cutoff densities, fixed-time no-jump error.
-/

module

public import PercLib.CriticalLRP.LevyAnalysis.I535.Coupling

/-!
# Joint time-space densities and fixed-time process error estimates.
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

/-- Integrability and unit mass of the real representative of an extended-real probability
density. -/
theorem integrable_toReal_and_integral_eq_one
    {X : Type*} [MeasurableSpace X] {ν : Measure X} {f : X → ℝ≥0∞}
    (hf : Measurable f) (hmass : ∫⁻ x, f x ∂ν = 1) :
    Integrable (fun x => (f x).toReal) ν ∧ ∫ x, (f x).toReal ∂ν = 1 := by
  have htop : (∫⁻ x, f x ∂ν) ≠ ⊤ := by rw [hmass]; exact ENNReal.one_ne_top
  refine ⟨integrable_toReal_of_lintegral_ne_top hf.aemeasurable htop, ?_⟩
  rw [integral_toReal hf.aemeasurable (ae_lt_top hf htop), hmass]
  simp

namespace SourceSpace

variable {d : ℕ} (S : SourceNormData d)

/-- Source-stable transition marginals as a Markov kernel on real time. -/
noncomputable def piInfEKernel [Nonempty (Fin d)] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) : Kernel ℝ (EuclideanSpace ℝ (Fin d)) :=
  ⟨fun t => (piInfETransition S hα hα2 t.toNNReal :
    Measure (EuclideanSpace ℝ (Fin d))),
    measurable_levyTransition_toNNReal (piInfE S α)
      (piInfE_levy_measure S hα hα2) (piInfE_symm S α)⟩

instance piInfEKernel_isMarkovKernel [Nonempty (Fin d)] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) : IsMarkovKernel (piInfEKernel S hα hα2) :=
  ⟨fun _t => (piInfETransition S hα hα2 _).2⟩

@[simp] theorem piInfEKernel_apply [Nonempty (Fin d)] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (t : ℝ) :
    piInfEKernel S hα hα2 t = (piInfETransition S hα hα2 t.toNNReal :
      Measure (EuclideanSpace ℝ (Fin d))) := rfl

/-- Jointly measurable source-stable transition representative. -/
noncomputable def piInfEJointDensity [Nonempty (Fin d)] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) : ℝ → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
  finiteReferenceJointDensity (piInfEKernel S hα hα2) volume

/-- Joint measurability from the kernel RN construction. -/
theorem measurable_piInfEJointDensity [Nonempty (Fin d)] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) :
    Measurable (Function.uncurry (piInfEJointDensity S hα hα2)) := by
  exact measurable_finiteReferenceJointDensity (piInfEKernel S hα hα2) volume

/-- Positive-time source-stable joint density law. -/
theorem withDensity_piInfEJointDensity_of_pos [Nonempty (Fin d)] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) {t : ℝ} (ht : 0 < t) :
    volume.withDensity (piInfEJointDensity S hα hα2 t) =
      (piInfETransition S hα hα2 t.toNNReal : Measure (EuclideanSpace ℝ (Fin d))) := by
  rw [← piInfEKernel_apply S hα hα2 t]
  apply withDensity_finiteReferenceJointDensity
  rw [piInfEKernel_apply]
  have htNN : 0 < t.toNNReal := Real.toNNReal_pos.mpr ht
  rw [← withDensity_piInfEDensity_of_pos S hα hα2 htNN]
  exact withDensity_absolutelyContinuous _ _

/-- The joint and continuous stable representatives agree almost everywhere at positive time. -/
theorem piInfEJointDensity_eq_ofReal_piInfEDensity [Nonempty (Fin d)] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) {t : ℝ} (ht : 0 < t) :
    piInfEJointDensity S hα hα2 t =ᵐ[volume] fun x =>
      ENNReal.ofReal (piInfEDensity S hα hα2 t.toNNReal x) := by
  have htNN : 0 < t.toNNReal := Real.toNNReal_pos.mpr ht
  have hm : Measurable (fun x => ENNReal.ofReal (piInfEDensity S hα hα2 t.toNNReal x)) :=
    (piInfEDensity_nonneg_and_continuous S hα hα2 htNN).2.measurable.ennreal_ofReal
  apply (withDensity_eq_iff_of_sigmaFinite
    ((measurable_piInfEJointDensity S hα hα2).comp
      (measurable_const.prodMk measurable_id)).aemeasurable hm.aemeasurable).mp
  change volume.withDensity (piInfEJointDensity S hα hα2 t) =
    volume.withDensity (fun x => ENNReal.ofReal (piInfEDensity S hα hα2 t.toNNReal x))
  rw [withDensity_piInfEJointDensity_of_pos S hα hα2 ht,
    withDensity_piInfEDensity_of_pos S hα hα2 htNN]

/-- Unit source-cutoff transition kernel on real time. -/
noncomputable def piOneEKernel [Nonempty (Fin d)] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) : Kernel ℝ (EuclideanSpace ℝ (Fin d)) :=
  ⟨fun t => (piOneETransition S hα hα2 t.toNNReal :
    Measure (EuclideanSpace ℝ (Fin d))),
    measurable_levyTransition_toNNReal (piOneE S α)
      (piOneE_levy_measure S hα hα2) (piOneE_symm S α)⟩

instance piOneEKernel_isMarkovKernel [Nonempty (Fin d)] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) : IsMarkovKernel (piOneEKernel S hα hα2) :=
  ⟨fun _t => (piOneETransition S hα hα2 _).2⟩

@[simp] theorem piOneEKernel_apply [Nonempty (Fin d)] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (t : ℝ) :
    piOneEKernel S hα hα2 t = (piOneETransition S hα hα2 t.toNNReal :
      Measure (EuclideanSpace ℝ (Fin d))) := rfl

/-- Jointly measurable unit source-cutoff transition representative. -/
noncomputable def piOneEJointDensity [Nonempty (Fin d)] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) : ℝ → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
  finiteReferenceJointDensity (piOneEKernel S hα hα2) volume

/-- Joint measurability of the unit-cutoff representative. -/
theorem measurable_piOneEJointDensity [Nonempty (Fin d)] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) :
    Measurable (Function.uncurry (piOneEJointDensity S hα hα2)) := by
  exact measurable_finiteReferenceJointDensity (piOneEKernel S hα hα2) volume

/-- Positive-time unit source-cutoff density law. -/
theorem withDensity_piOneEJointDensity_of_pos [Nonempty (Fin d)] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) {t : ℝ} (ht : 0 < t) :
    volume.withDensity (piOneEJointDensity S hα hα2 t) =
      (piOneETransition S hα hα2 t.toNNReal : Measure (EuclideanSpace ℝ (Fin d))) := by
  rw [← piOneEKernel_apply S hα hα2 t]
  apply withDensity_finiteReferenceJointDensity
  rw [piOneEKernel_apply]
  exact piOneETransition_absolutelyContinuous_of_pos S hα hα2 (Real.toNNReal_pos.mpr ht)

/-- Exact spatially dilated cutoff transition representative. -/
noncomputable def piLamEJointDensity [Nonempty (Fin d)] {α lam : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ENNReal.ofReal (lam ^ (-(d : ℝ))) *
    piOneEJointDensity S hα hα2 (levyRescaleTime α lam t : ℝ) (lam⁻¹ • x)

/-- Joint time-space measurability of the dilated cutoff representative. -/
theorem measurable_piLamEJointDensity [Nonempty (Fin d)] {α lam : ℝ}
    (hα : 0 < α) (hα2 : α < 2) :
    Measurable (Function.uncurry (piLamEJointDensity S hα hα2 (lam := lam))) := by
  apply Measurable.mul
  · exact measurable_const.ennreal_ofReal.comp measurable_fst
  · have hpair : Measurable (fun z : ℝ × EuclideanSpace ℝ (Fin d) =>
        ((levyRescaleTime α lam z.1 : ℝ), lam⁻¹ • z.2)) := by
      apply Measurable.prodMk
      · dsimp [levyRescaleTime]
        fun_prop
      · exact (measurable_const_smul lam⁻¹).comp measurable_snd
    exact (measurable_piOneEJointDensity S hα hα2).comp hpair

/-- Positive-time law of the explicitly dilated source-cutoff representative. -/
theorem withDensity_piLamEJointDensity_of_pos [Nonempty (Fin d)] {α lam : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (hlam : 0 < lam) {t : ℝ} (ht : 0 < t) :
    volume.withDensity (piLamEJointDensity S hα hα2 (lam := lam) t) =
      (piLamETransition S hα hα2 (lam := lam) t.toNNReal :
        Measure (EuclideanSpace ℝ (Fin d))) := by
  have hb : 0 < (levyRescaleTime α lam t : ℝ) := by
    rw [levyRescaleTime, Real.coe_toNNReal _
      (mul_nonneg (Real.rpow_nonneg hlam.le _) ht.le)]
    positivity
  have hm : Measurable (piOneEJointDensity S hα hα2 (levyRescaleTime α lam t : ℝ)) :=
    (measurable_piOneEJointDensity S hα hα2).comp
      (measurable_const.prodMk measurable_id)
  have hmap := map_const_smul_withDensity (volume : Measure (EuclideanSpace ℝ (Fin d)))
    hlam (f := piOneEJointDensity S hα hα2 (levyRescaleTime α lam t : ℝ)) hm
  rw [withDensity_piOneEJointDensity_of_pos S hα hα2 hb] at hmap
  change volume.withDensity (piLamEJointDensity S hα hα2 (lam := lam) t) =
    (piOneETransition S hα hα2 (levyRescaleTime α lam (t.toNNReal : ℝ)) :
      Measure (EuclideanSpace ℝ (Fin d))).map (fun x : EuclideanSpace ℝ (Fin d) => lam • x)
  unfold piLamEJointDensity
  rw [finrank_euclideanSpace_fin, Real.toNNReal_coe] at hmap
  rw [Real.coe_toNNReal _ ht.le]
  exact hmap.symm

/-- No-jump domination for the jointly measurable arbitrary-source densities. -/
theorem noJump_piLamEJointDensity_le_piInfEJointDensity [Nonempty (Fin d)] {α lam : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (hlam : 0 < lam) {t : ℝ} (ht : 0 < t) :
    ∀ᵐ (x : EuclideanSpace ℝ (Fin d)) ∂volume,
      ENNReal.ofReal (Real.exp (-t * (piGapE S α lam).real Set.univ)) *
          piLamEJointDensity S hα hα2 (lam := lam) t x ≤
        piInfEJointDensity S hα hα2 t x := by
  have htNN : 0 < t.toNNReal := Real.toNNReal_pos.mpr ht
  have hl : volume.withDensity (fun x => ENNReal.ofReal
      (Real.exp (-t * (piGapE S α lam).real Set.univ)) *
        piLamEJointDensity S hα hα2 (lam := lam) t x) =
      ENNReal.ofReal (Real.exp (-t * (piGapE S α lam).real Set.univ)) •
        (piLamETransition S hα hα2 (lam := lam) t.toNNReal :
          Measure (EuclideanSpace ℝ (Fin d))) := by
    have hmeas : Measurable (piLamEJointDensity S hα hα2 (lam := lam) t) :=
      (measurable_piLamEJointDensity S hα hα2).comp
        (measurable_const.prodMk measurable_id)
    have hf : (fun x => ENNReal.ofReal (Real.exp
        (-t * (piGapE S α lam).real Set.univ)) *
        piLamEJointDensity S hα hα2 (lam := lam) t x) =
        ENNReal.ofReal (Real.exp (-t * (piGapE S α lam).real Set.univ)) •
          piLamEJointDensity S hα hα2 (lam := lam) t := by
      funext x
      rfl
    rw [hf, withDensity_smul _ hmeas, ← withDensity_piLamEJointDensity_of_pos S hα hα2 hlam ht]
  have hm := noJump_smaller_piInfE S hα hα2 hlam t.toNNReal
  rw [Real.coe_toNNReal _ ht.le, ← hl, ← withDensity_piInfEJointDensity_of_pos S hα hα2 ht] at hm
  apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite
    (measurable_const.mul ((measurable_piLamEJointDensity S hα hα2 (lam := lam)).comp
      (measurable_const.prodMk measurable_id)))
  intro s hs _hfin
  exact (withDensity_apply _ hs).symm.trans_le
    ((Measure.le_iff'.mp hm s).trans_eq (withDensity_apply _ hs))

/-- Global mass of the positive-time source-stable joint density. -/
theorem lintegral_piInfEJointDensity_of_pos [Nonempty (Fin d)] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) {t : ℝ} (ht : 0 < t) :
    (∫⁻ x, piInfEJointDensity S hα hα2 t x ∂volume) = 1 := by
  have h := congrArg (fun m : Measure (EuclideanSpace ℝ (Fin d)) => m Set.univ)
    (withDensity_piInfEJointDensity_of_pos S hα hα2 ht)
  simpa only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    measure_univ] using h

/-- Global mass of the positive-time source-cutoff joint density. -/
theorem lintegral_piLamEJointDensity_of_pos [Nonempty (Fin d)] {α lam : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (hlam : 0 < lam) {t : ℝ} (ht : 0 < t) :
    (∫⁻ x, piLamEJointDensity S hα hα2 (lam := lam) t x ∂volume) = 1 := by
  have h := congrArg (fun m : Measure (EuclideanSpace ℝ (Fin d)) => m Set.univ)
    (withDensity_piLamEJointDensity_of_pos S hα hα2 hlam ht)
  simpa only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    measure_univ] using h

/-- Real source-stable transition representative. -/
noncomputable def piInfETransitionReal [Nonempty (Fin d)] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (piInfEJointDensity S hα hα2 t x).toReal

/-- Real source-cutoff transition representative. -/
noncomputable def piLamETransitionReal [Nonempty (Fin d)] {α lam : ℝ}
    (hα : 0 < α) (hα2 : α < 2) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (piLamEJointDensity S hα hα2 (lam := lam) t x).toReal

/-- Exact fixed-time global L1 error for the arbitrary-source no-jump coupling. -/
theorem integral_abs_piInfETransitionReal_sub_piLamETransitionReal_le
    [Nonempty (Fin d)] {α lam : ℝ} (hα : 0 < α) (hα2 : α < 2) (hlam : 0 < lam)
    {t : ℝ} (ht : 0 < t) :
    (∫ x, |piInfETransitionReal S hα hα2 t x - piLamETransitionReal S hα hα2 (lam := lam) t x|) ≤
      2 * (1 - Real.exp (-t * (piGapE S α lam).real Set.univ)) := by
  let q : ℝ := Real.exp (-t * (piGapE S α lam).real Set.univ)
  have hq1 : q ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) ENNReal.toReal_nonneg
  have hmI := measurable_piInfEJointDensity S hα hα2
  have hmL := measurable_piLamEJointDensity S hα hα2 (lam := lam)
  have hmi : Measurable (piInfEJointDensity S hα hα2 t) := hmI.comp
    (measurable_const.prodMk measurable_id)
  have hml : Measurable (piLamEJointDensity S hα hα2 (lam := lam) t) := hmL.comp
    (measurable_const.prodMk measurable_id)
  obtain ⟨hIi, hIm⟩ := integrable_toReal_and_integral_eq_one hmi
    (lintegral_piInfEJointDensity_of_pos S hα hα2 ht)
  obtain ⟨hLi, hLm⟩ := integrable_toReal_and_integral_eq_one hml
    (lintegral_piLamEJointDensity_of_pos S hα hα2 hlam ht)
  have hdom := noJump_piLamEJointDensity_le_piInfEJointDensity S hα hα2 hlam ht
  have hIfin := ae_lt_top hmi (lintegral_piInfEJointDensity_of_pos S hα hα2 ht ▸
    ENNReal.one_ne_top)
  have hLfin := ae_lt_top hml (lintegral_piLamEJointDensity_of_pos S hα hα2 hlam ht ▸
    ENNReal.one_ne_top)
  apply integral_abs_sub_le_two_mul_one_sub_of_ofReal_mul_le hq1
    (fun x => ENNReal.toReal_nonneg) (fun x => ENNReal.toReal_nonneg) hIi hLi hIm hLm
  filter_upwards [hdom, hIfin, hLfin] with x hx hxI hxL
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_toReal hxL.ne,
    ENNReal.ofReal_toReal hxI.ne]
  exact hx

/-- The exact source extra-jump rate tends to zero. -/
theorem tendsto_piGapE_real_univ [Nonempty (Fin d)] {α : ℝ} (hα : 0 < α) :
    Tendsto (fun lam : ℝ => (piGapE S α lam).real Set.univ) atTop (𝓝 0) := by
  have hr : Tendsto (fun lam : ℝ => lam ^ (-α)) atTop (𝓝 0) := by
    simpa using tendsto_rpow_neg_atTop (y := α) hα
  have heq : (fun lam : ℝ => lam ^ (-α)) =ᶠ[atTop]
      (fun lam => (piGapE S α lam).real Set.univ) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    exact (piGapE_real_univ S hα hlam).symm
  exact Tendsto.congr' heq hr

/-- Fixed-time global L1 convergence of arbitrary-source cutoff transition densities. -/
theorem tendsto_integral_abs_piInfETransitionReal_sub_piLamETransitionReal
    [Nonempty (Fin d)] {α : ℝ} (hα : 0 < α) (hα2 : α < 2) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun lam : ℝ => ∫ x,
      |piInfETransitionReal S hα hα2 t x - piLamETransitionReal S hα hα2 (lam := lam) t x|)
      atTop (𝓝 0) := by
  have hgap := tendsto_piGapE_real_univ S hα
  have he : Tendsto (fun lam : ℝ => Real.exp (-t * (piGapE S α lam).real Set.univ))
      atTop (𝓝 1) := by
    have harg : Tendsto (fun lam : ℝ => -t * (piGapE S α lam).real Set.univ) atTop (𝓝 0) := by
      simpa using hgap.const_mul (-t)
    simpa only [Function.comp_def, Real.exp_zero] using
      (Real.continuous_exp.tendsto (0 : ℝ)).comp harg
  have hbound : Tendsto (fun lam : ℝ => 2 * (1 - Real.exp
      (-t * (piGapE S α lam).real Set.univ))) atTop (𝓝 0) := by
    convert (tendsto_const_nhds.sub he).const_mul (2 : ℝ) using 1
    all_goals norm_num
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
    (Eventually.of_forall fun lam => integral_nonneg fun x => abs_nonneg _)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  exact integral_abs_piInfETransitionReal_sub_piLamETransitionReal_le S hα hα2 hlam ht

end SourceSpace

#print axioms integrable_toReal_and_integral_eq_one
#print axioms SourceSpace.withDensity_piInfEJointDensity_of_pos
#print axioms SourceSpace.piInfEJointDensity_eq_ofReal_piInfEDensity
#print axioms SourceSpace.withDensity_piOneEJointDensity_of_pos
#print axioms SourceSpace.withDensity_piLamEJointDensity_of_pos
#print axioms SourceSpace.noJump_piLamEJointDensity_le_piInfEJointDensity
#print axioms SourceSpace.integral_abs_piInfETransitionReal_sub_piLamETransitionReal_le
#print axioms SourceSpace.tendsto_integral_abs_piInfETransitionReal_sub_piLamETransitionReal

end PercLib.CriticalLRP.LevyAnalysis.I535
