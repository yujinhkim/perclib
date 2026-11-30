module

public import Mathlib
public import PercLib.CriticalLRP.LevyAnalysis.LevyMass

/-!
# Stable excursion-mass projection

Formalization supporting T. Hutchcroft, *Critical long-range percolation I: High
effective dimension*, arXiv:2508.18807v1, the paragraph immediately preceding
Theorem I.1.9 (supplied PDF p. 11). The main computation is the exact positive
stable-`1/2` total-mass tail `2 * c * λ^(-1/2)` and its lift to a `σ`-finite
measure-valued carrier whose zero-mass cell is null.

This file deliberately formalizes only the total-mass projection. The Dirac
carrier is not asserted to be the full integrated superprocess excursion, and
no stopped-time spatial marginal is substituted for that excursion. The
Brownian-snake construction, spatial motion, moment formula (I.1.11), and the
percolation scaling limits in Theorems I.1.9 and I.1.17 remain outside its scope.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace PercLib.CriticalLRP.ExcursionMass

/-- Density of the positive stable-`1/2` excursion-mass projection, with the
normalization left explicit. It is supported on `(0, ∞)`. -/
noncomputable def stableHalfMassDensity (c x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (if 0 < x then c * x ^ (-(3 : ℝ) / 2) else 0)

/-- The scalar measure with density `c x^(-3/2)` on `(0, ∞)`. For `c > 0`,
this realizes the total-mass projection having excursion tail constant `2c`. -/
noncomputable def stableHalfMassLaw (c : ℝ) : Measure ℝ :=
  volume.withDensity (stableHalfMassDensity c)

/-- A real mass `x` realized as a finite measure concentrated at `a`.
Negative real masses realize the zero measure; the scalar law is supported on
positive masses. -/
noncomputable def diracMassLift {E : Type*} [MeasurableSpace E] (a : E) (x : ℝ) : Measure E :=
  ENNReal.ofReal x • Measure.dirac a

/-- A measure-valued carrier realization of the scalar excursion-mass
projection. This is only the mass projection lifted to Dirac measures, not
the full spatial integrated-superprocess excursion. -/
noncomputable def diracMassCarrierLaw {E : Type*} [MeasurableSpace E] (c : ℝ) (a : E) :
    Measure (Measure E) :=
  (stableHalfMassLaw c).map (diracMassLift a)

theorem stableHalfMassLaw_sigmaFinite (c : ℝ) : SigmaFinite (stableHalfMassLaw c) := by
  unfold stableHalfMassLaw stableHalfMassDensity
  infer_instance

/-- Exact non-integrable-power tail computation for the scalar mass law.
This is the `lam^(-1/2)` formula in the paragraph preceding Theorem I.1.9,
with its normalization made explicit. -/
theorem stableHalfMassLaw_apply_Ici {c lam : ℝ} (hc : 0 ≤ c) (hlam : 0 < lam) :
    stableHalfMassLaw c (Ici lam) = ENNReal.ofReal (2 * c * lam ^ (-(1 : ℝ) / 2)) := by
  rw [stableHalfMassLaw, withDensity_apply _ measurableSet_Ici]
  have hrep :
      (∫⁻ x in Ici lam, stableHalfMassDensity c x) =
        ∫⁻ x in Ioi lam, ENNReal.ofReal (c * x ^ (-(3 : ℝ) / 2)) := by
    rw [← restrict_Ioi_eq_restrict_Ici]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    simp [stableHalfMassDensity, hlam.trans hx]
  rw [hrep, LevyAnalysis.lintegral_Ioi_const_mul_rpow hc (by norm_num) hlam]
  congr 1
  norm_num
  ring

theorem measurable_stableHalfMassDensity (c : ℝ) :
    Measurable (stableHalfMassDensity c) := by
  have hr : Measurable (fun x : ℝ => x ^ (-(3 : ℝ) / 2)) :=
    LevyAnalysis.measurable_rpow_const' _
  unfold stableHalfMassDensity
  exact ENNReal.measurable_ofReal.comp
    (Measurable.ite measurableSet_Ioi (measurable_const.mul hr) measurable_const)

/-- Almost every point of the scalar law has strictly positive mass. -/
theorem ae_stableHalfMassLaw_pos (c : ℝ) : ∀ᵐ x ∂stableHalfMassLaw c, 0 < x := by
  rw [stableHalfMassLaw, ae_withDensity_iff (measurable_stableHalfMassDensity c)]
  filter_upwards with x
  intro hx
  by_contra h
  have hnonpos : x ≤ 0 := le_of_not_gt h
  simp [stableHalfMassDensity, not_lt_of_ge hnonpos] at hx

/-- The Dirac lift is measurable for the Giry measurable space on measures. -/
theorem measurable_diracMassLift {E : Type*} [MeasurableSpace E] (a : E) :
    Measurable (diracMassLift a) := by
  exact (ENNReal.measurable_ofReal.comp measurable_id).smul_measure (Measure.dirac a)

/-- The total mass of the lifted atom is exactly the nonnegative real mass. -/
theorem diracMassLift_univ {E : Type*} [MeasurableSpace E] (a : E) (x : ℝ) :
    diracMassLift a x univ = ENNReal.ofReal x := by
  simp [diracMassLift]

/-- Every individual measure in the Dirac lift is finite. -/
theorem isFiniteMeasure_diracMassLift {E : Type*} [MeasurableSpace E] (a : E) (x : ℝ) :
    IsFiniteMeasure (diracMassLift a x) := by
  unfold diracMassLift
  exact Measure.smul_finite (Measure.dirac a) ENNReal.ofReal_ne_top

/-- Exact total-mass tail on the measure-valued carrier. -/
theorem diracMassCarrierLaw_mass_tail {E : Type*} [MeasurableSpace E]
    {c lam : ℝ} (hc : 0 ≤ c) (hlam : 0 < lam) (a : E) :
    diracMassCarrierLaw c a {μ | ENNReal.ofReal lam ≤ μ univ} =
      ENNReal.ofReal (2 * c * lam ^ (-(1 : ℝ) / 2)) := by
  have hset : MeasurableSet {μ : Measure E | ENNReal.ofReal lam ≤ μ univ} :=
    (Measure.measurable_coe MeasurableSet.univ) measurableSet_Ici
  rw [diracMassCarrierLaw, Measure.map_apply (measurable_diracMassLift a) hset]
  have hpre : diracMassLift a ⁻¹' {μ | ENNReal.ofReal lam ≤ μ univ} = Ici lam := by
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, diracMassLift_univ, Set.mem_Ici]
    rw [ENNReal.ofReal_le_ofReal_iff']
    exact or_iff_left (not_le_of_gt hlam)
  rw [hpre, stableHalfMassLaw_apply_Ici hc hlam]

/-- At positive normalization every positive-mass threshold has strictly
positive carrier mass. -/
theorem diracMassCarrierLaw_mass_tail_pos {E : Type*} [MeasurableSpace E]
    {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam) (a : E) :
    0 < diracMassCarrierLaw c a {μ | ENNReal.ofReal lam ≤ μ univ} := by
  rw [diracMassCarrierLaw_mass_tail hc.le hlam]
  exact ENNReal.ofReal_pos.mpr (by positivity)

/-- The carrier law is almost surely concentrated on measures of positive
(and hence nonzero) total mass. Every individual lifted Dirac measure is
finite, since `ENNReal.ofReal x ≠ ∞`. -/
theorem ae_diracMassCarrierLaw_mass_pos {E : Type*} [MeasurableSpace E] (c : ℝ) (a : E) :
    ∀ᵐ μ ∂diracMassCarrierLaw c a, 0 < μ univ := by
  have hset : MeasurableSet {μ : Measure E | 0 < μ univ} :=
    (Measure.measurable_coe MeasurableSet.univ) measurableSet_Ioi
  rw [diracMassCarrierLaw, ae_map_iff (measurable_diracMassLift a).aemeasurable hset]
  filter_upwards [ae_stableHalfMassLaw_pos c] with x hx
  simp [diracMassLift_univ, ENNReal.ofReal_pos, hx]

theorem ae_diracMassCarrierLaw_ne_zero {E : Type*} [MeasurableSpace E] (c : ℝ) (a : E) :
    ∀ᵐ μ ∂diracMassCarrierLaw c a, μ ≠ 0 := by
  filter_upwards [ae_diracMassCarrierLaw_mass_pos c a] with μ hμ
  intro hzero
  rw [hzero] at hμ
  simp at hμ

/-- Every positive threshold has finite carrier mass. -/
theorem diracMassCarrierLaw_mass_tail_ne_top {E : Type*} [MeasurableSpace E]
    {c lam : ℝ} (hc : 0 ≤ c) (hlam : 0 < lam) (a : E) :
    diracMassCarrierLaw c a {μ | ENNReal.ofReal lam ≤ μ univ} ≠ ∞ := by
  rw [diracMassCarrierLaw_mass_tail hc hlam]
  exact ENNReal.ofReal_ne_top

/-- The scalar law assigns no mass to the nonpositive reals. -/
theorem stableHalfMassLaw_apply_Iic_zero (c : ℝ) : stableHalfMassLaw c (Iic 0) = 0 := by
  rw [stableHalfMassLaw, withDensity_apply _ measurableSet_Iic]
  have hzero : stableHalfMassDensity c =ᵐ[volume.restrict (Iic 0)] 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
    simp [stableHalfMassDensity, not_lt_of_ge hx]
  rw [lintegral_congr_ae hzero]
  simp

/-- The zero-total-mass cell is null in the measure-valued carrier. -/
theorem diracMassCarrierLaw_mass_eq_zero {E : Type*} [MeasurableSpace E] (c : ℝ) (a : E) :
    diracMassCarrierLaw c a {μ | μ univ = 0} = 0 := by
  have hset : MeasurableSet {μ : Measure E | μ univ = 0} :=
    (Measure.measurable_coe MeasurableSet.univ) (measurableSet_singleton 0)
  rw [diracMassCarrierLaw, Measure.map_apply (measurable_diracMassLift a) hset]
  have hpre : diracMassLift a ⁻¹' {μ | μ univ = 0} = Iic 0 := by
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, diracMassLift_univ, Set.mem_Iic,
      ENNReal.ofReal_eq_zero]
  rw [hpre, stableHalfMassLaw_apply_Iic_zero]

/-- The measure-valued mass projection is genuinely `σ`-finite.  The cover
consists of the null zero-mass cell and the finite-mass cells above the
thresholds `(n+1)⁻¹`. -/
theorem diracMassCarrierLaw_sigmaFinite {E : Type*} [MeasurableSpace E]
    {c : ℝ} (hc : 0 ≤ c) (a : E) : SigmaFinite (diracMassCarrierLaw c a) := by
  let N : Measure (Measure E) := diracMassCarrierLaw c a
  let Z : Set (Measure E) := {μ | μ univ = 0}
  let T : ℕ → Set (Measure E) := fun n =>
    {μ | ENNReal.ofReal (((n : ℝ) + 1)⁻¹) ≤ μ univ}
  have hZ : N Z = 0 := by
    simpa [N, Z] using diracMassCarrierLaw_mass_eq_zero c a
  have hT (n : ℕ) : N (T n) < ∞ := by
    simp only [N, T]
    rw [diracMassCarrierLaw_mass_tail hc (by positivity)]
    exact ENNReal.ofReal_lt_top
  have hof (n : ℕ) : ENNReal.ofReal (((n : ℝ) + 1)⁻¹) =
      (((n + 1 : ℕ) : ℝ≥0∞))⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (by positivity)]
    simp [ENNReal.ofReal_add, ENNReal.ofReal_natCast]
  refine ⟨⟨⟨fun n => Z ∪ T n, fun _ => trivial, ?_, ?_⟩⟩⟩
  · intro n
    calc
      N (Z ∪ T n) ≤ N Z + N (T n) := measure_union_le _ _
      _ = N (T n) := by rw [hZ, zero_add]
      _ < ∞ := hT n
  · rw [eq_univ_iff_forall]
    intro μ
    by_cases hzero : μ univ = 0
    · refine mem_iUnion.2 ⟨0, Or.inl ?_⟩
      exact hzero
    · obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hzero
      refine mem_iUnion.2 ⟨n, Or.inr ?_⟩
      have hle : (((n + 1 : ℕ) : ℝ≥0∞))⁻¹ ≤ ((n : ℝ≥0∞))⁻¹ :=
        ENNReal.inv_le_inv' (by exact_mod_cast Nat.le_succ n)
      change ENNReal.ofReal (((n : ℝ) + 1)⁻¹) ≤ μ univ
      rw [hof]
      exact hle.trans hn.le

/-- Compiled non-vacuity check at the fully positive normalization and at a
unit threshold: the conclusion is a genuine nonzero finite mass. -/
example : diracMassCarrierLaw (E := ℝ) 1 0 {μ | ENNReal.ofReal 1 ≤ μ univ} =
    ENNReal.ofReal 2 := by
  convert diracMassCarrierLaw_mass_tail (E := ℝ) (a := (0 : ℝ))
    (c := 1) (lam := 1) zero_le_one zero_lt_one using 1
  norm_num

set_option linter.hashCommand false

#print axioms stableHalfMassLaw_apply_Ici
#print axioms diracMassCarrierLaw_mass_tail
#print axioms ae_diracMassCarrierLaw_ne_zero
#print axioms diracMassCarrierLaw_mass_tail_ne_top
#print axioms diracMassCarrierLaw_mass_tail_pos
#print axioms diracMassCarrierLaw_sigmaFinite

end PercLib.CriticalLRP.ExcursionMass
