/-
Accepted and independently rebuilt from Ultramath `smx52mqyn`, member `m8`.
Production review base `e2d8db9dc6fd4e35cfa4ab1ca013ca41ffd21944`;
reviewed scratch sources in
`.ultramath/smx52mqyn/m8/src/PercLib/CriticalLRP/LevyAnalysis/LevyTransition/`,
including `AbsoluteContinuity.lean`.
Additional positive-time RN variants were added and independently checked during
coordinator integration to avoid the impossible time-zero premise.
-/

module

public import PercLib.CriticalLRP.LevyAnalysis.LevyTransition.Scaling

/-!
# Absolute continuity away from the zero-jump atom

Finite-activity compound-Poisson laws are not absolutely continuous with respect to a
nontrivial additive Haar measure: their zero-jump term is a positive atom at the origin.
This module proves the complementary positive-jump results and identifies the atom exactly.
It also records the resulting positive-time restriction needed for the `PiOne` source-density
premise. No absolute continuity of the infinite-activity limit is asserted.
-/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Metric Set Filter ProbabilityTheory
open Module Complex
open scoped ENNReal NNReal Topology Pointwise BigOperators

namespace PercLib.CriticalLRP.LevyAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- Restriction of an absolutely continuous measure remains absolutely continuous with respect
to the original, unrestricted reference measure. -/
theorem absolutelyContinuous_restrict_left {μ ν : Measure E} (h : ν ≪ μ) (s : Set E) :
    ν.restrict s ≪ μ := by
  refine Measure.AbsolutelyContinuous.mk fun A hA hμA => ?_
  rw [Measure.restrict_apply hA]
  exact h (measure_mono_null Set.inter_subset_left hμA)

/-- Convolution on the right with a Haar-absolutely-continuous finite jump measure preserves
absolute continuity. This is the actual `addConv` used by the production transition construction. -/
theorem addConv_absolutelyContinuous_right (μ : Measure E) [μ.IsAddHaarMeasure]
    (ρ ν : Measure E) [SFinite ν] (hν : ν ≪ μ) : addConv ρ ν ≪ μ := by
  exact Measure.conv_absolutelyContinuous hν

/-- Every positive convolution power of a Haar-absolutely-continuous jump law is absolutely
continuous. The zeroth power is deliberately excluded: it is `dirac 0`. -/
theorem convPow_succ_absolutelyContinuous (μ : Measure E) [μ.IsAddHaarMeasure]
    (ρ : Measure E) [IsFiniteMeasure ρ] (hρ : ρ ≪ μ) (k : ℕ) :
    convPow ρ (k + 1) ≪ μ := by
  rw [convPow]
  exact addConv_absolutelyContinuous_right μ _ _ hρ

/-- A compound-Poisson law is absolutely continuous away from its possible zero-jump atom. -/
theorem compoundPoisson_restrict_compl_zero_absolutelyContinuous
    (μ : Measure E) [μ.IsAddHaarMeasure] (t : ℝ≥0) (ρ : Measure E)
    [IsFiniteMeasure ρ] (hρ : ρ ≪ μ) :
    (compoundPoisson t ρ).restrict ({0}ᶜ : Set E) ≪ μ := by
  rw [compoundPoisson, Measure.restrict_sum_of_countable]
  apply Measure.absolutelyContinuous_sum_left
  intro k
  cases k with
  | zero =>
      simp only [convPow, Nat.factorial_zero, Nat.cast_one, pow_zero, mul_one, div_one]
      rw [Measure.restrict_smul]
      have hz : (Measure.dirac (0 : E)).restrict ({0}ᶜ : Set E) = 0 := by
        rw [Measure.restrict_eq_zero]
        simp
      rw [hz]
      simp
  | succ k =>
      exact absolutelyContinuous_restrict_left
        ((convPow_succ_absolutelyContinuous μ ρ hρ k).smul_left _) _

/-- The atom at zero is exactly the zero-jump Poisson weight. All positive-jump terms vanish on
the Haar-null singleton. -/
theorem compoundPoisson_singleton_zero (μ : Measure E) [μ.IsAddHaarMeasure]
    (t : ℝ≥0) (ρ : Measure E) [IsFiniteMeasure ρ] (hρ : ρ ≪ μ) :
    compoundPoisson t ρ {0} =
      ENNReal.ofReal (Real.exp (-(t : ℝ) * ρ.real Set.univ)) := by
  rw [compoundPoisson, Measure.sum_apply _ (measurableSet_singleton 0), tsum_eq_single 0]
  · simp [convPow]
  · intro k hk
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    have hz : convPow ρ (k + 1) ({0} : Set E) = 0 :=
      convPow_succ_absolutelyContinuous μ ρ hρ k (measure_singleton 0)
    simp [Measure.smul_apply, hz]

/-- The restriction to the origin is exactly the zero-jump atom. -/
theorem compoundPoisson_restrict_zero (μ : Measure E) [μ.IsAddHaarMeasure]
    (t : ℝ≥0) (ρ : Measure E) [IsFiniteMeasure ρ] (hρ : ρ ≪ μ) :
    (compoundPoisson t ρ).restrict ({0} : Set E) =
      ENNReal.ofReal (Real.exp (-(t : ℝ) * ρ.real Set.univ)) • Measure.dirac 0 := by
  rw [Measure.restrict_singleton, compoundPoisson_singleton_zero μ t ρ hρ]

/-- Exact decomposition into the zero-jump atom and a part that is absolutely continuous with
respect to the ambient Haar measure. -/
theorem compoundPoisson_eq_zeroAtom_add_restrict_compl_zero
    (μ : Measure E) [μ.IsAddHaarMeasure] (t : ℝ≥0) (ρ : Measure E)
    [IsFiniteMeasure ρ] (hρ : ρ ≪ μ) :
    compoundPoisson t ρ =
      ENNReal.ofReal (Real.exp (-(t : ℝ) * ρ.real Set.univ)) • Measure.dirac 0 +
        (compoundPoisson t ρ).restrict ({0}ᶜ : Set E) := by
  rw [← compoundPoisson_restrict_zero μ t ρ hρ]
  exact (Measure.restrict_add_restrict_compl (measurableSet_singleton (0 : E))).symm

/-- In particular, no finite-activity compound-Poisson law with Haar-absolutely-continuous jumps
is itself absolutely continuous: its zero-jump weight is strictly positive. -/
theorem not_compoundPoisson_absolutelyContinuous (μ : Measure E) [μ.IsAddHaarMeasure]
    (t : ℝ≥0) (ρ : Measure E) [IsFiniteMeasure ρ] (hρ : ρ ≪ μ) :
    ¬ compoundPoisson t ρ ≪ μ := by
  intro h
  have hz := h (measure_singleton (0 : E))
  rw [compoundPoisson_singleton_zero μ t ρ hρ] at hz
  exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' hz

/-- Every small-jump restriction used in `exists_levyTransition` is a finite measure. -/
theorem isFiniteMeasure_restrict_trunc (Pi : Measure E)
    (hPi : ∫⁻ x, ENNReal.ofReal (min (‖x‖ ^ 2) 1) ∂Pi ≠ ⊤) (n : ℕ) :
    IsFiniteMeasure (Pi.restrict (truncSet n)) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  exact lt_top_iff_ne_top.mpr (truncSet_ne_top Pi hPi n)

/-- The actual finite `PiOne` truncations in the production construction have the off-zero
absolute-continuity property. -/
theorem piOne_trunc_compoundPoisson_restrict_compl_zero_absolutelyContinuous
    (μ : Measure E) [μ.IsAddHaarMeasure] {α : ℝ} (hα : 0 < α) (hα2 : α < 2)
    (t : ℝ≥0) (n : ℕ) :
    (compoundPoisson t ((PiOne α μ).restrict (truncSet n))).restrict
      ({0}ᶜ : Set E) ≪ μ := by
  let _ : IsFiniteMeasure ((PiOne α μ).restrict (truncSet n)) :=
    isFiniteMeasure_restrict_trunc _ (PiOne_levy_measure μ hα hα2) n
  exact compoundPoisson_restrict_compl_zero_absolutelyContinuous μ t _
    (absolutelyContinuous_restrict_left (PiOne_absolutelyContinuous μ α) _)

/-- The zero atom of each actual `PiOne` truncation is its exact finite-activity Poisson weight. -/
theorem piOne_trunc_compoundPoisson_singleton_zero
    (μ : Measure E) [μ.IsAddHaarMeasure] {α : ℝ} (hα : 0 < α) (hα2 : α < 2)
    (t : ℝ≥0) (n : ℕ) :
    compoundPoisson t ((PiOne α μ).restrict (truncSet n)) {0} =
      ENNReal.ofReal (Real.exp (-(t : ℝ) *
        ((PiOne α μ).restrict (truncSet n)).real Set.univ)) := by
  let _ : IsFiniteMeasure ((PiOne α μ).restrict (truncSet n)) :=
    isFiniteMeasure_restrict_trunc _ (PiOne_levy_measure μ hα hα2) n
  exact compoundPoisson_singleton_zero μ t _
    (absolutelyContinuous_restrict_left (PiOne_absolutelyContinuous μ α) _)

/-- The production unit-cutoff transition law at time zero is the Dirac law at zero. -/
theorem piOneTransition_zero (μ : Measure E) [μ.IsAddHaarMeasure] {α : ℝ}
    (hα : 0 < α) (hα2 : α < 2) :
    (piOneTransition μ hα hα2 0 : Measure E) = Measure.dirac 0 := by
  exact levyTransition_zero _ _ _

/-- Consequently the production `∀ t, piOneTransition ... t ≪ μ` premise is false at `t = 0`.
Positive-time absolute continuity is a separate question and is not decided here. -/
theorem not_forall_piOneTransition_absolutelyContinuous
    (μ : Measure E) [μ.IsAddHaarMeasure] {α : ℝ} (hα : 0 < α) (hα2 : α < 2) :
    ¬ (∀ t : ℝ≥0, (piOneTransition μ hα hα2 t : Measure E) ≪ μ) := by
  intro h
  have h0 := h 0 (measure_singleton (0 : E))
  rw [piOneTransition_zero μ hα hα2] at h0
  simp at h0

/-- Positive-time RN density identity. The all-times absolute-continuity premise
is impossible at zero, so the proof invokes it precisely at this positive
real time rather than smuggling the impossible t=0 case back in. -/
theorem withDensity_piOneDensity_of_pos (μ : Measure E) [μ.IsAddHaarMeasure]
    {α : ℝ} (hα : 0 < α) (hα2 : α < 2)
    (hAC : ∀ t : ℝ≥0, t ≠ 0 → (piOneTransition μ hα hα2 t : Measure E) ≪ μ)
    {t : ℝ} (ht : 0 < t) :
    μ.withDensity (fun x => ENNReal.ofReal (piOneDensity μ hα hα2 t x)) =
      (piOneTransition μ hα hα2 t.toNNReal : Measure E) := by
  rw [← Measure.withDensity_rnDeriv_eq _ _
    (hAC t.toNNReal (Real.toNNReal_pos.mpr ht).ne')]
  apply withDensity_congr_ae
  filter_upwards [Measure.rnDeriv_ne_top
    (piOneTransition μ hα hα2 t.toNNReal : Measure E) μ] with x hx
  rw [piOneDensity, ENNReal.ofReal_toReal hx]

/-- Positive-time form of the explicitly transported density identity. The
positive λ and t scalings produce a positive unit-cutoff time, so no absolute
continuity at zero is requested here either. -/
theorem withDensity_piLamDensity_of_pos (μ : Measure E) [μ.IsAddHaarMeasure]
    {α lam : ℝ} (hα : 0 < α) (hα2 : α < 2) (hlam : 0 < lam)
    (hAC : ∀ t : ℝ≥0, t ≠ 0 → (piOneTransition μ hα hα2 t : Measure E) ≪ μ)
    {t : ℝ} (ht : 0 < t) :
    μ.withDensity (fun x => ENNReal.ofReal (piLamDensity μ hα hα2 lam t x)) =
      (piLamTransition μ hα hα2 lam t.toNNReal : Measure E) := by
  have htime : levyRescaleTime α lam t = levyRescaleTime α lam (t.toNNReal : ℝ) := by
    unfold levyRescaleTime
    rw [Real.toNNReal_mul (Real.rpow_nonneg hlam.le _),
      Real.toNNReal_mul (Real.rpow_nonneg hlam.le _), Real.toNNReal_coe]
  rw [piLamTransition, ProbabilityMeasure.toMeasure_map, ← htime]
  have hpos : levyRescaleTime α lam t ≠ 0 := by
    unfold levyRescaleTime
    exact (Real.toNNReal_pos.mpr
      (mul_pos (Real.rpow_pos_of_pos hlam _) ht)).ne'
  have hbase := Measure.withDensity_rnDeriv_eq
    (piOneTransition μ hα hα2 (levyRescaleTime α lam t) : Measure E) μ
    (hAC _ hpos)
  rw [← hbase, map_const_smul_withDensity μ hlam (Measure.measurable_rnDeriv _ _)]
  apply withDensity_congr_ae
  have hfinite : ∀ᵐ x ∂μ,
      (piOneTransition μ hα hα2 (levyRescaleTime α lam t) : Measure E).rnDeriv μ
        (lam⁻¹ • x) ≠ ⊤ :=
    (μ.quasiMeasurePreserving_smul (inv_ne_zero hlam.ne')).tendsto_ae
      (Measure.rnDeriv_ne_top
        (piOneTransition μ hα hα2 (levyRescaleTime α lam t) : Measure E) μ)
  filter_upwards [hfinite] with x hx
  rw [piLamDensity, ENNReal.ofReal_mul (Real.rpow_nonneg hlam.le _),
    ENNReal.ofReal_toReal hx]

#print axioms withDensity_piOneDensity_of_pos
#print axioms withDensity_piLamDensity_of_pos

#print axioms absolutelyContinuous_restrict_left
#print axioms addConv_absolutelyContinuous_right
#print axioms convPow_succ_absolutelyContinuous
#print axioms compoundPoisson_restrict_compl_zero_absolutelyContinuous
#print axioms compoundPoisson_singleton_zero
#print axioms compoundPoisson_restrict_zero
#print axioms compoundPoisson_eq_zeroAtom_add_restrict_compl_zero
#print axioms not_compoundPoisson_absolutelyContinuous
#print axioms isFiniteMeasure_restrict_trunc
#print axioms piOne_trunc_compoundPoisson_restrict_compl_zero_absolutelyContinuous
#print axioms piOne_trunc_compoundPoisson_singleton_zero
#print axioms piOneTransition_zero
#print axioms not_forall_piOneTransition_absolutelyContinuous

end PercLib.CriticalLRP.LevyAnalysis
