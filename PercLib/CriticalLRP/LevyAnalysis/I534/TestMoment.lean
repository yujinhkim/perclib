/-
# Lemma I.5.34, step 1 of the source proof: reduction to compact-set moments

Hutchcroft, *Critical long-range percolation I* (arXiv:2508.18807v1), proof of Lemma I.5.34,
p. 95:

  "It suffices to prove that for each compact set `Λ ⊆ ℝ^d` there exists a finite constant `C(Λ)`
   such that `N[μ(Λ)^p] ≤ C(Λ)^p p!` for every integer `p ≥ 1`."

The passage from the compact-set statement to the stated compactly-supported continuous `φ`
uses only:

* `|μ[φ]| ≤ ‖φ‖_∞ μ(Λ)` when `φ` vanishes off `Λ`;
* monotonicity and `ℝ≥0∞`-homogeneity of the moment functional `N` (it is a measure in the
  measure-valued variable).



`lintegral_abs_test_pow_le` below proves exactly that reduction, with `C(φ) = ‖φ‖ C(Λ)`.
No property of the particular canonical excursion measure is used, and no target-shaped premise
is introduced: the single hypothesis `hmass` is the compact-set statement itself.
-/
module
public import Mathlib

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory Filter Real
open scoped ENNReal NNReal Topology

namespace TestMoment

/-- **Source step 1 of Lemma I.5.34.**  Let `ν` be a `σ`-finite positive measure on a family of
measures `μ i` on `E`, `Λ` a measurable set of finite `μ i`-mass, and `p ≥ 1`.  If the `p`-th
moment of `μ i (Λ)` under `ν` is at most `C(Λ)^p p!`, then for every real `φ` vanishing off `Λ`
with `|φ| ≤ B` the `p`-th moment of `μ i[φ]` under `ν` is at most `(B C(Λ))^p p!`.

The constant `B * C(Λ)` is exactly the source's `C(φ)`. -/
theorem lintegral_abs_test_pow_le
    {ι E : Type*} [MeasurableSpace ι] [MeasurableSpace E]
    (ν : Measure ι) (μ : ι → Measure E) {Λ : Set E} (hΛ : MeasurableSet Λ)
    (hfin : ∀ i, μ i Λ < ∞)
    {CΛ : ℝ} (hCΛ : 0 ≤ CΛ) {p : ℕ} (hp : 1 ≤ p)
    (hmass : ∫⁻ i, ENNReal.ofReal (((μ i Λ).toReal) ^ p) ∂ν
      ≤ ENNReal.ofReal (CΛ ^ p * (p.factorial : ℝ)))
    {φ : E → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hφ : ∀ x, x ∉ Λ → φ x = 0) (hφB : ∀ x, |φ x| ≤ B) :
    ∫⁻ i, ENNReal.ofReal (|∫ x, φ x ∂(μ i)| ^ p) ∂ν
      ≤ ENNReal.ofReal ((B * CΛ) ^ p * (p.factorial : ℝ)) := by
  -- pointwise bound `|μ i[φ]| ≤ B * μ i(Λ)`
  have key : ∀ i, |∫ x, φ x ∂(μ i)| ≤ B * (μ i Λ).toReal := by
    intro i
    have h1 : ‖∫ x, φ x ∂(μ i)‖
        ≤ ENNReal.toReal (∫⁻ x, ENNReal.ofReal ‖φ x‖ ∂(μ i)) :=
      norm_integral_le_lintegral_norm φ
    have hfin' : ENNReal.ofReal B * μ i Λ < ∞ :=
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hfin i)
    have h2 : ∫⁻ x, ENNReal.ofReal ‖φ x‖ ∂(μ i)
        ≤ ENNReal.ofReal B * μ i Λ := by
      have hpt : ∀ x, ENNReal.ofReal ‖φ x‖
          ≤ Λ.indicator (fun _ => ENNReal.ofReal B) x := by
        intro x
        by_cases hx : x ∈ Λ
        · rw [Set.indicator_of_mem hx]
          exact ENNReal.ofReal_le_ofReal (by simpa [Real.norm_eq_abs] using hφB x)
        · rw [Set.indicator_of_notMem hx, hφ x hx]
          simp
      calc ∫⁻ x, ENNReal.ofReal ‖φ x‖ ∂(μ i)
          ≤ ∫⁻ x, Λ.indicator (fun _ => ENNReal.ofReal B) x ∂(μ i) := lintegral_mono hpt
        _ = ENNReal.ofReal B * μ i Λ := lintegral_indicator_const hΛ _
    have h3 : ENNReal.toReal (∫⁻ x, ENNReal.ofReal ‖φ x‖ ∂(μ i))
        ≤ B * (μ i Λ).toReal := by
      have := ENNReal.toReal_mono hfin'.ne h2
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB] at this
    have h4 : |∫ x, φ x ∂(μ i)| ≤ ENNReal.toReal (∫⁻ x, ENNReal.ofReal ‖φ x‖ ∂(μ i)) := by
      simpa [Real.norm_eq_abs] using h1
    linarith
  -- raise to the `p`-th power and compare `∫⁻`
  have hstep : ∀ i, ENNReal.ofReal (|∫ x, φ x ∂(μ i)| ^ p)
      ≤ ENNReal.ofReal (B ^ p) * ENNReal.ofReal (((μ i Λ).toReal) ^ p) := by
    intro i
    have h0 : (0 : ℝ) ≤ |∫ x, φ x ∂(μ i)| := abs_nonneg _
    have hBm : (0 : ℝ) ≤ B * (μ i Λ).toReal := by
      have : (0 : ℝ) ≤ (μ i Λ).toReal := ENNReal.toReal_nonneg
      positivity
    calc ENNReal.ofReal (|∫ x, φ x ∂(μ i)| ^ p)
        ≤ ENNReal.ofReal ((B * (μ i Λ).toReal) ^ p) :=
          ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ h0 (key i) p)
      _ = ENNReal.ofReal (B ^ p) * ENNReal.ofReal (((μ i Λ).toReal) ^ p) := by
          rw [mul_pow, ENNReal.ofReal_mul (by positivity)]
  calc ∫⁻ i, ENNReal.ofReal (|∫ x, φ x ∂(μ i)| ^ p) ∂ν
      ≤ ∫⁻ i, ENNReal.ofReal (B ^ p) * ENNReal.ofReal (((μ i Λ).toReal) ^ p) ∂ν :=
        lintegral_mono hstep
    _ = ENNReal.ofReal (B ^ p) * ∫⁻ i, ENNReal.ofReal (((μ i Λ).toReal) ^ p) ∂ν :=
        lintegral_const_mul' _ _ (by simp)
    _ ≤ ENNReal.ofReal (B ^ p) * ENNReal.ofReal (CΛ ^ p * (p.factorial : ℝ)) := by
        gcongr
    _ = ENNReal.ofReal ((B * CΛ) ^ p * (p.factorial : ℝ)) := by
        rw [← ENNReal.ofReal_mul (by positivity), mul_pow, mul_assoc]

/-- **Lemma I.5.34 from its compact-set form, in the source's own quantifiers.**

For a `σ`-finite moment functional given by a measure `ν` on a family of measures `μ i`, if for
every compact set `Λ` there is a finite `C(Λ)` with `∫⁻ (μ i (Λ))^p ∂ν ≤ C(Λ)^p p!` for all
`p ≥ 1`, then for every compactly supported continuous `φ : E → ℝ` there is a finite `C(φ)` with
`∫⁻ |μ i[φ]|^p ∂ν ≤ C(φ)^p p!`; explicitly `C(φ) = ‖φ‖_∞ C(tsupport φ)`.

The only hypotheses beyond the compact-set estimate are `μ i (Λ) < ∞` for compact `Λ` (the
standard finiteness of excursion masses of compact sets under the canonical measure `N`) and the
Borel structure on `E`. -/
theorem lemma_I_5_34_of_compact_moment_bound
    {ι E : Type*} [MeasurableSpace ι] [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    (ν : Measure ι) (μ : ι → Measure E)
    (hfin : ∀ (i : ι) (Λ : Set E), IsCompact Λ → μ i Λ < ∞)
    (hcomp : ∀ (Λ : Set E), IsCompact Λ → ∃ CΛ : ℝ, 0 ≤ CΛ ∧ ∀ p : ℕ, 1 ≤ p →
      ∫⁻ i, ENNReal.ofReal (((μ i Λ).toReal) ^ p) ∂ν
        ≤ ENNReal.ofReal (CΛ ^ p * (p.factorial : ℝ)))
    {φ : E → ℝ} (hφc : Continuous φ) (hφs : HasCompactSupport φ) :
    ∃ Cφ : ℝ, 0 ≤ Cφ ∧ ∀ p : ℕ, 1 ≤ p →
      ∫⁻ i, ENNReal.ofReal (|∫ x, φ x ∂(μ i)| ^ p) ∂ν
        ≤ ENNReal.ofReal (Cφ ^ p * (p.factorial : ℝ)) := by
  obtain ⟨CΛ, hCΛ0, hΛ⟩ := hcomp (tsupport φ) hφs
  obtain ⟨B₀, hB₀⟩ := hφs.exists_bound_of_continuousOn hφc.continuousOn
  have hB : ∀ x : E, |φ x| ≤ max B₀ 0 := by
    intro x
    by_cases hx : x ∈ tsupport φ
    · have h1 : ‖φ x‖ ≤ B₀ := hB₀ x hx
      rw [Real.norm_eq_abs] at h1
      exact h1.trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]
      exact le_max_right _ _
  exact ⟨max B₀ 0 * CΛ, by positivity, fun p hp =>
    lintegral_abs_test_pow_le ν μ (isClosed_tsupport φ).measurableSet
      (fun i => hfin i _ hφs) hCΛ0 hp (hΛ p hp) (le_max_right B₀ (0:ℝ))
      (fun x hx => image_eq_zero_of_notMem_tsupport hx) hB⟩

end TestMoment

#print axioms TestMoment.lemma_I_5_34_of_compact_moment_bound

