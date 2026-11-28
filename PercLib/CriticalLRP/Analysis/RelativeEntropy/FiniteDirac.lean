/-
Copyright (c) 2026 PercLib contributors. Released under Apache 2.0.

Integrated from the accepted Ultramath candidate `smx0piwjd/m2`, based on production revision
`a7c0592cd8cdeebd55b718d72dde18afaa43fd48`; all candidate proofs are preserved unchanged.

# Kullback–Leibler divergence of a finitely supported law

The source's transcript comparison (Hutchcroft, arXiv:2106.06400, Section 3, (3.5)–(3.7)) is a
statement about the relative entropy `D(P_{β₁}‖P_{β₂})` of *stopped transcripts*.  On a finite
graph the stopped transcript is a finite atom, so its divergence is the elementary sum
`∑ p, mass₁ p · log (mass₁ p / mass₂ p)` (`LRP.Reveal.klHalt`, `klHalt_eq_haltMass`).

This file supplies the missing bridge from that elementary finite sum to the measure-theoretic
`InformationTheory.klDiv`: for a finite index type `ι` and weights `a b : ι → ℝ≥0` with `b > 0`,

`klDiv (∑ i, a i • δ i) (∑ i, b i • δ i) = ofReal (∑ i, b i · klFun (a i / b i))`,

and, when the two families are probability masses, the identified value
`ofReal (∑ i, a i · log (a i / b i))` used by `klHalt_eq_haltMass`.

The proof uses the explicit density `i ↦ a i / b i` of the first law with respect to the second
(`rnDeriv_withDensity`), and evaluates the resulting `lintegral` against the sum of Dirac masses.
No infinite-dimensional or limiting object is involved.
-/
module

public import Mathlib.MeasureTheory.Measure.Sum
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.InformationTheory.KullbackLeibler.KLFun
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Basic.ENNReal.BigOperators

/-!
# Finite Kullback–Leibler divergence
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace LRP
namespace KLFin

section General

variable {ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- The finitely supported law `∑ i, c i • δ i`, written as a `Measure.sum` so that the
`Measure.sum` API (`sum_apply`, `lintegral_sum_measure`) applies directly. -/
noncomputable def diracSum (c : ι → NNReal) : Measure ι :=
  Measure.sum fun i => (c i : ℝ≥0∞) • Measure.dirac i

open Classical in
/-- Mass of a measurable set under `diracSum`. -/
theorem diracSum_apply (c : ι → NNReal) {s : Set ι} (hs : MeasurableSet s) :
    diracSum c s = ∑' i, (c i : ℝ≥0∞) * (if i ∈ s then 1 else 0) := by
  rw [diracSum, Measure.sum_apply _ hs]
  refine tsum_congr fun i => ?_
  rw [Measure.smul_apply, Measure.dirac_apply, smul_eq_mul, Set.indicator_apply]
  rfl

open Classical in
/-- Mass of a singleton under `diracSum`. -/
theorem diracSum_singleton (c : ι → NNReal) (x : ι) : diracSum c {x} = c x := by
  rw [diracSum_apply c (measurableSet_singleton x), tsum_eq_sum (s := {x})]
  · simp
  · intro i hi
    rw [ite_eq_right (by simpa using hi), mul_zero]

open Classical in
/-- Total mass of `diracSum`. -/
theorem diracSum_univ (c : ι → NNReal) : diracSum c Set.univ = ∑' i, (c i : ℝ≥0∞) := by
  rw [diracSum_apply c MeasurableSet.univ]
  exact tsum_congr fun i => by simp

/-- Integration against `diracSum` is the weighted sum over the index type.  Only
`MeasurableSingletonClass` is needed, not measurability of the integrand. -/
theorem lintegral_diracSum (f : ι → ℝ≥0∞) (c : ι → NNReal) :
    ∫⁻ x, f x ∂(diracSum c) = ∑' i, (c i : ℝ≥0∞) * f i := by
  rw [diracSum, lintegral_sum_measure]
  exact tsum_congr fun i => by
    rw [lintegral_smul_measure, smul_eq_mul, lintegral_dirac]

/-- The density `i ↦ a i / b i` of `diracSum a` with respect to `diracSum b`. -/
noncomputable def ratioDens (a b : ι → NNReal) : ι → ℝ≥0∞ :=
  fun i => (a i / b i : NNReal)

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
theorem ratioDens_apply (a b : ι → NNReal) (i : ι) :
    ratioDens a b i = (a i / b i : NNReal) := rfl

/-- `diracSum a` is `diracSum b` with the explicit density `i ↦ a i / b i`. -/
theorem diracSum_withDensity (a b : ι → NNReal) (hb : ∀ i, 0 < b i) :
    (diracSum b).withDensity (ratioDens a b) = diracSum a := by
  classical
  refine Measure.ext fun s hs => ?_
  rw [withDensity_apply _ hs, ← MeasureTheory.lintegral_indicator hs, lintegral_diracSum,
    diracSum_apply a hs]
  refine tsum_congr fun i => ?_
  by_cases his : i ∈ s
  · rw [Set.indicator_of_mem his, ratioDens_apply, ite_eq_left his, mul_one,
      ← ENNReal.coe_mul, mul_div_cancel₀ _ (hb i).ne']
  · rw [Set.indicator_of_notMem his, ite_eq_right his]
    simp

/-- The first law is absolutely continuous with respect to the second one. -/
theorem diracSum_absolutelyContinuous (a b : ι → NNReal) (hb : ∀ i, 0 < b i) :
    diracSum a ≪ diracSum b := by
  rw [← diracSum_withDensity a b hb]
  exact withDensity_absolutelyContinuous _ _

/-- The Radon–Nikodym derivative of `diracSum a` with respect to `diracSum b` is the explicit
ratio density, provided that density is measurable (automatic on a finite index type). -/
theorem rnDeriv_diracSum (a b : ι → NNReal) (hb : ∀ i, 0 < b i)
    (hmeas : Measurable (ratioDens a b)) (hfin : diracSum b Set.univ < ⊤) :
    (diracSum a).rnDeriv (diracSum b) =ᵐ[diracSum b] ratioDens a b := by
  have : IsFiniteMeasure (diracSum b) := ⟨hfin⟩
  have h : (diracSum b).withDensity (ratioDens a b) = diracSum a := diracSum_withDensity a b hb
  rw [← h]
  exact Measure.rnDeriv_withDensity _ hmeas

end General

/-- The pointwise identity `b · klFun (a/b) = a · log (a/b) + b - a` for `b > 0`. -/
theorem mul_klFun_eq (a b : ℝ) (hb : 0 < b) :
    b * InformationTheory.klFun (a / b) = a * Real.log (a / b) + b - a := by
  have hb' : b ≠ 0 := hb.ne'
  rw [InformationTheory.klFun_apply]
  field_simp

section Finite

variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- On a finite index type the total mass of `diracSum c` is the finite sum of its weights. -/
theorem diracSum_univ_eq_sum (c : ι → NNReal) :
    diracSum c Set.univ = ∑ i, (c i : ℝ≥0∞) := by
  rw [diracSum_univ, tsum_fintype]

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
/-- A finite sum of finite weights is finite. -/
theorem sum_coe_lt_top (c : ι → NNReal) : ∑ i, (c i : ℝ≥0∞) < ⊤ :=
  lt_top_iff_ne_top.mpr
    (ENNReal.sum_ne_top.mpr fun i (_ : i ∈ Finset.univ) => ENNReal.coe_ne_top)

/-- **The Kullback–Leibler divergence of two finitely supported laws.**  For weights `a`, `b`
with `b` strictly positive,
`D(∑ a i • δ i ‖ ∑ b i • δ i) = ∑ i, b i · klFun (a i / b i)`. -/
theorem klDiv_diracSum (a b : ι → NNReal) (hb : ∀ i, 0 < b i) :
    InformationTheory.klDiv (diracSum a) (diracSum b)
      = ENNReal.ofReal
          (∑ i, (b i : ℝ) * InformationTheory.klFun ((a i : ℝ) / (b i : ℝ))) := by
  have hlt : ∀ c : ι → NNReal, diracSum c Set.univ < ⊤ := fun c => by
    rw [diracSum_univ_eq_sum]; exact sum_coe_lt_top c
  have hfin : IsFiniteMeasure (diracSum a) := ⟨hlt a⟩
  have hfin' : IsFiniteMeasure (diracSum b) := ⟨hlt b⟩
  have hac := diracSum_absolutelyContinuous a b hb
  have hmeas : Measurable (ratioDens a b) := measurable_of_countable _
  have hae := rnDeriv_diracSum a b hb hmeas (hlt b)
  have hstep : InformationTheory.klDiv (diracSum a) (diracSum b)
      = ∫⁻ x, ENNReal.ofReal (InformationTheory.klFun ((ratioDens a b x).toReal))
          ∂(diracSum b) := by
    rw [InformationTheory.klDiv_eq_lintegral_klFun_of_ac hac]
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with x hx
    rw [hx]
  rw [hstep, lintegral_diracSum, tsum_fintype]
  have hterm : ∀ i, (b i : ℝ≥0∞) *
      ENNReal.ofReal (InformationTheory.klFun ((ratioDens a b i).toReal))
      = ENNReal.ofReal ((b i : ℝ) *
          InformationTheory.klFun ((a i : ℝ) / (b i : ℝ))) := by
    intro i
    rw [ratioDens_apply, ENNReal.coe_toReal, NNReal.coe_div,
      ENNReal.ofReal_mul (by positivity)]
    simp
  rw [Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => hterm i]
  rw [← ENNReal.ofReal_sum_of_nonneg (s := Finset.univ) (f := fun i =>
    (b i : ℝ) * InformationTheory.klFun ((a i : ℝ) / (b i : ℝ))) (fun i _ => ?_)]
  · have h1 : (0 : ℝ) ≤ (a i : ℝ) / (b i : ℝ) := by positivity
    exact mul_nonneg (by positivity) (InformationTheory.klFun_nonneg h1)

/-- **The finite divergence of two probability masses in the source's form.**  When both families
are probability masses, the divergence of `diracSum a` from `diracSum b` is the elementary
relative entropy `∑ i, a i · log (a i / b i)` appearing in (3.5)–(3.7). -/
theorem klDiv_diracSum_of_sum_eq (a b : ι → NNReal) (hb : ∀ i, 0 < b i)
    (ha1 : ∑ i, a i = 1) (hb1 : ∑ i, b i = 1) :
    InformationTheory.klDiv (diracSum a) (diracSum b)
      = ENNReal.ofReal (∑ i, (a i : ℝ) * Real.log ((a i : ℝ) / (b i : ℝ))) := by
  rw [klDiv_diracSum a b hb]
  have hsum : ∑ i, (b i : ℝ) * InformationTheory.klFun ((a i : ℝ) / (b i : ℝ))
      = ∑ i, ((a i : ℝ) * Real.log ((a i : ℝ) / (b i : ℝ)) + (b i : ℝ) - (a i : ℝ)) :=
    Finset.sum_congr rfl fun i _ => mul_klFun_eq _ _ (by exact_mod_cast hb i)
  rw [hsum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hbR : ∑ i, (b i : ℝ) = 1 := by
    rw [← NNReal.coe_sum, hb1]; simp
  have haR : ∑ i, (a i : ℝ) = 1 := by
    rw [← NNReal.coe_sum, ha1]; simp
  rw [hbR, haR]
  ring_nf

end Finite

end KLFin
end LRP

namespace LRP
namespace KLFin

section General

variable {ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- **Pushforwards of finitely supported laws remain absolutely continuous.**  If the reference
weights `b` are strictly positive, then no set that is null for the pushforward of `diracSum b`
can carry mass under the pushforward of `diracSum a`: the two laws have the same finite support. -/
theorem diracSum_map_absolutelyContinuous {κ : Type*} [MeasurableSpace κ]
    {a b : ι → NNReal} (hb : ∀ i, 0 < b i) {π : ι → κ} (hπ : Measurable π) :
    (diracSum a).map π ≪ (diracSum b).map π :=
  (diracSum_absolutelyContinuous a b hb).map hπ

end General

end KLFin
end LRP
