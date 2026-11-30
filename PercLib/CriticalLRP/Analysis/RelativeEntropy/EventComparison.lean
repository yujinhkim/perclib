/-
# Event comparison from a Kullback–Leibler bound, with the source's `max` probability

This file assembles the *analytic* half of arXiv:2106.06400v3, Theorem 3.1:

  |P₁(A) - P₂(A)|²  ≤  2 · max{P₁(A), P₂(A)} · klDiv(P₁ ‖ P₂)

which, combined with the divergence bound `klDiv(P₁ ‖ P₂) ≤ |β₁-β₂|²/min{β₁,β₂} · ∑_e J_e Rev`,
reproduces the source's display exactly (the `2` here cancels the `1/2` in
`LRP.AdaptivePlan.klDiv_ans_le`).  The two ingredients are

* the **data processing inequality** `InformationTheory.klDiv_map_le`, applied to the
  two-point coding `evCode s : α → Fin 2` of the event, and
* the **two-point Pinsker inequality** `LRP.KLBern.klBern_ge_pinsker`.

Both are unconditional; the entire infinite-dimensional content of the source's argument is
concentrated in the single scalar hypothesis `klDiv P Q ≤ ofReal c`.  See the `Remaining gap`
section at the end of the file.

## Main results

* `LRP.KLBern.measurable_evCode`, `evCode_preimage_zero`, `evCode_preimage_one`
* `LRP.KLBern.map_evCode_zero`, `map_evCode_one` : the pushforward masses are `P s`, `P sᶜ`
* `LRP.KLBern.eq_diracSum_singletons` : a law on `Fin 2` is the `diracSum` of its atoms
* `LRP.KLBern.klDiv_map_evCode` : the divergence of the two pushforwards is the elementary
  two-point relative entropy of `(P s, P sᶜ)` against `(Q s, Q sᶜ)`
* `LRP.KLBern.toReal_compl`, `toReal_le_one`
* `LRP.KLBern.abs_sub_le_of_klDiv_le` : **the event-comparison bridge**
-/
module
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
public import PercLib.CriticalLRP.Analysis.RelativeEntropy.FiniteDirac
public import PercLib.CriticalLRP.Analysis.RelativeEntropy.EventComparison.Defs
public import PercLib.CriticalLRP.Analysis.RelativeEntropy.BernoulliPinsker

/-! # Generalized Pinsker and event coding -/

set_option autoImplicit false
set_option linter.hashCommand false

open MeasureTheory
open scoped ENNReal

@[expose] public section

namespace LRP
namespace KLBern

/-! ### The two-point coding of an event -/

theorem evCode_preimage_zero {α : Type*} (s : Set α) :
    evCode (α := α) s ⁻¹' {(0 : Fin 2)} = s := by
  classical
  ext x
  by_cases h : x ∈ s <;> simp [evCode, h]

theorem evCode_preimage_one {α : Type*} (s : Set α) :
    evCode (α := α) s ⁻¹' {(1 : Fin 2)} = sᶜ := by
  classical
  ext x
  by_cases h : x ∈ s <;> simp [evCode, h]

section Coding

variable {α : Type*} [MeasurableSpace α]

theorem measurable_evCode (s : Set α) (hs : MeasurableSet s) :
    Measurable (evCode (α := α) s) :=
  Measurable.ite hs measurable_const measurable_const

/-- The pushforward of a law along the two-point coding puts mass `P s` on `0`. -/
theorem map_evCode_zero (P : Measure α) (s : Set α) (hs : MeasurableSet s) :
    (P.map (evCode (α := α) s)) {(0 : Fin 2)} = P s := by
  rw [Measure.map_apply (measurable_evCode s hs) (measurableSet_singleton 0),
    evCode_preimage_zero]

/-- The pushforward of a law along the two-point coding puts mass `P sᶜ` on `1`. -/
theorem map_evCode_one (P : Measure α) (s : Set α) (hs : MeasurableSet s) :
    (P.map (evCode (α := α) s)) {(1 : Fin 2)} = P sᶜ := by
  rw [Measure.map_apply (measurable_evCode s hs) (measurableSet_singleton 1),
    evCode_preimage_one]

end Coding

section TwoPoint

variable {α : Type*} [MeasurableSpace α]

/-- A finite measure on `Fin 2` is the sum of the Dirac masses at its atoms.  This is the
`Measure.sum` API (`Measure.sum_smul_dirac`) rewritten in the repository's `KLFin.diracSum`
normal form, which is what `KLFin.klDiv_diracSum_of_sum_eq` consumes. -/
theorem eq_diracSum_singletons (μ : Measure (Fin 2)) [IsFiniteMeasure μ] :
    KLFin.diracSum (fun i : Fin 2 => (μ {i}).toNNReal) = μ := by
  rw [KLFin.diracSum]
  conv_rhs => rw [← Measure.sum_smul_dirac μ]
  congr 1 with i
  rw [ENNReal.coe_toNNReal (measure_ne_top μ {i})]

/-- Coercion bookkeeping: the `ℝ`-valued weight of an atom is its `toReal` value. -/
theorem coe_toNNReal_toReal {a : ℝ≥0∞} (h : a ≠ ⊤) : ((a.toNNReal) : ℝ) = a.toReal := by
  have h1 : (((a.toNNReal)) : ℝ≥0∞) = a := ENNReal.coe_toNNReal h
  have h2 := congrArg ENNReal.toReal h1
  rwa [ENNReal.coe_toReal] at h2

/-- **The two-point divergence of an event fibre.**  If the reference law gives the event and
its complement positive mass, then the divergence of the two pushforwards along `evCode s` is
the elementary relative entropy of the two-point laws `(P s, P sᶜ)` and `(Q s, Q sᶜ)`.

This is the only place where the event enters the `klDiv` bookkeeping; no infinite-answer-stream
object is used. -/
theorem klDiv_map_evCode (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (s : Set α) (hs : MeasurableSet s) (hQ0 : Q s ≠ 0) (hQ1 : Q sᶜ ≠ 0) :
    InformationTheory.klDiv (P.map (evCode (α := α) s)) (Q.map (evCode (α := α) s)) =
      ENNReal.ofReal ((P s).toReal * Real.log ((P s).toReal / (Q s).toReal) +
        (P sᶜ).toReal * Real.log ((P sᶜ).toReal / (Q sᶜ).toReal)) := by
  classical
  have hP : P.map (evCode (α := α) s) =
      KLFin.diracSum (fun i : Fin 2 => ((P.map (evCode (α := α) s)) {i}).toNNReal) :=
    (eq_diracSum_singletons _).symm
  have hQ : Q.map (evCode (α := α) s) =
      KLFin.diracSum (fun i : Fin 2 => ((Q.map (evCode (α := α) s)) {i}).toNNReal) :=
    (eq_diracSum_singletons _).symm
  have hcoeP : ∀ i : Fin 2,
      (((P.map (evCode (α := α) s)) {i}).toNNReal : ℝ) =
        ((P.map (evCode (α := α) s)) {i}).toReal :=
    fun i => coe_toNNReal_toReal (measure_ne_top _ _)
  have hcoeQ : ∀ i : Fin 2,
      (((Q.map (evCode (α := α) s)) {i}).toNNReal : ℝ) =
        ((Q.map (evCode (α := α) s)) {i}).toReal :=
    fun i => coe_toNNReal_toReal (measure_ne_top _ _)
  have hb : ∀ i : Fin 2, 0 < ((Q.map (evCode (α := α) s)) {i}).toNNReal := by
    intro i
    refine ENNReal.toNNReal_pos ?_ (measure_ne_top _ _)
    fin_cases i
    · change (Q.map (evCode (α := α) s)) {(0 : Fin 2)} ≠ 0
      rw [map_evCode_zero Q s hs]; exact hQ0
    · change (Q.map (evCode (α := α) s)) {(1 : Fin 2)} ≠ 0
      rw [map_evCode_one Q s hs]; exact hQ1
  have hsum : ∀ (R : Measure α) [IsProbabilityMeasure R],
      ∑ i : Fin 2, ((R.map (evCode (α := α) s)) {i}).toNNReal = 1 := by
    intro R _
    rw [← ENNReal.toNNReal_sum (s := Finset.univ)
      (f := fun i : Fin 2 => (R.map (evCode (α := α) s)) {i})
      (fun i _ => measure_ne_top _ _), Fin.sum_univ_two]
    rw [map_evCode_zero R s hs, map_evCode_one R s hs,
      measure_add_measure_compl hs, measure_univ]
    simp
  rw [hP, hQ,
    KLFin.klDiv_diracSum_of_sum_eq
      (a := fun i : Fin 2 => ((P.map (evCode (α := α) s)) {i}).toNNReal)
      (b := fun i : Fin 2 => ((Q.map (evCode (α := α) s)) {i}).toNNReal) hb (hsum P) (hsum Q)]
  congr 1
  rw [Fin.sum_univ_two, hcoeP, hcoeQ, hcoeP, hcoeQ]
  rw [map_evCode_zero P s hs, map_evCode_one P s hs,
    map_evCode_zero Q s hs, map_evCode_one Q s hs]

end TwoPoint

/-! ### Complement bookkeeping -/

section Complement

variable {α : Type*} [MeasurableSpace α]

/-- For a probability measure, the real mass of the complement is `1 - ` the real mass. -/
theorem toReal_compl {R : Measure α} [IsProbabilityMeasure R] {s : Set α}
    (hs : MeasurableSet s) : (R sᶜ).toReal = 1 - (R s).toReal := by
  have h1 : R s + R sᶜ = 1 := by rw [measure_add_measure_compl hs, measure_univ]
  have h2 : (R s).toReal + (R sᶜ).toReal = 1 := by
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), h1, ENNReal.toReal_one]
  linarith

/-- The real mass of any set is at most `1` under a probability measure. -/
theorem toReal_le_one {R : Measure α} [IsProbabilityMeasure R] (s : Set α) :
    (R s).toReal ≤ 1 := by
  have h : R s ≤ 1 := by
    rw [← measure_univ (μ := R)]
    exact measure_mono (Set.subset_univ s)
  simpa using ENNReal.toReal_mono (by simp) h

end Complement

/-! ### The event-comparison bridge -/

section Bridge

variable {α : Type*} [MeasurableSpace α]

/-- **Generalised Pinsker with the `max` event probability.**

For probability laws `P`, `Q` and a measurable event `s`, a finite divergence bound
`klDiv P Q ≤ c` forces

  |P(s) - Q(s)|²  ≤  2 · max{P(s), Q(s)} · c.

This is the inequality used in the proof of arXiv:2106.06400v3, Theorem 3.1; the `max` (rather
than a constant `1/4` or `2`) keeps the comparison valid when the event has small probability
under both laws, and it is exactly what cancels the `1/2` in `LRP.AdaptivePlan.klDiv_ans_le`.

The degenerate cases `Q(s) = 0` and `Q(sᶜ) = 0` are handled by absolute continuity: a finite
divergence forces `P ≪ Q`, so the two probabilities agree and the claim is `0 ≤ _`. -/
theorem abs_sub_le_of_klDiv_le (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {s : Set α} (hs : MeasurableSet s) {c : ℝ} (hc : 0 ≤ c)
    (hkl : InformationTheory.klDiv P Q ≤ ENNReal.ofReal c) :
    ((P s).toReal - (Q s).toReal) ^ 2 ≤
      2 * max (P s).toReal (Q s).toReal * c := by
  classical
  have hne : InformationTheory.klDiv P Q ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hkl
  have hac : P ≪ Q := (InformationTheory.klDiv_ne_top_iff.1 hne).1
  have hP1 : (P s).toReal ≤ 1 := toReal_le_one s
  have hQ1 : (Q s).toReal ≤ 1 := toReal_le_one s
  have hPnn : (0 : ℝ) ≤ (P s).toReal := ENNReal.toReal_nonneg
  have hQnn : (0 : ℝ) ≤ (Q s).toReal := ENNReal.toReal_nonneg
  rcases eq_or_lt_of_le hQnn with hq0 | hq0
  · -- `Q s = 0`, hence `P s = 0`.
    have hQs : Q s = 0 := by
      by_contra h
      exact (ENNReal.toReal_pos h (measure_ne_top _ _)).ne' hq0.symm
    have hPs : P s = 0 := hac hQs
    rw [hPs, hQs]
    simp
  rcases lt_or_eq_of_le hQ1 with hq1 | hq1
  · -- main case: `0 < Q s < 1`
    have hQ0' : Q s ≠ 0 := by
      rintro h
      rw [h] at hq0
      simp at hq0
    have hQ1' : Q sᶜ ≠ 0 := by
      intro h
      have hz : (Q sᶜ).toReal = 0 := by rw [h]; simp
      rw [toReal_compl hs] at hz
      linarith
    have hps : (P sᶜ).toReal = 1 - (P s).toReal := toReal_compl hs
    have hqs : (Q sᶜ).toReal = 1 - (Q s).toReal := toReal_compl hs
    have hmap := klDiv_map_evCode P Q s hs hQ0' hQ1'
    rw [hps, hqs] at hmap
    have hle := InformationTheory.klDiv_map_le P Q (measurable_evCode s hs)
    have hpins := klBern_ge_pinsker hPnn hP1 hq0 hq1
    have hfin : ENNReal.ofReal (((P s).toReal - (Q s).toReal) ^ 2 /
        (2 * max (P s).toReal (Q s).toReal)) ≤ ENNReal.ofReal c := by
      refine le_trans (ENNReal.ofReal_le_ofReal hpins) ?_
      rw [← hmap]
      exact le_trans hle hkl
    have hA0 : (0 : ℝ) ≤ ((P s).toReal - (Q s).toReal) ^ 2 /
        (2 * max (P s).toReal (Q s).toReal) := by
      refine div_nonneg (sq_nonneg _) ?_
      have h2 : (0 : ℝ) < max (P s).toReal (Q s).toReal := lt_of_lt_of_le hq0 (le_max_right _ _)
      linarith
    have hreal : ((P s).toReal - (Q s).toReal) ^ 2 /
        (2 * max (P s).toReal (Q s).toReal) ≤ c := by
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hfin
      rwa [ENNReal.toReal_ofReal hA0, ENNReal.toReal_ofReal hc] at h1
    have hpos : (0 : ℝ) < 2 * max (P s).toReal (Q s).toReal := by
      have h2 : (0 : ℝ) < max (P s).toReal (Q s).toReal := lt_of_lt_of_le hq0 (le_max_right _ _)
      linarith
    rw [div_le_iff₀ hpos] at hreal
    linarith
  · -- `Q s = 1`, hence `P s = 1`.
    have hQs : Q sᶜ = 0 := by
      have hz : (Q sᶜ).toReal = 0 := by
        rw [toReal_compl hs, hq1]
        ring
      by_contra h
      exact (ENNReal.toReal_pos h (measure_ne_top _ _)).ne' hz
    have hPs : P sᶜ = 0 := hac hQs
    have hpv : (P s).toReal = 1 := by
      have h := toReal_compl (R := P) hs
      rw [hPs] at h
      simp at h
      linarith
    rw [hpv, hq1]
    have hmax : max (1 : ℝ) 1 = 1 := max_self 1
    rw [hmax]
    nlinarith [hc]

end Bridge

/-! ### Remaining gap

The bridge above is unconditional.  It does **not** supply its hypothesis
`klDiv P₁ P₂ ≤ ofReal c` for the two intensity laws of the long-range model at infinite
exploration depth:

* `LRP.AdaptivePlan.klDiv_ans_le` bounds only the *depth-`n`* answer law, i.e.
  `klDiv (P₁.map (ans T e₀ · n)) (P₂.map (ans T e₀ · n)) ≤ ofReal ((β₂-β₁)²/(2β₁) · ∑_e J_e Rev)`.
* Passing from depth `n` to an event of the *whole* infinite answer stream requires either
  (i) the identification `klDiv P₁^∞ P₂^∞ = ⨆ n, klDiv P₁^n P₂^n`, i.e. lower semicontinuity of
  `klDiv` in the product topology on `Option Bool ^ ℕ`, or (ii) a martingale / chain-rule
  argument along the answer filtration.  Neither is established here, and copying the finite
  `tsum` into an infinite object would not establish it.
-/

set_option linter.hashCommand false in
#print axioms LRP.KLBern.klDiv_map_evCode

set_option linter.hashCommand false in
#print axioms LRP.KLBern.abs_sub_le_of_klDiv_le

end KLBern
end LRP
