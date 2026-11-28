/-
Copyright (c) 2026 PercLib contributors. Released under Apache 2.0.

Integrated from the accepted Ultramath candidate `smx0lefju/m1`, direction D.

# The two-intensity comparison at the canonical model, in the source orientation

Source: T. Hutchcroft, *On the derivation of mean-field percolation critical exponents from the
triangle condition* (arXiv:2106.06400), proof of Theorem 1.3, and T. Hutchcroft, *Critical
long-range percolation I* (arXiv:2508.18807v1), Proposition I.4.15, Case 3, which cites the
result as the volume-tail upper bound `P_{β_c}(|K| ≥ n) ⪯ n^{-1/2}`.

The two probabilistic inputs of the source's proof are isolated here as explicit hypotheses,
never assumed through their consequence:

* `hEv`: the *event-mass identification*.  The model's tail `M.lawTail β k` is the mass, under
  the transcript law `fl β` of the depth-`K` padded decision-tree transcript, of the set of
  transcripts whose computed volume is at least `k`.  In the source this is the statement that
  the exploration tree `T` Borel-computes the event `{|K| ≥ n}`; it is *not* proved here, since it
  needs the cluster exploration and the graph structure.
* `hKL`: the *relative entropy budget* (3.7),
  `D(fl β₁‖fl β₂) ≤ ((β₂-β₁)²/(2β₁)) R β₁`, where `R β₁ = ∑_e J_e Rev_{β₁}(T,e)` is the
  revealment budget at `β₁`.  The orientation is the source's: numerator `β₁`, reference `β₂`.
* `hRev`: the *revealment estimate* `R β₁ ≤ A ∑_{k ≤ n} P_{β₁}(|K| ≥ k)`.

Granted these, the conclusions below are unconditional theorems: the finite-layer two-intensity
display (3.8) at the canonical law, and its susceptibility form
`P_{β₂}(|K| ≥ n) ≤ (2/n + (4A/β₁)|β₂-β₁|²) χ_{β₁}` at finite `χ_{β₁}`.  The last step uses the
accepted layer cake `CriticalVolumeTail/CanonicalTail.lean`, which supplies
`∑_{k≤n} P_{β₁}(|K| ≥ k) ≤ χ_{β₁}` and `n P_{β₁}(|K| ≥ n) ≤ χ_{β₁}` without a finite-mean
assumption.
-/
module

public import PercLib.CriticalLRP.Analysis.SecondMomentCase3.CriticalVolumeTail.TailSource
public import PercLib.CriticalLRP.Analysis.SecondMomentCase3.CriticalVolumeTail.CanonicalTail

/-!
# The canonical two-intensity comparison from transcript data
-/

set_option autoImplicit false

@[expose] public section

open Finset
open scoped ENNReal NNReal

namespace PercLib.CriticalLRP.Orchestration.SourceModelData

variable (M : SourceModelData)

/-- **The source's (3.8) at the canonical model law.**  Let `fl β` be the padded transcript law at
intensity `β` on a countable transcript space `T`, with volume function `vol`, and suppose that the
model tail at each intensity is the transcript mass of `{vol ≥ k}` (`hEv`).  If the relative
entropy from the `β₁` transcript law to the `β₂` transcript law is at most
`((β₂-β₁)²/(2β₁)) R` (`hKL`) and the revealment budget `R` is at most
`A ∑_{k≤n} P_{β₁}(|K| ≥ k)` (`hRev`), then
`P_{β₂}(|K| ≥ n) ≤ 2 P_{β₁}(|K| ≥ n) + (4A/β₁)(β₂-β₁)² ∑_{k≤n} P_{β₁}(|K| ≥ k)`.

This is the source's displayed inequality (3.8) with the factor `4` multiplied by `A`, as in the
unnormalised model.  No hypothesis on the conclusion is used. -/
theorem lawTail_twoIntensity_le_sum {T : Type*} [Countable T] (vol : T → ℕ)
    (f₁ f₂ : T → ℝ)
    (hf₁ : ∀ x, 0 ≤ f₁ x) (hf₂ : ∀ x, 0 < f₂ x)
    (hs₁ : Summable f₁) (hs₂ : Summable f₂)
    (h₁ : ∑' x, f₁ x = 1) (h₂ : ∑' x, f₂ x = 1)
    (hkl : Summable fun x => f₁ x * Real.log (f₁ x / f₂ x))
    {β₁ β₂ : ℝ≥0} {A R : ℝ} (hβ₁ : 0 < β₁) (hβ : β₁ ≤ β₂)
    (hA : 0 ≤ A) {n : ℕ}
    (hKL : (∑' x, f₁ x * Real.log (f₁ x / f₂ x))
      ≤ ((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 / (2 * (β₁ : ℝ)) * R)
    (hRev : R ≤ A * ∑ k ∈ Finset.Icc 1 n, M.lawTail β₁ k)
    (hEv₁ : ∀ k : ℕ, M.lawTail β₁ k = ∑' x : {x // k ≤ vol x}, f₁ (x : T))
    (hEv₂ : ∀ k : ℕ, M.lawTail β₂ k = ∑' x : {x // k ≤ vol x}, f₂ (x : T)) :
    M.lawTail β₂ n ≤ 2 * M.lawTail β₁ n
      + 4 * A / (β₁ : ℝ) * ((β₂ : ℝ) - (β₁ : ℝ)) ^ 2
        * ∑ k ∈ Finset.Icc 1 n, M.lawTail β₁ k := by
  classical
  have hβ₁R : (0 : ℝ) < (β₁ : ℝ) := by exact_mod_cast hβ₁
  have hβR : (β₁ : ℝ) ≤ (β₂ : ℝ) := by exact_mod_cast hβ
  have hS : (∑ k ∈ Finset.Icc 1 n, M.lawTail β₁ k)
      = ∑ k ∈ Finset.Icc 1 n, ∑' x : {x // k ≤ vol x}, f₁ (x : T) :=
    Finset.sum_congr rfl fun k _ => hEv₁ k
  have hc0 : (0 : ℝ) ≤ ((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 / (2 * (β₁ : ℝ)) := by positivity
  have hKL' : (∑' x, f₁ x * Real.log (f₁ x / f₂ x))
      ≤ ((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 / (2 * (β₁ : ℝ))
        * (A * ∑ k ∈ Finset.Icc 1 n, ∑' x : {x // k ≤ vol x}, f₁ (x : T)) := by
    have hstep : ((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 / (2 * (β₁ : ℝ)) * R
        ≤ ((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 / (2 * (β₁ : ℝ))
          * (A * ∑ k ∈ Finset.Icc 1 n, M.lawTail β₁ k) :=
      mul_le_mul_of_nonneg_left hRev hc0
    rw [hS] at hstep
    exact le_trans hKL hstep
  have hmain := LRP.twoIntensity_tail_le_sum_tsum_source (β₁ := (β₁ : ℝ)) (β₂ := (β₂ : ℝ))
    vol hf₁ hf₂ hs₁ hs₂ h₁ h₂ hkl hβ₁R hβR hA hKL'
  rw [hEv₂ n, hEv₁ n, hS]
  exact hmain

/-- **The susceptibility form of the source's two-intensity comparison at the canonical law.**
At finite susceptibility `χ_{β₁}`, the display (3.8) together with Markov's inequality and the
layer cake gives `P_{β₂}(|K| ≥ n) ≤ (2/n + (4A/β₁)(β₂-β₁)²) χ_{β₁}`. -/
theorem lawTail_twoIntensity_le_chi {T : Type*} [Countable T] (vol : T → ℕ)
    (f₁ f₂ : T → ℝ)
    (hf₁ : ∀ x, 0 ≤ f₁ x) (hf₂ : ∀ x, 0 < f₂ x)
    (hs₁ : Summable f₁) (hs₂ : Summable f₂)
    (h₁ : ∑' x, f₁ x = 1) (h₂ : ∑' x, f₂ x = 1)
    (hkl : Summable fun x => f₁ x * Real.log (f₁ x / f₂ x))
    {β₁ β₂ : ℝ≥0} {A R : ℝ} (hβ₁ : 0 < β₁) (hβ : β₁ ≤ β₂)
    (hA : 0 ≤ A) {n : ℕ} (hn : 1 ≤ n)
    (hKL : (∑' x, f₁ x * Real.log (f₁ x / f₂ x))
      ≤ ((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 / (2 * (β₁ : ℝ)) * R)
    (hRev : R ≤ A * ∑ k ∈ Finset.Icc 1 n, M.lawTail β₁ k)
    (hEv₁ : ∀ k : ℕ, M.lawTail β₁ k = ∑' x : {x // k ≤ vol x}, f₁ (x : T))
    (hEv₂ : ∀ k : ℕ, M.lawTail β₂ k = ∑' x : {x // k ≤ vol x}, f₂ (x : T))
    (hχ : M.lawSusceptibility β₁ ≠ ⊤) :
    M.lawTail β₂ n ≤ (2 / (n : ℝ)
        + 4 * A / (β₁ : ℝ) * ((β₂ : ℝ) - (β₁ : ℝ)) ^ 2)
      * (M.lawSusceptibility β₁).toReal := by
  classical
  have hβ₁R : (0 : ℝ) < (β₁ : ℝ) := by exact_mod_cast hβ₁
  have hβR : (β₁ : ℝ) ≤ (β₂ : ℝ) := by exact_mod_cast hβ
  have hS : (∑ k ∈ Finset.Icc 1 n, M.lawTail β₁ k)
      = ∑ k ∈ Finset.Icc 1 n, ∑' x : {x // k ≤ vol x}, f₁ (x : T) :=
    Finset.sum_congr rfl fun k _ => hEv₁ k
  have hc0 : (0 : ℝ) ≤ ((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 / (2 * (β₁ : ℝ)) := by positivity
  have hKL' : (∑' x, f₁ x * Real.log (f₁ x / f₂ x))
      ≤ ((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 / (2 * (β₁ : ℝ))
        * (A * ∑ k ∈ Finset.Icc 1 n, ∑' x : {x // k ≤ vol x}, f₁ (x : T)) := by
    have hstep : ((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 / (2 * (β₁ : ℝ)) * R
        ≤ ((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 / (2 * (β₁ : ℝ))
          * (A * ∑ k ∈ Finset.Icc 1 n, M.lawTail β₁ k) :=
      mul_le_mul_of_nonneg_left hRev hc0
    rw [hS] at hstep
    exact le_trans hKL hstep
  have hMarkov : (n : ℝ) * (∑' x : {x // n ≤ vol x}, f₁ (x : T))
      ≤ (M.lawSusceptibility β₁).toReal := by
    rw [← hEv₁ n]
    exact M.lawTail_mul_le_toReal β₁ n hχ
  have hTail : (∑ k ∈ Finset.Icc 1 n, ∑' x : {x // k ≤ vol x}, f₁ (x : T))
      ≤ (M.lawSusceptibility β₁).toReal := by
    rw [← hS]
    exact M.sum_lawTail_le_toReal β₁ n hχ
  have hmain := LRP.twoIntensity_tail_le_chi_tsum_source (β₁ := (β₁ : ℝ)) (β₂ := (β₂ : ℝ))
    vol hf₁ hf₂ hs₁ hs₂ h₁ h₂ hkl hβ₁R hβR hA hn hKL' hMarkov hTail
  rw [← hEv₂ n] at hmain
  exact hmain

/-- **The predicate form of the source's two-intensity comparison, from transcript data.**

For a single countable transcript space `T` with a volume function `vol`, transcript laws
`fl β` for every intensity, and revealment budgets `R β`:

* `hEv` is the event-mass identification `P_β(|K| ≥ k) = (fl β){vol ≥ k}`;
* `hKL` is the source's relative entropy budget (3.7) with `Rev_{β₁}` at `β₁`;
* `hRev` is the revealment estimate of the source's display after (3.9);
* `hfl_pos`, `hfl_sum`, `hfl_summable`, `hkl_summable` say that the transcript laws are
  probability laws with a finite relative entropy; `fl` is strictly positive on `T` (in an
  application `T` is the support of the `β₂` law).

The conclusion is the real-valued comparison at finite susceptibility `χ_{β₁}`, which is the form
in which `[75]`'s theorem is consumed in Case 3 of the source.  The only inputs not proved here
are `hEv`, `hKL`, `hRev`; the passage from them to the comparison is unconditional. -/
theorem twoIntensityComparisonFinite_of_source {T : Type*} [Countable T] (vol : T → ℕ)
    (fl : ℝ≥0 → T → ℝ) (R : ℝ≥0 → ℝ) (A : ℝ) (hA : 0 ≤ A)
    (hfl_nonneg : ∀ (β : ℝ≥0) (x : T), 0 ≤ fl β x)
    (hfl_pos : ∀ (β : ℝ≥0), 0 < β → ∀ x : T, 0 < fl β x)
    (hfl_sum : ∀ β : ℝ≥0, ∑' x, fl β x = 1)
    (hfl_summable : ∀ β : ℝ≥0, Summable (fl β))
    (hkl_summable : ∀ β₁ β₂ : ℝ≥0, Summable fun x => fl β₁ x * Real.log (fl β₁ x / fl β₂ x))
    (hEv : ∀ (β : ℝ≥0) (k : ℕ), M.lawTail β k = ∑' x : {x // k ≤ vol x}, fl β (x : T))
    (hKL : ∀ β₁ β₂ : ℝ≥0, 0 < β₁ → β₁ ≤ β₂ →
      (∑' x, fl β₁ x * Real.log (fl β₁ x / fl β₂ x))
        ≤ ((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 / (2 * (β₁ : ℝ)) * R β₁)
    (hRev : ∀ (β₁ : ℝ≥0) (n : ℕ), 0 < β₁ →
      R β₁ ≤ A * ∑ k ∈ Finset.Icc 1 n, M.lawTail β₁ k) :
    ∀ (β₁ β₂ : ℝ≥0) (n : ℕ), 0 < β₁ → β₁ ≤ β₂ → 1 ≤ n →
      M.lawSusceptibility β₁ ≠ ⊤ →
      M.lawTail β₂ n ≤ (2 / (n : ℝ)
          + 4 * A / (β₁ : ℝ) * ((β₂ : ℝ) - (β₁ : ℝ)) ^ 2)
        * (M.lawSusceptibility β₁).toReal := by
  intro β₁ β₂ n hβ₁ hβ hn hχ
  have hβ₂ : 0 < β₂ := lt_of_lt_of_le hβ₁ hβ
  exact M.lawTail_twoIntensity_le_chi vol (fl β₁) (fl β₂)
    (hfl_nonneg β₁) (hfl_pos β₂ hβ₂) (hfl_summable β₁) (hfl_summable β₂)
    (hfl_sum β₁) (hfl_sum β₂) (hkl_summable β₁ β₂) hβ₁ hβ hA hn
    (hKL β₁ β₂ hβ₁ hβ) (hRev β₁ n hβ₁) (hEv β₁) (hEv β₂) hχ

end PercLib.CriticalLRP.Orchestration.SourceModelData

namespace PercLib.CriticalLRP.Orchestration.SourceModelData

set_option linter.hashCommand false in
#print axioms lawTail_twoIntensity_le_sum

set_option linter.hashCommand false in
#print axioms lawTail_twoIntensity_le_chi

set_option linter.hashCommand false in
#print axioms twoIntensityComparisonFinite_of_source

end PercLib.CriticalLRP.Orchestration.SourceModelData
