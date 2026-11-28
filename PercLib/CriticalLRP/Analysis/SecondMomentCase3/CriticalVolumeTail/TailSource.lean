/-
Copyright (c) 2026 PercLib contributors. Released under Apache 2.0.

Integrated from the accepted Ultramath candidate `smx0lefju/m1`, direction D.

# The two-intensity volume-tail comparison in the source orientation

Source: T. Hutchcroft, *On the derivation of mean-field percolation critical exponents from the
triangle condition* (arXiv:2106.06400), proof of Theorem 1.3, displays (3.8) and (3.9):

> `P_{β₂}(|K| ≥ n) ≤ 2 P_{β₁}(|K| ≥ n) + (4/β₁)|β₂ - β₁|² ∑_{k=1}^{n} P_{β₁}(|K| ≥ k)`

and, in the unnormalised model, the factor `4` is multiplied by `A = ∑_{e ∈ E^→_o} J_e`.

The source derives (3.9) from (3.2) applied to the laws of the `β₁`-transcript `X` and the
`β₂`-transcript `Y` with the event `𝒜` that the decision tree computes, and then argues by cases:
if `P_{β₂}(|K| ≥ n) ≤ 2 P_{β₁}(|K| ≥ n)` there is nothing to prove, and otherwise the larger of
the two event masses is the `β₂` one, so (3.9) gives `P_{β₂}(|K| ≥ n) ≤ (4A/β₁)|β₂-β₁|² ∑_{k≤n} …`.

The accepted `Entropy/TailAssembly.lean` performs this assembly for the *other* orientation of the
relative entropy (`twoIntensity_tail_le_sum`, which bounds the mass of the law appearing in the
numerator of the divergence).  The statements below are the same assembly in the source
orientation, on top of `event_mass_le_of_kl_source` / `event_mass_le_of_kl_tsum_source`: the
relative entropy is `D(f₁‖f₂)` with `f₁` the `β₁` law and `f₂` the `β₂` law, and the bounded
event mass is the `β₂` one.  Both the finite (`Finset`) and the countable (`∑'`) forms are given,
because the source's transcripts live in `{0,1,∅}^ℕ`.
-/
module

public import PercLib.CriticalLRP.Analysis.SecondMomentCase3.CriticalVolumeTail.SourcePinsker
public import PercLib.CriticalLRP.Analysis.SecondMomentCase3.CriticalVolumeTail.Entropy.TailAssembly

/-!
# From the relative entropy budget to the two-intensity tail comparison
-/

set_option autoImplicit false

@[expose] public section

open Finset

namespace LRP

/-! ### The finite form -/

section FiniteAssembly

variable {α : Type*} [Fintype α]

/-- **The finite two-intensity comparison (3.8) in the source orientation.**  For two probability
masses `f₁` (`β₁` law) and `f₂` (`β₂` law, strictly positive) on a finite configuration space, an
`ℕ`-valued volume `vol`, intensities `0 < β₁ ≤ β₂` and a constant `A ≥ 0`,
`P_{f₂}(vol ≥ n) ≤ 2 P_{f₁}(vol ≥ n) + (4A/β₁)(β₂-β₁)² ∑_{k≤n} P_{f₁}(vol ≥ k)`,
granted the relative-entropy budget `D(f₁‖f₂) ≤ ((β₂-β₁)²/(2β₁)) A ∑_{k≤n} P_{f₁}(vol ≥ k)`
of (3.7).  The passage from the budget to the display is `event_mass_le_of_kl_source` followed by
`8 · (Δβ)²/(2β₁) = 4 (Δβ)²/β₁`, i.e. the source's two-case argument. -/
theorem twoIntensity_tail_le_sum_source (f₁ f₂ : α → ℝ) (vol : α → ℕ)
    (hf₁ : ∀ x, 0 ≤ f₁ x) (hf₂ : ∀ x, 0 < f₂ x)
    (h₁ : ∑ x, f₁ x = 1) (h₂ : ∑ x, f₂ x = 1)
    {β₁ β₂ A : ℝ} (hβ₁ : 0 < β₁) (_hβ : β₁ ≤ β₂) (hA : 0 ≤ A) {n : ℕ}
    (hKL : ∑ x, f₁ x * Real.log (f₁ x / f₂ x)
      ≤ (β₂ - β₁) ^ 2 / (2 * β₁) * (A * ∑ k ∈ Finset.Icc 1 n,
          ∑ x ∈ Finset.univ.filter (fun x => k ≤ vol x), f₁ x)) :
    ∑ x ∈ Finset.univ.filter (fun x => n ≤ vol x), f₂ x
      ≤ 2 * (∑ x ∈ Finset.univ.filter (fun x => n ≤ vol x), f₁ x)
        + 4 * A / β₁ * (β₂ - β₁) ^ 2
          * ∑ k ∈ Finset.Icc 1 n,
              ∑ x ∈ Finset.univ.filter (fun x => k ≤ vol x), f₁ x := by
  classical
  have hS0 : 0 ≤ ∑ k ∈ Finset.Icc 1 n,
      ∑ x ∈ Finset.univ.filter (fun x => k ≤ vol x), f₁ x :=
    Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun x _ => hf₁ x
  have hκ0 : 0 ≤ (β₂ - β₁) ^ 2 / (2 * β₁)
      * (A * ∑ k ∈ Finset.Icc 1 n,
          ∑ x ∈ Finset.univ.filter (fun x => k ≤ vol x), f₁ x) := by
    have h1 : (0 : ℝ) ≤ (β₂ - β₁) ^ 2 / (2 * β₁) := by positivity
    exact mul_nonneg h1 (mul_nonneg hA hS0)
  have hmain := event_mass_le_of_kl_source f₁ f₂
    (Finset.univ.filter (fun x => n ≤ vol x)) hf₁ hf₂ h₁ h₂ hKL hκ0
  have hcoef : 8 * ((β₂ - β₁) ^ 2 / (2 * β₁)
      * (A * ∑ k ∈ Finset.Icc 1 n, ∑ x ∈ Finset.univ.filter (fun x => k ≤ vol x), f₁ x))
      = 4 * A / β₁ * (β₂ - β₁) ^ 2
        * ∑ k ∈ Finset.Icc 1 n,
            ∑ x ∈ Finset.univ.filter (fun x => k ≤ vol x), f₁ x := by
    field_simp
    ring
  linarith [hmain]

/-- **The susceptibility form of the finite two-intensity comparison in the source orientation.**
With the tail-sum inequalities `∑_{k≤n} P₁(vol ≥ k) ≤ E₁ vol` and `n P₁(vol ≥ n) ≤ E₁ vol`, (3.8)
gives `P_{f₂}(vol ≥ n) ≤ (2/n + (4A/β₁)(β₂-β₁)²) E_{f₁} vol`, which is the finite form of the
source's `P_{β₂}(|K| ≥ n) ≤ (2/n + (4A/β₁)|β₂-β₁|²) χ_{β₁}`. -/
theorem twoIntensity_tail_le_susceptibility_source (f₁ f₂ : α → ℝ) (vol : α → ℕ)
    (hf₁ : ∀ x, 0 ≤ f₁ x) (hf₂ : ∀ x, 0 < f₂ x)
    (h₁ : ∑ x, f₁ x = 1) (h₂ : ∑ x, f₂ x = 1)
    {β₁ β₂ A : ℝ} (hβ₁ : 0 < β₁) (hβ : β₁ ≤ β₂) (hA : 0 ≤ A)
    {n : ℕ} (hn : 1 ≤ n)
    (hKL : ∑ x, f₁ x * Real.log (f₁ x / f₂ x)
      ≤ (β₂ - β₁) ^ 2 / (2 * β₁) * (A * ∑ k ∈ Finset.Icc 1 n,
          ∑ x ∈ Finset.univ.filter (fun x => k ≤ vol x), f₁ x)) :
    ∑ x ∈ Finset.univ.filter (fun x => n ≤ vol x), f₂ x
      ≤ (2 / (n : ℝ) + 4 * A / β₁ * (β₂ - β₁) ^ 2)
        * ∑ x, f₁ x * (vol x : ℝ) := by
  classical
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hmain := twoIntensity_tail_le_sum_source f₁ f₂ vol hf₁ hf₂ h₁ h₂ hβ₁ hβ hA hKL
  have hχ0 : 0 ≤ ∑ x, f₁ x * (vol x : ℝ) :=
    Finset.sum_nonneg fun x _ => mul_nonneg (hf₁ x) (Nat.cast_nonneg (vol x))
  have hmarkov := mul_tailMass_le_expect f₁ hf₁ vol n
  have htail := sum_tailMass_le_expect f₁ hf₁ vol n
  have hb : ∑ x ∈ Finset.univ.filter (fun x => n ≤ vol x), f₁ x
      ≤ (∑ x, f₁ x * (vol x : ℝ)) / (n : ℝ) := by
    rw [le_div_iff₀ hnpos]
    nlinarith [hmarkov]
  have hC : 0 ≤ 4 * A / β₁ * (β₂ - β₁) ^ 2 := by positivity
  calc ∑ x ∈ Finset.univ.filter (fun x => n ≤ vol x), f₂ x
      ≤ 2 * (∑ x ∈ Finset.univ.filter (fun x => n ≤ vol x), f₁ x)
        + 4 * A / β₁ * (β₂ - β₁) ^ 2
          * ∑ k ∈ Finset.Icc 1 n,
              ∑ x ∈ Finset.univ.filter (fun x => k ≤ vol x), f₁ x := hmain
    _ ≤ 2 * ((∑ x, f₁ x * (vol x : ℝ)) / (n : ℝ))
        + 4 * A / β₁ * (β₂ - β₁) ^ 2 * ∑ x, f₁ x * (vol x : ℝ) := by
        have h1 : 2 * (∑ x ∈ Finset.univ.filter (fun x => n ≤ vol x), f₁ x)
            ≤ 2 * ((∑ x, f₁ x * (vol x : ℝ)) / (n : ℝ)) := by linarith
        have h2 : 4 * A / β₁ * (β₂ - β₁) ^ 2
            * ∑ k ∈ Finset.Icc 1 n, ∑ x ∈ Finset.univ.filter (fun x => k ≤ vol x), f₁ x
            ≤ 4 * A / β₁ * (β₂ - β₁) ^ 2 * ∑ x, f₁ x * (vol x : ℝ) :=
          mul_le_mul_of_nonneg_left htail hC
        linarith
    _ = (2 / (n : ℝ) + 4 * A / β₁ * (β₂ - β₁) ^ 2) * ∑ x, f₁ x * (vol x : ℝ) := by
        ring

end FiniteAssembly

/-! ### The countable form, for the transcript laws

The source's transcripts take values in the countable space `{0,1,∅}^ℕ`, so the sums over
configurations are `∑'`.  The statements below are the countable forms of (3.8) and of its
susceptibility consequence.  The Markov and tail-sum bounds on the `β₁` tail are kept as explicit
hypotheses here; at the canonical model they are supplied unconditionally by
`CriticalVolumeTail/CanonicalTail.lean` (`sum_lawTail_le_toReal`, `lawTail_mul_le_toReal`).
-/

section CountableAssembly

variable {α : Type*}

/-- **The countable two-intensity comparison (3.8) in the source orientation.**  For probability
masses `f₁` (`β₁` transcript law, nonnegative) and `f₂` (`β₂` transcript law, strictly positive)
on a countable type, an `ℕ`-valued volume `vol` and a relative-entropy budget
`D(f₁‖f₂) ≤ ((β₂-β₁)²/(2β₁)) A ∑_{k≤n} P_{f₁}(vol ≥ k)`, one has
`P_{f₂}(vol ≥ n) ≤ 2 P_{f₁}(vol ≥ n) + (4A/β₁)(β₂-β₁)² ∑_{k≤n} P_{f₁}(vol ≥ k)`. -/
theorem twoIntensity_tail_le_sum_tsum_source {f₁ f₂ : α → ℝ} (vol : α → ℕ)
    (hf₁ : ∀ x, 0 ≤ f₁ x) (hf₂ : ∀ x, 0 < f₂ x)
    (hs₁ : Summable f₁) (hs₂ : Summable f₂)
    (h₁ : ∑' x, f₁ x = 1) (h₂ : ∑' x, f₂ x = 1)
    (hkl : Summable fun x => f₁ x * Real.log (f₁ x / f₂ x))
    {β₁ β₂ A : ℝ} (hβ₁ : 0 < β₁) (_hβ : β₁ ≤ β₂) (hA : 0 ≤ A) {n : ℕ}
    (hKL : ∑' x, f₁ x * Real.log (f₁ x / f₂ x)
      ≤ (β₂ - β₁) ^ 2 / (2 * β₁) * (A * ∑ k ∈ Finset.Icc 1 n,
          ∑' x : {x // k ≤ vol x}, f₁ (x : α))) :
    (∑' x : {x // n ≤ vol x}, f₂ (x : α))
      ≤ 2 * (∑' x : {x // n ≤ vol x}, f₁ (x : α))
        + 4 * A / β₁ * (β₂ - β₁) ^ 2
          * ∑ k ∈ Finset.Icc 1 n, ∑' x : {x // k ≤ vol x}, f₁ (x : α) := by
  classical
  have hS0 : 0 ≤ ∑ k ∈ Finset.Icc 1 n,
      ∑' x : {x // k ≤ vol x}, f₁ (x : α) :=
    Finset.sum_nonneg fun k _ => tsum_nonneg fun x => hf₁ (x : α)
  have hκ0 : 0 ≤ (β₂ - β₁) ^ 2 / (2 * β₁)
      * (A * ∑ k ∈ Finset.Icc 1 n, ∑' x : {x // k ≤ vol x}, f₁ (x : α)) := by
    have h1 : (0 : ℝ) ≤ (β₂ - β₁) ^ 2 / (2 * β₁) := by positivity
    exact mul_nonneg h1 (mul_nonneg hA hS0)
  have hmain := event_mass_le_of_kl_tsum_source (s := {x : α | n ≤ vol x})
    hf₁ hf₂ hs₁ hs₂ h₁ h₂ hkl hKL hκ0
  have hmain' : (∑' x : {x // n ≤ vol x}, f₂ (x : α))
      ≤ 2 * (∑' x : {x // n ≤ vol x}, f₁ (x : α))
        + 8 * ((β₂ - β₁) ^ 2 / (2 * β₁)
          * (A * ∑ k ∈ Finset.Icc 1 n, ∑' x : {x // k ≤ vol x}, f₁ (x : α))) := hmain
  have hcoef : 8 * ((β₂ - β₁) ^ 2 / (2 * β₁)
      * (A * ∑ k ∈ Finset.Icc 1 n, ∑' x : {x // k ≤ vol x}, f₁ (x : α)))
      = 4 * A / β₁ * (β₂ - β₁) ^ 2
        * ∑ k ∈ Finset.Icc 1 n, ∑' x : {x // k ≤ vol x}, f₁ (x : α) := by
    field_simp
    ring
  linarith [hmain']

/-- **The susceptibility (χ) form of the countable comparison in the source orientation.**  Given
the tail-sum bound `∑_{k≤n} P₁(vol ≥ k) ≤ χ` and the Markov bound `n P₁(vol ≥ n) ≤ χ` for the
`β₁` law, (3.8) gives `P_{f₂}(vol ≥ n) ≤ (2/n + (4A/β₁)(β₂-β₁)²) χ`. -/
theorem twoIntensity_tail_le_chi_tsum_source {f₁ f₂ : α → ℝ} (vol : α → ℕ)
    (hf₁ : ∀ x, 0 ≤ f₁ x) (hf₂ : ∀ x, 0 < f₂ x)
    (hs₁ : Summable f₁) (hs₂ : Summable f₂)
    (h₁ : ∑' x, f₁ x = 1) (h₂ : ∑' x, f₂ x = 1)
    (hkl : Summable fun x => f₁ x * Real.log (f₁ x / f₂ x))
    {β₁ β₂ A χ : ℝ} (hβ₁ : 0 < β₁) (hβ : β₁ ≤ β₂) (hA : 0 ≤ A) {n : ℕ} (hn : 1 ≤ n)
    (hKL : ∑' x, f₁ x * Real.log (f₁ x / f₂ x)
      ≤ (β₂ - β₁) ^ 2 / (2 * β₁) * (A * ∑ k ∈ Finset.Icc 1 n,
          ∑' x : {x // k ≤ vol x}, f₁ (x : α)))
    (hMarkov : (n : ℝ) * (∑' x : {x // n ≤ vol x}, f₁ (x : α)) ≤ χ)
    (hTail : (∑ k ∈ Finset.Icc 1 n, ∑' x : {x // k ≤ vol x}, f₁ (x : α)) ≤ χ) :
    (∑' x : {x // n ≤ vol x}, f₂ (x : α))
      ≤ (2 / (n : ℝ) + 4 * A / β₁ * (β₂ - β₁) ^ 2) * χ := by
  classical
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hmain := twoIntensity_tail_le_sum_tsum_source vol hf₁ hf₂ hs₁ hs₂ h₁ h₂ hkl
    hβ₁ hβ hA hKL
  have hP₁ : (∑' x : {x // n ≤ vol x}, f₁ (x : α)) ≤ χ / (n : ℝ) := by
    rw [le_div_iff₀ hnpos]
    calc (∑' x : {x // n ≤ vol x}, f₁ (x : α)) * (n : ℝ)
        = (n : ℝ) * (∑' x : {x // n ≤ vol x}, f₁ (x : α)) := by ring
      _ ≤ χ := hMarkov
  have hC : 0 ≤ 4 * A / β₁ * (β₂ - β₁) ^ 2 := by positivity
  calc (∑' x : {x // n ≤ vol x}, f₂ (x : α))
      ≤ 2 * (∑' x : {x // n ≤ vol x}, f₁ (x : α))
        + 4 * A / β₁ * (β₂ - β₁) ^ 2
          * ∑ k ∈ Finset.Icc 1 n, ∑' x : {x // k ≤ vol x}, f₁ (x : α) := hmain
    _ ≤ 2 * (χ / (n : ℝ)) + 4 * A / β₁ * (β₂ - β₁) ^ 2 * χ := by
        have h1 : 2 * (∑' x : {x // n ≤ vol x}, f₁ (x : α)) ≤ 2 * (χ / (n : ℝ)) := by
          linarith
        have h2 : 4 * A / β₁ * (β₂ - β₁) ^ 2
            * ∑ k ∈ Finset.Icc 1 n, ∑' x : {x // k ≤ vol x}, f₁ (x : α)
            ≤ 4 * A / β₁ * (β₂ - β₁) ^ 2 * χ :=
          mul_le_mul_of_nonneg_left hTail hC
        linarith
    _ = (2 / (n : ℝ) + 4 * A / β₁ * (β₂ - β₁) ^ 2) * χ := by
        field_simp

end CountableAssembly

end LRP

namespace LRP

set_option linter.hashCommand false in
#print axioms LRP.twoIntensity_tail_le_sum_source

set_option linter.hashCommand false in
#print axioms LRP.twoIntensity_tail_le_susceptibility_source

set_option linter.hashCommand false in
#print axioms LRP.twoIntensity_tail_le_sum_tsum_source

set_option linter.hashCommand false in
#print axioms LRP.twoIntensity_tail_le_chi_tsum_source

end LRP
