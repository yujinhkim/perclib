/-
Copyright (c) 2026 PercLib contributors. Released under Apache 2.0.

Integrated from the accepted Ultramath candidate `smx0lefju/m1`, direction D.

# The generalised Pinsker inequality in the source orientation

Source: T. Hutchcroft, *On the derivation of mean-field percolation critical exponents from the
triangle condition* (arXiv:2106.06400), Section 3, display (3.2):

> if `μ` and `ν` are two probability measures on a common measurable space `Ω` then
> `|μ(A) - ν(A)|² ≤ 2 D_KL(μ‖ν) max{μ(A), ν(A)}` for every event `A ⊆ Ω`.

In the proof of Theorem 1.3 the source applies this with `μ` the law of the transcript `X` of the
decision tree under `P_{β₁}` and `ν` the law of the transcript `Y` under `P_{β₂}`; (3.7) is the
bound `D_KL(X‖Y) ≤ (|β₂-β₁|²/(2 min{β₁,β₂})) ∑_e J_e Rev_{β₁}(T,e)`, i.e. the relative entropy
*from the `β₁` law to the `β₂` law*, and the reference mass is the `β₂` one.

The accepted `Entropy/TailAssembly.lean` proves the finite and countable forms of (3.2) with the
roles `f` = bounded mass, `g` = reference mass, together with the event bound
`P_f(A) ≤ 2 P_g(A) + 8 D(f‖g)`, which bounds the mass of the *first* (numerator) law.  The
source needs the opposite conclusion: it has a bound on `D(f₁‖f₂)` and must bound the event mass
of `f₂`.  Because the inequality of (3.2) is symmetric in the two masses on the left and in the
`max` on the right, the correct form follows from the accepted one by swapping the roles; that
swap is performed here, in finite and in countable form, with the degenerate mass cases `0` and
`1` handled as in the accepted file.

The resulting `event_mass_le_of_kl_tsum_source` is exactly the step (3.9) → (3.8) of the source
(the two-case argument `two_le_add_eight_mul` of `Entropy/TailAssembly.lean`), stated at the
transcript laws `f₁`, `f₂` of the padded transscripts.
-/
module

public import PercLib.CriticalLRP.Analysis.SecondMomentCase3.CriticalVolumeTail.Entropy.TailAssembly

/-!
# Generalised Pinsker in the source orientation
-/

set_option autoImplicit false

@[expose] public section

open Finset

namespace LRP

/-! ### The finite form -/

section Finite

variable {α : Type*} [Fintype α]

/-- **The generalised Pinsker inequality (3.2) in the source orientation.**  For two probability
masses `f₁`, `f₂` with `f₂` strictly positive, and any event `s`,
`(f₂(s) - f₁(s))² ≤ 2 D(f₁‖f₂) max {f₂(s), f₁(s)}`, where `D(f₁‖f₂) = ∑ x, f₁ x log (f₁ x/f₂ x)`.
This is `LRP.event_mass_diff_sq_le` with the two masses exchanged: the left-hand side is invariant
under the exchange (it is a square) and the `max` is symmetric. -/
theorem event_mass_diff_sq_le_source (f₁ f₂ : α → ℝ) (s : Finset α)
    (hf₁ : ∀ x, 0 ≤ f₁ x) (hf₂ : ∀ x, 0 < f₂ x)
    (h₁ : ∑ x, f₁ x = 1) (h₂ : ∑ x, f₂ x = 1) :
    (∑ x ∈ s, f₂ x - ∑ x ∈ s, f₁ x) ^ 2
      ≤ 2 * (∑ x, f₁ x * Real.log (f₁ x / f₂ x))
        * max (∑ x ∈ s, f₂ x) (∑ x ∈ s, f₁ x) := by
  have h := event_mass_diff_sq_le f₁ f₂ s hf₁ hf₂ h₁ h₂
  have hneg : (∑ x ∈ s, f₂ x - ∑ x ∈ s, f₁ x)
      = -(∑ x ∈ s, f₁ x - ∑ x ∈ s, f₂ x) := by ring
  rw [hneg, neg_sq, max_comm (∑ x ∈ s, f₂ x) (∑ x ∈ s, f₁ x)]
  exact h

/-- **The event bound `P_{f₂}(A) ≤ 2 P_{f₁}(A) + 8 κ` from `D(f₁‖f₂) ≤ κ`.**  This is the form of
the generalised Pinsker step used in the source's passage from (3.9) to (3.8): the relative
entropy is bounded from the `β₁` law to the `β₂` law (as (3.7) provides it) and the event mass
that is bounded is the `β₂` one. -/
theorem event_mass_le_of_kl_source (f₁ f₂ : α → ℝ) (s : Finset α)
    (hf₁ : ∀ x, 0 ≤ f₁ x) (hf₂ : ∀ x, 0 < f₂ x)
    (h₁ : ∑ x, f₁ x = 1) (h₂ : ∑ x, f₂ x = 1) {κ : ℝ}
    (hκ : ∑ x, f₁ x * Real.log (f₁ x / f₂ x) ≤ κ) (hκ0 : 0 ≤ κ) :
    ∑ x ∈ s, f₂ x ≤ 2 * (∑ x ∈ s, f₁ x) + 8 * κ := by
  have h := event_mass_diff_sq_le_source f₁ f₂ s hf₁ hf₂ h₁ h₂
  have hb0 : 0 ≤ ∑ x ∈ s, f₁ x := Finset.sum_nonneg fun x _ => hf₁ x
  have hmax : 0 ≤ max (∑ x ∈ s, f₂ x) (∑ x ∈ s, f₁ x) := le_trans hb0 (le_max_right _ _)
  refine two_le_add_eight_mul (∑ x ∈ s, f₂ x) (∑ x ∈ s, f₁ x) κ hb0 hκ0 ?_
  calc (∑ x ∈ s, f₂ x - ∑ x ∈ s, f₁ x) ^ 2
      ≤ 2 * (∑ x, f₁ x * Real.log (f₁ x / f₂ x))
          * max (∑ x ∈ s, f₂ x) (∑ x ∈ s, f₁ x) := h
    _ ≤ 2 * κ * max (∑ x ∈ s, f₂ x) (∑ x ∈ s, f₁ x) := by
        refine mul_le_mul_of_nonneg_right ?_ hmax
        linarith

/-- **The event-level inequality in the form of the accepted finite-box hypothesis `hDM`.**
`LRP.Reveal.finiteBox_comparison` of `.ultramath/smx01s0xw/m2/Added.lean` takes as hypothesis
`(a₂ - a₁)² ≤ 2 D max {a₂, a₁}` for the two event masses `a_β` and a real number `D`.  If `a_β` is
the mass of the event under `f_β` and `D` dominates the relative entropy `D(f₁‖f₂)` in the source
orientation, then that hypothesis holds.  This is the form in which the two-case assembly of the
source consumes the transcript relative entropy (3.7). -/
theorem event_mass_diff_sq_le_of_kl_source (f₁ f₂ : α → ℝ) (s : Finset α)
    (hf₁ : ∀ x, 0 ≤ f₁ x) (hf₂ : ∀ x, 0 < f₂ x)
    (h₁ : ∑ x, f₁ x = 1) (h₂ : ∑ x, f₂ x = 1) {D : ℝ}
    (hκ : ∑ x, f₁ x * Real.log (f₁ x / f₂ x) ≤ D) :
    (∑ x ∈ s, f₂ x - ∑ x ∈ s, f₁ x) ^ 2
      ≤ 2 * D * max (∑ x ∈ s, f₂ x) (∑ x ∈ s, f₁ x) := by
  have h := event_mass_diff_sq_le_source f₁ f₂ s hf₁ hf₂ h₁ h₂
  have hb0 : 0 ≤ ∑ x ∈ s, f₁ x := Finset.sum_nonneg fun x _ => hf₁ x
  have hmax : 0 ≤ max (∑ x ∈ s, f₂ x) (∑ x ∈ s, f₁ x) := le_trans hb0 (le_max_right _ _)
  calc (∑ x ∈ s, f₂ x - ∑ x ∈ s, f₁ x) ^ 2
      ≤ 2 * (∑ x, f₁ x * Real.log (f₁ x / f₂ x))
        * max (∑ x ∈ s, f₂ x) (∑ x ∈ s, f₁ x) := h
    _ ≤ 2 * D * max (∑ x ∈ s, f₂ x) (∑ x ∈ s, f₁ x) := by
        refine mul_le_mul_of_nonneg_right ?_ hmax
        linarith

end Finite

/-! ### The countable form

The transcript space of the source is `{0,1,∅}^ℕ`, so the finite form does not apply to the laws
of `X` and `Y` directly.  The countable statements below are the finite ones with `∑` replaced by
`∑'`; the hypotheses on `f₂` (strict positivity, summability and total mass one) are the ones the
padded transcript law of the source satisfies on its support.
-/

section Countable

variable {α : Type*}

/-- Complements of a summable family sum to `1` minus the set, when the total mass is `1`. -/
theorem tsum_compl_eq_one_sub {f : α → ℝ} (s : Set α) (hfs : Summable f)
    (h1 : ∑' x, f x = 1) : ∑' x : (sᶜ : Set α), f x = 1 - ∑' x : s, f x := by
  have h := hfs.tsum_subtype_add_tsum_subtype_compl s
  linarith

/-- **Gibbs' inequality for the countable relative entropy.**  Two probability masses on a
countable type satisfy `0 ≤ ∑' x, f₁ x log (f₁ x/f₂ x)`; this is the log-sum inequality at the
total mass.  It is needed for the degenerate case `f₂(A) = 1` of the countable comparison below. -/
theorem kl_tsum_nonneg {f₁ f₂ : α → ℝ} (hf₁ : ∀ x, 0 ≤ f₁ x) (hf₂ : ∀ x, 0 < f₂ x)
    (hs₁ : Summable f₁) (hs₂ : Summable f₂)
    (h₁ : ∑' x, f₁ x = 1) (h₂ : ∑' x, f₂ x = 1)
    (hkl : Summable fun x => f₁ x * Real.log (f₁ x / f₂ x)) :
    0 ≤ ∑' x, f₁ x * Real.log (f₁ x / f₂ x) := by
  have h := log_sum_ineq_tsum hf₁ hf₂ hs₁ hs₂ hkl (by rw [h₁]; exact one_pos)
    (by rw [h₂]; exact one_pos)
  rw [h₁, h₂] at h
  simpa using h

/-- **The countable generalised Pinsker inequality (3.2) in the source orientation.**  On a
countable transcript space, for masses `f₁` (the `β₁` law, allowed to vanish) and `f₂` (the `β₂`
law, strictly positive) and any event `s`,
`(f₂(s) - f₁(s))² ≤ 2 D(f₁‖f₂) max {f₂(s), f₁(s)}`.  The proof splits on the `f₂`-mass `B` of
the event: `B = 0` forces the event to be empty, `B = 1` forces the complement to be empty, and
`0 < B < 1` is the interior case in which the binary comparison applies. -/
theorem event_mass_diff_sq_le_tsum_source {f₁ f₂ : α → ℝ} (s : Set α)
    (hf₁ : ∀ x, 0 ≤ f₁ x) (hf₂ : ∀ x, 0 < f₂ x)
    (hs₁ : Summable f₁) (hs₂ : Summable f₂)
    (h₁ : ∑' x, f₁ x = 1) (h₂ : ∑' x, f₂ x = 1)
    (hkl : Summable fun x => f₁ x * Real.log (f₁ x / f₂ x)) :
    (∑' x : s, f₂ x - ∑' x : s, f₁ x) ^ 2
      ≤ 2 * (∑' x, f₁ x * Real.log (f₁ x / f₂ x))
        * max (∑' x : s, f₂ x) (∑' x : s, f₁ x) := by
  classical
  have hsplit₁ := tsum_compl_eq_one_sub s hs₁ h₁
  have hsplit₂ := tsum_compl_eq_one_sub s hs₂ h₂
  have hA0 : 0 ≤ ∑' x : s, f₁ x := tsum_nonneg fun _ => hf₁ _
  have hB0 : 0 ≤ ∑' x : s, f₂ x := tsum_nonneg fun _ => (hf₂ _).le
  have hBc0 : 0 ≤ ∑' x : (sᶜ : Set α), f₂ x := tsum_nonneg fun _ => (hf₂ _).le
  have hAc0 : 0 ≤ ∑' x : (sᶜ : Set α), f₁ x := tsum_nonneg fun _ => hf₁ _
  have hA1 : ∑' x : s, f₁ x ≤ 1 := by linarith
  have hB1 : ∑' x : s, f₂ x ≤ 1 := by linarith
  rcases eq_or_lt_of_le hB0 with hBzero | hBpos
  · -- the `f₂`-mass of the event vanishes, so the event is empty
    have hs : s = ∅ := eq_empty_of_tsum_subtype_eq_zero hf₂ hs₂ hBzero.symm
    have hAz : ∑' x : s, f₁ x = 0 := tsum_subtype_of_eq_empty f₁ hs
    have hBz : ∑' x : s, f₂ x = 0 := tsum_subtype_of_eq_empty f₂ hs
    rw [hAz, hBz, max_self]
    simp
  rcases eq_or_lt_of_le hB1 with hBone | hBone_lt
  · -- the `f₂`-mass of the event is one, so the complement is empty
    have hBcz : ∑' x : (sᶜ : Set α), f₂ x = 0 := by linarith
    have hs : sᶜ = ∅ := eq_empty_of_tsum_subtype_eq_zero hf₂ hs₂ hBcz
    have hAcz : ∑' x : (sᶜ : Set α), f₁ x = 0 := tsum_subtype_of_eq_empty f₁ hs
    have hAone : ∑' x : s, f₁ x = 1 := by linarith
    have hkl0 := kl_tsum_nonneg hf₁ hf₂ hs₁ hs₂ h₁ h₂ hkl
    rw [hAone, hBone]
    simp only [max_self, mul_one]
    linarith
  · -- interior case
    have hBcpos : 0 < ∑' x : (sᶜ : Set α), f₂ x := by linarith
    have hbin := binary_kl_sq_le' hA0 hA1 hBpos hBone_lt
    have hcl := bkl_eventMass_le_kl_tsum s hf₁ hf₂ hs₁ hs₂ hkl hsplit₁ hsplit₂ hBpos hBcpos
    have hmax0 : 0 ≤ max (∑' x : s, f₁ x) (∑' x : s, f₂ x) :=
      le_trans hA0 (le_max_left _ _)
    have hsq : (∑' x : s, f₁ x - ∑' x : s, f₂ x) ^ 2
        ≤ 2 * (∑' x, f₁ x * Real.log (f₁ x / f₂ x))
          * max (∑' x : s, f₁ x) (∑' x : s, f₂ x) := by
      calc (∑' x : s, f₁ x - ∑' x : s, f₂ x) ^ 2
          ≤ 2 * max (∑' x : s, f₁ x) (∑' x : s, f₂ x)
            * bkl (∑' x : s, f₁ x) (∑' x : s, f₂ x) := hbin
        _ ≤ 2 * max (∑' x : s, f₁ x) (∑' x : s, f₂ x)
            * (∑' x, f₁ x * Real.log (f₁ x / f₂ x)) := by
              refine mul_le_mul_of_nonneg_left hcl ?_
              linarith
        _ = 2 * (∑' x, f₁ x * Real.log (f₁ x / f₂ x))
            * max (∑' x : s, f₁ x) (∑' x : s, f₂ x) := by ring
    have hneg : (∑' x : s, f₂ x - ∑' x : s, f₁ x)
        = -(∑' x : s, f₁ x - ∑' x : s, f₂ x) := by ring
    rw [hneg, neg_sq, max_comm (∑' x : s, f₂ x) (∑' x : s, f₁ x)]
    exact hsq

/-- **The countable event bound `P_{f₂}(A) ≤ 2 P_{f₁}(A) + 8 κ` from `D(f₁‖f₂) ≤ κ`.**  This is
the form of the source's step (3.9) → (3.8) that applies to the laws of the infinite padded
transcripts in `{0,1,∅}^ℕ`. -/
theorem event_mass_le_of_kl_tsum_source {f₁ f₂ : α → ℝ} (s : Set α)
    (hf₁ : ∀ x, 0 ≤ f₁ x) (hf₂ : ∀ x, 0 < f₂ x)
    (hs₁ : Summable f₁) (hs₂ : Summable f₂)
    (h₁ : ∑' x, f₁ x = 1) (h₂ : ∑' x, f₂ x = 1)
    (hkl : Summable fun x => f₁ x * Real.log (f₁ x / f₂ x))
    {κ : ℝ} (hκ : ∑' x, f₁ x * Real.log (f₁ x / f₂ x) ≤ κ) (hκ0 : 0 ≤ κ) :
    ∑' x : s, f₂ x ≤ 2 * (∑' x : s, f₁ x) + 8 * κ := by
  have h := event_mass_diff_sq_le_tsum_source s hf₁ hf₂ hs₁ hs₂ h₁ h₂ hkl
  have hb0 : 0 ≤ ∑' x : s, f₁ x := tsum_nonneg fun _ => hf₁ _
  have hmax : 0 ≤ max (∑' x : s, f₂ x) (∑' x : s, f₁ x) := le_trans hb0 (le_max_right _ _)
  refine two_le_add_eight_mul (∑' x : s, f₂ x) (∑' x : s, f₁ x) κ hb0 hκ0 ?_
  calc (∑' x : s, f₂ x - ∑' x : s, f₁ x) ^ 2
      ≤ 2 * (∑' x, f₁ x * Real.log (f₁ x / f₂ x))
        * max (∑' x : s, f₂ x) (∑' x : s, f₁ x) := h
    _ ≤ 2 * κ * max (∑' x : s, f₂ x) (∑' x : s, f₁ x) := by
        refine mul_le_mul_of_nonneg_right ?_ hmax
        linarith

end Countable

end LRP

namespace LRP

set_option linter.hashCommand false in
#print axioms LRP.event_mass_diff_sq_le_source

set_option linter.hashCommand false in
#print axioms LRP.event_mass_le_of_kl_source

set_option linter.hashCommand false in
#print axioms LRP.event_mass_diff_sq_le_of_kl_source

set_option linter.hashCommand false in
#print axioms LRP.tsum_compl_eq_one_sub

set_option linter.hashCommand false in
#print axioms LRP.kl_tsum_nonneg

set_option linter.hashCommand false in
#print axioms LRP.event_mass_diff_sq_le_tsum_source

set_option linter.hashCommand false in
#print axioms LRP.event_mass_le_of_kl_tsum_source

end LRP
