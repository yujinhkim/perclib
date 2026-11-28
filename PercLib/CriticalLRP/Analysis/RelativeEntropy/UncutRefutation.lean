/-
Copyright (c) 2026 PercLib contributors. Released under Apache 2.0.

Integrated from the accepted Ultramath candidate `smx0lefju/m3`, revision 2.



# The uncut two-intensity comparison is false at infinite susceptibility: an exact model

Direction d6 of swarm `smx0lefju`, item (i): an exact model with an infinite susceptibility in
which the *uncut* two-intensity comparison in its real-valued form is false while the *cutoff*
comparison holds.

Production's real-valued predicate `PercLib.CriticalLRP.Orchestration.SourceModelData.
TwoIntensityTailComparison A` reads

`lawTail β₂ n ≤ (2/n + (4A/β₁)(β₂-β₁)²) · (lawSusceptibility β₁).toReal`

with no finiteness hypothesis on the susceptibility.  If `lawSusceptibility β₁ = ⊤` then
`(⊤ : ℝ≥0∞).toReal = 0`, so the right-hand side collapses to `0` while the left-hand side can be
positive: the predicate is then false.  (Production's `TwoIntensityTailComparisonFinite` repairs
this by assuming `lawSusceptibility β₁ ≠ ⊤`; the `ℝ≥0∞` predicate
`TwoIntensityTailComparisonENN` is not affected, being `⊤` on the right.)

This file exhibits the failure in a concrete model rather than as an abstract degeneration.
The space is `ℕ` with the heavy-tailed probability mass

`f n = Z⁻¹ (n+1)⁻²`,   `Z = ∑_n (n+1)⁻²`,

and volume `vol n = n+1`.  Then

* `χ = ∑_n f n · vol n = Z⁻¹ ∑_n (n+1)⁻¹ = ⊤` (the harmonic series diverges), and
* the tail `P(vol ≥ n) = ∑_{vol ≥ n} f` is strictly positive for every `n`.

So for `f₁ = f₂ = f`, every `0 < β₁ ≤ β₂` and every `A ≥ 0`:

* the uncut real-valued comparison fails, because its right-hand side is `0` while
  `P(vol ≥ n) > 0`;
* the cutoff comparison `P₂(vol ≥ n) ≤ 2 P₁(vol ≥ n) + (A/β₁)(β₂-β₁)² ∑_{k≤n} P₁(vol ≥ k)`
  holds, since `P₁ = P₂ ≥ 0` and the remaining term is a product of nonnegative factors.

The entropy budget of (3.7) is satisfied with equality at `D(f‖f) = 0`, so the cutoff form is
exactly what the sharpened source-oriented comparison delivers in this model, and the two
statements genuinely differ: the truncation `∑_{k≤n}` is what survives an infinite
susceptibility.  No countable assembly theorem is used or needed below.
-/
module

public import Mathlib

set_option autoImplicit false
set_option linter.hashCommand false

@[expose] public section

open scoped ENNReal

/-!
# A heavy-tailed model with infinite susceptibility
-/

namespace LRP
namespace Sharp

/-- Unnormalised weights `1/(n+1)²`. -/
noncomputable def htW (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1) ^ 2

lemma htW_pos (n : ℕ) : 0 < htW n := by
  unfold htW
  positivity

lemma htW_summable : Summable htW := by
  have h : Summable (fun m : ℕ => 1 / (m : ℝ) ^ 2) :=
    (Real.summable_one_div_nat_pow (p := 2)).2 (by norm_num)
  have h' : Summable (fun n : ℕ => 1 / (((n + 1 : ℕ)) : ℝ) ^ 2) :=
    (summable_nat_add_iff (f := fun m : ℕ => 1 / (m : ℝ) ^ 2) 1).2 h
  have h'' : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
    simpa [Nat.cast_add, Nat.cast_one] using h'
  exact h''

/-- The normalising constant `Z = ∑_n (n+1)⁻²`. -/
noncomputable def htZ : ℝ := ∑' n, htW n

lemma htZ_pos : 0 < htZ := by
  have h := htW_summable.sum_le_tsum ({0} : Finset ℕ) (fun n _ => (htW_pos n).le)
  have h0 : htW 0 ≤ ∑' n, htW n := by simpa using h
  have hpos : 0 < htW 0 := htW_pos 0
  have : 0 < ∑' n, htW n := lt_of_lt_of_le hpos h0
  simpa [htZ] using this

/-- The heavy-tailed probability mass `f n = Z⁻¹ (n+1)⁻²`. -/
noncomputable def htF (n : ℕ) : ℝ := htW n / htZ

lemma htF_pos (n : ℕ) : 0 < htF n := by
  unfold htF
  exact div_pos (htW_pos n) htZ_pos

lemma htF_summable : Summable htF := by
  have h : Summable (fun n => htW n * (1 / htZ)) := htW_summable.mul_right (1 / htZ)
  have h2 : Summable (fun n => htW n / htZ) := by
    simpa [div_eq_mul_inv] using h
  exact h2

lemma htF_sum : (∑' n, htF n) = 1 := by
  have h1 : (∑' n, htF n) = ∑' n, htW n / htZ := rfl
  rw [h1, tsum_div_const, show (∑' x, htW x) = htZ from rfl]
  exact div_self htZ_pos.ne'

/-- The volume of the `n`-th point is `n + 1`. -/
def htVol (n : ℕ) : ℕ := n + 1

lemma htF_vol_eq (n : ℕ) :
    htF n * (htVol n : ℝ) = (1 / htZ) * (1 / ((n : ℝ) + 1)) := by
  unfold htF htW htVol
  push_cast
  have h1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp

/-- The susceptibility, as an extended nonnegative real. -/
noncomputable def htChi : ℝ≥0∞ := ∑' n, ENNReal.ofReal (htF n * (htVol n : ℝ))

/-- The harmonic series diverges. -/
lemma not_summable_inv_succ : ¬ Summable (fun n : ℕ => 1 / ((n : ℝ) + 1)) := by
  intro hs
  have hshift : Summable (fun n : ℕ => 1 / (((n + 1 : ℕ)) : ℝ)) := by
    simpa [Nat.cast_add, Nat.cast_one] using hs
  have h2 : Summable (fun m : ℕ => 1 / (m : ℝ)) :=
    (summable_nat_add_iff (f := fun m : ℕ => 1 / (m : ℝ)) 1).1 hshift
  have h2' : Summable (fun m : ℕ => 1 / (m : ℝ) ^ 1) := by simpa using h2
  have hlt : (1 : ℕ) < 1 := (Real.summable_one_div_nat_pow (p := 1)).1 h2'
  exact absurd hlt (by norm_num)

lemma not_summable_htFV : ¬ Summable (fun n : ℕ => htF n * (htVol n : ℝ)) := by
  intro hs
  have h : Summable (fun n : ℕ => htZ * (htF n * (htVol n : ℝ))) := hs.mul_left htZ
  have h' : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1)) := by
    refine h.congr ?_
    intro n
    rw [htF_vol_eq]
    have hZ : htZ ≠ 0 := htZ_pos.ne'
    field_simp
  exact not_summable_inv_succ h'

/-- For a nonnegative family with divergent sum, the `ℝ≥0∞` sum of the `ofReal`s is `⊤`. -/
lemma tsum_ofReal_eq_top {r : ℕ → ℝ} (hr : ∀ n, 0 ≤ r n) (h : ¬ Summable r) :
    (∑' n, ENNReal.ofReal (r n)) = ⊤ := by
  rcases eq_or_ne (∑' n, ENNReal.ofReal (r n)) ⊤ with htop | hne
  · exact htop
  · exfalso
    refine h (summable_of_sum_range_le (c := (∑' n, ENNReal.ofReal (r n)).toReal) hr ?_)
    intro N
    have hle : ENNReal.ofReal (∑ n ∈ Finset.range N, r n)
        ≤ ∑' n, ENNReal.ofReal (r n) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => hr i)]
      exact ENNReal.sum_le_tsum (Finset.range N)
    rwa [ENNReal.ofReal_le_iff_le_toReal hne] at hle

/-- **The susceptibility of the model is infinite.** -/
theorem htChi_eq_top : htChi = ⊤ := by
  rw [htChi]
  exact tsum_ofReal_eq_top (fun n => mul_nonneg (htF_pos n).le (Nat.cast_nonneg _))
    not_summable_htFV

/-- The tail probability `P(vol ≥ n)`. -/
noncomputable def htTail (n : ℕ) : ℝ := ∑' x : {x : ℕ // n ≤ htVol x}, htF x

lemma htTail_pos (n : ℕ) : 0 < htTail n := by
  have hmem : n ≤ htVol n := by simp [htVol]
  set x₀ : {x : ℕ // n ≤ htVol x} := ⟨n, hmem⟩ with hx₀
  have hsum : Summable (fun x : {x : ℕ // n ≤ htVol x} => htF x) :=
    htF_summable.subtype (fun x => n ≤ htVol x)
  have hle : htF x₀ ≤ ∑' x : {x : ℕ // n ≤ htVol x}, htF x := by
    have h := hsum.sum_le_tsum ({x₀} : Finset {x : ℕ // n ≤ htVol x})
      (fun x _ => (htF_pos x).le)
    simpa using h
  have hpos : 0 < htF x₀ := by
    rw [hx₀]
    exact htF_pos n
  rw [htTail]
  exact lt_of_lt_of_le hpos hle

/-- **The uncut real-valued comparison fails in this model.**  The right-hand side is
`(2/n + (4A/β₁)(β₂-β₁)²) · χ.toReal = 0` because `χ = ⊤`, while `P(vol ≥ n) > 0`. -/
theorem ht_uncut_real_form_false (n : ℕ) (_hn : 1 ≤ n) {β₁ β₂ A : ℝ}
    (_hβ₁ : 0 < β₁) (_hβ : β₁ ≤ β₂) (_hA : 0 ≤ A) :
    ¬ (htTail n ≤
        (2 / (n : ℝ) + 4 * A / β₁ * (β₂ - β₁) ^ 2) * htChi.toReal) := by
  have hzero : htChi.toReal = 0 := by
    rw [htChi_eq_top]
    simp
  have hpos := htTail_pos n
  rw [hzero, mul_zero]
  intro hcon
  exact absurd hcon (not_le.mpr hpos)

/-- **The cutoff comparison holds in the same model.**  Since the two laws coincide, the left side
is `P₁(vol ≥ n)` and the right side is `2 P₁(vol ≥ n)` plus a nonnegative term. -/
theorem ht_cutoff_true (n : ℕ) {β₁ β₂ A : ℝ} (hβ₁ : 0 < β₁) (hA : 0 ≤ A) :
    htTail n ≤ 2 * htTail n + (A / β₁ * (β₂ - β₁) ^ 2) * (∑ k ∈ Finset.Icc 1 n, htTail k) := by
  have h1 : 0 ≤ htTail n := (htTail_pos n).le
  have hS : 0 ≤ ∑ k ∈ Finset.Icc 1 n, htTail k :=
    Finset.sum_nonneg fun k _ => (htTail_pos k).le
  have hc : 0 ≤ A / β₁ * (β₂ - β₁) ^ 2 := by positivity
  have := mul_nonneg hc hS
  linarith

/-- **The dichotomy**, in one statement: in this exact model, with `β₁ ≤ β₂` and `A ≥ 0`, the
uncut real-valued comparison is false and the cutoff comparison is true, both for every `n ≥ 1`. -/
theorem uncut_false_cutoff_true (n : ℕ) (hn : 1 ≤ n) {β₁ β₂ A : ℝ}
    (hβ₁ : 0 < β₁) (hβ : β₁ ≤ β₂) (hA : 0 ≤ A) :
    ¬ (htTail n ≤ (2 / (n : ℝ) + 4 * A / β₁ * (β₂ - β₁) ^ 2) * htChi.toReal) ∧
      htTail n ≤ 2 * htTail n
        + (A / β₁ * (β₂ - β₁) ^ 2) * (∑ k ∈ Finset.Icc 1 n, htTail k) :=
  ⟨ht_uncut_real_form_false n hn hβ₁ hβ hA, ht_cutoff_true n hβ₁ hA⟩

end Sharp
end LRP

/-! ### Axiom audit -/

#print axioms LRP.Sharp.htChi_eq_top
#print axioms LRP.Sharp.htTail_pos
#print axioms LRP.Sharp.ht_uncut_real_form_false
#print axioms LRP.Sharp.ht_cutoff_true
#print axioms LRP.Sharp.uncut_false_cutoff_true
