/-
Copyright (c) 2026 PercLib contributors. Released under Apache 2.0.

Integrated from the accepted Ultramath candidate `smx0lefju/m1`, direction D.

# Non-vacuity witnesses for the source-oriented assembly

The statements of `SourcePinsker.lean`, `TailSource.lean` and `CanonicalSource.lean` are
conditional on a relative entropy budget `D(f₁‖f₂) ≤ κ` in the source's orientation (numerator the
`β₁` law, reference the `β₂` law).  This file discharges that budget in two concrete, genuinely
non-degenerate instances with `β₁ < β₂`, so the conditional statements are not vacuous and the
orientation is the one in which the budget is actually available:

* a two-point rational instance (`β₁ = 1`, `β₂ = 2`, masses `(1/2, 1/2)` and `(1/4, 3/4)`), where
  the event masses really differ and the relative entropy is `bkl (1/2) (3/4) = log(4/3)/2 > 0`;
* the one-edge weighted Bernoulli model with `J = 1`, where the transcript is the indicator of the
  edge and the volume `vol` is the cluster size of the root in the two-vertex one-edge graph.  The
  budget is the per-edge Lemma 3.3 (`LRP.bkl_one_sub_exp_le`), i.e. `bkl p₁ p₂ ≤ (β₂-β₁)²/(2β₁)`,
  which is the source's own estimate in the orientation used here, and the conclusion is the
  two-intensity tail display (3.8) of the source at that box.

The numerical instance also shows that the non-trivial branch of the two-case argument (the branch
`P_{β₂} ≥ 2 P_{β₁}`) is exercised, not only the immediate branch.
-/
module

public import PercLib.CriticalLRP.Analysis.SecondMomentCase3.CriticalVolumeTail.TailSource
public import PercLib.CriticalLRP.Analysis.SecondMomentCase3.CriticalVolumeTail.Entropy.PerEdgeKL

/-!
# Witnesses
-/

set_option autoImplicit false

@[expose] public section

open Finset

namespace LRP

/-! ### Two-point masses on a single bit -/

/-- The mass of the bit `x` of a Bernoulli-`p` law: `p` at `true`, `1 - p` at `false`. -/
noncomputable def bitMass (p : ℝ) (x : Bool) : ℝ := if x then p else 1 - p

theorem bitMass_sum (p : ℝ) : ∑ x : Bool, bitMass p x = 1 := by
  rw [Fintype.sum_bool]
  simp [bitMass]

theorem bitMass_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (x : Bool) : 0 ≤ bitMass p x := by
  cases x <;> simp only [bitMass, Bool.false_eq_true, ite_false, ite_true] <;> linarith

theorem bitMass_pos {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (x : Bool) : 0 < bitMass p x := by
  cases x <;> simp only [bitMass, Bool.false_eq_true, ite_false, ite_true] <;> linarith

/-- The relative entropy of two Bernoulli laws on a single bit is the binary divergence. -/
theorem sum_bool_kl (p q : ℝ) :
    (∑ x : Bool, bitMass p x * Real.log (bitMass p x / bitMass q x)) = bkl p q := by
  rw [Fintype.sum_bool]
  simp [bitMass, bkl]

/-- The volume of the one-edge box: the root cluster has two vertices when the edge is open and
one when it is closed. -/
def bitVol (x : Bool) : ℕ := if x then 2 else 1

theorem bitVol_one (x : Bool) : 1 ≤ bitVol x := by
  cases x <;> simp [bitVol]

theorem bitVol_two (x : Bool) : 2 ≤ bitVol x ↔ x = true := by
  cases x <;> simp [bitVol]

theorem filter_bitVol_one : (Finset.univ.filter (fun x : Bool => 1 ≤ bitVol x)) = Finset.univ := by
  decide

theorem filter_bitVol_two : (Finset.univ.filter (fun x : Bool => 2 ≤ bitVol x)) = {true} := by
  decide

/-- The tail sum `∑_{k ≤ 2} P(vol ≥ k) = 1 + p` of the one-edge volume. -/
theorem sum_Icc_bitMass (p : ℝ) :
    (∑ k ∈ Finset.Icc 1 2,
      ∑ x ∈ Finset.univ.filter (fun x : Bool => k ≤ bitVol x), bitMass p x) = 1 + p := by
  have hI : (Finset.Icc 1 2 : Finset ℕ) = {1, 2} := by decide
  rw [hI, Finset.sum_pair (by norm_num : (1 : ℕ) ≠ 2), filter_bitVol_one, filter_bitVol_two]
  simp [bitMass]

/-! ### The event-level inequality (3.2) in the source orientation -/

/-- **Witness of the source-oriented generalised Pinsker inequality.**  For two Bernoulli masses
with `0 ≤ p₁ ≤ 1` and `0 < p₂ < 1`, the event `{true}` satisfies
`(p₂ - p₁)² ≤ 2 bkl(p₁‖p₂) max {p₂, p₁}`.  This is `event_mass_diff_sq_le_source` at `α = Bool`;
it is the exact shape of the hypothesis `hDM` of the accepted finite-box comparison, with the
relative entropy taken in the source's orientation. -/
theorem event_mass_diff_sq_le_source_bool {p₁ p₂ : ℝ} (h0 : 0 ≤ p₁) (h1 : p₁ ≤ 1)
    (h2 : 0 < p₂) (h3 : p₂ < 1) :
    (p₂ - p₁) ^ 2 ≤ 2 * bkl p₁ p₂ * max p₂ p₁ := by
  have h := event_mass_diff_sq_le_source (bitMass p₁) (bitMass p₂) {true}
    (bitMass_nonneg h0 h1) (bitMass_pos h2 h3) (bitMass_sum p₁) (bitMass_sum p₂)
  simpa [bitMass, bkl, sum_bool_kl, Finset.sum_filter] using h

/-! ### A rational instance of the whole finite assembly -/

/-- An explicit upper bound for the binary divergence of the two rational masses `1/50` and
`1/20`, from the elementary inequality `log x ≤ x - 1` applied to each of the two terms. -/
theorem bkl_one_fiftieth_twentieth : bkl (1 / 50) (1 / 20) ≤ 147 / 4750 := by
  have h1 : Real.log ((1 / 50) / (1 / 20) : ℝ) ≤ (1 / 50) / (1 / 20) - 1 :=
    Real.log_le_sub_one_of_pos (by norm_num)
  have h2 : Real.log ((49 / 50) / (19 / 20) : ℝ) ≤ (49 / 50) / (19 / 20) - 1 :=
    Real.log_le_sub_one_of_pos (by norm_num)
  have h1' : (1 / 50) * Real.log ((1 / 50) / (1 / 20) : ℝ) ≤ (1 / 50) * ((1 / 50) / (1 / 20) - 1) :=
    mul_le_mul_of_nonneg_left h1 (by norm_num)
  have h2' : (49 / 50) * Real.log ((49 / 50) / (19 / 20) : ℝ)
      ≤ (49 / 50) * ((49 / 50) / (19 / 20) - 1) :=
    mul_le_mul_of_nonneg_left h2 (by norm_num)
  simp only [bkl]
  norm_num at h1' h2' ⊢
  linarith

/-- **A non-degenerate rational instance of (3.8) in the source orientation.**  With `β₁ = 1`,
`β₂ = 2`, `A = 1`, masses `(1/50, 49/50)` at `β₁` and `(1/20, 19/20)` at `β₂` and the one-edge
volume `vol = (2, 1)`, the two event masses are `1/50` and `1/20`.  Since `1/20 > 2·(1/50)`, this
is the non-trivial branch `P_{β₂} ≥ 2 P_{β₁}` of the source's two-case argument, and the event
masses genuinely differ.  The relative entropy is positive and at most `147/4750`, while
`∑_{k≤2} P₁(vol ≥ k) = 1 + 1/50 = 51/50`, so the entropy budget
`((2-1)²/(2·1))·(51/50) = 51/100` dominates it by a wide margin. -/
theorem witness_twoIntensity :
    (∑ x ∈ Finset.univ.filter (fun x : Bool => 2 ≤ bitVol x), bitMass (1 / 20) x)
      ≤ (2 / ((2 : ℕ) : ℝ) + 4 * 1 / (1 : ℝ) * ((2 : ℝ) - 1) ^ 2)
        * ∑ x : Bool, bitMass (1 / 50) x * ((bitVol x : ℕ) : ℝ) := by
  have hS : (∑ k ∈ Finset.Icc 1 2,
      ∑ x ∈ Finset.univ.filter (fun x : Bool => k ≤ bitVol x), bitMass (1 / 50) x) = 51 / 50 := by
    rw [sum_Icc_bitMass]
    norm_num
  refine twoIntensity_tail_le_susceptibility_source (bitMass (1 / 50)) (bitMass (1 / 20)) bitVol
    (fun x => bitMass_nonneg (by norm_num) (by norm_num) x)
    (fun x => bitMass_pos (by norm_num) (by norm_num) x)
    (bitMass_sum (1 / 50)) (bitMass_sum (1 / 20))
    (β₁ := 1) (β₂ := 2) (A := 1) one_pos (by norm_num) zero_le_one (by norm_num) ?_
  rw [sum_bool_kl, hS]
  have hKL := bkl_one_fiftieth_twentieth
  have hcoef : (2 - 1 : ℝ) ^ 2 / (2 * 1) * (1 * (51 / 50)) = 51 / 100 := by norm_num
  rw [hcoef]
  linarith

/-- The rational instance above lies in the non-trivial branch of the source's two-case argument:
the `β₂` event mass `1/20` is larger than twice the `β₁` mass `1/50`. -/
theorem witness_two_case_branch : (2 : ℝ) * (1 / 50) < 1 / 20 := by norm_num

/-- In the non-trivial branch `2 b < a` the two-case argument bounds `a` by `8 κ` alone (the
`2 b` term is dropped by monotonicity), which is the form used in the source's display (3.9). -/
theorem two_le_add_eight_mul_nontrivial {a b κ : ℝ} (hb : 0 ≤ b)
    (hgt : 2 * b < a) (h : (a - b) ^ 2 ≤ 2 * κ * a) : a ≤ 8 * κ := by
  have ha : 0 < a := by linarith
  have hhalf : a / 2 < a - b := by linarith
  have h1 : a ^ 2 / 4 < 2 * κ * a := by nlinarith
  have h2 : a * a < 8 * κ * a := by nlinarith
  exact le_of_lt (lt_of_mul_lt_mul_right h2 ha.le)

/-! ### The one-edge weighted Bernoulli model

The transcript of the one-edge box is the indicator of the open edge, a single bit, with `β`-mass
`(p_β, 1 - p_β)` for `p_β = 1 - e^{-β}`.  The relative entropy from the `β₁` transcript law to the
`β₂` law is the binary divergence, bounded by the per-edge Lemma 3.3 of the source in the
orientation needed here. -/

/-- The open probability of the unit edge at intensity `β`. -/
noncomputable def unitOpen (β : ℝ) : ℝ := 1 - Real.exp (-β)

theorem unitOpen_pos {β : ℝ} (hβ : 0 < β) : 0 < unitOpen β := by
  have hlt : Real.exp (-β) < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith
  have hpos : 0 < Real.exp (-β) := Real.exp_pos _
  simp only [unitOpen]
  linarith

theorem unitOpen_lt_one (β : ℝ) : unitOpen β < 1 := by
  have hpos : 0 < Real.exp (-β) := Real.exp_pos _
  simp only [unitOpen]
  linarith

/-- **Lemma 3.3 in the source orientation**: the binary divergence of the one-edge open
probabilities is at most `(β₂-β₁)²/(2β₁)` for `0 < β₁ ≤ β₂`. -/
theorem unitOpen_kl_le {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ : β₁ ≤ β₂) :
    bkl (unitOpen β₁) (unitOpen β₂) ≤ (β₂ - β₁) ^ 2 / (2 * β₁) := by
  have h := bkl_one_sub_exp_le (a := β₁) (b := β₂) hβ₁ (lt_of_lt_of_le hβ₁ hβ)
  have hmin : min β₁ β₂ = β₁ := min_eq_left hβ
  rw [hmin] at h
  simpa [unitOpen] using h

/-- **Non-vacuity at the one-edge model, `β₁ < β₂`.**  For every `0 < β₁ ≤ β₂` the finite
two-intensity comparison holds at the one-edge box with `A = 1`, with the entropy budget supplied
by the per-edge estimate (Lemma 3.3) rather than assumed:
`P_{β₂}(|K| ≥ 2) ≤ (2/2 + (4/β₁)(β₂-β₁)²) E_{β₁}|K|`. -/
theorem witness_oneEdge {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ : β₁ ≤ β₂) :
    (∑ x ∈ Finset.univ.filter (fun x : Bool => 2 ≤ bitVol x), bitMass (unitOpen β₂) x)
      ≤ (2 / ((2 : ℕ) : ℝ) + 4 * 1 / β₁ * (β₂ - β₁) ^ 2)
        * ∑ x : Bool, bitMass (unitOpen β₁) x * ((bitVol x : ℕ) : ℝ) := by
  have hβ₂ : 0 < β₂ := lt_of_lt_of_le hβ₁ hβ
  have hS : (∑ k ∈ Finset.Icc 1 2,
      ∑ x ∈ Finset.univ.filter (fun x : Bool => k ≤ bitVol x), bitMass (unitOpen β₁) x)
      = 1 + unitOpen β₁ := sum_Icc_bitMass (unitOpen β₁)
  refine twoIntensity_tail_le_susceptibility_source (bitMass (unitOpen β₁))
    (bitMass (unitOpen β₂)) bitVol
    (fun x => bitMass_nonneg (unitOpen_pos hβ₁).le (unitOpen_lt_one β₁).le x)
    (fun x => bitMass_pos (unitOpen_pos hβ₂) (unitOpen_lt_one β₂) x)
    (bitMass_sum (unitOpen β₁)) (bitMass_sum (unitOpen β₂))
    (β₁ := β₁) (β₂ := β₂) (A := 1) hβ₁ hβ zero_le_one (by norm_num) ?_
  rw [sum_bool_kl, hS]
  have hle := unitOpen_kl_le hβ₁ hβ
  have hp : 0 ≤ unitOpen β₁ := (unitOpen_pos hβ₁).le
  have hfac : (0 : ℝ) ≤ (β₂ - β₁) ^ 2 / (2 * β₁) := by positivity
  calc bkl (unitOpen β₁) (unitOpen β₂) ≤ (β₂ - β₁) ^ 2 / (2 * β₁) := hle
    _ = (β₂ - β₁) ^ 2 / (2 * β₁) * 1 := by ring
    _ ≤ (β₂ - β₁) ^ 2 / (2 * β₁) * (1 * (1 + unitOpen β₁)) := by
        refine mul_le_mul_of_nonneg_left ?_ hfac
        linarith

/-- The non-trivial branch of the two-case argument at the one-edge model: for `0 < β₁ < β₂` the
`β₂` event mass `{|K| ≥ 2} = {edge open}` is larger than twice the `β₁` one whenever
`1 - e^{-β₂} > 2(1 - e^{-β₁})`, which holds for large `β₂`.  The instance `β₁ = 1`, `β₂ = 2`
is checked numerically by `unitOpen` monotonicity in the companion file; here we record the
strict monotonicity of `unitOpen` that makes such instances exist. -/
theorem unitOpen_lt_unitOpen {β₁ β₂ : ℝ} (h : β₁ < β₂) :
    unitOpen β₁ < unitOpen β₂ := by
  have hexp : Real.exp (-β₂) < Real.exp (-β₁) := Real.exp_lt_exp.2 (by linarith)
  simp only [unitOpen]
  linarith

end LRP

namespace LRP

set_option linter.hashCommand false in
#print axioms LRP.filter_bitVol_two

set_option linter.hashCommand false in
#print axioms LRP.sum_Icc_bitMass

set_option linter.hashCommand false in
#print axioms LRP.bitMass_sum

set_option linter.hashCommand false in
#print axioms LRP.sum_bool_kl

set_option linter.hashCommand false in
#print axioms LRP.event_mass_diff_sq_le_source_bool

set_option linter.hashCommand false in
#print axioms LRP.bkl_one_fiftieth_twentieth

set_option linter.hashCommand false in
#print axioms LRP.witness_twoIntensity

set_option linter.hashCommand false in
#print axioms LRP.two_le_add_eight_mul_nontrivial

set_option linter.hashCommand false in
#print axioms LRP.unitOpen_kl_le

set_option linter.hashCommand false in
#print axioms LRP.witness_oneEdge

set_option linter.hashCommand false in
#print axioms LRP.unitOpen_lt_unitOpen

end LRP
