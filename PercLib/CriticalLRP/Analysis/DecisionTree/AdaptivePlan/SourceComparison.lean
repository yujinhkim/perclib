/-
Copyright (c) 2026 PercLib contributors. Released under Apache 2.0.
-/
module

public import PercLib.CriticalLRP.Analysis.RelativeEntropy.EventComparison
public import PercLib.CriticalLRP.Analysis.DecisionTree.AdaptivePlan.StreamKLLimit
public import PercLib.CriticalLRP.Analysis.DecisionTree.AdaptivePlan.NonnegKL
public import PercLib.CriticalLRP.Analysis.DecisionTree.Revealment.BudgetFibre

/-!
# The two-intensity comparison of the source's Theorem 3.1, assembled

Source: T. Hutchcroft, arXiv:2106.06400v3, pp. 16--19, display (3.1) and the constant of
Theorem 1.3.

Display (3.1) of the source compares the laws at two intensities `β₁`, `β₂` on a *measurable
event* `A`:

  |P_{β₁}(A) - P_{β₂}(A)|²
    ≤ (|β₁ - β₂|² / min{β₁,β₂}) · max{P_{β₁}(A), P_{β₂}(A)} · ∑_e J_e Rev_{β₁}(T,e).

The repository had the pieces separately (the finite-depth chain estimate
`klStream_le_budget_of_nonneg`, the depth-infinite passage `klDiv_streamLaw_le_iSup`, and the
event comparison `KLBern.abs_sub_le_of_klDiv_le`) but no theorem of the shape above.  This file
supplies the assembly, with

* the **infinite** revealed weight `∑'_e ofReal (J e) * μ_{β₁}(⋃ k, RevSet T k e)` as the third
  factor, obtained from the finite-depth sums by monotone measure union (no summability of `J`
  and no bounded stopping time is assumed);
* the **extended** case separated: the two-sided statement is proved in `ℝ≥0∞`, where an
  infinite revealed weight makes the right-hand side `⊤` and the comparison vacuous
  (`rhs_eq_top_of_pos`); the real-valued form is the corollary for *finite* revealed weight
  (`source_event_comparison_finite`);
* the exact coefficient arithmetic: `2 * ((β₂-β₁)²/(2β₁)) = (β₂-β₁)²/β₁` (the `2` of the
  two-point Pinsker cancels the `1/2` of the chain estimate) and
  `(β₂-β₁)²/β₁ = |β₁-β₂|²/min{β₁,β₂}` when `β₁ ≤ β₂`, with the symmetric case
  `β₂ ≤ β₁` handled by swapping the two laws (`source_event_comparison_min`).

The only hypotheses on the model are `Countable V`, `hJ : ∀ e, 0 ≤ J e` (nonnegative weights,
zero-weight edges allowed), `0 < β₁`, `0 < β₂`, and `NonRepeating T`.  No positivity of `J`, no
halting hypothesis and no summability of `∑_e J_e` are used.

Nothing here asserts the paper's `4A/β₁` constant of Theorem 1.3: that needs the cluster-tail
bound on `∑_e J_e Rev`, which is not proved in this file.  See the closing section.
-/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.style.longLine false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace LRP.SourceComparison

open LRP.ClusterReplay.AdaptiveSequence

/-! ## 1. The scalar coefficient of (3.1)

The first identity cancels the `2` of `KLBern.abs_sub_le_of_klDiv_le` against the `1/2` in
`(β₂-β₁)²/(2β₁)`; the second identifies `(β₂-β₁)²/β₁` with the source's
`|β₁-β₂|²/min{β₁,β₂}` in the orientation `β₁ ≤ β₂`.  This is where the units are fixed: `β₁` is
in the denominator, matching (3.1), and the third factor carries the weight `J_e` times a
*probability* `Rev`, so the right-hand side has the units of a squared probability. -/

theorem two_mul_div_two {x m : ℝ} : 2 * (x / (2 * m)) = x / m := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · field_simp

theorem two_mul_coef {β₁ β₂ : ℝ} :
    2 * ((β₂ - β₁) ^ 2 / (2 * β₁)) = (β₂ - β₁) ^ 2 / β₁ :=
  two_mul_div_two

theorem sq_sub_eq_abs_sq (a b : ℝ) : (b - a) ^ 2 = |a - b| ^ 2 := by
  rw [abs_sub_comm, sq_abs]

theorem sq_sub_swap (a b : ℝ) : (b - a) ^ 2 = (a - b) ^ 2 := by ring

theorem coef_eq_min {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂) :
    (β₂ - β₁) ^ 2 / (2 * β₁) = |β₁ - β₂| ^ 2 / (2 * min β₁ β₂) := by
  rw [min_eq_left hβ, sq_sub_eq_abs_sq]

theorem coef_div_eq_min {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂) :
    (β₂ - β₁) ^ 2 / β₁ = |β₁ - β₂| ^ 2 / min β₁ β₂ := by
  rw [min_eq_left hβ, sq_sub_eq_abs_sq]

/-- The same identity on the side of the extended nonnegative reals: the `2` of the two-point
Pinsker, as an `ℝ≥0∞` factor, turns the chain-estimate coefficient into the source's. -/
theorem two_mul_ofReal_div_two (c m : ℝ) :
    (2 : ℝ≥0∞) * ENNReal.ofReal (c / (2 * m)) = ENNReal.ofReal (c / m) := by
  have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) := by norm_num
  rw [h2, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), two_mul_div_two]

/-- With infinite revealed weight the third factor of (3.1) is `⊤`, and when both event
probabilities are positive so is the whole right-hand side: the displayed inequality then
carries no information.  This is the case the source's argument cannot reach. -/
theorem rhs_eq_top_of_pos {c m : ℝ} (hc : 0 < c) (hm : 0 < m) :
    ENNReal.ofReal c * ENNReal.ofReal m * (⊤ : ℝ≥0∞) = ⊤ := by
  have h1 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.2 hc).ne'
  have h2 : ENNReal.ofReal m ≠ 0 := (ENNReal.ofReal_pos.2 hm).ne'
  rw [mul_assoc, ENNReal.mul_top h2, ENNReal.mul_top h1]

/-! ## 2. The extended all-time revealed weight

The source's factor `∑_e J_e Rev_{β₁}(T,e)` is the extended sum over the *infinite*-time
revealment sets `⋃ k, RevSet T k e`.  The finite-depth budget of the chain estimate is the same
sum with `RevSet T n e`, and the passage from `n` to all times is monotone measure union — no
summability hypothesis, and no replacement of the infinite weight by a finite-cut one. -/

section Revealed

variable {V : Type*} [Countable V]

omit [Countable V] in
theorem tsum_revSet_le_allTime {J : Sym2 V → ℝ} {hJ : ∀ e, 0 ≤ J e} {β : ℝ≥0}
    (T : LRP.Tree.DecisionTree (Sym2 V)) (n : ℕ) :
    (∑' e : Sym2 V, ENNReal.ofReal (J e) *
        PercLib.CriticalLRP.longRangeMeasure J hJ β (LRP.Window.RevSet T n e))
      ≤ ∑' e : Sym2 V, ENNReal.ofReal (J e) *
          PercLib.CriticalLRP.longRangeMeasure J hJ β (⋃ k, LRP.Window.RevSet T k e) := by
  refine ENNReal.tsum_le_tsum fun e => ?_
  exact mul_le_mul_right
    (measure_mono (Set.subset_iUnion (fun k => LRP.Window.RevSet T k e) n)) _

end Revealed

/-! ## 3. The depth-infinite divergence bound in extended revealed-weight form -/

section KL

variable {V : Type*} [Countable V]

theorem klDiv_streamLaw_le_revealed {J : Sym2 V → ℝ} {hJ : ∀ e, 0 ≤ J e}
    (T : LRP.Tree.DecisionTree (Sym2 V)) (hNR : LRP.Tree.NonRepeating T)
    {β₁ β₂ : ℝ≥0} (hβ₁ : 0 < (β₁ : ℝ)) (hβ : β₁ ≤ β₂) {Rev : ℝ≥0∞}
    (hRev : ∀ n : ℕ, (∑' e : Sym2 V, ENNReal.ofReal (J e) *
        PercLib.CriticalLRP.longRangeMeasure J hJ β₁ (LRP.Window.RevSet T n e)) ≤ Rev) :
    InformationTheory.klDiv
        (StreamLaw.streamLaw (PercLib.CriticalLRP.bernoulliEdgeProb J hJ β₁) T)
        (StreamLaw.streamLaw (PercLib.CriticalLRP.bernoulliEdgeProb J hJ β₂) T)
      ≤ ENNReal.ofReal (((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 / (2 * (β₁ : ℝ))) * Rev := by
  have hβ₂ : 0 < (β₂ : ℝ) := lt_of_lt_of_le hβ₁ (by exact_mod_cast hβ)
  refine (StreamKLLimit.klDiv_streamLaw_le_iSup T
    (StreamKL.freshAlong_of_nonRepeating hNR) hβ₁ hβ₂).trans ?_
  refine iSup_le fun n => ?_
  exact (StreamKL.ofReal_klStream_le_revealment_of_nonneg T hNR J hJ hβ₁ hβ n).trans
    (mul_le_mul_right (hRev n) _)

/-- **The depth-infinite divergence bound with the all-time revealed weight.**  No hypothesis on
the summability of `J`, no halting hypothesis, and the value `⊤` is allowed. -/
theorem klDiv_streamLaw_le_revealedAllTime {J : Sym2 V → ℝ} {hJ : ∀ e, 0 ≤ J e}
    (T : LRP.Tree.DecisionTree (Sym2 V)) (hNR : LRP.Tree.NonRepeating T)
    {β₁ β₂ : ℝ≥0} (hβ₁ : 0 < (β₁ : ℝ)) (hβ : β₁ ≤ β₂) :
    InformationTheory.klDiv
        (StreamLaw.streamLaw (PercLib.CriticalLRP.bernoulliEdgeProb J hJ β₁) T)
        (StreamLaw.streamLaw (PercLib.CriticalLRP.bernoulliEdgeProb J hJ β₂) T)
      ≤ ENNReal.ofReal (((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 / (2 * (β₁ : ℝ))) *
          ∑' e : Sym2 V, ENNReal.ofReal (J e) *
            PercLib.CriticalLRP.longRangeMeasure J hJ β₁ (⋃ k, LRP.Window.RevSet T k e) :=
  klDiv_streamLaw_le_revealed T hNR hβ₁ hβ fun n => tsum_revSet_le_allTime T n

end KL

/-! ## 4. Event comparison from an extended divergence bound -/

section Event

variable {α : Type*} [MeasurableSpace α]

/-- **Generalised Pinsker with the `max` event probability, extended-valued.**  From
`klDiv P Q ≤ C` for an arbitrary `C : ℝ≥0∞`,

  (P(s) - Q(s))²  ≤  2 · max{P(s), Q(s)} · C.

The case `C = ⊤` is *not* an extra hypothesis: it is the branch in which the right-hand side is
`⊤` and the inequality is trivial (this is exactly the "infinite revealed weight" case of (3.1),
unless both probabilities vanish, which is also covered).  When `C ≠ ⊤` this is
`KLBern.abs_sub_le_of_klDiv_le`. -/
theorem ofReal_sq_sub_le_of_klDiv_le (P Q : Measure α) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {s : Set α} (hs : MeasurableSet s) {C : ℝ≥0∞}
    (hkl : InformationTheory.klDiv P Q ≤ C) :
    ENNReal.ofReal (((P s).toReal - (Q s).toReal) ^ 2) ≤
      2 * ENNReal.ofReal (max (P s).toReal (Q s).toReal) * C := by
  rcases eq_or_ne C ⊤ with hC | hC
  · rcases eq_or_lt_of_le (show (0 : ℝ) ≤ max (P s).toReal (Q s).toReal from
      le_trans ENNReal.toReal_nonneg (le_max_right _ _)) with hm0 | hmpos
    · have hP0 : (P s).toReal = 0 := by
        refine le_antisymm ?_ ENNReal.toReal_nonneg
        rw [hm0]
        exact le_max_left _ _
      have hQ0 : (Q s).toReal = 0 := by
        refine le_antisymm ?_ ENNReal.toReal_nonneg
        rw [hm0]
        exact le_max_right _ _
      simp [hP0, hQ0]
    · have hRHS : 2 * ENNReal.ofReal (max (P s).toReal (Q s).toReal) * C = ⊤ := by
        rw [hC, mul_assoc,
          ENNReal.mul_top (ENNReal.ofReal_pos.2 hmpos).ne',
          ENNReal.mul_top (by norm_num : (2 : ℝ≥0∞) ≠ 0)]
      rw [hRHS]
      exact le_top
  · rw [← ENNReal.ofReal_toReal hC] at hkl ⊢
    have h := KLBern.abs_sub_le_of_klDiv_le P Q hs ENNReal.toReal_nonneg hkl
    refine (ENNReal.ofReal_le_ofReal h).trans_eq ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_toReal hC]
    norm_num

end Event

/-! ## 5. The comparison of (3.1)

`P_β` is the law of the adaptive answer stream of `T` under the Bernoulli edge measure of
intensity `β`, so `P_β(A)` is defined for a measurable `A ⊆ (ℕ → Option Bool)` — the event is
read off the *whole* infinite answer stream, not a finite prefix.  No halting hypothesis, no
positivity of `J` and no summability of `∑_e J_e` appear. -/

section Comparison

variable {V : Type*} [Countable V]

/-- **The two-intensity comparison of (3.1) with an arbitrary extended majorant `Rev` for the
revealed weight.**  The statement is in `ℝ≥0∞`; `Rev = ⊤` makes the right-hand side `⊤`. -/
theorem source_event_comparison_of_revealed {J : Sym2 V → ℝ} {hJ : ∀ e, 0 ≤ J e}
    (T : LRP.Tree.DecisionTree (Sym2 V)) (hNR : LRP.Tree.NonRepeating T)
    {β₁ β₂ : ℝ≥0} (hβ₁ : 0 < (β₁ : ℝ)) (hβ : β₁ ≤ β₂)
    {A : Set (ℕ → Option Bool)} (hA : MeasurableSet A) {Rev : ℝ≥0∞}
    (hRev : ∀ n : ℕ, (∑' e : Sym2 V, ENNReal.ofReal (J e) *
        PercLib.CriticalLRP.longRangeMeasure J hJ β₁ (LRP.Window.RevSet T n e)) ≤ Rev) :
    ENNReal.ofReal ((((StreamLaw.streamLaw (PercLib.CriticalLRP.bernoulliEdgeProb J hJ β₁) T)
          A).toReal -
        ((StreamLaw.streamLaw (PercLib.CriticalLRP.bernoulliEdgeProb J hJ β₂) T) A).toReal) ^ 2)
      ≤ ENNReal.ofReal (((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 / (β₁ : ℝ)) *
          ENNReal.ofReal
            (max ((StreamLaw.streamLaw (PercLib.CriticalLRP.bernoulliEdgeProb J hJ β₁) T) A).toReal
              ((StreamLaw.streamLaw (PercLib.CriticalLRP.bernoulliEdgeProb J hJ β₂) T) A).toReal) *
          Rev := by
  letI : IsProbabilityMeasure
      (StreamLaw.streamLaw (PercLib.CriticalLRP.bernoulliEdgeProb J hJ β₁) T) :=
    ⟨StreamLaw.streamLaw_univ _ T⟩
  letI : IsProbabilityMeasure
      (StreamLaw.streamLaw (PercLib.CriticalLRP.bernoulliEdgeProb J hJ β₂) T) :=
    ⟨StreamLaw.streamLaw_univ _ T⟩
  have hkl := klDiv_streamLaw_le_revealed T hNR hβ₁ hβ hRev
  have h := ofReal_sq_sub_le_of_klDiv_le _ _ hA hkl
  refine h.trans ?_
  have hgrp : 2 * ENNReal.ofReal
        (max ((StreamLaw.streamLaw (PercLib.CriticalLRP.bernoulliEdgeProb J hJ β₁) T) A).toReal
          ((StreamLaw.streamLaw (PercLib.CriticalLRP.bernoulliEdgeProb J hJ β₂) T) A).toReal) *
      (ENNReal.ofReal (((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 / (2 * (β₁ : ℝ))) * Rev)
      = (2 * ENNReal.ofReal (((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 / (2 * (β₁ : ℝ)))) *
          ENNReal.ofReal
            (max ((StreamLaw.streamLaw (PercLib.CriticalLRP.bernoulliEdgeProb J hJ β₁) T) A).toReal
              ((StreamLaw.streamLaw (PercLib.CriticalLRP.bernoulliEdgeProb J hJ β₂) T) A).toReal) *
          Rev := by ring
  rw [hgrp, two_mul_ofReal_div_two]

/-- **The two-intensity comparison of (3.1), all-time revealed weight.**  The right-hand side is
the source's, with the third factor the *infinite*-time revealment weight. -/
theorem source_event_comparison {J : Sym2 V → ℝ} {hJ : ∀ e, 0 ≤ J e}
    (T : LRP.Tree.DecisionTree (Sym2 V)) (hNR : LRP.Tree.NonRepeating T)
    {β₁ β₂ : ℝ≥0} (hβ₁ : 0 < (β₁ : ℝ)) (hβ : β₁ ≤ β₂)
    {A : Set (ℕ → Option Bool)} (hA : MeasurableSet A) :
    ENNReal.ofReal ((((StreamLaw.streamLaw (PercLib.CriticalLRP.bernoulliEdgeProb J hJ β₁) T)
          A).toReal -
        ((StreamLaw.streamLaw (PercLib.CriticalLRP.bernoulliEdgeProb J hJ β₂) T) A).toReal) ^ 2)
      ≤ ENNReal.ofReal (((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 / (β₁ : ℝ)) *
          ENNReal.ofReal
            (max ((StreamLaw.streamLaw (PercLib.CriticalLRP.bernoulliEdgeProb J hJ β₁) T) A).toReal
              ((StreamLaw.streamLaw (PercLib.CriticalLRP.bernoulliEdgeProb J hJ β₂) T) A).toReal) *
          ∑' e : Sym2 V, ENNReal.ofReal (J e) *
            PercLib.CriticalLRP.longRangeMeasure J hJ β₁ (⋃ k, LRP.Window.RevSet T k e) :=
  source_event_comparison_of_revealed T hNR hβ₁ hβ hA fun n => tsum_revSet_le_allTime T n

/-- **The real-valued form of (3.1), finite revealed weight.**  This is the informative case:
`hRev` is the only finiteness input, and it is a property of the model at `β₁`, not of the
intensities. -/
theorem source_event_comparison_finite {J : Sym2 V → ℝ} {hJ : ∀ e, 0 ≤ J e}
    (T : LRP.Tree.DecisionTree (Sym2 V)) (hNR : LRP.Tree.NonRepeating T)
    {β₁ β₂ : ℝ≥0} (hβ₁ : 0 < (β₁ : ℝ)) (hβ : β₁ ≤ β₂)
    {A : Set (ℕ → Option Bool)} (hA : MeasurableSet A)
    (hRev : (∑' e : Sym2 V, ENNReal.ofReal (J e) *
        PercLib.CriticalLRP.longRangeMeasure J hJ β₁ (⋃ k, LRP.Window.RevSet T k e)) ≠ ⊤) :
    (((StreamLaw.streamLaw (PercLib.CriticalLRP.bernoulliEdgeProb J hJ β₁) T) A).toReal -
        ((StreamLaw.streamLaw (PercLib.CriticalLRP.bernoulliEdgeProb J hJ β₂) T) A).toReal) ^ 2
      ≤ ((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 / (β₁ : ℝ) *
          max ((StreamLaw.streamLaw (PercLib.CriticalLRP.bernoulliEdgeProb J hJ β₁) T) A).toReal
            ((StreamLaw.streamLaw (PercLib.CriticalLRP.bernoulliEdgeProb J hJ β₂) T) A).toReal *
          (∑' e : Sym2 V, ENNReal.ofReal (J e) *
            PercLib.CriticalLRP.longRangeMeasure J hJ β₁ (⋃ k, LRP.Window.RevSet T k e)).toReal := by
  have htop : ENNReal.ofReal (((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 / (β₁ : ℝ)) *
      ENNReal.ofReal
        (max ((StreamLaw.streamLaw (PercLib.CriticalLRP.bernoulliEdgeProb J hJ β₁) T) A).toReal
          ((StreamLaw.streamLaw (PercLib.CriticalLRP.bernoulliEdgeProb J hJ β₂) T) A).toReal) *
      (∑' e : Sym2 V, ENNReal.ofReal (J e) *
        PercLib.CriticalLRP.longRangeMeasure J hJ β₁ (⋃ k, LRP.Window.RevSet T k e)) ≠ ⊤ := by
    refine ENNReal.mul_ne_top ?_ hRev
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have h := ENNReal.toReal_mono htop (source_event_comparison T hNR hβ₁ hβ hA)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _),
    ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (le_trans ENNReal.toReal_nonneg (le_max_right _ _))] at h

/-- **The two-intensity comparison of (3.1) with the source's `|β₁-β₂|²/min{β₁,β₂}` coefficient
and no order hypothesis.**  The third factor is the revealed weight computed at the intensity
`min β₁ β₂`, i.e. at the *lower* of the two — that is where the `1/β` of the coefficient is
evaluated, exactly as in the source. -/
theorem source_event_comparison_min {J : Sym2 V → ℝ} {hJ : ∀ e, 0 ≤ J e}
    (T : LRP.Tree.DecisionTree (Sym2 V)) (hNR : LRP.Tree.NonRepeating T)
    {β₁ β₂ : ℝ≥0} (hβ₁ : 0 < (β₁ : ℝ)) (hβ₂ : 0 < (β₂ : ℝ))
    {A : Set (ℕ → Option Bool)} (hA : MeasurableSet A) :
    ENNReal.ofReal ((((StreamLaw.streamLaw (PercLib.CriticalLRP.bernoulliEdgeProb J hJ β₁) T)
          A).toReal -
        ((StreamLaw.streamLaw (PercLib.CriticalLRP.bernoulliEdgeProb J hJ β₂) T) A).toReal) ^ 2)
      ≤ ENNReal.ofReal (|(β₁ : ℝ) - (β₂ : ℝ)| ^ 2 / min (β₁ : ℝ) (β₂ : ℝ)) *
          ENNReal.ofReal
            (max ((StreamLaw.streamLaw (PercLib.CriticalLRP.bernoulliEdgeProb J hJ β₁) T) A).toReal
              ((StreamLaw.streamLaw (PercLib.CriticalLRP.bernoulliEdgeProb J hJ β₂) T) A).toReal) *
          (∑' e : Sym2 V, ENNReal.ofReal (J e) *
            PercLib.CriticalLRP.longRangeMeasure J hJ (min β₁ β₂)
              (⋃ k, LRP.Window.RevSet T k e)) := by
  by_cases h : β₁ ≤ β₂
  · have hle : (β₁ : ℝ) ≤ (β₂ : ℝ) := by exact_mod_cast h
    rw [min_eq_left h, min_eq_left hle, ← sq_sub_eq_abs_sq]
    exact source_event_comparison T hNR hβ₁ h hA
  · have hle : (β₂ : ℝ) ≤ (β₁ : ℝ) := by
      exact_mod_cast le_of_lt (not_le.1 h)
    rw [min_eq_right (le_of_lt (not_le.1 h)), min_eq_right hle, sq_abs]
    have hswap := source_event_comparison (J := J) (hJ := hJ) (β₁ := β₂) (β₂ := β₁) T hNR hβ₂
      (le_of_lt (not_le.1 h)) hA
    rw [max_comm
      ((StreamLaw.streamLaw (PercLib.CriticalLRP.bernoulliEdgeProb J hJ β₂) T) A).toReal
      ((StreamLaw.streamLaw (PercLib.CriticalLRP.bernoulliEdgeProb J hJ β₁) T) A).toReal] at hswap
    have hlhs : (((StreamLaw.streamLaw
          (PercLib.CriticalLRP.bernoulliEdgeProb J hJ β₂) T) A).toReal -
        ((StreamLaw.streamLaw (PercLib.CriticalLRP.bernoulliEdgeProb J hJ β₁) T) A).toReal) ^ 2
        = (((StreamLaw.streamLaw
            (PercLib.CriticalLRP.bernoulliEdgeProb J hJ β₁) T) A).toReal -
          ((StreamLaw.streamLaw (PercLib.CriticalLRP.bernoulliEdgeProb J hJ β₂) T) A).toReal) ^ 2 :=
      by ring
    rw [hlhs] at hswap
    exact hswap

end Comparison

/-! ## 5a. The interface for a model event computed by the tree

The source applies (3.1) to a Borel event `A ⊆ {0,1}^E` that the tree `T` *Borel-computes*: the
answer stream decides membership.  In the present formulation that is exactly the statement that
the model event is the preimage under `streamMap T` of a measurable set of answer streams, and the
comparison then applies verbatim.  Note what this does and does not say: `Measure.map_apply` is an
*identity*, so no information is lost.  A comparison of the two *configuration-space* laws
`longRangeMeasure J hJ β` themselves cannot be obtained this way, and indeed is false in general,
because the data processing inequality goes the other way
(`klDiv (μ.map f) (ν.map f) ≤ klDiv μ ν`): the answer stream is a coarsening of the configuration.
This is precisely why the source needs the Borel-computability hypothesis and not merely
measurability of `A`. -/

section Preimage

variable {V : Type*} [Countable V]

/-- **The comparison of (3.1) for a model event that the tree computes.**  If the model event is
`streamMap T ⁻¹' A` for a measurable `A` on the answer streams, then its `β₁`- and `β₂`-masses
satisfy the source's inequality — with no further hypothesis on the event. -/
theorem source_event_comparison_replayEvent {J : Sym2 V → ℝ} {hJ : ∀ e, 0 ≤ J e}
    (T : LRP.Tree.DecisionTree (Sym2 V)) (hNR : LRP.Tree.NonRepeating T)
    {β₁ β₂ : ℝ≥0} (hβ₁ : 0 < (β₁ : ℝ)) (hβ : β₁ ≤ β₂)
    {A : Set (ℕ → Option Bool)} (hA : MeasurableSet A) :
    ENNReal.ofReal ((((PercLib.CriticalLRP.longRangeMeasure J hJ β₁)
          (StreamLaw.streamMap T ⁻¹' A)).toReal -
        ((PercLib.CriticalLRP.longRangeMeasure J hJ β₂)
          (StreamLaw.streamMap T ⁻¹' A)).toReal) ^ 2)
      ≤ ENNReal.ofReal (((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 / (β₁ : ℝ)) *
          ENNReal.ofReal
            (max ((PercLib.CriticalLRP.longRangeMeasure J hJ β₁)
                (StreamLaw.streamMap T ⁻¹' A)).toReal
              ((PercLib.CriticalLRP.longRangeMeasure J hJ β₂)
                (StreamLaw.streamMap T ⁻¹' A)).toReal) *
          ∑' e : Sym2 V, ENNReal.ofReal (J e) *
            PercLib.CriticalLRP.longRangeMeasure J hJ β₁ (⋃ k, LRP.Window.RevSet T k e) := by
  have h := source_event_comparison (J := J) (hJ := hJ) T hNR hβ₁ hβ hA
  simp only [StreamLaw.streamLaw, PercLib.CriticalLRP.longRangeMeasure,
    Measure.map_apply (StreamLaw.measurable_streamMap T) hA] at h ⊢
  exact h

end Preimage

/-! ## 5b. The arithmetic step from (3.1) to the `4` of Theorem 1.3

The source derives Theorem 1.3 from (3.1) by a two-case split: if `P_{β₂}(A) ≤ 2 P_{β₁}(A)` there
is nothing to prove, and otherwise `|P_{β₂}(A) - P_{β₁}(A)| ≥ P_{β₂}(A)/2`, which turns the
*quadratic* comparison into a *linear* bound `P_{β₂}(A) ≤ 4 · coefficient · Σ_e J_e Rev` — this is
where the constant `4` of `4A/β₁` comes from.  The lemma below isolates exactly that step; it is
pure real arithmetic and says nothing about the model.  It does **not** supply the model bound on
`Σ_e J_e Rev` (that is the cluster-tail step). -/

theorem le_two_mul_add_four_mul {p q C S : ℝ} (hp : 0 ≤ p) (hC : 0 ≤ C) (hS : 0 ≤ S)
    (h : (q - p) ^ 2 ≤ C * max p q * S) :
    q ≤ 2 * p + 4 * C * S := by
  have hCS : 0 ≤ C * S := mul_nonneg hC hS
  by_cases hq : q ≤ 2 * p
  · nlinarith
  · have h2p : 2 * p < q := not_le.1 hq
    have hpq : p < q := by linarith
    have hqpos : 0 < q := by linarith
    rw [max_eq_right (le_of_lt hpq)] at h
    have hsq : q ^ 2 / 4 ≤ (q - p) ^ 2 := by nlinarith
    have h2 : q * (q / 4) ≤ q * (C * S) := by
      calc q * (q / 4) = q ^ 2 / 4 := by ring
        _ ≤ C * q * S := le_trans hsq h
        _ = q * (C * S) := by ring
    have h3 : q / 4 ≤ C * S := le_of_mul_le_mul_left h2 hqpos
    linarith

/-! ## 5c. When is the revealed weight finite, and a non-vacuity witness

The real-valued form of (3.1) needs the revealed weight at the lower intensity to be finite.  The
sufficient condition proved here is the natural one: a finite *total* edge weight.  It shows the
statement is not vacuous, and it is the only place where anything like a summability hypothesis
enters — the source's own normalisation gives `A < ∞` per vertex, hence a finite total inside any
finite cluster.

The second result is a consistency check of the mechanism: at equal intensities the comparison
must say that the two event probabilities *coincide*, and it does. -/

section FiniteRevealed

variable {V : Type*} [Countable V]

omit [Countable V] in
/-- **The all-time revealed weight is at most the total edge weight.** -/
theorem revealedAllTime_le_tsum {J : Sym2 V → ℝ} {hJ : ∀ e, 0 ≤ J e} {β : ℝ≥0}
    (T : LRP.Tree.DecisionTree (Sym2 V)) :
    (∑' e : Sym2 V, ENNReal.ofReal (J e) *
        PercLib.CriticalLRP.longRangeMeasure J hJ β (⋃ k, LRP.Window.RevSet T k e))
      ≤ ∑' e : Sym2 V, ENNReal.ofReal (J e) := by
  refine ENNReal.tsum_le_tsum fun e => ?_
  calc ENNReal.ofReal (J e) *
        PercLib.CriticalLRP.longRangeMeasure J hJ β (⋃ k, LRP.Window.RevSet T k e)
      ≤ ENNReal.ofReal (J e) * 1 := by
        refine mul_le_mul_right ?_ _
        rw [← measure_univ
          (μ := PercLib.CriticalLRP.longRangeMeasure J hJ β)]
        exact measure_mono (Set.subset_univ _)
    _ = ENNReal.ofReal (J e) := mul_one _

omit [Countable V] in
/-- A finite total edge weight makes the revealed weight finite. -/
theorem revealedAllTime_ne_top_of_tsum_ne_top {J : Sym2 V → ℝ} {hJ : ∀ e, 0 ≤ J e}
    {β : ℝ≥0} (T : LRP.Tree.DecisionTree (Sym2 V))
    (hsum : (∑' e : Sym2 V, ENNReal.ofReal (J e)) ≠ ⊤) :
    (∑' e : Sym2 V, ENNReal.ofReal (J e) *
        PercLib.CriticalLRP.longRangeMeasure J hJ β (⋃ k, LRP.Window.RevSet T k e)) ≠ ⊤ :=
  ne_top_of_le_ne_top hsum (revealedAllTime_le_tsum T)

/-- **The real-valued comparison of (3.1) without any revealed-weight hypothesis**: a finite total
edge weight suffices, and the third factor may be replaced by that total. -/
theorem source_event_comparison_finite_of_tsum {J : Sym2 V → ℝ} {hJ : ∀ e, 0 ≤ J e}
    (T : LRP.Tree.DecisionTree (Sym2 V)) (hNR : LRP.Tree.NonRepeating T)
    {β₁ β₂ : ℝ≥0} (hβ₁ : 0 < (β₁ : ℝ)) (hβ : β₁ ≤ β₂)
    {A : Set (ℕ → Option Bool)} (hA : MeasurableSet A)
    (hsum : (∑' e : Sym2 V, ENNReal.ofReal (J e)) ≠ ⊤) :
    (((StreamLaw.streamLaw (PercLib.CriticalLRP.bernoulliEdgeProb J hJ β₁) T) A).toReal -
        ((StreamLaw.streamLaw (PercLib.CriticalLRP.bernoulliEdgeProb J hJ β₂) T) A).toReal) ^ 2
      ≤ ((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 / (β₁ : ℝ) *
          max ((StreamLaw.streamLaw (PercLib.CriticalLRP.bernoulliEdgeProb J hJ β₁) T) A).toReal
            ((StreamLaw.streamLaw (PercLib.CriticalLRP.bernoulliEdgeProb J hJ β₂) T) A).toReal *
          (∑' e : Sym2 V, ENNReal.ofReal (J e)).toReal := by
  have hmain := source_event_comparison_finite (hJ := hJ) T hNR hβ₁ hβ hA
    (revealedAllTime_ne_top_of_tsum_ne_top (hJ := hJ) T hsum)
  have hle : (∑' e : Sym2 V, ENNReal.ofReal (J e) *
        PercLib.CriticalLRP.longRangeMeasure J hJ β₁ (⋃ k, LRP.Window.RevSet T k e)).toReal
      ≤ (∑' e : Sym2 V, ENNReal.ofReal (J e)).toReal :=
    ENNReal.toReal_mono hsum (revealedAllTime_le_tsum (hJ := hJ) T)
  refine hmain.trans (mul_le_mul_of_nonneg_left hle ?_)
  positivity

/-- **A non-vacuity witness: the all-closed kernel.**  With `J ≡ 0` the total weight is finite
(and `0`), so the real comparison applies, and its right-hand side is `0`: every measurable event
of the answer stream has the same probability at the two intensities.  This shows that the
hypotheses of `source_event_comparison_finite_of_tsum` are simultaneously satisfiable and that the
mechanism returns the true answer in a case where the answer is known. -/
theorem streamLaw_event_toReal_eq_of_zero_kernel {V : Type*} [Countable V]
    (T : LRP.Tree.DecisionTree (Sym2 V)) (hNR : LRP.Tree.NonRepeating T)
    {β₁ β₂ : ℝ≥0} (hβ₁ : 0 < (β₁ : ℝ)) (hβ : β₁ ≤ β₂)
    {A : Set (ℕ → Option Bool)} (hA : MeasurableSet A) :
    ((StreamLaw.streamLaw
        (PercLib.CriticalLRP.bernoulliEdgeProb (fun _ => (0 : ℝ)) (fun _ => le_refl 0) β₁) T)
        A).toReal
      = ((StreamLaw.streamLaw
        (PercLib.CriticalLRP.bernoulliEdgeProb (fun _ => (0 : ℝ)) (fun _ => le_refl 0) β₂) T)
        A).toReal := by
  have hsum : (∑' e : Sym2 V, ENNReal.ofReal ((fun _ => (0 : ℝ)) e)) ≠ ⊤ := by
    simp
  have h := source_event_comparison_finite_of_tsum (J := fun _ => (0 : ℝ))
    (hJ := fun _ => le_refl 0) T hNR hβ₁ hβ hA hsum
  have hzero : (∑' e : Sym2 V, ENNReal.ofReal ((fun _ => (0 : ℝ)) e)).toReal = 0 := by
    simp
  rw [hzero, mul_zero] at h
  have hsq : (((StreamLaw.streamLaw
        (PercLib.CriticalLRP.bernoulliEdgeProb (fun _ => (0 : ℝ)) (fun _ => le_refl 0) β₁) T)
        A).toReal -
      ((StreamLaw.streamLaw
        (PercLib.CriticalLRP.bernoulliEdgeProb (fun _ => (0 : ℝ)) (fun _ => le_refl 0) β₂) T)
        A).toReal) ^ 2 = 0 := by
    refine le_antisymm h (sq_nonneg _)
  exact sub_eq_zero.1 ((pow_eq_zero_iff (n := 2) (by norm_num)).1 hsq)

/-- **The linear consequence of (3.1) with the source's constant `4`.**  This is the form in which
Theorem 1.3 consumes the comparison (the source's display (3.8)/(3.9)): the *quadratic*
comparison implies

  P_{β₂}(A)  ≤  2 P_{β₁}(A) + 4 · (|β₁-β₂|²/β₁) · (revealed weight).

The `4` is the source's, and comes from `le_two_mul_add_four_mul`, not from the analytic input.
What is still missing for Theorem 1.3 is the *model* bound on the revealed weight
(`∑_e J_e Rev ≤ E_{β₁}[|K| ∧ n]`); this lemma does not supply it. -/
theorem source_event_comparison_linear {J : Sym2 V → ℝ} {hJ : ∀ e, 0 ≤ J e}
    (T : LRP.Tree.DecisionTree (Sym2 V)) (hNR : LRP.Tree.NonRepeating T)
    {β₁ β₂ : ℝ≥0} (hβ₁ : 0 < (β₁ : ℝ)) (hβ : β₁ ≤ β₂)
    {A : Set (ℕ → Option Bool)} (hA : MeasurableSet A)
    (hRev : (∑' e : Sym2 V, ENNReal.ofReal (J e) *
        PercLib.CriticalLRP.longRangeMeasure J hJ β₁ (⋃ k, LRP.Window.RevSet T k e)) ≠ ⊤) :
    ((StreamLaw.streamLaw (PercLib.CriticalLRP.bernoulliEdgeProb J hJ β₂) T) A).toReal
      ≤ 2 * ((StreamLaw.streamLaw (PercLib.CriticalLRP.bernoulliEdgeProb J hJ β₁) T) A).toReal +
        4 * (((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 / (β₁ : ℝ)) *
          (∑' e : Sym2 V, ENNReal.ofReal (J e) *
            PercLib.CriticalLRP.longRangeMeasure J hJ β₁ (⋃ k, LRP.Window.RevSet T k e)).toReal := by
  have hcomp := source_event_comparison_finite (J := J) (hJ := hJ) T hNR hβ₁ hβ hA hRev
  have hsq : (((StreamLaw.streamLaw (PercLib.CriticalLRP.bernoulliEdgeProb J hJ β₂) T) A).toReal -
        ((StreamLaw.streamLaw (PercLib.CriticalLRP.bernoulliEdgeProb J hJ β₁) T) A).toReal) ^ 2
      ≤ ((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 / (β₁ : ℝ) *
          max ((StreamLaw.streamLaw (PercLib.CriticalLRP.bernoulliEdgeProb J hJ β₁) T) A).toReal
            ((StreamLaw.streamLaw (PercLib.CriticalLRP.bernoulliEdgeProb J hJ β₂) T) A).toReal *
          (∑' e : Sym2 V, ENNReal.ofReal (J e) *
            PercLib.CriticalLRP.longRangeMeasure J hJ β₁ (⋃ k, LRP.Window.RevSet T k e)).toReal := by
    rw [sq_sub_swap]
    exact hcomp
  exact le_two_mul_add_four_mul ENNReal.toReal_nonneg (by positivity) ENNReal.toReal_nonneg hsq

end FiniteRevealed

/-! ## 6. What is *not* claimed, and the remaining model hypothesis

* **The `4A/β₁` constant of Theorem 1.3 is not derived here.**  It requires bounding the third
  factor `∑_e J_e Rev_{β₁}(T,e)` by `A · (cluster tail)`, with `A` the common positive incident
  total of the source model; that is a statement about the model, not about the comparison, and
  it is not proved in this file.  The constant produced here is exactly the source's
  `|β₁-β₂|²/min{β₁,β₂}`; the factor `4A/β₁` is what remains after that bound.
* **The only model hypotheses kept in the statements** besides `NonRepeating T` are
  `hJ : ∀ e, 0 ≤ J e` and — for the real-valued form — the finiteness `hRev ≠ ⊤` of the
  all-time revealed weight at the lower intensity.  Nothing else, in particular no bound on
  `∑_e J_e` and no halting hypothesis, is assumed.
* The comparison is between `P_{β₁}(A)` and `P_{β₂}(A)` for a measurable event `A` of the
  answer stream, which is the source's `P_β(A)` after the model's event is read on the stream.
  A model event that is only known to be Borel-computable on the cluster needs the separate
  transport `model_lawTailAt_eq_streamLaw`; that transport is not redone here.
-/

set_option linter.hashCommand false in
#print axioms LRP.SourceComparison.two_mul_coef

set_option linter.hashCommand false in
#print axioms LRP.SourceComparison.coef_div_eq_min

set_option linter.hashCommand false in
#print axioms LRP.SourceComparison.tsum_revSet_le_allTime

set_option linter.hashCommand false in
#print axioms LRP.SourceComparison.klDiv_streamLaw_le_revealed

set_option linter.hashCommand false in
#print axioms LRP.SourceComparison.klDiv_streamLaw_le_revealedAllTime

set_option linter.hashCommand false in
#print axioms LRP.SourceComparison.ofReal_sq_sub_le_of_klDiv_le

set_option linter.hashCommand false in
#print axioms LRP.SourceComparison.source_event_comparison_of_revealed

set_option linter.hashCommand false in
#print axioms LRP.SourceComparison.source_event_comparison

set_option linter.hashCommand false in
#print axioms LRP.SourceComparison.source_event_comparison_finite

set_option linter.hashCommand false in
#print axioms LRP.SourceComparison.source_event_comparison_min

set_option linter.hashCommand false in
#print axioms LRP.SourceComparison.revealedAllTime_le_tsum

set_option linter.hashCommand false in
#print axioms LRP.SourceComparison.revealedAllTime_ne_top_of_tsum_ne_top

set_option linter.hashCommand false in
#print axioms LRP.SourceComparison.source_event_comparison_finite_of_tsum

set_option linter.hashCommand false in
#print axioms LRP.SourceComparison.source_event_comparison_replayEvent

set_option linter.hashCommand false in
#print axioms LRP.SourceComparison.le_two_mul_add_four_mul

set_option linter.hashCommand false in
#print axioms LRP.SourceComparison.source_event_comparison_linear

set_option linter.hashCommand false in
#print axioms LRP.SourceComparison.streamLaw_event_toReal_eq_of_zero_kernel

end LRP.SourceComparison
