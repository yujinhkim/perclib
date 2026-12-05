/-
Integrated from member packet `smx9gn1vj/m7` after coordinator source review
and independent strict compilation. The full member-relative source mapping is
retained in this batch's integration documentation. This is PARTIAL support,
not a FULL numbered-row promotion.
-/
/-
Weighted Hölder comparison for the directional moments in Lemma I.5.18.

This module proves the finite-moment part of the first inequality in display
(I.5.28), at the actual normalized cutoff law.  If `A_j` is the cutoff
`2j`-directional moment, then

  `A_1^(n+1) ≤ A_(n+1) * A_0^n`.

Consequently `A_0 * (A_1 / A_0)^(n+1) ≤ A_(n+1)` when `A_0 > 0`.
The proof is Hölder's inequality for the exact cutoff two-point weighted sums;
it uses no volume-moment asymptotic and no finite-window replacement of the
cutoff law.  This is a component of I.5.18, not the asymptotic ODE itself.
-/

module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I518.Defs
public import Mathlib.Analysis.MeanInequalities

/-! Hölder comparisons for the exact directional moments of the cutoff law.  The
main results realize the first inequality of source display (I.5.28), without
asserting the subsequent asymptotic estimate or the I.5.18 moment ODE. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open scoped Topology

namespace PercLib.CriticalLRP.I518

/-- Finiteness of the zeroth and `(n+1)`-st weighted moments gives finiteness of
the first weighted moment.  The elementary pointwise input is
`a ≤ 1 + a^(n+1)` for `a ≥ 0`. -/
theorem summable_weighted_first_of_summable {ι : Type*} (w a : ι → ℝ) (n : ℕ)
    (hw : ∀ i, 0 ≤ w i) (ha : ∀ i, 0 ≤ a i)
    (hzero : Summable w) (htop : Summable fun i => w i * a i ^ (n + 1)) :
    Summable fun i => w i * a i := by
  apply Summable.of_nonneg_of_le (f := fun i => w i + w i * a i ^ (n + 1))
  · intro i
    exact mul_nonneg (hw i) (ha i)
  · intro i
    have hai : a i ≤ 1 + a i ^ (n + 1) := by
      by_cases hi : a i ≤ 1
      · exact hi.trans (le_add_of_nonneg_right (pow_nonneg (ha i) (n + 1)))
      · have hi' : 1 ≤ a i := (not_le.mp hi).le
        have hp : a i ^ 1 ≤ a i ^ (n + 1) :=
          pow_le_pow_right₀ hi' (Nat.succ_le_succ (Nat.zero_le n))
        simpa using hp.trans (le_add_of_nonneg_left zero_le_one)
    calc
      w i * a i ≤ w i * (1 + a i ^ (n + 1)) :=
        mul_le_mul_of_nonneg_left hai (hw i)
      _ = w i + w i * a i ^ (n + 1) := by ring
  · exact hzero.add htop

/-- Infinite weighted Hölder inequality, with summability of the product sum as
an explicit conclusion-level input. -/
theorem tsum_weighted_first_le_holder {ι : Type*} (w a : ι → ℝ) {q : ℝ}
    (hq : 1 ≤ q) (hw : ∀ i, 0 ≤ w i) (ha : ∀ i, 0 ≤ a i)
    (hzero : Summable w) (htop : Summable fun i => w i * a i ^ q)
    (hone : Summable fun i => w i * a i) :
    (∑' i, w i * a i) ≤
      (∑' i, w i) ^ (1 - q⁻¹) * (∑' i, w i * a i ^ q) ^ q⁻¹ := by
  apply hone.tsum_le_of_sum_le
  intro s
  have hqw : 0 ≤ 1 - q⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hq)
  have hqinv : 0 ≤ q⁻¹ := inv_nonneg.mpr (zero_le_one.trans hq)
  calc
    (∑ i ∈ s, w i * a i) ≤
        (∑ i ∈ s, w i) ^ (1 - q⁻¹) * (∑ i ∈ s, w i * a i ^ q) ^ q⁻¹ :=
      Real.inner_le_weight_mul_Lp_of_nonneg s hq w a hw ha
    _ ≤ (∑' i, w i) ^ (1 - q⁻¹) * (∑' i, w i * a i ^ q) ^ q⁻¹ := by
      apply mul_le_mul
      · exact Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => hw i)
          (hzero.sum_le_tsum s fun i _ => hw i) hqw
      · exact Real.rpow_le_rpow
          (Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (Real.rpow_nonneg (ha i) q))
          (htop.sum_le_tsum s fun i _ => mul_nonneg (hw i) (Real.rpow_nonneg (ha i) q))
          hqinv
      · exact Real.rpow_nonneg
          (Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (Real.rpow_nonneg (ha i) q)) q⁻¹
      · exact Real.rpow_nonneg (tsum_nonneg hw) (1 - q⁻¹)

/-- The power form of weighted Hölder comparison for arbitrary integer order. -/
theorem tsum_weighted_first_pow_le {ι : Type*} (w a : ι → ℝ) (n : ℕ)
    (hw : ∀ i, 0 ≤ w i) (ha : ∀ i, 0 ≤ a i)
    (hzero : Summable w) (htop : Summable fun i => w i * a i ^ (n + 1)) :
    (∑' i, w i * a i) ^ (n + 1) ≤
      (∑' i, w i * a i ^ (n + 1)) * (∑' i, w i) ^ n := by
  have hq : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  have hq0 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have htop' : Summable fun i => w i * a i ^ (((n + 1 : ℕ) : ℝ)) := by
    simpa only [Real.rpow_natCast] using htop
  have hone : Summable fun i => w i * a i :=
    summable_weighted_first_of_summable w a n hw ha hzero htop
  have h := tsum_weighted_first_le_holder w a hq hw ha hzero htop' hone
  have hnonneg : 0 ≤ ∑' i, w i * a i :=
    tsum_nonneg fun i => mul_nonneg (hw i) (ha i)
  have hpow := pow_le_pow_left₀ hnonneg h (n + 1)
  have hexponent :
      (1 - (((n + 1 : ℕ) : ℝ))⁻¹) * (((n + 1 : ℕ) : ℝ)) = (n : ℝ) := by
    rw [sub_mul, one_mul, inv_mul_cancel₀ hq0]
    push_cast
    ring
  have hroot :
      ((∑' i, w i) ^ (1 - (((n + 1 : ℕ) : ℝ))⁻¹)) ^ (n + 1) =
        (∑' i, w i) ^ n := by
    rw [← Real.rpow_mul_natCast (tsum_nonneg hw), hexponent, Real.rpow_natCast]
  rw [mul_pow, hroot, Real.rpow_inv_natCast_pow
    (tsum_nonneg fun i => mul_nonneg (hw i) (Real.rpow_nonneg (ha i) _))
    (Nat.succ_ne_zero n)] at hpow
  simpa only [Real.rpow_natCast, mul_comm] using hpow

namespace SourceModelData

open PercLib.CriticalLRP.Orchestration
open PercLib.CriticalLRP.Orchestration.M2

/-- At the actual cutoff law, the `(n+1)`-st directional moment dominates the
corresponding power of the first directional moment.  This is exactly the
finite-moment inequality preceding the asymptotic lower bound in (I.5.28). -/
theorem higherMoment_first_pow_le (M : SourceModelData) (n : ℕ) (r : ℝ)
    (u : Fin M.d → ℝ) (hzero : M.cutMoment 1 r ≠ ⊤)
    (htop : displacementMoment M (n + 1) r u ≠ ⊤) :
    (higherMoment M 1 r u) ^ (n + 1) ≤
      higherMoment M (n + 1) r u * (higherMoment M 0 r u) ^ n := by
  let w : M.V → ℝ := fun y => cutTwoPoint M r y
  let a : M.V → ℝ := fun y => (dot (toVec y) u) ^ 2
  have hw : ∀ y, 0 ≤ w y := fun y => cutTwoPoint_nonneg M r y
  have ha : ∀ y, 0 ≤ a y := fun y => sq_nonneg _
  have hzero' : Summable w := by
    have h := hzero
    rw [cutMoment_one_eq_tsum M r] at h
    exact ENNReal.summable_toReal h
  have htop' : Summable fun y => w y * a y ^ (n + 1) := by
    have h := htop
    rw [displacementMoment_eq_tsum M (n + 1) r u] at h
    have hs := ENNReal.summable_toReal h
    apply hs.congr
    intro y
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_two_mul_nonneg (n + 1)),
      w, a, cutTwoPoint]
    rw [pow_mul]
    exact mul_comm _ _
  have hmain := tsum_weighted_first_pow_le w a n hw ha hzero' htop'
  have hzero_eq : higherMoment M 0 r u = ∑' y, w y := by
    unfold higherMoment
    rw [displacementMoment_toReal_eq_tsum M 0 r u]
    apply tsum_congr
    intro y
    simp [w]
  have hone_eq : higherMoment M 1 r u = ∑' y, w y * a y := by
    unfold higherMoment
    rw [displacementMoment_toReal_eq_tsum M 1 r u]
    apply tsum_congr
    intro y
    simp only [mul_one, w, a]
    exact mul_comm _ _
  have htop_eq : higherMoment M (n + 1) r u = ∑' y, w y * a y ^ (n + 1) := by
    unfold higherMoment
    rw [displacementMoment_toReal_eq_tsum M (n + 1) r u]
    apply tsum_congr
    intro y
    simp only [w, a]
    rw [pow_mul]
    exact mul_comm _ _
  rw [hzero_eq, hone_eq, htop_eq]
  exact hmain

/-- The normalized form of `higherMoment_first_pow_le`, valid whenever the
zeroth directional moment is positive as well as finite. -/
theorem normalized_higherMoment_le (M : SourceModelData) (n : ℕ) (r : ℝ)
    (u : Fin M.d → ℝ) (hzero : M.cutMoment 1 r ≠ ⊤)
    (htop : displacementMoment M (n + 1) r u ≠ ⊤)
    (hpos : 0 < higherMoment M 0 r u) :
    (higherMoment M 1 r u / higherMoment M 0 r u) ^ (n + 1) *
        higherMoment M 0 r u ≤ higherMoment M (n + 1) r u := by
  have h := higherMoment_first_pow_le M n r u hzero htop
  rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (pow_pos hpos (n + 1))]
  calc
    (higherMoment M 1 r u) ^ (n + 1) * higherMoment M 0 r u ≤
        (higherMoment M (n + 1) r u * (higherMoment M 0 r u) ^ n) *
          higherMoment M 0 r u := mul_le_mul_of_nonneg_right h hpos.le
    _ = higherMoment M (n + 1) r u * (higherMoment M 0 r u) ^ (n + 1) := by
      rw [pow_succ]
      ring

end SourceModelData
end PercLib.CriticalLRP.I518

set_option linter.hashCommand false

#print axioms PercLib.CriticalLRP.I518.summable_weighted_first_of_summable
#print axioms PercLib.CriticalLRP.I518.tsum_weighted_first_le_holder
#print axioms PercLib.CriticalLRP.I518.tsum_weighted_first_pow_le
#print axioms PercLib.CriticalLRP.I518.SourceModelData.higherMoment_first_pow_le
#print axioms PercLib.CriticalLRP.I518.SourceModelData.normalized_higherMoment_le
