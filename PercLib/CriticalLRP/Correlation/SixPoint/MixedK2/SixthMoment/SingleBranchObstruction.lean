/-
Source-fidelity audit of the auxiliary single-branch `p = 6, k = 2` cover in
Hutchcroft, *Critical long-range percolation I*, arXiv:2508.18807v1, Lemma I.4.16.

The production `SixthMoment/HubOne.lean` file leaves `SixCoverOne` unproved and
explicitly does not decide the root-first tuple `(0,3,3,3,3,3)` on the six-cycle.
This file decides that literal auxiliary premise: it is false for every family of
945 leaf labellings at the homogeneous step profile with opening probability
`1/256`. One hub and five two-point factors give the uniform bound
`6 * 32 * θ^6`, whereas the sixfold event at that tuple has probability at least
`θ^3`.

This refutes only the auxiliary single-branch cover, on a nearest-neighbour
six-cycle. It does not refute the source's generalized tree-graph inequality,
any actual sixfold moment bound, or the positive long-range lattice family.
The fully collapsed tuple is different: production proves that the single-branch
cover survives there (`sixCoverOne_collapsed`).
-/
module

public import PercLib.CriticalLRP.Correlation.SixPoint.MixedK2.SixthMoment.HubOne

/-!
# A refutation of the auxiliary single-branch sixth-moment cover

The root-first tuple on the homogeneous six-cycle rules out the auxiliary `SixCoverOne`
predicate for every 945-labelling family. Five factor bounds contrast with the three-edge cylinder
lower bound. This decides only an auxiliary proof route, not Lemma I.4.16 or its lattice model.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped ENNReal NNReal BigOperators
open PercLib.Percolation.Bond
open PercLib.Probability

namespace PercLib.CriticalLRP.TreeExpansion.HubK2SixCounterexample

open PercLib.CriticalLRP.Counterexample.Cycle6
open PercLib.CriticalLRP.TreeExpansion.FivePoint
open PercLib.CriticalLRP.TreeExpansion.HubK2

/-- A single-branch integrand is bounded by `2^5 θ^6` whenever the sum of its
five cyclic-distance exponents is at least six. -/
theorem hubOne_le_gen (θ : unitInterval) (hθ : unitInterval.toNNReal θ ≤ 1)
    {a b d e f g c : ZMod 6}
    (hE : 6 ≤ max (cdist a c) (cdist b c) + max (cdist d c) (cdist e c)
      + cdist f c + cdist g c + cdist 0 c) :
    hubOne (stepProfile θ) (0 : ZMod 6) a b d e f g c
      ≤ 32 * (unitInterval.toNNReal θ : ℝ≥0∞) ^ 6 := by
  set ee : ℝ≥0∞ := (unitInterval.toNNReal θ : ℝ≥0∞) with hee
  have hpow : ee ^ (max (cdist a c) (cdist b c) + max (cdist d c) (cdist e c)
      + cdist f c + cdist g c + cdist 0 c) ≤ ee ^ 6 := by
    refine pow_le_pow_right_of_le_one' ?_ hE
    rw [hee]
    simpa using hθ
  have h1 : jointP (stepProfile θ) a b c ≤ 2 * ee ^ max (cdist a c) (cdist b c) :=
    jointP_le_gen θ hθ a b c
  have h2 : jointP (stepProfile θ) d e c ≤ 2 * ee ^ max (cdist d c) (cdist e c) :=
    jointP_le_gen θ hθ d e c
  have h3 : tau (stepProfile θ) f c ≤ 2 * ee ^ cdist f c := tau_le_gen θ hθ f c
  have h4 : tau (stepProfile θ) g c ≤ 2 * ee ^ cdist g c := tau_le_gen θ hθ g c
  have h5 : tau (stepProfile θ) 0 c ≤ 2 * ee ^ cdist 0 c := tau_le_gen θ hθ 0 c
  calc hubOne (stepProfile θ) (0 : ZMod 6) a b d e f g c
      ≤ ((2 * ee ^ max (cdist a c) (cdist b c)) *
          (2 * ee ^ max (cdist d c) (cdist e c))) *
          (((2 * ee ^ cdist f c) * (2 * ee ^ cdist g c)) * (2 * ee ^ cdist 0 c)) := by
        unfold hubOne
        gcongr
    _ = 32 * ee ^ (max (cdist a c) (cdist b c) + max (cdist d c) (cdist e c)
          + cdist f c + cdist g c + cdist 0 c) := by
        rw [pow_add, pow_add, pow_add, pow_add]
        ring
    _ ≤ 32 * ee ^ 6 := mul_le_mul' le_rfl hpow

/-- At the root-first leaf vector, the five exponents of the single-branch shape
sum to at least six for every labelling and every branch vertex. -/
theorem expOne_ite (i : Fin 6) (c : ZMod 6) :
    6 ≤ max (cdist (L0 i 0) c) (cdist (L0 i 1) c)
      + max (cdist (L0 i 2) c) (cdist (L0 i 3) c)
      + cdist (L0 i 4) c + cdist (L0 i 5) c + cdist 0 c := by
  have k := cdist_zero_three c
  fin_cases i <;>
    simp only [L0, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.reduceEq, ↓reduceIte] <;>
    omega

/-- Every single-branch slot at the root-first degenerate tuple is at most
`6 * 32 * θ^6` at `θ = 1/256`. -/
theorem slotOne_le256 (σ : Equiv.Perm (Fin 6)) :
    slotOne (stepProfile theta256) σ (0 : ZMod 6) leaves6
      ≤ 6 * (32 * ((1 / 256 : ℝ≥0) : ℝ≥0∞) ^ 6) := by
  obtain ⟨i, hi⟩ := σ.surjective 0
  have hL : ∀ j : Fin 6, leaves6 (σ j) = L0 i j := by
    intro j
    rw [leaves6_eq, L0]
    by_cases hj : j = i
    · rw [hj, hi]
      simp
    · have hne : σ j ≠ 0 := fun hh => hj (σ.injective (by rw [hh, hi]))
      rw [ite_neg_eq hne, ite_neg_eq hj]
  simp only [slotOne]
  rw [hL 0, hL 1, hL 2, hL 3, hL 4, hL 5]
  calc ∑' c : ZMod 6,
        hubOne (stepProfile theta256) (0 : ZMod 6)
          (L0 i 0) (L0 i 1) (L0 i 2) (L0 i 3) (L0 i 4) (L0 i 5) c
      ≤ ∑' _c : ZMod 6, (32 * ((1 / 256 : ℝ≥0) : ℝ≥0∞) ^ 6) :=
        ENNReal.tsum_le_tsum fun c => by
          simpa only [toNNReal_theta256] using
            hubOne_le_gen theta256 theta256_le_one (expOne_ite i c)
    _ = 6 * (32 * ((1 / 256 : ℝ≥0) : ℝ≥0∞) ^ 6) := by
        rw [tsum_zmod6_const]

/-- The numerical comparison at `945` shapes: the total single-branch upper bound
is strictly smaller than the event's `θ^3` lower bound. -/
theorem numOne_lt :
    (945 : ℝ≥0∞) * (6 * (32 * ((1 / 256 : ℝ≥0) : ℝ≥0∞) ^ 6))
      < ((1 / 256 : ℝ≥0) : ℝ≥0∞) ^ 3 := by
  have hnn : (945 : ℝ≥0) * (6 * (32 * (1 / 256 : ℝ≥0) ^ 6))
      < (1 / 256 : ℝ≥0) ^ 3 := by
    rw [← NNReal.coe_lt_coe]
    push_cast
    norm_num
  have hcoe : ((945 : ℝ≥0) * (6 * (32 * ((1 / 256 : ℝ≥0)) ^ 6)) : ℝ≥0∞)
      < (((1 / 256 : ℝ≥0) ^ 3 : ℝ≥0) : ℝ≥0∞) := ENNReal.coe_lt_coe.2 hnn
  calc (945 : ℝ≥0∞) * (6 * (32 * ((1 / 256 : ℝ≥0) : ℝ≥0∞) ^ 6))
      = ((945 : ℝ≥0) * (6 * (32 * (1 / 256 : ℝ≥0) ^ 6)) : ℝ≥0∞) := by
          push_cast
          ring
    _ < (((1 / 256 : ℝ≥0) ^ 3 : ℝ≥0) : ℝ≥0∞) := hcoe
    _ = ((1 / 256 : ℝ≥0) : ℝ≥0∞) ^ 3 := by push_cast; ring

/-- **The auxiliary single-branch `p = 6, k = 2` cover is false** at the
root-first degenerate tuple on the homogeneous nearest-neighbour six-cycle with
`θ = 1/256`, for every family of `945` leaf labellings.

This is a refutation of `SixCoverOne`, not of Lemma I.4.16 or its lattice model. -/
theorem sixCoverOne_false256 (pat : Fin 945 → Equiv.Perm (Fin 6)) :
    ¬ SixCoverOne (stepProfile theta256) (0 : ZMod 6) pat := by
  intro h
  have hlow : ((1 / 256 : ℝ≥0) : ℝ≥0∞) ^ 3
      ≤ law (stepProfile theta256) (sixConnSet (0 : ZMod 6) 0 3 3 3 3 3) := by
    rw [sixConnSet_degenerate]
    exact eps_cube_le_law_conn_three256
  have hcover := h 0 3 3 3 3 3
  have hhigh : (∑' t : Fin 945,
      slotOne (stepProfile theta256) (pat t) (0 : ZMod 6) ![0, 3, 3, 3, 3, 3])
      ≤ (945 : ℝ≥0∞) * (6 * (32 * ((1 / 256 : ℝ≥0) : ℝ≥0∞) ^ 6)) := by
    have hstep : (∑' t : Fin 945,
        slotOne (stepProfile theta256) (pat t) (0 : ZMod 6) ![0, 3, 3, 3, 3, 3])
        ≤ ∑' _t : Fin 945, (6 * (32 * ((1 / 256 : ℝ≥0) : ℝ≥0∞) ^ 6)) :=
      ENNReal.tsum_le_tsum fun t => slotOne_le256 (pat t)
    simpa only [tsum_fin945_const] using hstep
  have hchain : ((1 / 256 : ℝ≥0) : ℝ≥0∞) ^ 3
      ≤ (945 : ℝ≥0∞) * (6 * (32 * ((1 / 256 : ℝ≥0) : ℝ≥0∞) ^ 6)) :=
    hlow.trans (hcover.trans hhigh)
  exact absurd hchain (not_le.2 numOne_lt)

end PercLib.CriticalLRP.TreeExpansion.HubK2SixCounterexample

set_option linter.hashCommand false

#print axioms PercLib.CriticalLRP.TreeExpansion.HubK2SixCounterexample.hubOne_le_gen
#print axioms PercLib.CriticalLRP.TreeExpansion.HubK2SixCounterexample.expOne_ite
#print axioms PercLib.CriticalLRP.TreeExpansion.HubK2SixCounterexample.slotOne_le256
#print axioms PercLib.CriticalLRP.TreeExpansion.HubK2SixCounterexample.numOne_lt
#print axioms PercLib.CriticalLRP.TreeExpansion.HubK2SixCounterexample.sixCoverOne_false256
