/-
Independent source-fidelity audit of Hutchcroft Lemma I.4.17.

Read-only against production `.scratch/critical-lrp-orchestration` at
`02feb43807cc159ad3ae2fb37bae8b8dfab7a480` (with its integrated, uncommitted modules).

This file proves two separate things:

* the common-basepoint, two-sided ENNReal form for positive natural indices p,q, with the
  explicit production coefficients and meanVol at the common basepoint;
* the literally-all-natural-indices reading is false already at p=q=0, for arbitrary
  nonnegative integer coefficients, because the displayed sum is empty while the diagonal
  moment gap is one.

No definitions and no modifications to production.
-/
module

public import PercLib.CriticalLRP.Correlation.I417.Composition.Models
public import PercLib.CriticalLRP.Correlation.I417.General.QZeroStar.Main

open MeasureTheory Measure ProbabilityTheory unitInterval
open PercLib.Percolation.Bond
open scoped ENNReal NNReal BigOperators

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.style.longLine false
set_option linter.hashCommand false

@[expose] public section

namespace PercLib.CriticalLRP.I417IndependentAudit

open PercLib.CriticalLRP

variable {V : Type*} [Countable V] [DecidableEq V]

/-- The production polynomial is literally the source normal form, with natural (hence
nonnegative integer) coefficients and `T^L(x,y)` in the source orientation. -/
theorem markedGapPoly_eq_source_normal_form (π : Sym2 V → unitInterval) (p q : ℕ)
    (χ : ℝ≥0∞) (x y : V) :
    I417SummedClose.markedGapPoly π p q χ x y =
      ∑ L ∈ Finset.Icc 3 (p + q + 1),
        (I417SummedClose.composedCoeff p q L : ℝ≥0∞) *
          I417Base.iterPow (fun a b => (edgeMeasure π) (connSet a b)) L x y *
            χ ^ (2 * p + 2 * q + 1 - L) := by
  rw [I417SummedClose.markedGapPoly]
  refine Finset.sum_congr rfl fun L _ => ?_
  ring

/-- **Positive-index source form, independently assembled.**  On a genuinely
vertex-transitive independent bond model, the two cluster moments are evaluated at one common
basepoint `o`; the excluded moment is the actual one-copy disconnected moment at `x,y`.  The first
conjunct is the nontruncated form of nonnegativity.  The second has the explicit finite
natural-number coefficients `composedCoeff`, and uses `meanVol π o`, not a root-dependent
surrogate.

The assumptions `1 ≤ p` and `1 ≤ q` are kept visible: they are not discharged by the printed
lemma, whose immediate text contains no explicit quantifier for p,q. -/
theorem two_sided_basepoint_of_transitive (π : Sym2 V → unitInterval)
    (hπ : ∀ e, π e < 1) (o x y : V)
    (htrans : ∀ v : V, ∃ g : V ≃ V,
      (∀ e : Sym2 V, π (Sym2.map g e) = π e) ∧ g o = v)
    {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    I417A.rawDiff π x y p q ≤
        (∫⁻ ω, Percolation.cardFun (cluster ω o) ^ p ∂(edgeMeasure π)) *
          (∫⁻ ω, Percolation.cardFun (cluster ω o) ^ q ∂(edgeMeasure π)) ∧
      (∫⁻ ω, Percolation.cardFun (cluster ω o) ^ p ∂(edgeMeasure π)) *
          (∫⁻ ω, Percolation.cardFun (cluster ω o) ^ q ∂(edgeMeasure π)) -
        I417A.rawDiff π x y p q ≤
          I417SummedClose.markedGapPoly π p q (I417.meanVol π o) x y := by
  constructor
  · exact I417SummedClose.momentDiff_nonneg_basepoint_of_transitive
      π hπ o x y p q htrans
  · rw [← I417Example.meanVol_eq_of_transitive π o htrans x]
    exact I417SummedClose.moment_gap_le_markedGapPoly_basepoint
      π hπ o x y htrans hp hq

/-- **All-natural-index scope is impossible.**  For every opening profile, every vertex, and
every family `C p q L` of nonnegative integers, the source-shaped upper bound fails at
`p=q=0`, `x=y`.  Indeed, the left side is `P(x ↔ x)=1`, while `Icc 3 (0+0+1)` is empty.

This is a statement about all source quantifiers being read literally over natural indices,
not about the proved positive-index theorem above. -/
theorem no_natural_coefficient_bound_zero_zero (π : Sym2 V → unitInterval) (x : V)
    (C : ℕ → ℕ → ℕ → ℕ) :
    ¬ (I417A.momentProd π x x 0 0 - I417A.rawDiff π x x 0 0 ≤
      ∑ L ∈ Finset.Icc 3 (0 + 0 + 1),
        (C 0 0 L : ℝ≥0∞) *
          (I417Base.iterPow (fun a b => (edgeMeasure π) (connSet a b)) L x x *
            (I417.meanVol π x) ^ (2 * 0 + 2 * 0 + 1 - L))) := by
  rw [I417Gen.momentProd_sub_rawDiff_zero_zero, edgeMeasure_connSet_self]
  norm_num

/-- On the diagonal, the excluded disconnected moment is exactly zero, for all exponents
and without any finite-moment hypothesis. -/
theorem rawDiff_self (π : Sym2 V → unitInterval) (x : V) (p q : ℕ) :
    I417A.rawDiff π x x p q = 0 := by
  have h : I417A.notConnSet x x = (∅ : Set (Config V)) := by
    ext ω
    constructor
    · intro hω
      exact False.elim (hω (connects_refl ω x))
    · intro hω
      exact False.elim hω
  rw [I417A.rawDiff, h]
  simp

/-- Excluding only `(0,0)` does not repair the natural-index reading.  At `(1,0)` and `x=y`,
the gap is the first cluster moment, which is at least one, while `Icc 3 (1+0+1)` is empty. -/
theorem no_natural_coefficient_bound_one_zero (π : Sym2 V → unitInterval) (x : V)
    (C : ℕ → ℕ → ℕ → ℕ) :
    ¬ (I417A.momentProd π x x 1 0 - I417A.rawDiff π x x 1 0 ≤
      ∑ L ∈ Finset.Icc 3 (1 + 0 + 1),
        (C 1 0 L : ℝ≥0∞) *
          (I417Base.iterPow (fun a b => (edgeMeasure π) (connSet a b)) L x x *
            (I417.meanVol π x) ^ (2 * 1 + 2 * 0 + 1 - L))) := by
  have hone : 1 ≤ I417A.momentProd π x x 1 0 := by
    rw [I417Gen.momentProd_right_zero]
    simp only [pow_one]
    calc
      1 = ∫⁻ _ω, (1 : ℝ≥0∞) ∂(edgeMeasure π) := by simp
      _ ≤ ∫⁻ ω, Percolation.cardFun (cluster ω x) ∂(edgeMeasure π) :=
        lintegral_mono fun ω => I417Gen.one_le_cardFun_cluster ω x
  have hpos : 0 < I417A.momentProd π x x 1 0 := lt_of_lt_of_le zero_lt_one hone
  rw [rawDiff_self, tsub_zero]
  norm_num
  exact ne_of_gt hpos

/-- In particular, the actual production polynomial cannot be extended to `(0,0)` merely by
keeping the same formula. -/
theorem markedGapPoly_zero_zero_upper_false (π : Sym2 V → unitInterval) (x : V) :
    ¬ (I417A.momentProd π x x 0 0 - I417A.rawDiff π x x 0 0 ≤
      I417SummedClose.markedGapPoly π 0 0 (I417.meanVol π x) x x) := by
  rw [I417Gen.momentProd_sub_rawDiff_zero_zero, edgeMeasure_connSet_self]
  norm_num [I417SummedClose.markedGapPoly]


end PercLib.CriticalLRP.I417IndependentAudit
