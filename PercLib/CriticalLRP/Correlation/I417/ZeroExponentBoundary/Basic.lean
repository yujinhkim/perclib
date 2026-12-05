/-
Boundary calculus for Lemma I.4.17.  Theorems only; no new definitions.
-/
module

public import PercLib.CriticalLRP.Correlation.I417.Composition.Models
public import PercLib.CriticalLRP.Correlation.I417.General.QZeroStar.Main
public import PercLib.CriticalLRP.Correlation.I417.General.QZeroStarAtlas4.Eval

open MeasureTheory Measure ProbabilityTheory unitInterval
open scoped ENNReal NNReal BigOperators

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.style.longLine false

@[expose] public section

namespace PercLib.CriticalLRP.I417SummedClose

open PercLib.CriticalLRP

variable {V : Type*} [Countable V] [DecidableEq V]

/-- The composed coefficient vanishes when there is no fresh arm. -/
theorem composedCoeff_right_zero (p L : ℕ) : composedCoeff p 0 L = 0 := by
  simp [composedCoeff]

/-- The composed coefficient vanishes when the base marked-depth sum is empty. -/
theorem composedCoeff_left_zero (q L : ℕ) : composedCoeff 0 q L = 0 := by
  simp [composedCoeff]

/-- The production polynomial is identically zero at `q = 0`. -/
theorem markedGapPoly_right_zero (π : Sym2 V → unitInterval) (p : ℕ)
    (χ : ℝ≥0∞) (x y : V) : markedGapPoly π p 0 χ x y = 0 := by
  simp [markedGapPoly, composedCoeff_right_zero]

/-- The production polynomial is identically zero at `p = 0`. -/
theorem markedGapPoly_left_zero (π : Sym2 V → unitInterval) (q : ℕ)
    (χ : ℝ≥0∞) (x y : V) : markedGapPoly π 0 q χ x y = 0 := by
  simp [markedGapPoly, composedCoeff_left_zero]

/-- Non-connection is symmetric. -/
theorem notConnSet_comm (x y : V) : I417A.notConnSet x y = I417A.notConnSet y x := by
  ext ω
  exact not_congr ⟨connects_symm, connects_symm⟩

/-- The raw disconnected moment is symmetric in its two endpoints and exponents. -/
theorem rawDiff_swap (π : Sym2 V → unitInterval) (x y : V) (p q : ℕ) :
    I417A.rawDiff π x y p q = I417A.rawDiff π y x q p := by
  simp only [I417A.rawDiff, notConnSet_comm, mul_comm]

/-- The product of the two moments is symmetric. -/
theorem momentProd_swap (π : Sym2 V → unitInterval) (x y : V) (p q : ℕ) :
    I417A.momentProd π x y p q = I417A.momentProd π y x q p := by
  simp only [I417A.momentProd, mul_comm]

/-- The subtractive `p = 0` identity, with only the honest finiteness premise. -/
theorem momentProd_sub_rawDiff_left_zero (π : Sym2 V → unitInterval) (x y : V) (q : ℕ)
    (hfin : I417A.rawDiff π x y 0 q ≠ ⊤) :
    I417A.momentProd π x y 0 q - I417A.rawDiff π x y 0 q = I417Gen.starMoment π y x q := by
  rw [momentProd_swap, rawDiff_swap]
  apply I417Gen.momentProd_sub_rawDiff_right_zero
  rwa [← rawDiff_swap]

/-- The production polynomial cannot bound a nonzero finite `q = 0` moment gap. -/
theorem not_moment_gap_le_markedGapPoly_right_zero (π : Sym2 V → unitInterval) (x y : V)
    (p : ℕ) (χ : ℝ≥0∞) (hfin : I417A.rawDiff π x y p 0 ≠ ⊤)
    (hconn : 0 < (edgeMeasure π) (connSet x y)) :
    ¬ I417A.momentProd π x y p 0 - I417A.rawDiff π x y p 0 ≤
      markedGapPoly π p 0 χ x y := by
  rw [markedGapPoly_right_zero, I417Gen.momentProd_sub_rawDiff_right_zero π x y p hfin]
  exact not_le_of_gt (I417Gen.starMoment_pos π x y p hconn)

/-- The production polynomial cannot bound a nonzero finite `p = 0` moment gap. -/
theorem not_moment_gap_le_markedGapPoly_left_zero (π : Sym2 V → unitInterval) (x y : V)
    (q : ℕ) (χ : ℝ≥0∞) (hfin : I417A.rawDiff π x y 0 q ≠ ⊤)
    (hconn : 0 < (edgeMeasure π) (connSet x y)) :
    ¬ I417A.momentProd π x y 0 q - I417A.rawDiff π x y 0 q ≤
      markedGapPoly π 0 q χ x y := by
  rw [markedGapPoly_left_zero, momentProd_sub_rawDiff_left_zero π x y q hfin]
  have hconn' : 0 < (edgeMeasure π) (connSet y x) := by
    rwa [I417Example.connSet_comm]
  exact not_le_of_gt (I417Gen.starMoment_pos π y x q hconn')

/-- At `(0,0)` no finiteness premise is needed: the gap is exactly the connectivity. -/
theorem momentProd_sub_rawDiff_zero_zero' (π : Sym2 V → unitInterval) (x y : V) :
    I417A.momentProd π x y 0 0 - I417A.rawDiff π x y 0 0 =
      (edgeMeasure π) (connSet x y) :=
  I417Gen.momentProd_sub_rawDiff_zero_zero π x y

/-- The printed empty-sum bound at `(0,0)` is false for positive connectivity. -/
theorem not_moment_gap_le_markedGapPoly_zero_zero (π : Sym2 V → unitInterval) (x y : V)
    (χ : ℝ≥0∞) (hconn : 0 < (edgeMeasure π) (connSet x y)) :
    ¬ I417A.momentProd π x y 0 0 - I417A.rawDiff π x y 0 0 ≤
      markedGapPoly π 0 0 χ x y := by
  rw [markedGapPoly_right_zero, I417Gen.momentProd_sub_rawDiff_zero_zero]
  exact not_le_of_gt hconn


/-- Disconnection from itself is impossible, so the raw moment at a diagonal pair vanishes. -/
theorem rawDiff_self (π : Sym2 V → unitInterval) (x : V) (p q : ℕ) :
    I417A.rawDiff π x x p q = 0 := by
  have hset : I417A.notConnSet x x = (∅ : Set (Config V)) := by
    ext ω
    simp only [I417A.notConnSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact not_not_intro (connects_refl ω x)
  simp [I417A.rawDiff, hset]

/-- A self-pair gives a counterexample to the production polynomial at `(0,0)`, with no
finiteness or positive-connection assumption. -/
theorem not_moment_gap_le_markedGapPoly_zero_zero_self (π : Sym2 V → unitInterval)
    (x : V) (χ : ℝ≥0∞) :
    ¬ I417A.momentProd π x x 0 0 - I417A.rawDiff π x x 0 0 ≤
      markedGapPoly π 0 0 χ x x := by
  apply not_moment_gap_le_markedGapPoly_zero_zero
  rw [I417Example.measure_connSet_self]
  norm_num

/-- The literal printed upper bound at `(0,0)` fails for *every* choice of coefficients:
its sum is empty, while the gap at a self-pair is one. -/
theorem not_printed_upper_zero_zero_self (π : Sym2 V → unitInterval) (x : V)
    (C T : ℕ → ℝ≥0∞) (χ : ℝ≥0∞) :
    ¬ I417A.momentProd π x x 0 0 - I417A.rawDiff π x x 0 0 ≤
      ∑ L ∈ Finset.Icc 3 (0 + 0 + 1), C L * (T L * χ ^ (2 * 0 + 2 * 0 + 1 - L)) := by
  have hgap := I417Gen.momentProd_sub_rawDiff_zero_zero π x x
  rw [I417Example.measure_connSet_self] at hgap
  rw [hgap]
  norm_num

/-- A self-pair also refutes the empty printed sum at `(0,1)` whenever the raw moment is
finite; at a self-pair that finiteness is automatic. -/
theorem not_moment_gap_le_markedGapPoly_zero_one_self (π : Sym2 V → unitInterval)
    (x : V) (χ : ℝ≥0∞) :
    ¬ I417A.momentProd π x x 0 1 - I417A.rawDiff π x x 0 1 ≤
      markedGapPoly π 0 1 χ x x := by
  apply not_moment_gap_le_markedGapPoly_left_zero
  · rw [rawDiff_self]
    simp
  · rw [I417Example.measure_connSet_self]
    norm_num

/-- The symmetric `(1,0)` empty-sum counterexample at a self-pair. -/
theorem not_moment_gap_le_markedGapPoly_one_zero_self (π : Sym2 V → unitInterval)
    (x : V) (χ : ℝ≥0∞) :
    ¬ I417A.momentProd π x x 1 0 - I417A.rawDiff π x x 1 0 ≤
      markedGapPoly π 1 0 χ x x := by
  apply not_moment_gap_le_markedGapPoly_right_zero
  · rw [rawDiff_self]
    simp
  · rw [I417Example.measure_connSet_self]
    norm_num

/-- What the existing marked tree-graph theorem actually proves at `q = 0`: after the exact
subtraction identity, the star moment has depths `2, …, p+1`.  The source display starts at
`3`, so the depth-two term is the only remaining summand-range discrepancy for `1 ≤ p`. -/
theorem moment_gap_right_zero_le_nonplane_markedDepth (π : Sym2 V → unitInterval)
    (hπ : ∀ e, π e < 1) (x y : V) {p : ℕ} (hp : 1 ≤ p)
    (hχ : ∀ v : V, I417.meanVol π v = I417.meanVol π x)
    (hfin : I417A.rawDiff π x y p 0 ≠ ⊤) :
    I417A.momentProd π x y p 0 - I417A.rawDiff π x y p 0 ≤
      ∑ ℓ ∈ Finset.Icc 2 (p + 1),
        (I417MarkedTransversal.nonplaneMarkedCount p ℓ : ℝ≥0∞) *
          ((I417.meanVol π x) ^ (2 * p + 1 - ℓ) *
            I417Base.iterPow (fun a b => edgeMeasure π (connSet a b)) ℓ x y) := by
  rw [I417Gen.momentProd_sub_rawDiff_right_zero π x y p hfin,
    QZeroStarAtlas4.starMoment_eq_jointPow]
  apply I417MarkedTransversal.jointPow_le_nonplane_markedDepth π hπ _ _ x hp y
  intro v
  exact hχ v

/-- The same honest boundary bound at `p = 0`, obtained by endpoint symmetry. -/
theorem moment_gap_left_zero_le_nonplane_markedDepth (π : Sym2 V → unitInterval)
    (hπ : ∀ e, π e < 1) (x y : V) {q : ℕ} (hq : 1 ≤ q)
    (hχ : ∀ v : V, I417.meanVol π v = I417.meanVol π y)
    (hfin : I417A.rawDiff π x y 0 q ≠ ⊤) :
    I417A.momentProd π x y 0 q - I417A.rawDiff π x y 0 q ≤
      ∑ ℓ ∈ Finset.Icc 2 (q + 1),
        (I417MarkedTransversal.nonplaneMarkedCount q ℓ : ℝ≥0∞) *
          ((I417.meanVol π y) ^ (2 * q + 1 - ℓ) *
            I417Base.iterPow (fun a b => edgeMeasure π (connSet a b)) ℓ y x) := by
  rw [momentProd_sub_rawDiff_left_zero π x y q hfin,
    QZeroStarAtlas4.starMoment_eq_jointPow]
  apply I417MarkedTransversal.jointPow_le_nonplane_markedDepth π hπ _ _ y hq x
  intro v
  exact hχ v



/-- With arbitrary coefficients the `(0,1)` source sum is empty, so its upper bound also
fails at every self-pair. -/
theorem not_printed_upper_zero_one_self (π : Sym2 V → unitInterval) (x : V)
    (C T : ℕ → ℝ≥0∞) (χ : ℝ≥0∞) :
    ¬ I417A.momentProd π x x 0 1 - I417A.rawDiff π x x 0 1 ≤
      ∑ L ∈ Finset.Icc 3 (0 + 1 + 1), C L * (T L * χ ^ (2 * 0 + 2 * 1 + 1 - L)) := by
  simpa [markedGapPoly_left_zero] using
    (not_moment_gap_le_markedGapPoly_zero_one_self π x χ)

/-- With arbitrary coefficients the `(1,0)` source sum is empty, so its upper bound also
fails at every self-pair. -/
theorem not_printed_upper_one_zero_self (π : Sym2 V → unitInterval) (x : V)
    (C T : ℕ → ℝ≥0∞) (χ : ℝ≥0∞) :
    ¬ I417A.momentProd π x x 1 0 - I417A.rawDiff π x x 1 0 ≤
      ∑ L ∈ Finset.Icc 3 (1 + 0 + 1), C L * (T L * χ ^ (2 * 1 + 2 * 0 + 1 - L)) := by
  simpa [markedGapPoly_right_zero] using
    (not_moment_gap_le_markedGapPoly_one_zero_self π x χ)

/-- Infinite raw moment at `q = 0` forces the product moment to be infinite. -/
theorem momentProd_right_zero_eq_top_of_rawDiff_eq_top (π : Sym2 V → unitInterval)
    (x y : V) (p : ℕ) (htop : I417A.rawDiff π x y p 0 = ⊤) :
    I417A.momentProd π x y p 0 = ⊤ := by
  have hsum := (I417Gen.rawDiff_add_starMoment π x y p).symm
  rw [htop] at hsum
  simpa using hsum

/-- Infinite raw moment at `p = 0` forces the product moment to be infinite. -/
theorem momentProd_left_zero_eq_top_of_rawDiff_eq_top (π : Sym2 V → unitInterval)
    (x y : V) (q : ℕ) (htop : I417A.rawDiff π x y 0 q = ⊤) :
    I417A.momentProd π x y 0 q = ⊤ := by
  rw [momentProd_swap]
  apply momentProd_right_zero_eq_top_of_rawDiff_eq_top
  rwa [← rawDiff_swap]

/-- Complete `q = 0` characterization for the zero production polynomial when connection has
positive probability: the truncated-subtraction bound holds exactly in the `⊤ - ⊤` case. -/
theorem moment_gap_le_markedGapPoly_right_zero_iff_of_pos (π : Sym2 V → unitInterval)
    (x y : V) (p : ℕ) (χ : ℝ≥0∞)
    (hconn : 0 < (edgeMeasure π) (connSet x y)) :
    (I417A.momentProd π x y p 0 - I417A.rawDiff π x y p 0 ≤
      markedGapPoly π p 0 χ x y) ↔ I417A.rawDiff π x y p 0 = ⊤ := by
  constructor
  · intro hgap
    by_contra hfin
    exact not_moment_gap_le_markedGapPoly_right_zero π x y p χ hfin hconn hgap
  · intro htop
    have hm := momentProd_right_zero_eq_top_of_rawDiff_eq_top π x y p htop
    rw [markedGapPoly_right_zero, htop, hm]
    simp

/-- Complete `p = 0` characterization for the zero production polynomial when connection has
positive probability: the truncated-subtraction bound holds exactly in the `⊤ - ⊤` case. -/
theorem moment_gap_le_markedGapPoly_left_zero_iff_of_pos (π : Sym2 V → unitInterval)
    (x y : V) (q : ℕ) (χ : ℝ≥0∞)
    (hconn : 0 < (edgeMeasure π) (connSet x y)) :
    (I417A.momentProd π x y 0 q - I417A.rawDiff π x y 0 q ≤
      markedGapPoly π 0 q χ x y) ↔ I417A.rawDiff π x y 0 q = ⊤ := by
  constructor
  · intro hgap
    by_contra hfin
    exact not_moment_gap_le_markedGapPoly_left_zero π x y q χ hfin hconn hgap
  · intro htop
    have hm := momentProd_left_zero_eq_top_of_rawDiff_eq_top π x y q htop
    rw [markedGapPoly_left_zero, htop, hm]
    simp



/-- The additive `p = 0` identity holds without any finiteness premise. -/
theorem rawDiff_add_starMoment_left_zero (π : Sym2 V → unitInterval) (x y : V) (q : ℕ) :
    I417A.rawDiff π x y 0 q + I417Gen.starMoment π y x q = I417A.momentProd π x y 0 q := by
  rw [rawDiff_swap, momentProd_swap]
  exact I417Gen.rawDiff_add_starMoment π y x q


end PercLib.CriticalLRP.I417SummedClose
