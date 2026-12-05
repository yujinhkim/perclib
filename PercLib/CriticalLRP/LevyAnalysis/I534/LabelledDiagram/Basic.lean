/-
Integrated from member packet `smx9fpg1a/m7` after coordinator source review
and independent strict compilation. The full member-relative source mapping is
retained in this batch's integration documentation. This is PARTIAL support,
not a FULL numbered-row promotion.
-/
module

public import PercLib.CriticalLRP.LevyAnalysis.I534.LabelledDiagram.Defs

/-!
# Source-class factorial assembly for Lemma I.5.34

This file bounds the actual non-plane labelled source diagram of (I.1.11), rather
than replacing its tree class by an unlabelled plane-tree superset.  The remaining
analytic input is a uniform bound on every source-tree diagram.  The exact
child-swap orbit count and an explicit odd-double-factorial estimate then give the
factorial growth required by Lemma I.5.34.

No canonical excursion measure is constructed or assumed here.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal BigOperators

namespace PercLib.CriticalLRP.Orchestration.I534Canonical

open PercLib.CriticalLRP.Orchestration
open PercLib.CriticalLRP.TreeExpansion

/-- The source odd double factorial `(2n-1)!!` is at most `2^n n!`. -/
theorem M_le_two_pow_mul_factorial (n : ℕ) :
    VolumeMoments.M n ≤ 2 ^ n * n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [VolumeMoments.M_succ, Nat.factorial_succ, pow_succ]
      calc
        (2 * n + 1) * VolumeMoments.M n
            ≤ (2 * n + 1) * (2 ^ n * n.factorial) := Nat.mul_le_mul_left _ ih
        _ ≤ (2 * (n + 1)) * (2 ^ n * n.factorial) :=
          Nat.mul_le_mul_right _ (by omega)
        _ = 2 ^ n * 2 * ((n + 1) * n.factorial) := by ring

/-- A uniform estimate on every representative of the actual source non-plane
labelled tree class bounds its complete diagram sum by the orbit cardinality. -/
theorem sourceClassDiagramSum_le_of_tree_bound
    {E : Type*} [MeasurableSpace E] [Zero E] {n : ℕ}
    (μ : Measure E) (G : E → E → ℝ≥0∞) (φ : Fin n → E → ℝ≥0∞) (B : ℝ≥0∞)
    (htree : ∀ S ∈ (RTree.swapOrbits (Fin n)).attach,
      I111.treeDiagram μ G φ (RTree.orbitRep (Fin n) S) ≤ B) :
    I111.sourceClassDiagramSum μ G φ ≤
      ((RTree.swapOrbits (Fin n)).card : ℝ≥0∞) * B := by
  unfold I111.sourceClassDiagramSum
  calc
    (∑ S ∈ (RTree.swapOrbits (Fin n)).attach,
        I111.treeDiagram μ G φ (RTree.orbitRep (Fin n) S))
        ≤ ∑ _S ∈ (RTree.swapOrbits (Fin n)).attach, B := by
          exact Finset.sum_le_sum fun S hS => htree S hS
    _ = ((RTree.swapOrbits (Fin n)).card : ℝ≥0∞) * B := by
      simp [Finset.sum_const, nsmul_eq_mul]

/-- Scalar comparison used for the canonical non-plane source prefactor. -/
theorem canonical_prefactor_mul_tree_bound_le
    {A K : ℝ≥0∞} (hK : 1 ≤ K) (n : ℕ) (hn : 1 ≤ n) :
    (2 : ℝ≥0∞) ^ (2 * n - 2) *
        ((VolumeMoments.M (n - 1) : ℕ) * ((A * K) ^ n * K ^ (n - 1))) ≤
      (8 * A * K * K) ^ n * (n.factorial : ℝ≥0∞) := by
  have hM : (VolumeMoments.M (n - 1) : ℝ≥0∞) ≤
      (2 : ℝ≥0∞) ^ (n - 1) * (n.factorial : ℝ≥0∞) := by
    calc
      (VolumeMoments.M (n - 1) : ℝ≥0∞)
          ≤ (2 : ℝ≥0∞) ^ (n - 1) * (((n - 1).factorial : ℕ) : ℝ≥0∞) := by
            exact_mod_cast M_le_two_pow_mul_factorial (n - 1)
      _ ≤ (2 : ℝ≥0∞) ^ (n - 1) * (n.factorial : ℝ≥0∞) := by
        gcongr
        omega
  have hKn : K ^ (n - 1) ≤ K ^ n := pow_le_pow_right' hK (by omega)
  have htwo : (2 : ℝ≥0∞) ^ (2 * n - 2) * (2 : ℝ≥0∞) ^ (n - 1) ≤
      (8 : ℝ≥0∞) ^ n := by
    calc
      (2 : ℝ≥0∞) ^ (2 * n - 2) * (2 : ℝ≥0∞) ^ (n - 1)
          = (2 : ℝ≥0∞) ^ ((2 * n - 2) + (n - 1)) := by rw [pow_add]
      _ ≤ (2 : ℝ≥0∞) ^ (3 * n) := pow_le_pow_right' (by norm_num) (by omega)
      _ = (8 : ℝ≥0∞) ^ n := by rw [show (8 : ℝ≥0∞) = 2 ^ 3 by norm_num, pow_mul]
  calc
    (2 : ℝ≥0∞) ^ (2 * n - 2) *
        ((VolumeMoments.M (n - 1) : ℕ) * ((A * K) ^ n * K ^ (n - 1)))
        ≤ (2 : ℝ≥0∞) ^ (2 * n - 2) *
          (((2 : ℝ≥0∞) ^ (n - 1) * (n.factorial : ℝ≥0∞)) *
            ((A * K) ^ n * K ^ n)) := by gcongr
    _ = ((2 : ℝ≥0∞) ^ (2 * n - 2) * (2 : ℝ≥0∞) ^ (n - 1)) *
          ((A * K) ^ n * K ^ n) * (n.factorial : ℝ≥0∞) := by ring
    _ ≤ (8 : ℝ≥0∞) ^ n * ((A * K) ^ n * K ^ n) * (n.factorial : ℝ≥0∞) := by
      gcongr
    _ = (8 * A * K * K) ^ n * (n.factorial : ℝ≥0∞) := by
      simp only [mul_pow]
      ring

/-- **Source-class reduced moment estimate.**  If every actual labelled source tree
with `n` non-root leaves has the standard Riesz per-tree bound, then the diagram on
the right of (I.1.11) has factorial growth.  The non-plane tree class and its exact
`(2n-3)!!` count are used directly; no plane-tree superset is introduced. -/
theorem canonicalMomentDiagram_factorial_le_of_tree_bound
    {E : Type*} [MeasurableSpace E] [Zero E] {n : ℕ} (hn : 1 ≤ n)
    (μ : Measure E) (G : E → E → ℝ≥0∞) (φ : Fin n → E → ℝ≥0∞) (A K : ℝ≥0∞)
    (hK : 1 ≤ K)
    (htree : ∀ S ∈ (RTree.swapOrbits (Fin n)).attach,
      I111.treeDiagram μ G φ (RTree.orbitRep (Fin n) S) ≤
        (A * K) ^ n * K ^ (n - 1)) :
    I111.canonicalMomentDiagram μ G φ ≤
      (8 * A * K * K) ^ n * (n.factorial : ℝ≥0∞) := by
  rw [I111.canonicalMomentDiagram]
  have hsum := sourceClassDiagramSum_le_of_tree_bound μ G φ
    ((A * K) ^ n * K ^ (n - 1)) htree
  rw [I111.card_sourceClasses hn] at hsum
  exact (mul_le_mul_of_nonneg_left hsum zero_le).trans
    (canonical_prefactor_mul_tree_bound_le hK n hn)

end PercLib.CriticalLRP.Orchestration.I534Canonical

end
