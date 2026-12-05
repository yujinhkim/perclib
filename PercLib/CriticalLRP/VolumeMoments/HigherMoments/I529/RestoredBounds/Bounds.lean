/-
Reviewed completed partial package from smx9ymoo4; named inputs remain explicit.
No FULL-row promotion is claimed by this migration comment.
-/

module

public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I529.RestoredBounds.Defs

/-! # Signed restored-splitting bounds and monotone two-cluster envelopes -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.hashCommand false
set_option linter.unusedSimpArgs false

@[expose] public section

open MeasureTheory Filter Finset
open scoped BigOperators Topology

namespace PercLib.CriticalLRP.I529

open PercLib.CriticalLRP
open PercLib.CriticalLRP.I528
open PercLib.CriticalLRP.I527

attribute [local instance] Classical.propDecidable

variable {V : Type*} {d n : ℕ}

/-- Every splitting envelope is nonnegative, including empty old or restored
coordinate products. -/
theorem restoredSplitEnvelope_nonneg [Sub V]
    (ell : (Fin d → ℝ) → V → ℝ) (A B : Finset V)
    (P : Fin n → SourceMonomial d) (I : Finset (Fin n))
    (S : (i : I) → Fin 3 → Multiset (Fin d → ℝ)) (x y : V) :
    0 ≤ restoredSplitEnvelope ell A B P I S x y := by
  unfold restoredSplitEnvelope
  positivity

/-- The whole restored envelope is nonnegative. -/
theorem restoredIncrementEnvelope_nonneg [Sub V]
    (ell : (Fin d → ℝ) → V → ℝ) (A B : Finset V)
    (P : Fin n → SourceMonomial d) (x y : V) :
    0 ≤ restoredIncrementEnvelope ell A B P x y := by
  unfold restoredIncrementEnvelope
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    restoredSplitEnvelope_nonneg ell A B P _ _ x y

/-- At order zero there is no nonempty restored coordinate subset, so the
complete envelope vanishes rather than acquiring a spurious degree-zero term. -/
@[simp] theorem restoredIncrementEnvelope_order_zero [Sub V]
    (ell : (Fin d → ℝ) → V → ℝ) (A B : Finset V)
    (P : Fin 0 → SourceMonomial d) (x y : V) :
    restoredIncrementEnvelope ell A B P x y = 0 := by
  unfold restoredIncrementEnvelope
  apply Finset.sum_eq_zero
  intro I hI
  have hIne : I.Nonempty := (Finset.mem_filter.mp hI).2
  have hI0 : I = ∅ := Subsingleton.elim _ _
  simp [hI0] at hIne

/-- Absolute sums are monotone in the finite carrier. -/
theorem sum_abs_le_sum_abs_of_subset {A B : Finset V} (hAB : A ⊆ B)
    (q : V → ℝ) : ∑ z ∈ A, |q z| ≤ ∑ z ∈ B, |q z| := by
  exact Finset.sum_le_sum_of_subset_of_nonneg hAB fun _ _ _ => abs_nonneg _

/-- The exact signed splitting term is dominated by its nonnegative envelope. -/
theorem abs_restoredSplitTerm_le_envelope [Sub V]
    (ell : (Fin d → ℝ) → V → ℝ) (A B : Finset V)
    (P : Fin n → SourceMonomial d) (I : Finset (Fin n))
    (S : (i : I) → Fin 3 → Multiset (Fin d → ℝ)) (x y : V) :
    |restoredSplitTerm ell A B P I S x y| ≤
      restoredSplitEnvelope ell A B P I S x y := by
  unfold restoredSplitTerm restoredSplitEnvelope
  simp only [abs_mul, Finset.abs_prod]
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  gcongr with i hi
  · exact Finset.abs_sum_le_sum_abs _ _
  · exact Finset.abs_sum_le_sum_abs _ _

/-- Triangle inequality for the complete signed restored increment. -/
theorem abs_restoredIncrement_le_envelope [Sub V]
    (ell : (Fin d → ℝ) → V → ℝ) (A B : Finset V)
    (P : Fin n → SourceMonomial d) (x y : V) :
    |restoredIncrement ell A B P x y| ≤
      restoredIncrementEnvelope ell A B P x y := by
  unfold restoredIncrement restoredIncrementEnvelope
  calc
    |∑ I ∈ Finset.univ.filter fun I : Finset (Fin n) => I.Nonempty,
        ∑ S ∈ familySplittingSet P I, restoredSplitTerm ell A B P I S x y|
        ≤ ∑ I ∈ Finset.univ.filter fun I : Finset (Fin n) => I.Nonempty,
          |∑ S ∈ familySplittingSet P I, restoredSplitTerm ell A B P I S x y| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ I ∈ Finset.univ.filter fun I : Finset (Fin n) => I.Nonempty,
          ∑ S ∈ familySplittingSet P I, |restoredSplitTerm ell A B P I S x y| := by
      exact Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ I ∈ Finset.univ.filter fun I : Finset (Fin n) => I.Nonempty,
          ∑ S ∈ familySplittingSet P I, restoredSplitEnvelope ell A B P I S x y := by
      exact Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
        abs_restoredSplitTerm_le_envelope ell A B P _ _ x y

/-- Enlarging both finite old/restored carriers enlarges every splitting
envelope.  No distinctness, positivity, or partition assumption is used. -/
theorem restoredSplitEnvelope_mono [Sub V]
    (ell : (Fin d → ℝ) → V → ℝ) {A A' B B' : Finset V}
    (hA : A ⊆ A') (hB : B ⊆ B')
    (P : Fin n → SourceMonomial d) (I : Finset (Fin n))
    (S : (i : I) → Fin 3 → Multiset (Fin d → ℝ)) (x y : V) :
    restoredSplitEnvelope ell A B P I S x y ≤
      restoredSplitEnvelope ell A' B' P I S x y := by
  unfold restoredSplitEnvelope
  have hnew : (∏ i : I, ∑ z ∈ B, |multisetEval ell (S i 1) (z - y)|) ≤
      ∏ i : I, ∑ z ∈ B', |multisetEval ell (S i 1) (z - y)| := by
    exact Finset.prod_le_prod₀
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (fun _ _ => sum_abs_le_sum_abs_of_subset hB _)
  have hold : (∏ i ∈ Iᶜ, ∑ z ∈ A, |orderedEval ell (P i) z|) ≤
      ∏ i ∈ Iᶜ, ∑ z ∈ A', |orderedEval ell (P i) z| := by
    exact Finset.prod_le_prod₀
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (fun _ _ => sum_abs_le_sum_abs_of_subset hA _)
  have hroot : 0 ≤ ∏ i : I, |multisetEval ell (S i 0) x| *
      |multisetEval ell (S i 2) (y - x)| :=
    Finset.prod_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hnew0 : 0 ≤ ∏ i : I, ∑ z ∈ B,
      |multisetEval ell (S i 1) (z - y)| :=
    Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hold0 : 0 ≤ ∏ i ∈ Iᶜ, ∑ z ∈ A, |orderedEval ell (P i) z| :=
    Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hnew hroot) (Nat.cast_nonneg _))
    hold hold0
    (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hroot
      ((Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _))))

/-- Monotonicity of the complete old/restored-cluster envelope. -/
theorem restoredIncrementEnvelope_mono [Sub V]
    (ell : (Fin d → ℝ) → V → ℝ) {A A' B B' : Finset V}
    (hA : A ⊆ A') (hB : B ⊆ B')
    (P : Fin n → SourceMonomial d) (x y : V) :
    restoredIncrementEnvelope ell A B P x y ≤
      restoredIncrementEnvelope ell A' B' P x y := by
  unfold restoredIncrementEnvelope
  exact Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
    restoredSplitEnvelope_mono ell hA hB P _ _ x y

/-- The actual finite-cluster restored increment is bounded by the explicit
majorant definition, on every configuration. -/
theorem abs_restoredIncrementReal_le_majorant [Countable V] [AddCommGroup V]
    (ell : (Fin d → ℝ) → V → ℝ) (P : Fin n → SourceMonomial d)
    (o : V) (x y : V) (ω : Config V) :
    |restoredIncrementReal ell P o x y ω| ≤
      restoredWindowMajorant ell P o x y ω := by
  classical
  by_cases hx : x ∈ cluster ω o
  · by_cases hy : y ∈ cluster ω o
    · simp [restoredIncrementReal, restoredWindowMajorant, hx, hy]
    · by_cases hxf : (cluster ω o).Finite
      · by_cases hyf : (cluster ω y).Finite
        · simpa [restoredIncrementReal, restoredWindowMajorant, hx, hy, hxf, hyf] using
            (abs_restoredIncrement_le_envelope ell hxf.toFinset hyf.toFinset P x y)
        · simp [restoredIncrementReal, restoredWindowMajorant, hx, hy, hxf, hyf]
      · simp [restoredIncrementReal, restoredWindowMajorant, hx, hy, hxf]
  · simp [restoredIncrementReal, restoredWindowMajorant, hx]

/-- On finite old and restored clusters, every spatial truncation is dominated
by the one fixed full-cluster majorant. -/
theorem abs_orientedRestoredIncrement_le_majorant_of_finite
    [Countable V] [AddCommGroup V]
    (ell : (Fin d → ℝ) → V → ℝ) (P : Fin n → SourceMonomial d)
    (o : V) (x y : V) (A : Finset V) {ω : Config V}
    (ho : (cluster ω o).Finite) (hy : (cluster ω y).Finite) :
    |orientedRestoredIncrement ell P o A x y ω| ≤
      restoredWindowMajorant ell P o x y ω := by
  classical
  by_cases hx : x ∈ cluster ω o
  · by_cases hyo : y ∈ cluster ω o
    · simp [orientedRestoredIncrement, restoredWindowMajorant, hx, hyo]
    · have hsubO : truncatedCluster o A ω ⊆ ho.toFinset := by
        intro z hz
        exact ho.mem_toFinset.mpr (Finset.mem_filter.mp hz).2
      have hsubY : truncatedCluster y A ω ⊆ hy.toFinset := by
        intro z hz
        exact hy.mem_toFinset.mpr (Finset.mem_filter.mp hz).2
      have hbound := (abs_restoredIncrement_le_envelope ell
        (truncatedCluster o A ω) (truncatedCluster y A ω) P x y).trans
        (restoredIncrementEnvelope_mono ell hsubO hsubY P x y)
      simpa [orientedRestoredIncrement, restoredWindowMajorant, hx, hyo, ho, hy] using hbound
  · simp [orientedRestoredIncrement, restoredWindowMajorant, hx]

end PercLib.CriticalLRP.I529
