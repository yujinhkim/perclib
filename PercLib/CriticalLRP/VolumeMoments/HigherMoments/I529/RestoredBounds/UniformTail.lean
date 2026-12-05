/-
Source anchor: Hutchcroft, Lemma I.5.29 (p. 85), and the finite spatial
exhaustion preceding the I.5.28 derivative exchange.
Integrated smxa3x7g7/m5 packet: signed restored-window tail bounds, not a FULL-row claim.
-/
module

public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I529.RestoredBounds.Series
public import PercLib.CriticalLRP.Analysis.GyrationMoments.I58SourceFlux
public import PercLib.CriticalLRP.Analysis.Cutoff.SecondMoment.WindowExchange.Main

/-! # Sharp signed restored-window errors -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.hashCommand false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

@[expose] public section

open MeasureTheory Measure Filter Finset
open scoped BigOperators ENNReal NNReal Topology

namespace PercLib.CriticalLRP.I529

open PercLib.CriticalLRP
open PercLib.CriticalLRP.I528
open PercLib.CriticalLRP.I527
open PercLib.CriticalLRP.Orchestration

attribute [local instance] Classical.propDecidable

/-- A finite sum over a nested pair is bounded by the absolute sum on the
complement.  The difference of absolute sums, rather than their sum, is what
makes this estimate useful after spatial exhaustion. -/
theorem abs_sum_sub_sum_le_sum_abs_sdiff {V : Type*} (A B : Finset V)
    (hBA : B ⊆ A) (q : V → ℝ) :
    |∑ x ∈ A, q x - ∑ x ∈ B, q x| ≤ ∑ x ∈ A \ B, |q x| := by
  classical
  rw [← Finset.sum_sdiff hBA]
  simp only [add_sub_cancel_right]
  exact Finset.abs_sum_le_sum_abs _ _

/-- Product-of-sums form of the nested finite-tail estimate. -/
theorem abs_prod_sum_sub_prod_sum_le_prod_sum_abs_sub {ι V : Type*}
    (s : Finset ι) (A B : Finset V) (hBA : B ⊆ A) (q : ι → V → ℝ) :
    |(∏ i ∈ s, ∑ x ∈ A, q i x) - (∏ i ∈ s, ∑ x ∈ B, q i x)| ≤
      (∏ i ∈ s, ∑ x ∈ A, |q i x|) - (∏ i ∈ s, ∑ x ∈ B, |q i x|) := by
  classical
  let a : ι → ℝ := fun i => ∑ x ∈ A, q i x
  let b : ι → ℝ := fun i => ∑ x ∈ B, q i x
  let F : ι → ℝ := fun i => ∑ x ∈ A, |q i x|
  let T : ι → ℝ := fun i => ∑ x ∈ B, |q i x|
  have hT : ∀ i ∈ s, 0 ≤ T i := by
    intro i hi
    exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hTF : ∀ i ∈ s, T i ≤ F i := by
    intro i hi
    exact sum_abs_le_sum_abs_of_subset hBA _
  have hb : ∀ i ∈ s, |b i| ≤ T i := by
    intro i hi
    exact Finset.abs_sum_le_sum_abs _ _
  have hab : ∀ i ∈ s, |a i - b i| ≤ F i - T i := by
    intro i hi
    calc
      |a i - b i| ≤ ∑ x ∈ A \ B, |q i x| := abs_sum_sub_sum_le_sum_abs_sdiff A B hBA _
      _ = F i - T i := by
        have h := Finset.sum_sdiff (f := fun x => |q i x|) hBA
        dsimp only [F, T]
        linarith
  have ha : ∀ i ∈ s, |a i| ≤ F i := by
    intro i hi
    exact Finset.abs_sum_le_sum_abs _ _
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      have hrec : |(∏ j ∈ s, a j) - (∏ j ∈ s, b j)| ≤
          (∏ j ∈ s, F j) - (∏ j ∈ s, T j) := by
        apply ih
        · exact fun j hj => hT j (Finset.mem_insert_of_mem hj)
        · exact fun j hj => hTF j (Finset.mem_insert_of_mem hj)
        · exact fun j hj => hb j (Finset.mem_insert_of_mem hj)
        · exact fun j hj => hab j (Finset.mem_insert_of_mem hj)
        · exact fun j hj => ha j (Finset.mem_insert_of_mem hj)
      have hbhead : |b i| ≤ T i := hb i (Finset.mem_insert_self _ _)
      have habhead : |a i - b i| ≤ F i - T i := hab i (Finset.mem_insert_self _ _)
      have hTi : 0 ≤ T i := hT i (Finset.mem_insert_self _ _)
      have hTFi : T i ≤ F i := hTF i (Finset.mem_insert_self _ _)
      have hprodA : |∏ j ∈ s, a j| ≤ ∏ j ∈ s, F j := by
        rw [Finset.abs_prod]
        exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
          (fun j hj => ha j (Finset.mem_insert_of_mem hj))
      simp only [Finset.prod_insert hi]
      change |a i * (∏ j ∈ s, a j) - b i * (∏ j ∈ s, b j)| ≤
        F i * (∏ j ∈ s, F j) - T i * (∏ j ∈ s, T j)
      calc
        |a i * (∏ j ∈ s, a j) - b i * (∏ j ∈ s, b j)| =
            |(a i - b i) * (∏ j ∈ s, a j) +
              b i * ((∏ j ∈ s, a j) - (∏ j ∈ s, b j))| := by
                congr 1
                ring
        _ ≤ |(a i - b i) * (∏ j ∈ s, a j)| +
              |b i * ((∏ j ∈ s, a j) - (∏ j ∈ s, b j))| := abs_add_le _ _
        _ = |a i - b i| * |∏ j ∈ s, a j| +
              |b i| * |(∏ j ∈ s, a j) - (∏ j ∈ s, b j)| := by
                rw [abs_mul, abs_mul]
        _ ≤ (F i - T i) * (∏ j ∈ s, F j) +
              T i * ((∏ j ∈ s, F j) - (∏ j ∈ s, T j)) := by
                exact add_le_add
                  (mul_le_mul habhead hprodA (abs_nonneg _) (sub_nonneg.mpr hTFi))
                  (mul_le_mul hbhead hrec (abs_nonneg _) hTi)
        _ = F i * (∏ j ∈ s, F j) - T i * (∏ j ∈ s, T j) := by ring

end PercLib.CriticalLRP.I529

namespace PercLib.CriticalLRP.I529

open PercLib.CriticalLRP
open PercLib.CriticalLRP.I528
open PercLib.CriticalLRP.I527

/-- Two-factor companion of the product tail estimate. -/
private theorem abs_mul_sub_mul_le_prod_sub_prod {a b c d F G T U : ℝ}
    (hT : 0 ≤ T) (hTF : T ≤ F)
    (hb : |b| ≤ G) (hc : |c| ≤ T)
    (hac : |a - c| ≤ F - T) (hbd : |b - d| ≤ G - U) :
    |a * b - c * d| ≤ F * G - T * U := by
  calc
    |a * b - c * d| = |(a - c) * b + c * (b - d)| := by congr 1; ring
    _ ≤ |(a - c) * b| + |c * (b - d)| := abs_add_le _ _
    _ = |a - c| * |b| + |c| * |b - d| := by rw [abs_mul, abs_mul]
    _ ≤ (F - T) * G + T * (G - U) := by
      exact add_le_add
        (mul_le_mul hac hb (abs_nonneg _) (sub_nonneg.mpr hTF))
        (mul_le_mul hc hbd (abs_nonneg _) hT)
    _ = F * G - T * U := by ring

/-- **Exact signed tail of one genuine restored splitting term.**  Enlarging
both finite old/restored carriers changes the signed term by at most the
*difference* of its full and truncated absolute envelopes.  Ordered factors,
repetitions, signed multiplicities, attachment and bridge evaluations are all
unchanged. -/
theorem abs_restoredSplitTerm_full_sub_truncated_le_envelope_sub {V : Type*}
    [Sub V] {d n : ℕ} (ell : (Fin d → ℝ) → V → ℝ)
    {A A' B B' : Finset V} (hAA' : A ⊆ A') (hBB' : B ⊆ B')
    (P : Fin n → SourceMonomial d) (I : Finset (Fin n))
    (S : (i : I) → Fin 3 → Multiset (Fin d → ℝ)) (x y : V) :
    |restoredSplitTerm ell A' B' P I S x y - restoredSplitTerm ell A B P I S x y| ≤
      restoredSplitEnvelope ell A' B' P I S x y -
        restoredSplitEnvelope ell A B P I S x y := by
  classical
  let newFull : ℝ := ∏ i : I, ∑ z ∈ B', multisetEval ell (S i 1) (z - y)
  let newTrunc : ℝ := ∏ i : I, ∑ z ∈ B, multisetEval ell (S i 1) (z - y)
  let oldFull : ℝ := ∏ i ∈ Iᶜ, ∑ z ∈ A', orderedEval ell (P i) z
  let oldTrunc : ℝ := ∏ i ∈ Iᶜ, ∑ z ∈ A, orderedEval ell (P i) z
  let newFullAbs : ℝ := ∏ i : I, ∑ z ∈ B', |multisetEval ell (S i 1) (z - y)|
  let newTruncAbs : ℝ := ∏ i : I, ∑ z ∈ B, |multisetEval ell (S i 1) (z - y)|
  let oldFullAbs : ℝ := ∏ i ∈ Iᶜ, ∑ z ∈ A', |orderedEval ell (P i) z|
  let oldTruncAbs : ℝ := ∏ i ∈ Iᶜ, ∑ z ∈ A, |orderedEval ell (P i) z|
  have hnew : |newFull - newTrunc| ≤ newFullAbs - newTruncAbs := by
    exact abs_prod_sum_sub_prod_sum_le_prod_sum_abs_sub Finset.univ B' B hBB' _
  have hold : |oldFull - oldTrunc| ≤ oldFullAbs - oldTruncAbs := by
    exact abs_prod_sum_sub_prod_sum_le_prod_sum_abs_sub Iᶜ A' A hAA' _
  have hnewTrunc : |newTrunc| ≤ newTruncAbs := by
    dsimp only [newTrunc, newTruncAbs]
    rw [Finset.abs_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
      (fun _ _ => Finset.abs_sum_le_sum_abs _ _)
  have holdFull : |oldFull| ≤ oldFullAbs := by
    dsimp only [oldFull, oldFullAbs]
    rw [Finset.abs_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
      (fun _ _ => Finset.abs_sum_le_sum_abs _ _)
  have hnew0 : 0 ≤ newTruncAbs := by
    exact Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hnewMono : newTruncAbs ≤ newFullAbs := by
    exact Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (fun _ _ => sum_abs_le_sum_abs_of_subset hBB' _)
  have hmul : |newFull * oldFull - newTrunc * oldTrunc| ≤
      newFullAbs * oldFullAbs - newTruncAbs * oldTruncAbs :=
    abs_mul_sub_mul_le_prod_sub_prod hnew0 hnewMono holdFull hnewTrunc hnew hold
  unfold restoredSplitTerm restoredSplitEnvelope
  change |(familyMultiplicity P I S : ℝ) *
      ((∏ i : I, multisetEval ell (S i 0) x * multisetEval ell (S i 2) (y - x)) *
        newFull) * oldFull -
    (familyMultiplicity P I S : ℝ) *
      ((∏ i : I, multisetEval ell (S i 0) x * multisetEval ell (S i 2) (y - x)) *
        newTrunc) * oldTrunc| ≤ _
  calc
    _ = |(familyMultiplicity P I S : ℝ) *
        (∏ i : I, multisetEval ell (S i 0) x * multisetEval ell (S i 2) (y - x))| *
        |newFull * oldFull - newTrunc * oldTrunc| := by
      rw [← abs_mul]
      congr 1
      ring
    _ ≤ |(familyMultiplicity P I S : ℝ) *
        (∏ i : I, multisetEval ell (S i 0) x * multisetEval ell (S i 2) (y - x))| *
        (newFullAbs * oldFullAbs - newTruncAbs * oldTruncAbs) :=
      mul_le_mul_of_nonneg_left hmul (abs_nonneg _)
    _ = _ := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      dsimp only [newFullAbs, newTruncAbs, oldFullAbs, oldTruncAbs]
      rw [Finset.abs_prod]
      simp only [abs_mul]
      ring

end PercLib.CriticalLRP.I529

namespace PercLib.CriticalLRP.I529

open PercLib.CriticalLRP
open PercLib.CriticalLRP.I528
open PercLib.CriticalLRP.I527

/-- The sharp signed tail bound for the complete finite splitting sum. -/
theorem abs_restoredIncrement_full_sub_truncated_le_envelope_sub {V : Type*}
    [Sub V] {d n : ℕ} (ell : (Fin d → ℝ) → V → ℝ)
    {A A' B B' : Finset V} (hAA' : A ⊆ A') (hBB' : B ⊆ B')
    (P : Fin n → SourceMonomial d) (x y : V) :
    |restoredIncrement ell A' B' P x y - restoredIncrement ell A B P x y| ≤
      restoredIncrementEnvelope ell A' B' P x y -
        restoredIncrementEnvelope ell A B P x y := by
  classical
  let J := Finset.univ.filter fun I : Finset (Fin n) => I.Nonempty
  calc
    |restoredIncrement ell A' B' P x y - restoredIncrement ell A B P x y| =
        |∑ I ∈ J, ((∑ S ∈ familySplittingSet P I, restoredSplitTerm ell A' B' P I S x y) -
          (∑ S ∈ familySplittingSet P I, restoredSplitTerm ell A B P I S x y))| := by
      unfold restoredIncrement
      rw [Finset.sum_sub_distrib]
    _ ≤ ∑ I ∈ J, |(∑ S ∈ familySplittingSet P I, restoredSplitTerm ell A' B' P I S x y) -
          (∑ S ∈ familySplittingSet P I, restoredSplitTerm ell A B P I S x y)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ I ∈ J, ∑ S ∈ familySplittingSet P I,
          |restoredSplitTerm ell A' B' P I S x y - restoredSplitTerm ell A B P I S x y| := by
      apply Finset.sum_le_sum
      intro I hI
      rw [← Finset.sum_sub_distrib]
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ I ∈ J, ∑ S ∈ familySplittingSet P I,
          (restoredSplitEnvelope ell A' B' P I S x y -
            restoredSplitEnvelope ell A B P I S x y) := by
      exact Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
        abs_restoredSplitTerm_full_sub_truncated_le_envelope_sub ell hAA' hBB' P _ _ x y
    _ = restoredIncrementEnvelope ell A' B' P x y -
          restoredIncrementEnvelope ell A B P x y := by
      dsimp only [J]
      unfold restoredIncrementEnvelope
      simp only [Finset.sum_sub_distrib]

/-- On finite old and restored clusters, the genuinely signed untruncated
increment minus its spatial truncation is controlled by the corresponding
mixed-envelope tail. -/
theorem abs_restoredIncrementReal_sub_oriented_le_envelope_sub
    {V : Type*} [Countable V] [AddCommGroup V] {d n : ℕ}
    (ell : (Fin d → ℝ) → V → ℝ) (P : Fin n → SourceMonomial d)
    (o x y : V) (A : Finset V) {ω : Config V}
    (ho : (cluster ω o).Finite) (hy : (cluster ω y).Finite) :
    |restoredIncrementReal ell P o x y ω - orientedRestoredIncrement ell P o A x y ω| ≤
      restoredIncrementEnvelope ell ho.toFinset hy.toFinset P x y -
        restoredIncrementEnvelope ell (truncatedCluster o A ω) (truncatedCluster y A ω) P x y := by
  classical
  have hsubO : truncatedCluster o A ω ⊆ ho.toFinset := by
    intro z hz
    exact ho.mem_toFinset.mpr (Finset.mem_filter.mp hz).2
  have hsubY : truncatedCluster y A ω ⊆ hy.toFinset := by
    intro z hz
    exact hy.mem_toFinset.mpr (Finset.mem_filter.mp hz).2
  have hnonneg : 0 ≤ restoredIncrementEnvelope ell ho.toFinset hy.toFinset P x y -
      restoredIncrementEnvelope ell (truncatedCluster o A ω) (truncatedCluster y A ω) P x y :=
    sub_nonneg.mpr (restoredIncrementEnvelope_mono ell hsubO hsubY P x y)
  by_cases hx : x ∈ cluster ω o
  · by_cases hyo : y ∈ cluster ω o
    · simpa [restoredIncrementReal, orientedRestoredIncrement, hx, hyo] using hnonneg
    · simpa [restoredIncrementReal, orientedRestoredIncrement, hx, hyo, ho, hy] using
        (abs_restoredIncrement_full_sub_truncated_le_envelope_sub ell hsubO hsubY P x y)
  · simpa [restoredIncrementReal, orientedRestoredIncrement, hx] using hnonneg

end PercLib.CriticalLRP.I529

namespace PercLib.CriticalLRP.I529

open PercLib.CriticalLRP
open PercLib.CriticalLRP.I528
open PercLib.CriticalLRP.I527
open PercLib.CriticalLRP.Orchestration

/-- Both orientations of the exact untruncated-minus-truncated closed-edge
error, with no signed-term positivity or exclusion simplification. -/
theorem abs_closedRestoredIncrementReal_sub_le_envelope_sub_mk
    {V : Type*} [Countable V] [AddCommGroup V] {d n : ℕ}
    (ell : (Fin d → ℝ) → V → ℝ) (P : Fin n → SourceMonomial d)
    (o : V) (A : Finset V) (x y : V) {ω : Config V}
    (ho : (cluster ω o).Finite) (hx : (cluster ω x).Finite)
    (hy : (cluster ω y).Finite) :
    |closedRestoredIncrementReal ell P o s(x, y) ω -
        closedRestoredIncrement ell P o A s(x, y) ω| ≤
      (restoredIncrementEnvelope ell ho.toFinset hy.toFinset P x y -
        restoredIncrementEnvelope ell (truncatedCluster o A ω) (truncatedCluster y A ω) P x y) +
      (restoredIncrementEnvelope ell ho.toFinset hx.toFinset P y x -
        restoredIncrementEnvelope ell (truncatedCluster o A ω) (truncatedCluster x A ω) P y x) := by
  classical
  have hsubO : truncatedCluster o A ω ⊆ ho.toFinset := by
    intro z hz
    exact ho.mem_toFinset.mpr (Finset.mem_filter.mp hz).2
  have hsubX : truncatedCluster x A ω ⊆ hx.toFinset := by
    intro z hz
    exact hx.mem_toFinset.mpr (Finset.mem_filter.mp hz).2
  have hsubY : truncatedCluster y A ω ⊆ hy.toFinset := by
    intro z hz
    exact hy.mem_toFinset.mpr (Finset.mem_filter.mp hz).2
  have hXY := abs_restoredIncrementReal_sub_oriented_le_envelope_sub
    ell P o x y A ho hy
  have hYX := abs_restoredIncrementReal_sub_oriented_le_envelope_sub
    ell P o y x A ho hx
  have hXY0 : 0 ≤ restoredIncrementEnvelope ell ho.toFinset hy.toFinset P x y -
      restoredIncrementEnvelope ell (truncatedCluster o A ω) (truncatedCluster y A ω) P x y :=
    sub_nonneg.mpr (restoredIncrementEnvelope_mono ell hsubO hsubY P x y)
  have hYX0 : 0 ≤ restoredIncrementEnvelope ell ho.toFinset hx.toFinset P y x -
      restoredIncrementEnvelope ell (truncatedCluster o A ω) (truncatedCluster x A ω) P y x :=
    sub_nonneg.mpr (restoredIncrementEnvelope_mono ell hsubO hsubX P y x)
  by_cases he : s(x, y) ∈ ω
  · simp only [closedRestoredIncrementReal, closedRestoredIncrement,
      Sym2.lift_mk, he, ite_true, sub_self, abs_zero]
    exact add_nonneg hXY0 hYX0
  · simp only [closedRestoredIncrementReal, closedRestoredIncrement,
      Sym2.lift_mk, he, ite_false]
    calc
      |(restoredIncrementReal ell P o x y ω + restoredIncrementReal ell P o y x ω) -
        (orientedRestoredIncrement ell P o A x y ω +
          orientedRestoredIncrement ell P o A y x ω)| =
        |(restoredIncrementReal ell P o x y ω - orientedRestoredIncrement ell P o A x y ω) +
          (restoredIncrementReal ell P o y x ω - orientedRestoredIncrement ell P o A y x ω)| := by
            congr 1
            ring
      _ ≤ |restoredIncrementReal ell P o x y ω - orientedRestoredIncrement ell P o A x y ω| +
          |restoredIncrementReal ell P o y x ω - orientedRestoredIncrement ell P o A y x ω| :=
        abs_add_le _ _
      _ ≤ _ := add_le_add hXY hYX

end PercLib.CriticalLRP.I529

namespace PercLib.CriticalLRP.I529

open PercLib.CriticalLRP
open PercLib.CriticalLRP.I528
open PercLib.CriticalLRP.I527
open PercLib.CriticalLRP.Orchestration

attribute [local instance] Classical.propDecidable

/-- Source-supported form on the actual loop-safe cutoff law. -/
theorem abs_sourceClosedRestoredIncrementReal_sub_le_envelope_sub_mk
    (M : SourceModelData) {n : ℕ} (r : ℝ)
    (ell : (Fin M.d → ℝ) → M.V → ℝ) (P : Fin n → SourceMonomial M.d)
    (A : Finset M.V) (x y : M.V) {ω : Config M.V}
    (ho : (cluster ω (0 : M.V)).Finite) (hx : (cluster ω x).Finite)
    (hy : (cluster ω y).Finite) :
    |sourceClosedRestoredIncrementReal M r ell P s(x, y) ω -
        sourceClosedRestoredIncrement M r ell P A s(x, y) ω| ≤
      if inSupport M r s(x, y) then
        (restoredIncrementEnvelope ell ho.toFinset hy.toFinset P x y -
          restoredIncrementEnvelope ell (truncatedCluster 0 A ω) (truncatedCluster y A ω) P x y) +
        (restoredIncrementEnvelope ell ho.toFinset hx.toFinset P y x -
          restoredIncrementEnvelope ell (truncatedCluster 0 A ω) (truncatedCluster x A ω) P y x)
      else 0 := by
  by_cases hs : inSupport M r s(x, y)
  · simpa only [sourceClosedRestoredIncrementReal, sourceClosedRestoredIncrement,
      hs, ite_true] using
      (abs_closedRestoredIncrementReal_sub_le_envelope_sub_mk ell P 0 A x y ho hx hy)
  · simp [sourceClosedRestoredIncrementReal, sourceClosedRestoredIncrement, hs]

/-- The genuine single-edge Russo majorant for an ordered signed monomial,
including a finite edge cutoff. -/
theorem abs_cutEdgeDeriv_mul_pivotalFlux_cutFun_clusterWeightTrunc_le
    (M : SourceModelData) {n : ℕ} (P : Fin n → SourceMonomial M.d)
    (A : Finset M.V) (r : ℝ) (S : Finset (Sym2 M.V)) (e : Sym2 M.V) :
    |M.cutEdgeDeriv r e * pivotalFlux (M.cutLaw r)
        (cutFun S (clusterWeightTrunc
          (fun i => orderedEval (fun u x => I59.latticeDot x u) (P i)) 0 A)) e| ≤
      |M.cutEdgeDeriv r e| *
        (2 * max (clusterWeightBound
          (fun i => orderedEval (fun u x => I59.latticeDot x u) (P i)) A) 0 *
          (M.cutLaw r).real {ω : Config M.V | e ∈ touchSet ω 0}) := by
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact abs_pivotalFlux_cutFun_le (M.cutLaw r) (le_max_right _ _)
    (fun ω => (abs_clusterWeightTrunc_le _ 0 A ω).trans (le_max_left _ _))
    (measurable_clusterWeightTrunc _ 0 A) (clusterWeightTrunc_dep _ 0 A) e

/-- The exact `hfluxDom` predecessor gives absolute summability of every
finite-edge-cutoff signed pivotal family; no positivity of signed increments
or additional infinite-series convergence is assumed. -/
theorem summable_abs_cutEdgeDeriv_mul_pivotalFlux_cutFun_clusterWeightTrunc
    (M : SourceModelData) {n : ℕ} (P : Fin n → SourceMonomial M.d)
    (A : Finset M.V) (r : ℝ) (S : Finset (Sym2 M.V))
    (hdom : Summable fun e : Sym2 M.V => |M.cutEdgeDeriv r e| *
      (2 * max (clusterWeightBound
        (fun i => orderedEval (fun u x => I59.latticeDot x u) (P i)) A) 0 *
        (M.cutLaw r).real {ω : Config M.V | e ∈ touchSet ω 0})) :
    Summable fun e : Sym2 M.V => |M.cutEdgeDeriv r e * pivotalFlux (M.cutLaw r)
      (cutFun S (clusterWeightTrunc
        (fun i => orderedEval (fun u x => I59.latticeDot x u) (P i)) 0 A)) e| := by
  exact Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
    (fun e => abs_cutEdgeDeriv_mul_pivotalFlux_cutFun_clusterWeightTrunc_le M P A r S e) hdom

/-- **Exact finite-edge Russo window domination.**  The same summable
`hfluxDom` family bounds the absolute value of the complete signed finite
window, retaining every coefficient and sign.  This is a bound, not an
assertion of the missing locally uniform insertion limit. -/
theorem abs_sum_cutEdgeDeriv_mul_pivotalFlux_cutFun_clusterWeightTrunc_le
    (M : SourceModelData) {n : ℕ} (P : Fin n → SourceMonomial M.d)
    (A : Finset M.V) (r : ℝ) (S : Finset (Sym2 M.V))
    (hdom : Summable fun e : Sym2 M.V => |M.cutEdgeDeriv r e| *
      (2 * max (clusterWeightBound
        (fun i => orderedEval (fun u x => I59.latticeDot x u) (P i)) A) 0 *
        (M.cutLaw r).real {ω : Config M.V | e ∈ touchSet ω 0})) :
    |∑ e ∈ S, M.cutEdgeDeriv r e * pivotalFlux (M.cutLaw r)
      (cutFun S (clusterWeightTrunc
        (fun i => orderedEval (fun u x => I59.latticeDot x u) (P i)) 0 A)) e| ≤
      ∑' e : Sym2 M.V, |M.cutEdgeDeriv r e| *
        (2 * max (clusterWeightBound
          (fun i => orderedEval (fun u x => I59.latticeDot x u) (P i)) A) 0 *
          (M.cutLaw r).real {ω : Config M.V | e ∈ touchSet ω 0}) := by
  calc
    _ ≤ ∑ e ∈ S, |M.cutEdgeDeriv r e * pivotalFlux (M.cutLaw r)
        (cutFun S (clusterWeightTrunc
          (fun i => orderedEval (fun u x => I59.latticeDot x u) (P i)) 0 A)) e| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ e ∈ S, |M.cutEdgeDeriv r e| *
        (2 * max (clusterWeightBound
          (fun i => orderedEval (fun u x => I59.latticeDot x u) (P i)) A) 0 *
          (M.cutLaw r).real {ω : Config M.V | e ∈ touchSet ω 0}) := by
      exact Finset.sum_le_sum fun e _ =>
        abs_cutEdgeDeriv_mul_pivotalFlux_cutFun_clusterWeightTrunc_le M P A r S e
    _ ≤ _ := hdom.sum_le_tsum S (fun e _ => by positivity)

end PercLib.CriticalLRP.I529

namespace PercLib.CriticalLRP.I529

open PercLib.CriticalLRP
open PercLib.CriticalLRP.I528
open PercLib.CriticalLRP.I527
open PercLib.CriticalLRP.Orchestration
open PercLib.CriticalLRP.SecondMomentExchange

attribute [local instance] Classical.propDecidable

/-- A uniform bound on the source pivotal rate bounds each nonzero derivative
coefficient. -/
theorem abs_cutEdgeDeriv_le_of_rate_bound (M : SourceModelData)
    {I : Set ℝ} {Dc : ℝ} (hIpos : ∀ r ∈ I, 0 < r) (hDc : 0 ≤ Dc)
    (hDwin : ∀ r ∈ I, ((M.betaCrit : ℝ) * (-(deriv M.K r))) *
      ((M.ball r).ncard : ℝ) ≤ Dc) :
    ∀ r ∈ I, ∀ e : Sym2 M.V, |M.cutEdgeDeriv r e| ≤ Dc := by
  intro r hr e
  by_cases hs : inSupport M r e
  · obtain ⟨x, y, hxy, rfl, hdist⟩ := hs
    have h := (M.weight_incident_le (hIpos r hr) x {s(x, y)}).trans (hDwin r hr)
    simpa using h
  · rw [M.cutEdgeDeriv_eq_zero_of_not_support hs, abs_zero]
    exact hDc

/-- **The complete `hfluxDom` predecessor from sharpness.**  Finite expected
cluster volume at the right endpoint and a uniform incident-rate bound give
the exact summability input for every ordered signed monomial truncation. -/
theorem summable_fluxDom_clusterWeightTrunc_of_rightBound
    (M : SourceModelData) {n : ℕ} (P : Fin n → SourceMonomial M.d)
    (A : Finset M.V) {I : Set ℝ} {c Dc : ℝ}
    (hIc : ∀ r ∈ I, r ≤ c) (hIpos : ∀ r ∈ I, 0 < r) (hcpos : 0 < c) (hDc : 0 ≤ Dc)
    (hDwin : ∀ r ∈ I, ((M.betaCrit : ℝ) * (-(deriv M.K r))) *
      ((M.ball r).ncard : ℝ) ≤ Dc) (htop : M.cutMoment 1 c ≠ ⊤) :
    ∀ r ∈ I, Summable fun e : Sym2 M.V => |M.cutEdgeDeriv r e| *
      (2 * max (clusterWeightBound
        (fun i => orderedEval (fun u x => I59.latticeDot x u) (P i)) A) 0 *
        (M.cutLaw r).real {ω : Config M.V | e ∈ touchSet ω 0}) := by
  intro r hr
  have hvol := M.cutVolume_ne_top_of_rightBound hIc hIpos hcpos htop r hr
  have hdeg : ∀ x : M.V, ∀ u : Finset (Sym2 M.V),
      ∑ e ∈ u, |M.cutEdgeDeriv r e| * (if x ∈ e then (1 : ℝ) else 0) ≤ Dc := by
    intro x u
    exact (M.weight_incident_le (hIpos r hr) x u).trans (hDwin r hr)
  have hdeg' : ∀ x : M.V, ∀ u : Finset (Sym2 M.V),
      ∑ e ∈ u, |M.cutEdgeDeriv r e| *
        (@ite ℝ (x ∈ e)
          (@Sym2.Mem.decidable M.V (fun a b => Classical.propDecidable (a = b)) x e)
          (1 : ℝ) 0) ≤ Dc := by
    intro x u
    rw [show (∑ e ∈ u, |M.cutEdgeDeriv r e| *
          (@ite ℝ (x ∈ e)
            (@Sym2.Mem.decidable M.V (fun a b => Classical.propDecidable (a = b)) x e)
            (1 : ℝ) 0)) =
        ∑ e ∈ u, |M.cutEdgeDeriv r e| *
          (@ite ℝ (x ∈ e)
            (@Sym2.Mem.decidable M.V (fun a b => Fintype.decidablePiFintype a b) x e)
            (1 : ℝ) 0) from by
      refine Finset.sum_congr rfl fun e _ => ?_
      exact congrArg (fun t => |M.cutEdgeDeriv r e| * t)
        (CutoffFlux.ite_inst_irrel _ _ (1 : ℝ) 0)]
    exact hdeg x u
  have hbase := summable_abs_weight_touch (o := (0 : M.V)) (M.cutLaw r)
    (M.cutEdgeDeriv r) hDc hdeg' hvol
  exact (hbase.mul_left (2 * max (clusterWeightBound
    (fun i => orderedEval (fun u x => I59.latticeDot x u) (P i)) A) 0)).congr
      (fun e => by ring)

end PercLib.CriticalLRP.I529

namespace PercLib.CriticalLRP.I529

open PercLib.CriticalLRP
open PercLib.CriticalLRP.I528
open PercLib.CriticalLRP.I527
open PercLib.CriticalLRP.Orchestration
open PercLib.CriticalLRP.SecondMomentExchange

attribute [local instance] Classical.propDecidable

/-- The uncut counterpart of the single-edge pivotal bound. -/
theorem abs_cutEdgeDeriv_mul_pivotalFlux_clusterWeightTrunc_le
    (M : SourceModelData) {n : ℕ} (P : Fin n → SourceMonomial M.d)
    (A : Finset M.V) (r : ℝ) (e : Sym2 M.V) :
    |M.cutEdgeDeriv r e * pivotalFlux (M.cutLaw r)
        (clusterWeightTrunc (fun i => orderedEval (fun u x => I59.latticeDot x u) (P i)) 0 A) e| ≤
      |M.cutEdgeDeriv r e| *
        (2 * max (clusterWeightBound
          (fun i => orderedEval (fun u x => I59.latticeDot x u) (P i)) A) 0 *
          (M.cutLaw r).real {ω : Config M.V | e ∈ touchSet ω 0}) := by
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact abs_pivotalFlux_le (M.cutLaw r) (le_max_right _ _)
    (fun ω => (abs_clusterWeightTrunc_le _ 0 A ω).trans (le_max_left _ _))
    (measurable_clusterWeightTrunc _ 0 A) (clusterWeightTrunc_dep _ 0 A) e

/-- Summability of the larger-law touching events weighted by a constant on
cutoff support.  The per-vertex bound is the finite support degree, not a
false global finite-support claim. -/
theorem summable_supportConst_abs_mul_touch (M : SourceModelData) {c Dc : ℝ}
    (hDc : 0 ≤ Dc) (htop : M.cutMoment 1 c ≠ ⊤) :
    Summable fun e : Sym2 M.V => |(if inSupport M c e then Dc else 0)| *
      (M.cutLaw c).real {ω : Config M.V | e ∈ touchSet ω 0} := by
  classical
  have hvol : (∫⁻ ω, clusterVol ω (0 : M.V) ∂(M.cutLaw c)) ≠ ⊤ := by
    simpa only [Orchestration.SourceModelData.cutMoment, pow_one] using htop
  have hdeg : ∀ x : M.V, ∀ u : Finset (Sym2 M.V),
      ∑ e ∈ u, |(if inSupport M c e then Dc else 0)| *
        (if x ∈ e then (1 : ℝ) else 0) ≤ Dc * ((M.ball c).ncard : ℝ) := by
    intro x u
    calc
      _ ≤ ∑ e ∈ u, Dc * (if x ∈ e ∧ inSupport M c e then (1 : ℝ) else 0) := by
        apply Finset.sum_le_sum
        intro e he
        by_cases hx : x ∈ e <;> by_cases hs : inSupport M c e <;>
          simp [hx, hs, hDc, abs_of_nonneg hDc]
      _ = Dc * (((u.filter fun e => x ∈ e ∧ inSupport M c e).card : ℕ) : ℝ) := by
        simp_rw [mul_ite, mul_one, mul_zero]
        rw [← Finset.sum_filter]
        simp [mul_comm]
      _ ≤ Dc * ((M.ball c).ncard : ℝ) :=
        mul_le_mul_of_nonneg_left (M.card_filter_incidentSupport_le c x u) hDc
  have hdeg' : ∀ x : M.V, ∀ u : Finset (Sym2 M.V),
      ∑ e ∈ u, |(if inSupport M c e then Dc else 0)| *
        (@ite ℝ (x ∈ e)
          (@Sym2.Mem.decidable M.V (fun a b => Classical.propDecidable (a = b)) x e)
          (1 : ℝ) 0) ≤ Dc * ((M.ball c).ncard : ℝ) := by
    intro x u
    rw [show (∑ e ∈ u, |(if inSupport M c e then Dc else 0)| *
          (@ite ℝ (x ∈ e)
            (@Sym2.Mem.decidable M.V (fun a b => Classical.propDecidable (a = b)) x e)
            (1 : ℝ) 0)) =
        ∑ e ∈ u, |(if inSupport M c e then Dc else 0)| *
          (@ite ℝ (x ∈ e)
            (@Sym2.Mem.decidable M.V (fun a b => Fintype.decidablePiFintype a b) x e)
            (1 : ℝ) 0) from by
      refine Finset.sum_congr rfl fun e _ => ?_
      exact congrArg (fun t => |(if inSupport M c e then Dc else 0)| * t)
        (CutoffFlux.ite_inst_irrel _ _ (1 : ℝ) 0)]
    exact hdeg x u
  exact summable_abs_weight_touch (o := (0 : M.V)) (M.cutLaw c)
    (fun e => if inSupport M c e then Dc else 0)
    (D := Dc * ((M.ball c).ncard : ℝ))
    (mul_nonneg hDc (Nat.cast_nonneg _)) hdeg' hvol

end PercLib.CriticalLRP.I529

namespace PercLib.CriticalLRP.I529

open PercLib.CriticalLRP
open PercLib.CriticalLRP.I528
open PercLib.CriticalLRP.I527
open PercLib.CriticalLRP.Orchestration
open PercLib.CriticalLRP.SecondMomentExchange

attribute [local instance] Classical.propDecidable

/-- **Locally uniform finite-edge convergence for the full pivotal series.**
On a positive right-bounded source window, sharpness supplies one summable
majorant for every full (not `cutFun`) signed pivotal term.  Weierstrass then
gives exactly the T1 limit for the ordered monomial observable at each fixed
spatial truncation.  This theorem does not assert the separate insertion or
restored spatial limit. -/
theorem tendstoLocallyUniformlyOn_finsetSum_pivotalFlux_clusterWeightTrunc_of_rightBound
    (M : SourceModelData) {n : ℕ} (P : Fin n → SourceMonomial M.d)
    (A : Finset M.V) (S : ℕ → Finset (Sym2 M.V)) (hSmono : Monotone S)
    (hS : ∀ e : Sym2 M.V, ∃ k, e ∈ S k)
    {I : Set ℝ} {c Dc : ℝ} (hIc : ∀ r ∈ I, r ≤ c) (hIpos : ∀ r ∈ I, 0 < r)
    (hcpos : 0 < c) (hDc : 0 ≤ Dc)
    (hDwin : ∀ r ∈ I, ((M.betaCrit : ℝ) * (-(deriv M.K r))) *
      ((M.ball r).ncard : ℝ) ≤ Dc) (htop : M.cutMoment 1 c ≠ ⊤) :
    TendstoLocallyUniformlyOn
      (fun k r => ∑ e ∈ S k, M.cutEdgeDeriv r e * pivotalFlux (M.cutLaw r)
        (clusterWeightTrunc (fun i => orderedEval (fun u x => I59.latticeDot x u) (P i)) 0 A) e)
      (fun r => ∑' e : Sym2 M.V, M.cutEdgeDeriv r e * pivotalFlux (M.cutLaw r)
        (clusterWeightTrunc (fun i => orderedEval (fun u x => I59.latticeDot x u) (P i)) 0 A) e)
      atTop I := by
  classical
  let C : ℝ := 2 * max (clusterWeightBound
    (fun i => orderedEval (fun u x => I59.latticeDot x u) (P i)) A) 0
  let u : Sym2 M.V → ℝ := fun e => |(if inSupport M c e then Dc else 0)| *
    (C * (M.cutLaw c).real {ω : Config M.V | e ∈ touchSet ω 0})
  have hbase := summable_supportConst_abs_mul_touch M hDc htop
  have hu : Summable u := by
    exact (hbase.mul_left C).congr (fun e => by dsimp only [u]; ring)
  refine tendstoLocallyUniformlyOn_finsetSum_of_dominated S hSmono hS hu ?_
  intro e r hr
  rw [Real.norm_eq_abs]
  apply (abs_cutEdgeDeriv_mul_pivotalFlux_clusterWeightTrunc_le M P A r e).trans
  by_cases hs : inSupport M r e
  · have hsc : inSupport M c e := by
      obtain ⟨x, y, hxy, he, hd⟩ := hs
      exact ⟨x, y, hxy, he, hd.trans (hIc r hr)⟩
    have hcoeff := abs_cutEdgeDeriv_le_of_rate_bound M hIpos hDc hDwin r hr e
    have htouch := M.m1_real_touchSet_mono_radius (hIpos r hr) hcpos (hIc r hr) e
    dsimp only [u, C]
    rw [ite_eq_left hsc, abs_of_nonneg hDc]
    exact mul_le_mul hcoeff (mul_le_mul_of_nonneg_left htouch (by positivity))
      (by positivity) hDc
  · rw [M.cutEdgeDeriv_eq_zero_of_not_support hs, abs_zero, zero_mul]
    dsimp only [u, C]
    positivity

end PercLib.CriticalLRP.I529

#print axioms PercLib.CriticalLRP.I529.abs_restoredSplitTerm_full_sub_truncated_le_envelope_sub
#print axioms PercLib.CriticalLRP.I529.abs_sourceClosedRestoredIncrementReal_sub_le_envelope_sub_mk
#print axioms PercLib.CriticalLRP.I529.summable_fluxDom_clusterWeightTrunc_of_rightBound
#print axioms PercLib.CriticalLRP.I529.tendstoLocallyUniformlyOn_finsetSum_pivotalFlux_clusterWeightTrunc_of_rightBound

#print axioms PercLib.CriticalLRP.I529.abs_restoredIncrement_full_sub_truncated_le_envelope_sub
#print axioms PercLib.CriticalLRP.I529.abs_closedRestoredIncrementReal_sub_le_envelope_sub_mk
#print axioms PercLib.CriticalLRP.I529.abs_sum_cutEdgeDeriv_mul_pivotalFlux_cutFun_clusterWeightTrunc_le
#print axioms PercLib.CriticalLRP.I529.summable_supportConst_abs_mul_touch
