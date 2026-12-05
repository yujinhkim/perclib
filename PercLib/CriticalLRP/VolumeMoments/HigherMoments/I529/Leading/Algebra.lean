/-
Reviewed conditional normalized leading assembly from smx9ymoo4/m2.
Restored/mixed-cluster and common moment inputs remain explicit.
-/

/-
Exact restored-flux splitting algebra for the scoped I.5.29 assembly.
-/

module

public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I529.Leading.Defs

/-! # The complete restored flux is the sum of its actual splitting terms -/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Set
open scoped BigOperators Topology

namespace PercLib.CriticalLRP.I529

open PercLib.CriticalLRP
open PercLib.CriticalLRP.I527
open PercLib.CriticalLRP.I528
open PercLib.CriticalLRP.Orchestration
open LongRangePercolation.LatticeBallRiemann

attribute [local instance] Classical.propDecidable

@[simp] theorem mem_splittingFinset {d n : ℕ} (P : Fin n → SourceMonomial d)
    (i : SplittingIndex d n) :
    i ∈ splittingFinset P ↔ i.1.Nonempty ∧ i.2 ∈ familySplittingSet P i.1 := by
  rcases i with ⟨I, S⟩
  simp [splittingFinset]

/-- The full restored increment on actual clusters is exactly the finite sum
of all its nonempty oriented splitting contributions. -/
theorem restoredIncrementReal_eq_sum_splitting {V : Type*} [Countable V]
    [AddCommGroup V] {d n : ℕ} (ell : (Fin d → ℝ) → V → ℝ)
    (P : Fin n → SourceMonomial d) (o x y : V) (ω : Config V) :
    restoredIncrementReal ell P o x y ω =
      ∑ i ∈ splittingFinset P,
        orientedRestoredSplitReal ell P o x y i.1 i.2 ω := by
  by_cases hx : x ∈ cluster ω o
  · by_cases hy : y ∈ cluster ω o
    · simp [restoredIncrementReal, orientedRestoredSplitReal, hx, hy]
    · by_cases hKo : (cluster ω o).Finite
      · by_cases hKy : (cluster ω y).Finite
        · simp only [restoredIncrementReal, orientedRestoredSplitReal, hx, hy,
            hKo, hKy, ite_true, ite_false, dite_true]
          rw [restoredIncrement]
          exact Finset.sum_sigma' _ _ _
        · simp [restoredIncrementReal, orientedRestoredSplitReal, hx, hy, hKo, hKy]
      · simp [restoredIncrementReal, orientedRestoredSplitReal, hx, hy, hKo]
  · simp [restoredIncrementReal, orientedRestoredSplitReal, hx]

/-- Both orientations and the closed-coordinate test commute with the finite
family-splitting sum. -/
theorem closedRestoredIncrementReal_eq_sum_splitting {V : Type*} [Countable V]
    [AddCommGroup V] {d n : ℕ} (ell : (Fin d → ℝ) → V → ℝ)
    (P : Fin n → SourceMonomial d) (o : V) (e : Sym2 V) (ω : Config V) :
    closedRestoredIncrementReal ell P o e ω =
      ∑ i ∈ splittingFinset P, closedRestoredSplitReal ell P o i.1 i.2 e ω := by
  induction e using Sym2.inductionOn with
  | _ x y =>
      simp only [closedRestoredIncrementReal, closedRestoredSplitReal, Sym2.lift_mk]
      by_cases he : s(x, y) ∈ ω
      · simp [he]
      · simp only [he, ite_false]
        rw [restoredIncrementReal_eq_sum_splitting,
          restoredIncrementReal_eq_sum_splitting]
        simp only [Finset.sum_add_distrib]

/-- The source-support wrapper preserves the exact splitting expansion. -/
theorem sourceClosedRestoredIncrementReal_eq_sum_splitting (M : SourceModelData)
    (r : ℝ) {n : ℕ} (P : Fin n → SourceMonomial M.d) (e : Sym2 M.V)
    (ω : Config M.V) :
    sourceClosedRestoredIncrementReal M r (fun u x => I59.latticeDot x u) P e ω =
      ∑ i ∈ splittingFinset P, sourceClosedRestoredSplitReal M r P i.1 i.2 e ω := by
  by_cases he : Orchestration.inSupport M r e
  · simp only [sourceClosedRestoredIncrementReal, sourceClosedRestoredSplitReal,
      he, ite_true]
    exact closedRestoredIncrementReal_eq_sum_splitting _ _ _ _ _
  · simp [sourceClosedRestoredIncrementReal, sourceClosedRestoredSplitReal, he]

/-- **Exact percolating `R_i` decomposition.**  The interchange hypotheses are
only the genuine finite-moment and countable signed restored-flux predecessors;
no asymptotic error or two-cluster decoupling is assumed. -/
theorem tsum_sourceClosedRestoredIncrementReal_eq_sum_splittingFlux
    (M : SourceModelData) (r : ℝ) {n : ℕ} (P : Fin n → SourceMonomial M.d)
    (hInt : ∀ e : Sym2 M.V, ∀ i ∈ splittingFinset P,
      Integrable (sourceClosedRestoredSplitReal M r P i.1 i.2 e) (M.cutLaw r))
    (hSum : ∀ i ∈ splittingFinset P, Summable fun e : Sym2 M.V =>
      ∫ ω, sourceClosedRestoredSplitReal M r P i.1 i.2 e ω ∂(M.cutLaw r)) :
    (∑' e : Sym2 M.V, ∫ ω, sourceClosedRestoredIncrementReal M r
      (fun u x => I59.latticeDot x u) P e ω ∂(M.cutLaw r)) =
      ∑ i ∈ splittingFinset P, splittingContribution M r P i := by
  calc
    _ = ∑' e : Sym2 M.V, ∑ i ∈ splittingFinset P,
        ∫ ω, sourceClosedRestoredSplitReal M r P i.1 i.2 e ω ∂(M.cutLaw r) := by
      apply tsum_congr
      intro e
      rw [← MeasureTheory.integral_finsetSum _ (hInt e)]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun ω =>
        sourceClosedRestoredIncrementReal_eq_sum_splitting M r P e ω
    _ = ∑ i ∈ splittingFinset P, ∑' e : Sym2 M.V,
        ∫ ω, sourceClosedRestoredSplitReal M r P i.1 i.2 e ω ∂(M.cutLaw r) :=
      Summable.tsum_finsetSum hSum
    _ = _ := rfl

/-- The old-cluster `Fin`-enumerated product is exactly the product over the
complement occurring in `restoredSplitTerm`; no dummy coordinate or extra
cluster-volume factor is present. -/
theorem finiteWeightSum_oldSplitFactors (M : SourceModelData) {n : ℕ}
    (P : Fin n → SourceMonomial M.d) (I : Finset (Fin n)) (A : Finset M.V) :
    I528.finiteWeightSum
      (fun j : Fin Iᶜ.card => (P (Iᶜ.orderEmbOfFin rfl j)).eval) A =
      ∏ i ∈ Iᶜ, ∑ x ∈ A, (P i).eval x := by
  unfold I528.finiteWeightSum
  calc
    (∏ j : Fin Iᶜ.card, ∑ x ∈ A, (P (Iᶜ.orderEmbOfFin rfl j)).eval x) =
        ∏ i : {j : Fin n // j ∈ Iᶜ}, ∑ x ∈ A, (P i).eval x := by
      apply Fintype.prod_equiv (Iᶜ.orderIsoOfFin rfl)
      intro j
      rfl
    _ = _ := Finset.prod_attach Iᶜ (fun i => ∑ x ∈ A, (P i).eval x)

/-- The translated restored-cluster product is exactly the `I`-indexed product
in the trinomial splitting. -/
theorem finiteWeightSum_newSplitFactors (M : SourceModelData) {n : ℕ}
    (I : Finset (Fin n)) (S : (i : I) → Fin 3 → Multiset (Fin M.d → ℝ))
    (A : Finset M.V) :
    I528.finiteWeightSum
      (fun j : Fin I.card => multisetEval (fun u z => I59.latticeDot z u)
        (S (I.orderIsoOfFin rfl j) 1)) A =
      ∏ i : I, ∑ x ∈ A, multisetEval (fun u z => I59.latticeDot z u) (S i 1) x := by
  unfold I528.finiteWeightSum
  exact Fintype.prod_equiv (I.orderIsoOfFin rfl) _ _ (fun _ => rfl)

/-- Translation of the new-cluster weight does not change its `Fin`-indexed
subset representation. -/
theorem finiteWeightSum_newTranslatedSplitFactors (M : SourceModelData) {n : ℕ}
    (I : Finset (Fin n)) (S : (i : I) → Fin 3 → Multiset (Fin M.d → ℝ))
    (A : Finset M.V) (y : M.V) :
    I528.finiteWeightSum
      (fun j : Fin I.card => fun z => multisetEval (fun u z => I59.latticeDot z u)
        (S (I.orderIsoOfFin rfl j) 1) (z - y)) A =
      ∏ i : I, ∑ x ∈ A, multisetEval (fun u z => I59.latticeDot z u) (S i 1) (x - y) := by
  unfold I528.finiteWeightSum
  exact Fintype.prod_equiv (I.orderIsoOfFin rfl) _ _ (fun _ => rfl)

/-- **Direct source fingerprint of one restored summand.**  The factors whose
expectations define `twoClusterFactor` are literally the old and translated-new
factors of `restoredSplitTerm`; the remaining product is exactly the bridge
summand integrated over the source ball. -/
theorem restoredSplitTerm_eq_attachment_bridge_new_old
    (M : SourceModelData) {n : ℕ} (P : Fin n → SourceMonomial M.d)
    (I : Finset (Fin n)) (S : (i : I) → Fin 3 → Multiset (Fin M.d → ℝ))
    (A B : Finset M.V) (x y : M.V) :
    I528.restoredSplitTerm (fun u z => I59.latticeDot z u) A B P I S x y =
      (I528.familyMultiplicity P I S : ℝ) *
        (((oldAttachment M I S x) *
            (∏ i : I, multisetEval (fun u z => I59.latticeDot z u) (S i 2) (y - x))) *
          I528.finiteWeightSum
            (fun j : Fin I.card => fun z => multisetEval (fun u z => I59.latticeDot z u)
              (S (I.orderIsoOfFin rfl j) 1) (z - y)) B *
          I528.finiteWeightSum
            (fun j : Fin Iᶜ.card => (P (Iᶜ.orderEmbOfFin rfl j)).eval) A) := by
  rw [finiteWeightSum_newTranslatedSplitFactors, finiteWeightSum_oldSplitFactors]
  simp only [I528.restoredSplitTerm, oldAttachment, Finset.prod_mul_distrib,
    I528.orderedEval, I527.SourceMonomial.eval]
  ring

/-- On a finite old cluster the rooted observable in `oldSplitMoment` is the
rooted attachment sum times exactly the source complement product. -/
theorem rootedClusterProductReal_oldSplit_eq_of_finite
    (M : SourceModelData) {n : ℕ} (P : Fin n → SourceMonomial M.d)
    (I : Finset (Fin n)) (S : (i : I) → Fin 3 → Multiset (Fin M.d → ℝ))
    (o : M.V) {ω : Config M.V} (hK : (cluster ω o).Finite) :
    I528.rootedClusterProductReal (oldAttachment M I S)
      (fun j : Fin Iᶜ.card => (P (Iᶜ.orderEmbOfFin rfl j)).eval) o ω =
      (∑ x ∈ hK.toFinset, oldAttachment M I S x) *
        ∏ i ∈ Iᶜ, ∑ z ∈ hK.toFinset, (P i).eval z := by
  unfold I528.rootedClusterProductReal
  rw [I528.clusterSpatialReal_eq_sum_of_finite _ _ hK,
    I528.clusterProductReal_eq_finiteWeightSum_of_finite _ _ hK,
    finiteWeightSum_oldSplitFactors]

/-- On a finite restored cluster the observable in `newSplitMoment` is exactly
the source `I`-indexed ordered product. -/
theorem clusterProductReal_newSplit_eq_of_finite
    (M : SourceModelData) {n : ℕ}
    (I : Finset (Fin n)) (S : (i : I) → Fin 3 → Multiset (Fin M.d → ℝ))
    (o : M.V) {ω : Config M.V} (hK : (cluster ω o).Finite) :
    I528.clusterProductReal
      (fun j : Fin I.card => multisetEval (fun u z => I59.latticeDot z u)
        (S (I.orderIsoOfFin rfl j) 1)) o ω =
      ∏ i : I, ∑ z ∈ hK.toFinset,
        multisetEval (fun u z => I59.latticeDot z u) (S i 1) z := by
  rw [I528.clusterProductReal_eq_finiteWeightSum_of_finite _ _ hK,
    finiteWeightSum_newSplitFactors]

/-- Definitionally exact separation into the genuine restored/decoupling
residual and the discrete two-cluster leading term. -/
theorem splittingContribution_eq_residual_add_ball_mul_factor
    (M : SourceModelData) (r : ℝ) {n : ℕ} (P : Fin n → SourceMonomial M.d)
    (I : Finset (Fin n)) (S : (i : I) → Fin 3 → Multiset (Fin M.d → ℝ)) :
    restoredSplitFlux M r P I S = restoredSplitResidual M r P I S +
      sourceBridgeBallSum M r I S * twoClusterFactor M r P I S := by
  unfold restoredSplitResidual
  ring

/-- The signed leading product is the absolute two-cluster factor times the
actual source unit-ball bridge integral. -/
theorem leadingSplitProduct_eq_factor_mul_integral
    (M : SourceModelData) (r : ℝ) {n : ℕ} (P : Fin n → SourceMonomial M.d)
    (I : Finset (Fin n)) (S : (i : I) → Fin 3 → Multiset (Fin M.d → ℝ)) :
    leadingSplitProduct M r P I S = twoClusterFactor M r P I S *
      splittingUnitBallIntegral M I S := rfl

end PercLib.CriticalLRP.I529

#print axioms PercLib.CriticalLRP.I529.restoredIncrementReal_eq_sum_splitting
#print axioms PercLib.CriticalLRP.I529.closedRestoredIncrementReal_eq_sum_splitting
#print axioms PercLib.CriticalLRP.I529.tsum_sourceClosedRestoredIncrementReal_eq_sum_splittingFlux
#print axioms PercLib.CriticalLRP.I529.finiteWeightSum_oldSplitFactors
#print axioms PercLib.CriticalLRP.I529.finiteWeightSum_newSplitFactors
#print axioms PercLib.CriticalLRP.I529.restoredSplitTerm_eq_attachment_bridge_new_old
#print axioms PercLib.CriticalLRP.I529.rootedClusterProductReal_oldSplit_eq_of_finite
#print axioms PercLib.CriticalLRP.I529.clusterProductReal_newSplit_eq_of_finite
