/-
Constant-monomial observables behind the I.5.29 hA normalization obstruction.
These definitions and proofs are evaluated configuration by configuration,
including infinite clusters, before any expectation or asymptotic is invoked.
-/

module

public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I529.Leading.SourceBound.Signed
public import PercLib.CriticalLRP.VolumeMoments.FirstMoment.Divergence

/-! # Empty-monomial cluster observables and the constant splitting -/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology

namespace PercLib.CriticalLRP.I529

open PercLib.CriticalLRP
open PercLib.CriticalLRP.I527
open PercLib.CriticalLRP.I528
open PercLib.CriticalLRP.Orchestration

attribute [local instance] Classical.propDecidable

/-- The signed constant-one spatial observable agrees everywhere with the real
cutoff-cluster cardinality convention: finite cardinality on finite clusters
and zero (the real totalization of infinity) on infinite clusters. -/
theorem clusterSpatialReal_one {V : Type*} [Countable V] [AddCommGroup V]
    (o : V) (ω : Config V) :
    I528.clusterSpatialReal (fun _ => (1 : ℝ)) o ω = (clusterVol ω o).toReal := by
  classical
  by_cases hK : (cluster ω o).Finite
  · rw [I528.clusterSpatialReal_eq_sum_of_finite _ _ hK]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [clusterVol_eq_encard, hK.encard_eq_coe_toFinset_card]
    simp
  · have hinf : (cluster ω o).Infinite := hK
    have hnot : ¬Summable ((cluster ω o).indicator (fun _ => (1 : ℝ))) := by
      intro hs
      have hsub : Summable (fun _ : cluster ω o => (1 : ℝ)) := by
        have h := summable_subtype_iff_indicator.mpr hs
        simpa only [Function.comp_def] using h
      have : Finite (cluster ω o) := Finite.of_summable_const (by norm_num) hsub
      exact hK (Set.toFinite _)
    rw [I528.clusterSpatialReal, tsum_eq_zero_of_not_summable hnot,
      clusterVol_eq_encard, Set.encard_eq_top hinf]
    simp

/-- A zero-coordinate ordered monomial contributes exactly one, independently
of the configuration. -/
theorem clusterProductReal_finZero_one {V : Type*} [Countable V] [AddCommGroup V]
    (o : V) (ω : Config V) :
    I528.clusterProductReal (fun _ : Fin 0 => fun _ : V => (1 : ℝ)) o ω = 1 := by
  simp [I528.clusterProductReal]

/-- A one-coordinate constant monomial is the same real cluster cardinality as
`clusterSpatialReal_one`; repetitions and the function-indexed definition are
retained through `Equiv.funUnique`. -/
theorem clusterProductReal_finOne_one {V : Type*} [Countable V] [AddCommGroup V]
    (o : V) (ω : Config V) :
    I528.clusterProductReal (fun _ : Fin 1 => fun _ : V => (1 : ℝ)) o ω =
      (clusterVol ω o).toReal := by
  rw [← clusterSpatialReal_one o ω]
  unfold I528.clusterProductReal I528.clusterSpatialReal
  rw [← (Equiv.funUnique (Fin 1) V).tsum_eq]
  apply tsum_congr
  intro x
  simp [Fin.forall_fin_one, Equiv.funUnique, Equiv.piUnique, Set.indicator_apply]

/-- Real Bochner integration of the cluster cardinality agrees with the real
part of `cutMoment 1` whenever that extended first moment is finite. -/
theorem integral_clusterVol_toReal_eq_cutMoment (M : SourceModelData) (r : ℝ)
    (hfin : M.cutMoment 1 r ≠ ∞) :
    (∫ ω, (clusterVol ω (0 : M.V)).toReal ∂(M.cutLaw r)) =
      (M.cutMoment 1 r).toReal := by
  have htop : (∫⁻ ω, clusterVol ω (0 : M.V) ∂(M.cutLaw r)) ≠ ∞ := by
    simpa only [SourceModelData.cutMoment, pow_one] using hfin
  simpa only [SourceModelData.cutMoment, pow_one] using
    (integral_toReal (measurable_clusterVol (0 : M.V)).aemeasurable
      (ae_lt_top (measurable_clusterVol (0 : M.V)) htop))

/-- Every three-colour factor of a degree-zero monomial is empty. -/
@[simp] theorem splitFactor_constantSourceMonomial {d : ℕ}
    (c : I528.Colouring (constantSourceMonomial d)) (k : Fin 3) :
    I528.splitFactor (constantSourceMonomial d) c k = 0 := by
  apply Multiset.eq_zero_of_forall_notMem
  intro u hu
  simp only [I528.splitFactor, Multiset.mem_map] at hu
  obtain ⟨j, _, _⟩ := hu
  exact Fin.elim0 j

/-- The constant splitting belongs to the actual finite splitting family. -/
theorem constantSplittingIndex_mem (M : SourceModelData) :
    constantSplittingIndex M.d ∈ splittingFinset (constantMonomialFamily M.d) := by
  apply (mem_splittingFinset (constantMonomialFamily M.d)
    (constantSplittingIndex M.d)).2
  constructor
  · simp [constantSplittingIndex]
  · unfold I528.familySplittingSet
    rw [Fintype.mem_piFinset]
    intro i
    have hsplit : (fun _ : Fin 3 => (0 : Multiset (Fin M.d → ℝ))) ∈
        I528.splittingSet (constantSourceMonomial M.d) := by
      unfold I528.splittingSet
      rw [Finset.mem_image]
      refine ⟨fun _ : Fin 0 => (0 : Fin 3), Finset.mem_univ _, ?_⟩
      funext k
      apply Multiset.eq_zero_of_forall_notMem
      intro u hu
      simp only [I528.splitFactor, Multiset.mem_map] at hu
      obtain ⟨j, _, _⟩ := hu
      exact Fin.elim0 j
    simpa [constantMonomialFamily, constantSplittingIndex] using hsplit

/-- Its bridge degree is exactly zero. -/
@[simp] theorem constantSplittingIndex_thirdDegree (d : ℕ) :
    splittingThirdDegree (constantSplittingIndex d) = 0 := by
  simp [splittingThirdDegree, constantSplittingIndex, I528.thirdDegree]

/-- The old-cluster moment of the same splitting is also the real first cutoff
moment: the attachment is empty and the complement has zero coordinates. -/
theorem oldSplitMoment_constantSplittingIndex (M : SourceModelData) (r : ℝ)
    (hfin : M.cutMoment 1 r ≠ ∞) :
    oldSplitMoment M r (constantMonomialFamily M.d)
      (constantSplittingIndex M.d).1 (constantSplittingIndex M.d).2 =
      (M.cutMoment 1 r).toReal := by
  have hpoint : ∀ ω : Config M.V,
      I528.rootedClusterProductReal
        (oldAttachment M (constantSplittingIndex M.d).1 (constantSplittingIndex M.d).2)
        (fun j : Fin (constantSplittingIndex M.d).1ᶜ.card =>
          ((constantMonomialFamily M.d)
            ((constantSplittingIndex M.d).1ᶜ.orderEmbOfFin rfl j)).eval)
        (0 : M.V) ω = (clusterVol ω (0 : M.V)).toReal := by
    intro ω
    rw [I528.rootedClusterProductReal]
    have hatt : oldAttachment M (constantSplittingIndex M.d).1
        (constantSplittingIndex M.d).2 = (fun _ : M.V => (1 : ℝ)) := by
      funext x
      simp [oldAttachment, constantSplittingIndex, I528.multisetEval]
    rw [hatt, clusterSpatialReal_one]
    have hprod : I528.clusterProductReal
        (fun j : Fin (constantSplittingIndex M.d).1ᶜ.card =>
          ((constantMonomialFamily M.d)
            ((constantSplittingIndex M.d).1ᶜ.orderEmbOfFin rfl j)).eval)
        (0 : M.V) ω = 1 := by
      change I528.clusterProductReal
        (fun _ : Fin 0 => fun x : M.V => (constantSourceMonomial M.d).eval x)
        (0 : M.V) ω = 1
      have hfun : (fun _ : Fin 0 => fun x : M.V =>
          (constantSourceMonomial M.d).eval x) =
          (fun _ : Fin 0 => fun _ : M.V => (1 : ℝ)) := by
        funext j x
        change (∏ j : Fin 0, I59.latticeDot x (Fin.elim0 j)) = 1
        simp
      rw [hfun]
      exact clusterProductReal_finZero_one (0 : M.V) ω
    rw [hprod, mul_one]
  simp only [oldSplitMoment]
  rw [integral_congr_ae (Filter.Eventually.of_forall hpoint)]
  exact integral_clusterVol_toReal_eq_cutMoment M r hfin

/-- The unique degree-zero splitting has multiplicity one. -/
@[simp] theorem familyMultiplicity_constantSplittingIndex (d : ℕ) :
    I528.familyMultiplicity (constantMonomialFamily d)
      (constantSplittingIndex d).1 (constantSplittingIndex d).2 = 1 := by
  have hfun : ∀ c : I528.Colouring (constantSourceMonomial d),
      I528.splitFactor (constantSourceMonomial d) c = (fun _ => 0) := by
    intro c
    funext k
    exact splitFactor_constantSourceMonomial c k
  have hfilter : (Finset.univ.filter fun c : I528.Colouring (constantSourceMonomial d) =>
      I528.splitFactor (constantSourceMonomial d) c = (fun _ => 0)) = Finset.univ := by
    apply Finset.filter_true_of_mem
    intro c _
    exact hfun c
  have hmult : I528.multiplicity (constantSourceMonomial d) (fun _ => 0) = 1 := by
    unfold I528.multiplicity
    rw [hfilter, Finset.card_univ, Fintype.card_eq_one_iff]
    refine ⟨fun _ : Fin 0 => (0 : Fin 3), fun c => ?_⟩
    funext j
    exact Fin.elim0 j
  simp [I528.familyMultiplicity, constantSplittingIndex, constantMonomialFamily, hmult]

/-- Its new-cluster moment is exactly the real first cutoff moment. -/
theorem newSplitMoment_constantSplittingIndex (M : SourceModelData) (r : ℝ)
    (hfin : M.cutMoment 1 r ≠ ∞) :
    newSplitMoment M r (constantSplittingIndex M.d).1
      (constantSplittingIndex M.d).2 = (M.cutMoment 1 r).toReal := by
  have hpoint : ∀ ω : Config M.V,
      I528.clusterProductReal
        (fun j : Fin (constantSplittingIndex M.d).1.card =>
          multisetEval (fun u z => I59.latticeDot z u)
            ((constantSplittingIndex M.d).2
              ((constantSplittingIndex M.d).1.orderIsoOfFin rfl j) 1))
        (0 : M.V) ω = (clusterVol ω (0 : M.V)).toReal := by
    intro ω
    change I528.clusterProductReal
      (fun _ : Fin 1 => fun x : M.V =>
        multisetEval (fun u z => I59.latticeDot z u) 0 x) (0 : M.V) ω =
      (clusterVol ω (0 : M.V)).toReal
    simpa only [I528.multisetEval, Multiset.map_zero, Multiset.prod_zero] using
      (clusterProductReal_finOne_one (V := M.V) (0 : M.V) ω)
  simp only [newSplitMoment]
  rw [integral_congr_ae (Filter.Eventually.of_forall hpoint)]
  exact integral_clusterVol_toReal_eq_cutMoment M r hfin

/-- The source-ball integral of the constant splitting is one. -/
@[simp] theorem splittingUnitBallIntegral_constantSplittingIndex (M : SourceModelData) :
    splittingUnitBallIntegral M (constantSplittingIndex M.d).1
      (constantSplittingIndex M.d).2 = 1 := by
  apply splittingUnitBallIntegral_eq_one_of_empty M (constantSplittingIndex M.d).2
  intro _
  rfl

/-- The actual two-cluster factor is the square of the first cutoff moment. -/
theorem twoClusterFactor_constantSplittingIndex (M : SourceModelData) (r : ℝ)
    (hfin : M.cutMoment 1 r ≠ ∞) :
    twoClusterFactor M r (constantMonomialFamily M.d)
      (constantSplittingIndex M.d).1 (constantSplittingIndex M.d).2 =
      ((M.cutMoment 1 r).toReal) ^ 2 := by
  unfold twoClusterFactor
  rw [familyMultiplicity_constantSplittingIndex]
  norm_num
  rw [oldSplitMoment_constantSplittingIndex M r hfin,
    newSplitMoment_constantSplittingIndex M r hfin]
  ring

/-- The actual indexed leading term is the same square. -/
theorem splittingLeading_constantSplittingIndex (M : SourceModelData) (r : ℝ)
    (hfin : M.cutMoment 1 r ≠ ∞) :
    splittingLeading M r (constantMonomialFamily M.d) (constantSplittingIndex M.d) =
      ((M.cutMoment 1 r).toReal) ^ 2 := by
  unfold splittingLeading leadingSplitProduct
  rw [twoClusterFactor_constantSplittingIndex M r hfin,
    splittingUnitBallIntegral_constantSplittingIndex]
  ring

/-- The literal fixed-`B` bound for the constant splitting is incompatible with
an unbounded first cutoff moment. No positivity assumption on `B` is needed. -/
theorem not_tendsto_cutMoment_toReal_atTop_of_constant_bound
    (M : SourceModelData) (B : ℝ)
    (hfin : ∀ᶠ r : ℝ in atTop, M.cutMoment 1 r ≠ ∞)
    (hbound : ∀ᶠ r : ℝ in atTop,
      |r ^ (splittingThirdDegree (constantSplittingIndex M.d) : ℝ) *
        splittingLeading M r (constantMonomialFamily M.d) (constantSplittingIndex M.d)| ≤
        B * (M.cutMoment 1 r).toReal) :
    ¬Tendsto (fun r : ℝ => (M.cutMoment 1 r).toReal) atTop atTop := by
  intro hdiv
  have hle : ∀ᶠ r : ℝ in atTop, (M.cutMoment 1 r).toReal ≤ B := by
    filter_upwards [hfin, hbound,
      hdiv.eventually (eventually_gt_atTop (0 : ℝ))] with r hr hA hrpos
    have heq : |r ^ (splittingThirdDegree (constantSplittingIndex M.d) : ℝ) *
        splittingLeading M r (constantMonomialFamily M.d) (constantSplittingIndex M.d)| =
        ((M.cutMoment 1 r).toReal) ^ 2 := by
      rw [constantSplittingIndex_thirdDegree, Nat.cast_zero, Real.rpow_zero, one_mul,
        splittingLeading_constantSplittingIndex M r hr]
      exact abs_of_nonneg (sq_nonneg _)
    rw [heq] at hA
    by_contra hnle
    have hgt : B < (M.cutMoment 1 r).toReal := lt_of_not_ge hnle
    nlinarith [mul_pos hrpos (sub_pos.mpr hgt)]
  obtain ⟨r, hrle, hrgt⟩ :=
    (hle.and (hdiv.eventually (eventually_ge_atTop (B + 1)))).exists
  linarith

/-- **No fixed `B` can instantiate literal hA at the degree-zero printed scale.**
The hypotheses are exactly the infinite uncut critical mean and eventual finite
cutoff first moments used by the existing real-divergence theorem. -/
theorem no_uniform_hA_at_firstMoment_scale (M : SourceModelData) (B : ℝ)
    (htop : (∫⁻ ω, clusterVol ω (0 : M.V) ∂(M.law M.betaCrit)) = ∞)
    (hfin : ∀ᶠ r : ℝ in atTop, M.cutMoment 1 r ≠ ∞) :
    ¬ (∀ᶠ r : ℝ in atTop, ∀ i ∈ splittingFinset (constantMonomialFamily M.d),
      |r ^ (splittingThirdDegree i : ℝ) *
        splittingLeading M r (constantMonomialFamily M.d) i| ≤
        B * (M.cutMoment 1 r).toReal) := by
  intro hA
  have hbound : ∀ᶠ r : ℝ in atTop,
      |r ^ (splittingThirdDegree (constantSplittingIndex M.d) : ℝ) *
        splittingLeading M r (constantMonomialFamily M.d) (constantSplittingIndex M.d)| ≤
        B * (M.cutMoment 1 r).toReal := by
    filter_upwards [hA] with r hr
    exact hr (constantSplittingIndex M.d) (constantSplittingIndex_mem M)
  apply not_tendsto_cutMoment_toReal_atTop_of_constant_bound M B hfin hbound
  have hdiv := I42C.tendsto_cutMassAt_atTop_nhds_top M htop
  have hfinMass : ∀ᶠ r : ℝ in atTop, M.cutMassAt r 0 ≠ ∞ := by
    simpa only [Orchestration.SourceModelData.cutMassAt_zero_eq_cutMoment] using hfin
  have hreal := I42C.tendsto_cutMassAt_toReal_atTop M hdiv hfinMass
  simpa only [Orchestration.SourceModelData.cutMassAt_zero_eq_cutMoment] using hreal

end PercLib.CriticalLRP.I529

#print axioms PercLib.CriticalLRP.I529.clusterSpatialReal_one
#print axioms PercLib.CriticalLRP.I529.clusterProductReal_finZero_one
#print axioms PercLib.CriticalLRP.I529.clusterProductReal_finOne_one
#print axioms PercLib.CriticalLRP.I529.integral_clusterVol_toReal_eq_cutMoment
#print axioms PercLib.CriticalLRP.I529.constantSplittingIndex_mem
#print axioms PercLib.CriticalLRP.I529.oldSplitMoment_constantSplittingIndex
#print axioms PercLib.CriticalLRP.I529.familyMultiplicity_constantSplittingIndex
#print axioms PercLib.CriticalLRP.I529.newSplitMoment_constantSplittingIndex
#print axioms PercLib.CriticalLRP.I529.twoClusterFactor_constantSplittingIndex
#print axioms PercLib.CriticalLRP.I529.splittingLeading_constantSplittingIndex
#print axioms PercLib.CriticalLRP.I529.no_uniform_hA_at_firstMoment_scale
