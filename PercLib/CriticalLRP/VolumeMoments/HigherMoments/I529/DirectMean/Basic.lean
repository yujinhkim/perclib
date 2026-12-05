/-
Source: supplied tom1.pdf, Lemma I.5.29, (I.5.35)--(I.5.36),
paper-tex.txt lines 2565--2589.  Exact ordered displacement expansion used
before Lemma I.5.27; this is not the restored-residual theorem.
-/

module

public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I529.Leading.Assembly
public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I527.Conditional.Defs
public import PercLib.CriticalLRP.Analysis.GyrationMoments.I52CaseOne.Assembly

/-! # Ordered displacement colourings for the direct I.5.29 mean -/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology

namespace PercLib.CriticalLRP.I529.DirectMean

open PercLib.CriticalLRP
open PercLib.CriticalLRP.I527
open PercLib.CriticalLRP.I528
open PercLib.CriticalLRP.Orchestration
open PercLib.CriticalLRP.I59

attribute [local instance] Classical.propDecidable

/-- Keep only an ordered set of occurrences in a source monomial.  Repeated
directions at distinct occurrence positions remain distinct. -/
noncomputable def select {d : ℕ} (P : SourceMonomial d)
    (s : Finset (Fin P.degree)) : SourceMonomial d where
  degree := s.card
  direction := fun j => P.direction (s.orderEmbOfFin rfl j)

/-- Evaluation of a selected occurrence family is the corresponding restricted
ordered product. -/
theorem eval_select {d : ℕ} (P : SourceMonomial d)
    (s : Finset (Fin P.degree)) (x : Fin d → ℤ) :
    (select P s).eval x = ∏ j ∈ s, latticeDot x (P.direction j) := by
  classical
  calc
    (select P s).eval x = ∏ j : Fin s.card,
        latticeDot x ((select P s).direction j) := rfl
    _ = ∏ j : Fin s.card, latticeDot x
        (P.direction (s.orderEmbOfFin rfl j)) := rfl
    _ = ∏ j : {j // j ∈ s}, latticeDot x (P.direction j) := by
      apply Fintype.prod_equiv (s.orderIsoOfFin rfl)
      intro _j
      rfl
    _ = _ := Finset.prod_attach s (fun j => latticeDot x (P.direction j))

/-- The sign carried by the occurrences sent to the second argument. -/
noncomputable def colourSign {d : ℕ} (P : SourceMonomial d)
    (c : Fin P.degree → Fin 2) : ℝ :=
  (-1) ^ (Finset.univ.filter fun j => c j = 1).card

private theorem latticeDot_sub_eq {d : ℕ} (x y : Fin d → ℤ)
    (u : Fin d → ℝ) :
    latticeDot (x - y) u = latticeDot x u - latticeDot y u := by
  simp only [latticeDot, Pi.sub_apply, Int.cast_sub, sub_mul]
  exact Finset.sum_sub_distrib (s := Finset.univ)
    (f := fun j => (x j : ℝ) * u j) (g := fun j => (y j : ℝ) * u j)

/-- Exact two-colour expansion of a monomial evaluated on a displacement.
The sum is over all `2 ^ P.degree` ordered colourings; no fibre is discarded. -/
theorem eval_sub_eq_sum_colourSign {d : ℕ} (P : SourceMonomial d)
    (x y : Fin d → ℤ) :
    P.eval (x - y) = ∑ c : Fin P.degree → Fin 2,
      colourSign P c *
        (select P (Finset.univ.filter fun j => c j = 0)).eval x *
        (select P (Finset.univ.filter fun j => c j = 1)).eval y := by
  classical
  let a : Fin P.degree → ℝ := fun j => latticeDot x (P.direction j)
  let b : Fin P.degree → ℝ := fun j => latticeDot y (P.direction j)
  calc
    P.eval (x - y) = ∏ j, ∑ k : Fin 2, ![a j, -b j] k := by
      unfold SourceMonomial.eval
      apply Finset.prod_congr rfl
      intro j _hj
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, a, b]
      rw [latticeDot_sub_eq]
      ring
    _ = ∑ c : Fin P.degree → Fin 2, ∏ j, ![a j, -b j] (c j) :=
      Fintype.prod_sum _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro c _hc
      let f : Fin 2 → ℝ := fun k =>
        ∏ i ∈ Finset.univ.filter fun i => c i = k, ![a i, -b i] (c i)
      have hfactor : (∏ j, ![a j, -b j] (c j)) = ∏ k, f k :=
        (Finset.prod_fiberwise Finset.univ c
          (fun j => ![a j, -b j] (c j))).symm
      rw [hfactor, Fin.prod_univ_two]
      have hzero : f 0 = ∏ j ∈ Finset.univ.filter fun j => c j = 0, a j := by
        unfold f
        apply Finset.prod_congr rfl
        intro j hj
        rw [(Finset.mem_filter.mp hj).2]
        rfl
      have hone : f 1 = ∏ j ∈ Finset.univ.filter fun j => c j = 1, -b j := by
        unfold f
        apply Finset.prod_congr rfl
        intro j hj
        rw [(Finset.mem_filter.mp hj).2]
        rfl
      rw [hzero, hone, Finset.prod_neg, eval_select, eval_select]
      unfold colourSign
      ring

/-- Absolute displacement bound by genuine monomial evaluations at the two
arguments separately. -/
theorem abs_eval_sub_le_sum {d : ℕ} (P : SourceMonomial d)
    (x y : Fin d → ℤ) :
    |P.eval (x - y)| ≤ ∑ c : Fin P.degree → Fin 2,
      |(select P (Finset.univ.filter fun j => c j = 0)).eval x| *
        |(select P (Finset.univ.filter fun j => c j = 1)).eval y| := by
  rw [eval_sub_eq_sum_colourSign]
  calc
    _ ≤ ∑ c : Fin P.degree → Fin 2,
        |colourSign P c *
          (select P (Finset.univ.filter fun j => c j = 0)).eval x *
          (select P (Finset.univ.filter fun j => c j = 1)).eval y| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro c _hc
      rw [abs_mul, abs_mul, colourSign, abs_pow, abs_neg, abs_one, one_pow, one_mul]

/-- All independent two-colourings of the occurrences of a finite monomial
family. -/
abbrev DisplacementColouring {d n : ℕ} (P : Fin n → SourceMonomial d) :=
  (i : Fin n) → Fin (P i).degree → Fin 2

/-- The ordinary monomial family on `2*n` physical points produced by a
colouring.  The left `n` points receive colour zero and the right `n` receive
colour one. -/
noncomputable def expandedFamily {d n : ℕ} (P : Fin n → SourceMonomial d)
    (c : DisplacementColouring P) (j : Fin (n + n)) : SourceMonomial d :=
  Fin.addCases
    (fun i => select (P i) (Finset.univ.filter fun k => c i k = 0))
    (fun i => select (P i) (Finset.univ.filter fun k => c i k = 1)) j

/-- Actual common-cluster displacement weight on one ordered `2*n`-tuple. -/
noncomputable def displacementWeight {d n : ℕ} (P : Fin n → SourceMonomial d)
    (z : Fin (n + n) → Fin d → ℤ) : ℝ≥0∞ :=
  ∏ i, ENNReal.ofReal |(P i).eval (z (Fin.castAdd n i) - z (Fin.natAdd n i))|

/-- Ordinary absolute monomial weight associated to an expanded family. -/
noncomputable def expandedWeight {d n : ℕ} (P : Fin n → SourceMonomial d)
    (c : DisplacementColouring P) (z : Fin (n + n) → Fin d → ℤ) : ℝ≥0∞ :=
  ∏ j, ENNReal.ofReal |(expandedFamily P c j).eval (z j)|

/-- Pointwise colouring majorant.  Its right side is a finite sum of ordinary
monomial weights, with the original ordered occurrences and signs handled. -/
theorem displacementWeight_le_sum_expanded {d n : ℕ}
    (P : Fin n → SourceMonomial d) (z : Fin (n + n) → Fin d → ℤ) :
    displacementWeight P z ≤ ∑ c : DisplacementColouring P, expandedWeight P c z := by
  classical
  unfold displacementWeight
  calc
    _ ≤ ∏ i, ∑ ci : Fin (P i).degree → Fin 2,
        (ENNReal.ofReal
          |(select (P i) (Finset.univ.filter fun k => ci k = 0)).eval
            (z (Fin.castAdd n i))| *
        ENNReal.ofReal
          |(select (P i) (Finset.univ.filter fun k => ci k = 1)).eval
            (z (Fin.natAdd n i))|) := by
      apply Finset.prod_le_prod₀ (fun _ _ => zero_le)
      intro i _hi
      have h := ENNReal.ofReal_le_ofReal
        (abs_eval_sub_le_sum (P i) (z (Fin.castAdd n i)) (z (Fin.natAdd n i)))
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))] at h
      refine h.trans_eq (Finset.sum_congr rfl ?_)
      intro ci _hci
      rw [ENNReal.ofReal_mul (abs_nonneg _)]
    _ = _ := by
      rw [Fintype.prod_sum]
      apply Finset.sum_congr rfl
      intro c _hc
      unfold expandedWeight expandedFamily
      rw [Fin.prod_univ_add, ← Finset.prod_mul_distrib]
      simp only [Fin.addCases_left, Fin.addCases_right]

/-- Every expanded family has exactly the original total degree. -/
theorem totalDegree_expandedFamily (M : SourceModelData) {n : ℕ}
    (P : Fin n → SourceMonomial M.d) (c : DisplacementColouring P) :
    totalDegree M (expandedFamily P c) = totalDegree M P := by
  classical
  unfold totalDegree expandedFamily
  rw [Fin.sum_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right]
  have hone (i : Fin n) :
      (Finset.univ.filter fun k => c i k = 0).card +
        (Finset.univ.filter fun k => c i k = 1).card = (P i).degree := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (P i).degree))) (fun k => c i k = 0)
    have hnot : (Finset.univ.filter fun k => ¬c i k = 0) =
        Finset.univ.filter fun k => c i k = 1 := by
      apply Finset.filter_congr
      intro k _hk
      generalize c i k = v
      have hv := v.isLt
      omega
    rw [hnot] at h
    simpa using h
  change (∑ i, (Finset.univ.filter fun k => c i k = 0).card) +
      (∑ i, (Finset.univ.filter fun k => c i k = 1).card) = ∑ i, (P i).degree
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _hi => hone i

/-- There are exactly `2 ^ totalDegree` ordered displacement colourings. -/
theorem card_displacementColouring (M : SourceModelData) {n : ℕ}
    (P : Fin n → SourceMonomial M.d) :
    Fintype.card (DisplacementColouring P) = 2 ^ totalDegree M P := by
  classical
  simp only [DisplacementColouring, Fintype.card_pi,
    Fintype.card_fin, Finset.prod_const, Finset.card_univ]
  exact Finset.prod_pow_eq_pow_sum Finset.univ (fun i => (P i).degree) 2

/-- Colouring does not change any direction, so the unit-source convention is
inherited by every expanded family. -/
theorem unitSourceMonomial_expandedFamily (M : SourceModelData) {n : ℕ}
    (P : Fin n → SourceMonomial M.d) (hP : UnitSourceMonomial M P)
    (c : DisplacementColouring P) : UnitSourceMonomial M (expandedFamily P c) := by
  intro j
  refine Fin.addCases ?_ ?_ j
  · intro i
    have hfamily : expandedFamily P c (Fin.castAdd n i) =
        select (P i) (Finset.univ.filter fun k' => c i k' = 0) := by
      unfold expandedFamily
      exact Fin.addCases_left i
    have hsel : ∀ k : Fin (select (P i)
        (Finset.univ.filter fun k' => c i k' = 0)).degree,
        M2.dot ((select (P i) (Finset.univ.filter fun k' => c i k' = 0)).direction k)
          ((select (P i) (Finset.univ.filter fun k' => c i k' = 0)).direction k) = 1 := by
      intro k
      exact hP i _
    exact hfamily.symm ▸ hsel
  · intro i
    have hfamily : expandedFamily P c (Fin.natAdd n i) =
        select (P i) (Finset.univ.filter fun k' => c i k' = 1) := by
      unfold expandedFamily
      exact Fin.addCases_right i
    have hsel : ∀ k : Fin (select (P i)
        (Finset.univ.filter fun k' => c i k' = 1)).degree,
        M2.dot ((select (P i) (Finset.univ.filter fun k' => c i k' = 1)).direction k)
          ((select (P i) (Finset.univ.filter fun k' => c i k' = 1)).direction k) = 1 := by
      intro k
      exact hP i _
    exact hfamily.symm ▸ hsel

/-- The direct displacement expectation at the actual cutoff law is bounded by
the finite sum of ordinary I.5.27 monomial integrals.  Everything is in
`ℝ≥0∞`, so the inequality needs no moment-finiteness or real-totalization input. -/
theorem lintegral_displacement_le_sum_expanded (M : SourceModelData) (r : ℝ)
    {n : ℕ} (P : Fin n → SourceMonomial M.d) :
    (∫⁻ ω, clusterWeightedSum 0 (displacementWeight P) ω ∂(M.cutLaw r)) ≤
      ∑ c : DisplacementColouring P,
        ∫⁻ ω, clusterWeightedSum 0 (expandedWeight P c) ω ∂(M.cutLaw r) := by
  classical
  calc
    _ ≤ ∫⁻ ω, clusterWeightedSum 0
        (fun z => ∑ c : DisplacementColouring P, expandedWeight P c z) ω
        ∂(M.cutLaw r) := by
      apply lintegral_mono
      intro ω
      unfold clusterWeightedSum
      apply ENNReal.tsum_le_tsum
      intro z
      exact mul_le_mul_of_nonneg_right (displacementWeight_le_sum_expanded P z) zero_le
    _ = ∫⁻ ω, ∑ c : DisplacementColouring P,
        clusterWeightedSum 0 (expandedWeight P c) ω ∂(M.cutLaw r) := by
      apply lintegral_congr
      intro ω
      simp only [clusterWeightedSum, Finset.sum_mul]
      exact Summable.tsum_finsetSum (fun _c _hc => ENNReal.summable)
    _ = _ := MeasureTheory.lintegral_finsetSum Finset.univ
      (fun c _hc => measurable_clusterWeightedSum 0 (expandedWeight P c))

/-- Case 1 identifies the size-biased cluster mean at its exact `r ^ (2α)`
scale.  The constants are the actual first- and second-moment limits. -/
theorem exists_tendsto_sizeBiasedMean_div_twoAlpha_caseOne (M : SourceModelData)
    (h3α : 3 * M.α < (M.d : ℝ)) (hsub : M.SubcriticalFiniteMean)
    (htop : M.uncutMean M.betaCrit = ⊤) :
    ∃ A c : ℝ, 0 < A ∧ 0 < c ∧
      Tendsto (fun r => (M.cutMoment 2 r).toReal / r ^ (3 * M.α)) atTop (𝓝 A) ∧
      Tendsto (fun r => (M.cutMoment 1 r).toReal / r ^ M.α) atTop (𝓝 c) ∧
      Tendsto (fun r => i527SizeBiasedMean M r / r ^ (2 * M.α)) atTop (𝓝 (A / c)) := by
  obtain ⟨_, hP, hH⟩ := PropositionI42Source.caseOne M h3α hsub htop
  obtain ⟨A, hA, h2⟩ := CaseOne.tendsto_div_two_of_caseOne_source M M.hα h3α
    (by simpa only [SourceModelData.cutMassReal] using hP) hH.1
  have hβ : 0 < (M.betaCrit : ℝ) := PowerLawI42.betaCrit_pos_of_uncutMean_eq_top M htop
  let c : ℝ := M.α / (M.betaCrit : ℝ)
  have hc : 0 < c := div_pos M.hα hβ
  have h1 : Tendsto (fun r => (M.cutMoment 1 r).toReal / r ^ M.α) atTop (𝓝 c) := by
    simpa only [c, i527FirstMoment] using
      (I52CaseOne.SourceModelData.caseOne_firstMoment M h3α hsub htop)
  refine ⟨A, c, hA, hc, h2, h1, ?_⟩
  have hdiv := h2.div h1 hc.ne'
  apply hdiv.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have h3eq : r ^ (3 * M.α) = r ^ (2 * M.α) * r ^ M.α := by
    rw [← Real.rpow_add hr]
    congr 1
    ring
  dsimp [i527SizeBiasedMean, i527FirstMoment]
  rw [h3eq]
  have hr2 : r ^ (2 * M.α) ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
  have hr1 : r ^ M.α ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
  field_simp

/-- The direct I.5.36 bound loses exactly `3α-d` after division by the
corrected restored scale `r ^ (d+α) H`. -/
theorem tendsto_sizeBiasedMean_sq_div_caseOne (M : SourceModelData)
    (h3α : 3 * M.α < (M.d : ℝ)) (hsub : M.SubcriticalFiniteMean)
    (htop : M.uncutMean M.betaCrit = ⊤) :
    Tendsto (fun r => i527SizeBiasedMean M r ^ 2 / r ^ ((M.d : ℝ) + M.α))
      atTop (𝓝 0) := by
  obtain ⟨A, c, hA, hc, _h2, _h1, hratio⟩ :=
    exists_tendsto_sizeBiasedMean_div_twoAlpha_caseOne M h3α hsub htop
  have hpow : Tendsto (fun r : ℝ => r ^ (3 * M.α - (M.d : ℝ))) atTop (𝓝 0) := by
    simpa only [show 3 * M.α - (M.d : ℝ) = -((M.d : ℝ) - 3 * M.α) by ring] using
      (tendsto_rpow_neg_atTop (show 0 < (M.d : ℝ) - 3 * M.α by linarith))
  have hprod := (hratio.pow 2).mul hpow
  rw [mul_zero] at hprod
  apply hprod.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hpower : r ^ (3 * M.α - (M.d : ℝ)) =
      r ^ (4 * M.α) / r ^ ((M.d : ℝ) + M.α) := by
    rw [← Real.rpow_sub hr]
    congr 1
    ring
  have hsquare : (r ^ (2 * M.α)) ^ (2 : ℕ) = r ^ (4 * M.α) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]
    congr 1
    ring
  rw [hpower, ← hsquare]
  have hden : r ^ ((M.d : ℝ) + M.α) ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
  have hr2 : r ^ (2 * M.α) ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
  field_simp

end PercLib.CriticalLRP.I529.DirectMean

#print axioms PercLib.CriticalLRP.I529.DirectMean.eval_sub_eq_sum_colourSign
#print axioms PercLib.CriticalLRP.I529.DirectMean.tendsto_sizeBiasedMean_sq_div_caseOne
#print axioms PercLib.CriticalLRP.I529.DirectMean.displacementWeight_le_sum_expanded
#print axioms PercLib.CriticalLRP.I529.DirectMean.totalDegree_expandedFamily
#print axioms PercLib.CriticalLRP.I529.DirectMean.card_displacementColouring
#print axioms PercLib.CriticalLRP.I529.DirectMean.unitSourceMonomial_expandedFamily
#print axioms PercLib.CriticalLRP.I529.DirectMean.lintegral_displacement_le_sum_expanded
