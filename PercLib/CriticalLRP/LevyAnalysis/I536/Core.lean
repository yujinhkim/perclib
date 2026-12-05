/-
Analytic core of Lemma I.5.36 of Hutchcroft, *Critical long-range percolation I*
(arXiv:2508.18807v1, PDF p. 97).  See `Defs.lean` for the tree-diagram objects and the
telescoping/factorisation lemmas.

The diagram integral of I.5.36 is a sum over trees `T` of
`∫ ∏_{i ~ j} K (x_i - x_j) ∏_i φ_i(x_i)`, with `2n` vertices, `2n - 1` free variables and one
kernel factor per edge; Lemma I.5.35 supplies `K λ → G` in `L¹` on compact sets.  The theorem
below is the second (`s → ∞`) limit for one such tree, in the form in which the kernel factors are
written against the tree's own edge-difference variables.  It shows that local `L¹` convergence of
the kernel alone drives the whole multilinear diagram, for every number of edges and for
sign-changing bounded test functionals supported in a product of bounded boxes.  In particular no
product-integrability or tree-domination hypothesis is needed at this step: each kernel factor has
its own integration variable, and Tonelli factorises the box integral.
-/
module
public import PercLib.CriticalLRP.LevyAnalysis.I536.Defs

@[expose] public section

namespace UltraM6

open MeasureTheory Filter
open scoped Topology

set_option linter.style.longLine false

/-! ## The generic diagram limit -/

section DiagramLimit

variable {d k : ℕ}

/-- **The tree-diagram limit.**  If the kernels `K t` converge to `G` in `L¹` on each of the boxes
`B i`, then the multilinear diagram integral with one kernel factor per coordinate converges,
provided the test functional `Φ` is bounded by `M` and supported in the product of the boxes. -/
theorem tendsto_diagram_integral {l : Filter ℝ}
    (K : ℝ → Ec d → ℝ) (G : Ec d → ℝ) (Φ : (Fin k → Ec d) → ℝ)
    (M : ℝ) (B : Fin k → Set (Ec d))
    (hM : 0 ≤ M) (hΦbdd : ∀ y, |Φ y| ≤ M) (hΦsupp : ∀ y, Φ y ≠ 0 → ∀ i, y i ∈ B i)
    (hΦmeas : AEStronglyMeasurable Φ volume)
    (hB : ∀ i, MeasurableSet (B i))
    (hKmeas : ∀ t, Measurable (K t)) (hGmeas : Measurable G)
    (hKint : ∀ t i, IntegrableOn (K t) (B i)) (hGint : ∀ i, IntegrableOn G (B i))
    (hconv : ∀ i, Tendsto (fun t => ∫ x in B i, |K t x - G x|) l (𝓝 0)) :
    Tendsto (fun t => ∫ y : Fin k → Ec d, (∏ i, K t (y i)) * Φ y) l
      (𝓝 (∫ y : Fin k → Ec d, (∏ i, G (y i)) * Φ y)) := by
  classical
  -- (1) `Φ` is bounded by `M` times the box indicator.
  have hΦM : ∀ y, |Φ y| ≤ M * boxInd B y := by
    intro y
    by_cases h : ∀ i, y i ∈ B i
    · rw [boxInd_of_mem h, mul_one]; exact hΦbdd y
    · have h0 : Φ y = 0 := by
        by_contra hc
        exact h (hΦsupp y hc)
      rw [h0, boxInd_of_not_mem h, mul_zero, abs_zero]
  -- (2) The box-restricted factors are integrable.
  have hg_int : ∀ (t : ℝ) (i : Fin k), Integrable (boxK (K t) G (B i)) volume := fun t i =>
    (integrable_indicator_iff (hB i)).mpr ((hKint t i).abs.add (hGint i).abs)
  have hg_nonneg : ∀ (t : ℝ) (i : Fin k) (x : Ec d), 0 ≤ boxK (K t) G (B i) x := by
    intro t i x
    rw [boxK, Set.indicator_apply]
    split_ifs <;> positivity
  have hprod_int : ∀ t : ℝ,
      Integrable (fun y : Fin k → Ec d => ∏ i, boxK (K t) G (B i) (y i)) volume :=
    fun t => Integrable.fintype_prod (fun i => hg_int t i)
  have hdom_int : ∀ t : ℝ,
      Integrable (fun y : Fin k → Ec d => M * ∏ i, boxK (K t) G (B i) (y i)) volume :=
    fun t => (hprod_int t).const_mul M
  -- (3) Integrability of the two diagram integrals.
  have hK_prod_int : ∀ t : ℝ,
      Integrable (fun y : Fin k → Ec d => (∏ i, K t (y i)) * Φ y) volume := by
    intro t
    refine Integrable.mono' (hdom_int t) ?_ ?_
    · exact (Finset.measurable_prod _ (fun i _ =>
        (hKmeas t).comp (measurable_pi_apply i))).aestronglyMeasurable.mul hΦmeas
    · refine Filter.Eventually.of_forall (fun y => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      by_cases hb : ∀ i, y i ∈ B i
      · have h1 : |∏ i, K t (y i)| ≤ ∏ i, (|K t (y i)| + |G (y i)|) := by
          simpa [add_comm] using
            abs_prod_le_prod_add Finset.univ (fun i => G (y i)) (fun i => K t (y i))
        have h2 : ∏ i, (|K t (y i)| + |G (y i)|) = ∏ i, boxK (K t) G (B i) (y i) :=
          Finset.prod_congr rfl (fun i _ => by
            rw [boxK]
            exact (Set.indicator_of_mem (hb i) (fun z => |K t z| + |G z|)).symm)
        calc |∏ i, K t (y i)| * |Φ y| ≤ (∏ i, boxK (K t) G (B i) (y i)) * M := by
              rw [← h2]
              exact mul_le_mul h1 (hΦbdd y) (abs_nonneg _) (by positivity)
          _ = M * ∏ i, boxK (K t) G (B i) (y i) := by ring
      · have hΦ0 : Φ y = 0 := by
          by_contra hc; exact hb (hΦsupp y hc)
        rw [hΦ0, abs_zero, mul_zero]
        exact mul_nonneg hM (Finset.prod_nonneg (fun i _ => hg_nonneg t i (y i)))
  have hG_prod_int : ∀ t : ℝ,
      Integrable (fun y : Fin k → Ec d => (∏ i, G (y i)) * Φ y) volume := by
    intro t
    refine Integrable.mono' (hdom_int t) ?_ ?_
    · exact (Finset.measurable_prod _ (fun i _ =>
        hGmeas.comp (measurable_pi_apply i))).aestronglyMeasurable.mul hΦmeas
    · refine Filter.Eventually.of_forall (fun y => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      by_cases hb : ∀ i, y i ∈ B i
      · have h1 : |∏ i, G (y i)| ≤ ∏ i, |G (y i)| := by rw [Finset.abs_prod]
        have h2 : ∏ i, |G (y i)| ≤ ∏ i, boxK (K t) G (B i) (y i) :=
          prod_le_prod_of_nonneg _ (fun i _ => abs_nonneg _) (fun i _ => by
            rw [boxK, Set.indicator_of_mem (hb i)]
            exact le_add_of_nonneg_left (abs_nonneg _))
        calc |∏ i, G (y i)| * |Φ y| ≤ (∏ i, boxK (K t) G (B i) (y i)) * M :=
              mul_le_mul (h1.trans h2) (hΦbdd y) (abs_nonneg _)
                (Finset.prod_nonneg (fun i _ => hg_nonneg t i (y i)))
          _ = M * ∏ i, boxK (K t) G (B i) (y i) := by ring
      · have hΦ0 : Φ y = 0 := by
          by_contra hc; exact hb (hΦsupp y hc)
        rw [hΦ0, abs_zero, mul_zero]
        exact mul_nonneg hM (Finset.prod_nonneg (fun i _ => hg_nonneg t i (y i)))
  -- (4) Uniform local `L¹` bounds.
  set D : Fin k → ℝ := fun i => 3 * (∫ x in B i, |G x|) + 1 with hD
  have hG_box_nonneg : ∀ i, 0 ≤ ∫ x in B i, |G x| :=
    fun i => integral_nonneg (fun x => abs_nonneg _)
  have hconv_ev : ∀ i, ∀ᶠ t in l, (∫ x in B i, |K t x - G x|) ≤ 1 := by
    intro i
    have hball := (hconv i).eventually (Metric.ball_mem_nhds (0:ℝ) one_pos)
    filter_upwards [hball] with t ht
    have hdist : dist (∫ x in B i, |K t x - G x|) 0 < 1 := ht
    rw [Real.dist_eq, sub_zero] at hdist
    have hnn : 0 ≤ ∫ x in B i, |K t x - G x| := integral_nonneg (fun x => abs_nonneg _)
    rw [abs_of_nonneg hnn] at hdist
    exact le_of_lt hdist
  have hK_ev : ∀ᶠ t in l, ∀ i, (∫ x in B i, |K t x|) ≤ 2 * (∫ x in B i, |G x|) + 1 := by
    filter_upwards [Filter.eventually_all.mpr hconv_ev] with t ht
    intro i
    have hsplit : ∫ x in B i, |K t x| ≤ ∫ x in B i, (|K t x - G x| + |G x|) := by
      refine integral_mono_ae ((hKint t i).abs)
        (((hKint t i).sub (hGint i)).abs.add (hGint i).abs)
        (Filter.Eventually.of_forall (fun x => ?_))
      calc |K t x| = |(K t x - G x) + G x| := by ring_nf
        _ ≤ |K t x - G x| + |G x| := abs_add_le _ _
    have hsum : (∫ x in B i, (|K t x - G x| + |G x|))
        = (∫ x in B i, |K t x - G x|) + ∫ x in B i, |G x| := by
      rw [integral_add]
      · exact ((hKint t i).sub (hGint i)).abs
      · exact (hGint i).abs
    rw [hsum] at hsplit
    linarith [ht i, hG_box_nonneg i]
  -- (5) Integrability of the box-restricted product of the edge factors.
  have hbox_int : ∀ (t : ℝ) (j : Fin k),
      Integrable (fun y : Fin k → Ec d =>
        Set.indicator (B j) (fun z => |K t z - G z|) (y j) *
          ∏ i ∈ Finset.univ.erase j, Set.indicator (B i) (fun z => |K t z| + |G z|) (y i))
        volume := by
    intro t j
    have hvv : ∀ y : Fin k → Ec d,
        Set.indicator (B j) (fun z => |K t z - G z|) (y j) *
          ∏ i ∈ Finset.univ.erase j, Set.indicator (B i) (fun z => |K t z| + |G z|) (y i)
          = ∏ i, (if i = j then Set.indicator (B j) (fun z => |K t z - G z|)
              else Set.indicator (B i) (fun z => |K t z| + |G z|)) (y i) := by
      intro y
      have hm := Finset.mul_prod_erase (Finset.univ : Finset (Fin k))
        (fun i => (if i = j then Set.indicator (B j) (fun z => |K t z - G z|)
            else Set.indicator (B i) (fun z => |K t z| + |G z|)) (y i)) (Finset.mem_univ j)
      rw [← hm]
      congr 1
      · simp
      · refine Finset.prod_congr rfl (fun i hi => ?_)
        have hij : i ≠ j := Finset.ne_of_mem_erase hi
        simp [hij]
    rw [funext hvv]
    refine Integrable.fintype_prod (μ := fun _ : Fin k => (volume : Measure (Ec d)))
      (fun i => ?_)
    split_ifs with h
    · simpa using (integrable_indicator_iff (hB j)).mpr ((hKint t j).sub (hGint j)).abs
    · have h12 : IntegrableOn (fun z => |K t z| + |G z|) (B i) :=
        ((hKint t i).abs).add ((hGint i).abs)
      simpa using (integrable_indicator_iff (hB i)).mpr h12
  have hF_int : ∀ (t : ℝ) (j : Fin k),
      Integrable (fun y : Fin k → Ec d => diagF (K t) G j y * boxInd B y) volume := by
    intro t j
    refine Integrable.mono' (hbox_int t j) ?_ ?_
    · refine Measurable.aestronglyMeasurable ?_
      have hm : Measurable fun y : Fin k → Ec d =>
          |K t (y j) - G (y j)| * ∏ i ∈ Finset.univ.erase j, (|K t (y i)| + |G (y i)|) := by
        refine Measurable.mul ?_ (Finset.measurable_prod _ (fun i _ => ?_))
        · exact (((hKmeas t).comp (measurable_pi_apply j)).sub
            (hGmeas.comp (measurable_pi_apply j))).abs
        · exact ((hKmeas t).comp (measurable_pi_apply i)).abs.add
            (hGmeas.comp (measurable_pi_apply i)).abs
      exact hm.mul (measurable_const.indicator
        (MeasurableSet.pi Set.countable_univ (fun i _ => hB i)))
    · refine Filter.Eventually.of_forall (fun y => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      have hFnn : 0 ≤ diagF (K t) G j y := by rw [diagF]; positivity
      have hboxnn : 0 ≤ boxInd B y := boxInd_nonneg B y
      rw [abs_of_nonneg hFnn, abs_of_nonneg hboxnn]
      by_cases hb : ∀ i, y i ∈ B i
      · rw [boxInd_of_mem hb, mul_one]
        exact le_of_eq (by
          rw [diagF]
          congr 1
          · exact (Set.indicator_of_mem (hb j) (fun z => |K t z - G z|)).symm
          · exact (Finset.prod_congr rfl
              (fun i _ => Set.indicator_of_mem (hb i) (fun z => |K t z| + |G z|))).symm)
      · rw [boxInd_of_not_mem hb, mul_zero]
        exact mul_nonneg (Set.indicator_nonneg (fun z _ => abs_nonneg _) (y j))
          (Finset.prod_nonneg (fun i _ =>
            Set.indicator_nonneg (fun z _ => by positivity) (y i)))
  -- (6) The bound on the box-restricted diagram integral.
  have hF_bound : ∀ᶠ t in l, ∀ j : Fin k,
      (∫ y : Fin k → Ec d, diagF (K t) G j y * boxInd B y) ≤
        (∫ x in B j, |K t x - G x|) * ∏ i ∈ Finset.univ.erase j, D i := by
    filter_upwards [Filter.eventually_all.mpr hconv_ev, hK_ev] with t ht htK
    intro j
    have hboxeq : (fun y : Fin k → Ec d => diagF (K t) G j y * boxInd B y)
        ≤ᵐ[volume] (fun y : Fin k → Ec d =>
          Set.indicator (B j) (fun z => |K t z - G z|) (y j) *
            ∏ i ∈ Finset.univ.erase j, Set.indicator (B i) (fun z => |K t z| + |G z|) (y i)) := by
      refine Filter.Eventually.of_forall (fun y => ?_)
      dsimp only
      by_cases hb : ∀ i, y i ∈ B i
      · rw [boxInd_of_mem hb, mul_one]
        refine le_of_eq ?_
        rw [diagF]
        congr 1
        · exact (Set.indicator_of_mem (hb j) (fun z => |K t z - G z|)).symm
        · exact (Finset.prod_congr rfl
            (fun i _ => Set.indicator_of_mem (hb i) (fun z => |K t z| + |G z|))).symm
      · rw [boxInd_of_not_mem hb, mul_zero]
        exact mul_nonneg (Set.indicator_nonneg (fun z _ => abs_nonneg _) (y j))
          (Finset.prod_nonneg (fun i _ =>
            Set.indicator_nonneg (fun z _ => by positivity) (y i)))
    have h1 : (∫ y : Fin k → Ec d, diagF (K t) G j y * boxInd B y) ≤
        ∫ y : Fin k → Ec d,
          Set.indicator (B j) (fun z => |K t z - G z|) (y j) *
            ∏ i ∈ Finset.univ.erase j, Set.indicator (B i) (fun z => |K t z| + |G z|) (y i) :=
      integral_mono_ae (hF_int t j) (hbox_int t j) hboxeq
    refine h1.trans ?_
    rw [integral_indicator_prod_erase B hB (fun z => |K t z - G z|)
      (fun i z => |K t z| + |G z|) j]
    refine mul_le_mul le_rfl ?_ (by positivity) (by positivity)
    refine prod_le_prod_of_nonneg _ (fun i _ => by positivity) (fun i _ => ?_)
    have hsum2 : (∫ x in B i, (|K t x| + |G x|))
        = (∫ x in B i, |K t x|) + ∫ x in B i, |G x| := by
      rw [integral_add]
      · exact (hKint t i).abs
      · exact (hGint i).abs
    rw [hsum2, hD]
    have h2 := htK i
    simp only
    linarith [hG_box_nonneg i]
  -- (7) The pointwise domination of the difference.
  have hpoint : ∀ (t : ℝ) (y : Fin k → Ec d),
      |(∏ i, K t (y i)) * Φ y - (∏ i, G (y i)) * Φ y|
        ≤ ∑ j, M * (diagF (K t) G j y * boxInd B y) := by
    intro t y
    rw [← sub_mul]
    have h1 : |(∏ i, K t (y i)) - (∏ i, G (y i))| ≤ ∑ j, diagF (K t) G j y := by
      have h := abs_prod_sub_prod_le_sum (Finset.univ : Finset (Fin k))
        (fun i => K t (y i)) (fun i => G (y i))
      simpa [diagF] using h
    calc |((∏ i, K t (y i)) - (∏ i, G (y i))) * Φ y|
        = |(∏ i, K t (y i)) - (∏ i, G (y i))| * |Φ y| := abs_mul _ _
      _ ≤ (∑ j, diagF (K t) G j y) * (M * boxInd B y) :=
          mul_le_mul h1 (hΦM y) (abs_nonneg _)
            (Finset.sum_nonneg (fun j _ => by rw [diagF]; positivity))
      _ = ∑ j, M * (diagF (K t) G j y * boxInd B y) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl (fun j _ => by ring)
  -- (8) Squeeze.
  have hsum_fun : ∀ t : ℝ, (fun y : Fin k → Ec d =>
      ∑ j, M * (diagF (K t) G j y * boxInd B y))
      = fun y : Fin k → Ec d =>
          |∑ j, M * (diagF (K t) G j y * boxInd B y)| := by
    intro t
    funext y
    refine (abs_of_nonneg ?_).symm
    exact Finset.sum_nonneg (fun j _ => mul_nonneg hM (mul_nonneg (by rw [diagF]; positivity)
      (boxInd_nonneg B y)))
  have hdiff_norm :
      Tendsto (fun t => ‖∫ y : Fin k → Ec d, ((∏ i, K t (y i)) - (∏ i, G (y i))) * Φ y‖)
        l (𝓝 0) := by
    have hbd : Tendsto (fun t => ∑ j, M * ((∫ x in B j, |K t x - G x|) *
        ∏ i ∈ Finset.univ.erase j, D i)) l (𝓝 0) := by
      have hterm : ∀ j ∈ (Finset.univ : Finset (Fin k)),
          Tendsto (fun t : ℝ => (∫ x in B j, |K t x - G x|) * M *
            ∏ i ∈ Finset.univ.erase j, D i) l (𝓝 ((0:ℝ) * M *
            ∏ i ∈ Finset.univ.erase j, D i)) := by
        intro j _
        exact ((hconv j).mul_const M).mul_const _
      have hz := tendsto_finsetSum (Finset.univ : Finset (Fin k)) hterm
      simp only [zero_mul, Finset.sum_const_zero] at hz
      refine hz.congr' (Filter.Eventually.of_forall (fun t => ?_))
      exact (Finset.sum_congr rfl (fun j _ => by ring)).symm
    refine squeeze_zero' (Filter.Eventually.of_forall (fun t => norm_nonneg _)) ?_ hbd
    filter_upwards [hF_bound] with t ht
    rw [Real.norm_eq_abs]
    have hsub : (fun y : Fin k → Ec d =>
        ((∏ i, K t (y i)) - (∏ i, G (y i))) * Φ y)
        = fun y : Fin k → Ec d =>
          (∏ i, K t (y i)) * Φ y - (∏ i, G (y i)) * Φ y := by
      funext y; exact sub_mul _ _ _
    rw [hsub]
    refine (abs_integral_le_integral_abs).trans ?_
    refine (integral_mono_ae ((hK_prod_int t).sub (hG_prod_int t)).abs
      (integrable_finsetSum _ (fun j _ => (hF_int t j).const_mul M))
      (Filter.Eventually.of_forall (hpoint t))).trans ?_
    rw [integral_finsetSum _ (fun j _ => (hF_int t j).const_mul M)]
    refine Finset.sum_le_sum (fun j _ => ?_)
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (ht j) hM
  -- (9) Telescoping of the integral and conclusion.
  have hdiff : Tendsto
      (fun t => ∫ y : Fin k → Ec d, ((∏ i, K t (y i)) - (∏ i, G (y i))) * Φ y) l (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa using hdiff_norm)
  have hsplit : ∀ t : ℝ,
      (∫ y : Fin k → Ec d, ((∏ i, K t (y i)) - (∏ i, G (y i))) * Φ y)
        = (∫ y : Fin k → Ec d, (∏ i, K t (y i)) * Φ y)
          - ∫ y : Fin k → Ec d, (∏ i, G (y i)) * Φ y := by
    intro t
    rw [← integral_sub (hK_prod_int t) (hG_prod_int t)]
    exact integral_congr_ae (Filter.Eventually.of_forall (fun y => sub_mul _ _ _))
  have hfin : Tendsto
      (fun t => (∫ y : Fin k → Ec d, (∏ i, K t (y i)) * Φ y)
        - ∫ y : Fin k → Ec d, (∏ i, G (y i)) * Φ y) l (𝓝 0) :=
    hdiff.congr' (Filter.Eventually.of_forall hsplit)
  simpa using hfin.add_const (∫ y : Fin k → Ec d, (∏ i, G (y i)) * Φ y)

end DiagramLimit

end UltraM6
