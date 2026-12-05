module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I58FinalReview.Basic
public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I527.SourceMono.Basic
public import PercLib.CriticalLRP.Analysis.SecondMomentCase1.Source.Main
public import PercLib.CriticalLRP.Analysis.Cutoff.I42.Cases12

/-!
# Case 1 of the mixed spatial remainder in Lemma I.5.7

The three-point specialization of the genuine weighted tree-graph inequality I.5.9.
-/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.hashCommand false
set_option linter.unusedSimpArgs false

open MeasureTheory Filter Finset
open scoped ENNReal NNReal BigOperators Topology

@[expose] public section

namespace PercLib.CriticalLRP.I57Case1Mixed

open PercLib.CriticalLRP Orchestration I59

namespace Orchestration.SourceModelData

variable (M : SourceModelData)

/-- The actual second directional moment times two independent cluster points is bounded by
`27 χ⁴ F_u`.  This uses the stronger first-spatial-moment estimate proved inside I.5.9,
not merely its larger moment-shaped printed corollary. -/
theorem clusterVol_sq_mul_spatialMomentENN_le (M : SourceModelData) (r : ℝ)
    (u : Fin M.d → ℝ) :
    (∫⁻ ω, clusterVol ω (0 : M.V) ^ 2 *
        spatialMomentENN (fun x => M2.dot (toVec x) u ^ 2) (0 : M.V) ω
      ∂(M.cutLaw r)) ≤
      27 * (M.cutMoment 1 r) ^ 4 * M2.displacementMoment M 1 r u := by
  let π := M.cutProbAt M.betaCrit r
  let k : M.V → M.V → ℝ≥0∞ := fun a b => edgeMeasure π (connSet a b)
  let T : M.V → ℝ≥0∞ := fun y => k 0 y
  have hk : ∀ a b, k a b = T (b - a) := by
    intro a b
    exact twoPointFunction_eq_origin (KernelPower.cutKernel_shift M r)
      (M.cutKernel_nonneg r) M.betaCrit a b
  have hper : ∀ y, T (y - 0) = T y := by
    intro y
    exact (hk 0 y).symm
  have hprob : ∀ a b, edgeMeasure π (connSet a b) = k a b := fun _ _ => rfl
  have hπ : ∀ e, π e < 1 := by
    intro e
    exact bernoulliEdgeProb_lt_one (M.cutKernel_nonneg r) M.betaCrit e
  have h := weighted_labelled_sum_le π hπ 0 k T hk hper hprob
    (n := 3) (by norm_num) ![0, 0, (2 : ℝ)]
    (fun i y => |latticeDot y (![0, 0, u] i)|)
    (by intro i; fin_cases i <;> norm_num)
    (fun i y => abs_nonneg _) (fun i => by fin_cases i <;> simp)
    (fun i a b => by fin_cases i <;> simp [abs_latticeDot_add_le])
  norm_num [Fin.prod_univ_three, Fin.sum_univ_three, Real.rpow_two,
    sq_abs, VolumeMoments.M] at h
  have hmean : (∑' y, T y) = M.cutMoment 1 r := by
    change I417.meanVol (M.cutProbAt M.betaCrit r) 0 = M.cutMoment 1 r
    rw [I417.meanVol, I417.tsum_connSet_eq_lintegral, SourceModelData.cutMoment,
      SourceModelData.cutLaw, longRangeMeasure]
    simp only [pow_one]
    rfl
  have hT (y : M.V) : T y = M.cutTwoPointE r (0 : M.V) y := rfl
  have hsup : (Finset.univ.sup fun i : Fin 3 => ∑' y : M.V,
      ENNReal.ofReal (latticeDot y (![0, 0, u] i) ^ 2) * T y) =
      M2.displacementMoment M 1 r u := by
    rw [M2.displacementMoment_eq_tsum]
    apply le_antisymm
    · apply Finset.sup_le
      intro i hi
      fin_cases i <;>
        simp [hT, M2.cutTwoPointE_eq_production, latticeDot, M2.dot, toVec, mul_comm]
    · have hle := Finset.le_sup (f := fun i : Fin 3 => ∑' y : M.V,
        ENNReal.ofReal (latticeDot y (![0, 0, u] i) ^ 2) * T y)
        (Finset.mem_univ (2 : Fin 3))
      simpa [hT, M2.cutTwoPointE_eq_production, latticeDot, M2.dot, toVec, mul_comm] using hle
  rw [hmean, hsup, ← lintegral_clusterWeightedSum] at h
  have hvol (ω : Config M.V) : Percolation.cardFun (cluster ω (0 : M.V)) =
      clusterVol ω (0 : M.V) := cardFun_cluster_eq_clusterVol' M ω 0
  have hsp (ω : Config M.V) :
      clusterSpatialSum (fun y => ENNReal.ofReal (latticeDot y u ^ 2)) 0 ω =
        spatialMomentENN (fun x => M2.dot (toVec x) u ^ 2) 0 ω := by
    unfold clusterSpatialSum spatialMomentENN
    apply tsum_congr
    intro y
    by_cases hy : y ∈ cluster ω (0 : M.V) <;>
      simp [Set.indicator, hy, latticeDot, M2.dot, toVec, mul_comm]
  calc
    _ = ∫⁻ ω, clusterWeightedSum 0 (fun x : Fin 3 → M.V =>
        ENNReal.ofReal (latticeDot (x 2) u ^ 2)) ω ∂(M.cutLaw r) := by
      apply lintegral_congr
      intro ω
      rw [I527.clusterWeightedSum_single (0 : M.V) (2 : Fin 3)
        (fun y => ENNReal.ofReal (latticeDot y u ^ 2)) ω]
      rw [hvol, hsp]
    _ ≤ _ := h


/-- The windowed mixed observable is increasing in the edge configuration. -/
theorem monotone_mixedSpatialObservable (M : SourceModelData) (u : Fin M.d → ℝ)
    (W : Set M.V) : Monotone (fun ω : Config M.V =>
      clusterVol ω (0 : M.V) * clusterVolIn ω (0 : M.V) W *
        spatialMomentENN (fun x => M2.dot (toVec x) u ^ 2) (0 : M.V) ω) := by
  intro ω ω' hω
  have hvol : clusterVol ω (0 : M.V) ≤ clusterVol ω' (0 : M.V) :=
    clusterVol_mono' hω 0
  have hwin : clusterVolIn ω (0 : M.V) W ≤ clusterVolIn ω' (0 : M.V) W := by
    change ((cluster ω (0 : M.V) ∩ W).encard : ℝ≥0∞) ≤
      ((cluster ω' (0 : M.V) ∩ W).encard : ℝ≥0∞)
    exact_mod_cast Set.encard_mono
      (Set.inter_subset_inter_left W (cluster_mono hω (0 : M.V)))
  have hsp : spatialMomentENN (fun x => M2.dot (toVec x) u ^ 2) (0 : M.V) ω ≤
      spatialMomentENN (fun x => M2.dot (toVec x) u ^ 2) (0 : M.V) ω' := by
    unfold spatialMomentENN
    apply ENNReal.tsum_le_tsum
    intro x
    by_cases hx : x ∈ cluster ω (0 : M.V)
    · rw [Set.indicator_of_mem hx,
        Set.indicator_of_mem (cluster_mono hω (0 : M.V) hx)]
    · rw [Set.indicator_of_notMem hx]
      simp
  exact mul_le_mul (mul_le_mul hvol hwin zero_le zero_le) hsp zero_le zero_le

/-- The actual mixed spatial remainder is monotone in the cutoff radius. -/
theorem mixedSpatialRemainder_mono (M : SourceModelData) (u : Fin M.d → ℝ) :
    Monotone (fun r : ℝ => ∫⁻ ω, clusterVol ω (0 : M.V) *
      clusterVolIn ω (0 : M.V) (M.ball r) *
        spatialMomentENN (fun x => M2.dot (toVec x) u ^ 2) (0 : M.V) ω
      ∂(M.cutLaw r)) := by
  intro r b hrb
  calc
    (∫⁻ ω, clusterVol ω (0 : M.V) * clusterVolIn ω (0 : M.V) (M.ball r) *
        spatialMomentENN (fun x => M2.dot (toVec x) u ^ 2) (0 : M.V) ω
      ∂(M.cutLaw r)) ≤
      ∫⁻ ω, clusterVol ω (0 : M.V) * clusterVolIn ω (0 : M.V) (M.ball b) *
        spatialMomentENN (fun x => M2.dot (toVec x) u ^ 2) (0 : M.V) ω
      ∂(M.cutLaw r) := by
        apply lintegral_mono
        intro ω
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (clusterVolIn_mono (BallAverage.ball_mono M hrb)) zero_le) zero_le
    _ ≤ _ := lintegral_mono_of_le_of_mono (fun e => M.monotone_cutProb e hrb)
      (((measurable_clusterVol (0 : M.V)).mul
        (measurable_clusterVolIn (0 : M.V) (M.ball b))).mul
        (measurable_spatialMomentENN _ _))
      (monotone_mixedSpatialObservable M u (M.ball b))

/-- The real shadow of the windowed mixed remainder is measurable. -/
theorem measurable_mixedSpatialRemainder_toReal (M : SourceModelData)
    (u : Fin M.d → ℝ) : Measurable (fun r : ℝ =>
      (∫⁻ ω, clusterVol ω (0 : M.V) * clusterVolIn ω (0 : M.V) (M.ball r) *
        spatialMomentENN (fun x => M2.dot (toVec x) u ^ 2) (0 : M.V) ω
      ∂(M.cutLaw r)).toReal) :=
  ENNReal.measurable_toReal.comp (mixedSpatialRemainder_mono M u).measurable

/-- The genuine I.5.9 bound for the actual windowed mixed spatial remainder. -/
theorem mixedSpatialRemainder_le_treeGraph (M : SourceModelData) (r : ℝ)
    (u : Fin M.d → ℝ) :
    (∫⁻ ω, clusterVol ω (0 : M.V) * clusterVolIn ω (0 : M.V) (M.ball r) *
        spatialMomentENN (fun x => M2.dot (toVec x) u ^ 2) (0 : M.V) ω
      ∂(M.cutLaw r)) ≤
      27 * (M.cutMoment 1 r) ^ 4 * M2.displacementMoment M 1 r u := by
  calc
    _ ≤ ∫⁻ ω, clusterVol ω (0 : M.V) ^ 2 *
        spatialMomentENN (fun x => M2.dot (toVec x) u ^ 2) (0 : M.V) ω
      ∂(M.cutLaw r) := by
        apply lintegral_mono
        intro ω
        calc
          clusterVol ω (0 : M.V) * clusterVolIn ω (0 : M.V) (M.ball r) *
              spatialMomentENN (fun x => M2.dot (toVec x) u ^ 2) (0 : M.V) ω ≤
            (clusterVol ω (0 : M.V) * clusterVol ω (0 : M.V)) *
              spatialMomentENN (fun x => M2.dot (toVec x) u ^ 2) (0 : M.V) ω :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left
                (Percolation.clusterVolIn_le_clusterVol ω (0 : M.V) (M.ball r)) zero_le)
              zero_le
          _ = _ := by ring
    _ ≤ _ := clusterVol_sq_mul_spatialMomentENN_le M r u


/-- The exact second, mixed spatial error ratio in Lemma I.5.7. -/
noncomputable def mixedSpatialRatio (M : SourceModelData) (u : Fin M.d → ℝ) (r : ℝ) : ℝ :=
  (∫⁻ ω, clusterVol ω (0 : M.V) * clusterVolIn ω (0 : M.V) (M.ball r) *
      spatialMomentENN (fun x => M2.dot (toVec x) u ^ 2) (0 : M.V) ω
    ∂(M.cutLaw r)).toReal /
    (r ^ M.d * (M.cutMoment 1 r).toReal *
      max (M2.displacementMoment M 1 r u).toReal
        (r ^ 2 * (M.cutMoment 1 r).toReal))

/-- Scalar cancellation used for the source denominator. -/
theorem div_le_cube_div_of_le {A H χ F D : ℝ} (hA : 0 < A) (hχ : 0 < χ)
    (hD : 0 < D) (hFD : F ≤ D) (hH : H ≤ 27 * χ ^ 4 * F) :
    H / (A * χ * D) ≤ 27 * χ ^ 3 / A := by
  apply (div_le_iff₀ (mul_pos (mul_pos hA hχ) hD)).2
  have hcoef : 0 ≤ 27 * χ ^ 4 := by positivity
  have hcancel : (27 * χ ^ 3 / A) * (A * χ * D) = 27 * χ ^ 4 * D := by
    field_simp [hA.ne']
  calc
    H ≤ 27 * χ ^ 4 * F := hH
    _ ≤ 27 * χ ^ 4 * D := mul_le_mul_of_nonneg_left hFD hcoef
    _ = (27 * χ ^ 3 / A) * (A * χ * D) := hcancel.symm

/-- The ratio is measurable in the cutoff radius, including its actual numerator. -/
theorem measurable_mixedSpatialRatio (M : SourceModelData) (u : Fin M.d → ℝ) :
    Measurable (mixedSpatialRatio M u) := by
  have hH := measurable_mixedSpatialRemainder_toReal M u
  have hχ : Measurable (fun r : ℝ => (M.cutMoment 1 r).toReal) :=
    ENNReal.measurable_toReal.comp (M.cutMoment_monotone 1).measurable
  have hFmono : Monotone (fun r : ℝ => M2.displacementMoment M 1 r u) :=
    fun _a _b hab => M2.displacementMoment_mono M 1 u hab
  have hF : Measurable (fun r : ℝ => (M2.displacementMoment M 1 r u).toReal) :=
    ENNReal.measurable_toReal.comp hFmono.measurable
  exact hH.div (((measurable_id.pow_const M.d).mul hχ).mul
    (hF.max ((measurable_id.pow_const 2).mul hχ)))

/-- The source ratio is nonnegative at every positive radius, including when the directional
moment vanishes. -/
theorem mixedSpatialRatio_nonneg_of_pos (M : SourceModelData) (u : Fin M.d → ℝ)
    {r : ℝ} (hr : 0 < r) : 0 ≤ mixedSpatialRatio M u r := by
  unfold mixedSpatialRatio
  apply div_nonneg ENNReal.toReal_nonneg
  exact mul_nonneg (mul_nonneg (pow_pos hr M.d).le ENNReal.toReal_nonneg)
    (le_trans ENNReal.toReal_nonneg (le_max_left _ _))

/-- Finite-moment form of the mixed spatial ratio bound `≤ 27 χ³ / r^d`. -/
theorem mixedSpatialRatio_le_cube_div (M : SourceModelData) (r : ℝ) (hr : 0 < r)
    (u : Fin M.d → ℝ) (h1 : M.cutMoment 1 r ≠ ⊤)
    (hF : M2.displacementMoment M 1 r u ≠ ⊤) :
    mixedSpatialRatio M u r ≤ 27 * (M.cutMoment 1 r).toReal ^ 3 / r ^ M.d := by
  have hRfin : (27 : ℝ≥0∞) * (M.cutMoment 1 r) ^ 4 *
      M2.displacementMoment M 1 r u ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top h1)) hF
  have hH := ENNReal.toReal_mono hRfin (mixedSpatialRemainder_le_treeGraph M r u)
  have hHreal : (∫⁻ ω, clusterVol ω (0 : M.V) *
      clusterVolIn ω (0 : M.V) (M.ball r) *
      spatialMomentENN (fun x => M2.dot (toVec x) u ^ 2) (0 : M.V) ω
      ∂(M.cutLaw r)).toReal ≤
      27 * (M.cutMoment 1 r).toReal ^ 4 *
        (M2.displacementMoment M 1 r u).toReal := by
    simpa [ENNReal.toReal_mul, ENNReal.toReal_pow] using hH
  have hχ : 0 < (M.cutMoment 1 r).toReal :=
    lt_of_lt_of_le one_pos (M.one_le_cutMoment_one_toReal r h1)
  have hsecond : 0 < r ^ 2 * (M.cutMoment 1 r).toReal :=
    mul_pos (pow_pos hr 2) hχ
  unfold mixedSpatialRatio
  exact div_le_cube_div_of_le (pow_pos hr M.d) hχ
    (lt_of_lt_of_le hsecond (le_max_right _ _)) (le_max_left _ _) hHreal

/-- The same bound with directional finiteness derived from the first cutoff moment. -/
theorem mixedSpatialRatio_le_cube_div_of_one (M : SourceModelData) {r : ℝ}
    (hr : 0 < r) (u : Fin M.d → ℝ) (h1 : M.cutMoment 1 r ≠ ⊤) :
    mixedSpatialRatio M u r ≤ 27 * (M.cutMoment 1 r).toReal ^ 3 / r ^ M.d :=
  mixedSpatialRatio_le_cube_div M r hr u h1
    (M.displacementMoment_one_ne_top_of_one r hr.le h1 u)


/-- A one-sided first-moment upper bound gives the source's exact power-law majorant for
the mixed spatial error ratio. -/
theorem eventually_mixedSpatialRatio_le_rpow_of_firstMomentUpper
    (M : SourceModelData) (u : Fin M.d → ℝ) {C : ℝ}
    (h1 : ∀ᶠ r : ℝ in atTop, M.cutMoment 1 r ≠ ⊤)
    (hup : M.FirstMomentUpperAt C) :
    ∀ᶠ r : ℝ in atTop, mixedSpatialRatio M u r ≤
      27 * C ^ 3 * r ^ (3 * M.α - M.d) := by
  filter_upwards [hup, h1, eventually_gt_atTop (0 : ℝ)] with r hupr h1r hr
  refine (mixedSpatialRatio_le_cube_div_of_one M hr u h1r).trans ?_
  have hcube : (M.cutMoment 1 r).toReal ^ 3 ≤ (C * r ^ M.α) ^ 3 :=
    pow_le_pow_left₀ ENNReal.toReal_nonneg hupr 3
  have hstep : 27 * (M.cutMoment 1 r).toReal ^ 3 / r ^ M.d ≤
      27 * (C * r ^ M.α) ^ 3 / r ^ M.d := by
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hcube (by norm_num)) (pow_pos hr M.d).le
  have hpow3 : (r ^ M.α) ^ 3 = r ^ (3 * M.α) := by
    rw [← Real.rpow_natCast (r ^ M.α) 3, ← Real.rpow_mul hr.le]
    push_cast
    ring_nf
  have hid : 27 * (C * r ^ M.α) ^ 3 / r ^ M.d =
      27 * C ^ 3 * r ^ (3 * M.α - M.d) := by
    rw [mul_pow, hpow3, ← Real.rpow_natCast r M.d]
    calc
      27 * (C ^ 3 * r ^ (3 * M.α)) / r ^ (M.d : ℝ) =
          27 * C ^ 3 * (r ^ (3 * M.α) / r ^ (M.d : ℝ)) := by ring
      _ = 27 * C ^ 3 * r ^ (3 * M.α - M.d) := by rw [← Real.rpow_sub hr]
  exact hstep.trans_eq hid

/-- Under `d > 3α`, a one-sided first-moment upper bound suffices for both convergence to
zero and logarithmic integrability of the actual mixed spatial ratio. -/
theorem isLogErrorFunction_mixedSpatialRatio_of_firstMomentUpper
    (M : SourceModelData) (u : Fin M.d → ℝ) {C : ℝ}
    (h3α : 3 * M.α < (M.d : ℝ))
    (h1 : ∀ᶠ r : ℝ in atTop, M.cutMoment 1 r ≠ ⊤)
    (hup : M.FirstMomentUpperAt C) :
    Analysis.IsLogErrorFunction (mixedSpatialRatio M u) := by
  have hb := eventually_mixedSpatialRatio_le_rpow_of_firstMomentUpper
    M u h1 hup
  have hnn : ∀ᶠ r : ℝ in atTop, 0 ≤ mixedSpatialRatio M u r := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact mixedSpatialRatio_nonneg_of_pos M u hr
  have hg : Tendsto (fun r : ℝ => 27 * C ^ 3 * r ^ (3 * M.α - M.d))
      atTop (𝓝 0) := by
    have h := (TriangleAverage.tendsto_rpow_neg_atTop_zero
      (a := 3 * M.α - M.d) (by linarith)).const_mul (27 * C ^ 3)
    simpa only [mul_zero] using h
  refine ⟨⟨measurable_mixedSpatialRatio M u, ?_⟩, squeeze_zero' hnn hb hg⟩
  have hbneg : ∀ᶠ r : ℝ in atTop, mixedSpatialRatio M u r ≤
      (27 * C ^ 3) * r ^ (-((M.d : ℝ) - 3 * M.α)) := by
    filter_upwards [hb] with r hr
    simpa only [neg_sub] using hr
  exact Analysis.integrableOn_abs_div_of_eventually_le_rpow_neg
    (measurable_mixedSpatialRatio M u) (by linarith) hnn hbneg

/-- The normalized first-moment asymptotic discharges all inputs of the mixed Case-1 error. -/
theorem isLogErrorFunction_mixedSpatialRatio_of_hP (M : SourceModelData)
    (u : Fin M.d → ℝ) (h3α : 3 * M.α < (M.d : ℝ))
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal /
      ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1)) :
    Analysis.IsLogErrorFunction (mixedSpatialRatio M u) := by
  have h1 : ∀ᶠ r : ℝ in atTop, M.cutMoment 1 r ≠ ⊤ :=
    Filter.Eventually.of_forall (fun r => M.cutMoment_one_ne_top_of_asymptotic hP r)
  exact isLogErrorFunction_mixedSpatialRatio_of_firstMomentUpper
    M u h3α h1 (CaseOne.firstMomentUpperAt_of_hP M M.hα hP)

/-- Case 1 (`d > 3α`) of Proposition I.4.2 supplies the normalized asymptotic. -/
theorem isLogErrorFunction_mixedSpatialRatio_of_caseOne (M : SourceModelData)
    (u : Fin M.d → ℝ) (h3α : 3 * M.α < (M.d : ℝ))
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤) :
    Analysis.IsLogErrorFunction (mixedSpatialRatio M u) := by
  obtain ⟨_, hP, _⟩ := PropositionI42Source.caseOne M h3α hsub htop
  exact isLogErrorFunction_mixedSpatialRatio_of_hP M u h3α hP

end Orchestration.SourceModelData
end PercLib.CriticalLRP.I57Case1Mixed
