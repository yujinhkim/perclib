/-
Integrated from `.ultramath/smx9k2mqq/m7` after coordinator source review
and strict compilation. This is PARTIAL support for I.5.18, not FULL.
-/
module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I58MomentInputs.Basic
public import PercLib.CriticalLRP.Analysis.GyrationMoments.I518.SpatialMoments
public import PercLib.CriticalLRP.Analysis.GyrationMoments.I518.Defs
public import PercLib.CriticalLRP.Analysis.GyrationMoments.I57Case1Mixed.Basic
public import PercLib.CriticalLRP.Analysis.GyrationMoments.I57CaseOne.Main

/-!
# Higher mixed-window estimates for Lemma I.5.18 in the strict Case-1 regime

The three-point case of the proved spatially weighted tree-graph inequality
I.5.9 bounds the genuine `2p`-th mixed spatial remainder by a constant times
`χ⁴ F_p`. This is the arbitrary-order extension of the second-moment estimate
used in Lemma I.5.7. No finite-window law or four-point Gladkov alternative is
used in this strict-Case-1 component.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.hashCommand false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open MeasureTheory Filter Finset
open scoped ENNReal NNReal BigOperators Topology

attribute [local instance] Classical.propDecidable

namespace PercLib.CriticalLRP.I518

open PercLib.CriticalLRP Orchestration I59

set_option linter.flexible false in
/-- The stronger first-spatial-moment consequence of I.5.9: the `2p`-th
spatial moment with two further independent cluster points is bounded by
`3^(max(2p,1)+1) χ⁴ F_p`. -/
theorem clusterVol_sq_mul_higherSpatialMomentENN_le (M : SourceModelData) (r : ℝ)
    (p : ℕ) (u : Fin M.d → ℝ) :
    (∫⁻ ω, clusterVol ω (0 : M.V) ^ 2 *
        spatialMomentENN (fun x => M2.dot (toVec x) u ^ (2 * p)) (0 : M.V) ω
      ∂(M.cutLaw r)) ≤
      3 * ENNReal.ofReal ((3 : ℝ) ^ (max (2 * (p : ℝ)) 1)) *
        (M.cutMoment 1 r) ^ 4 * M2.displacementMoment M p r u := by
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
  have habs (a : ℝ) : |a| ^ (2 * (p : ℝ)) = a ^ (2 * p) := by
    rw [show (2 * (p : ℝ)) = (((2 * p : ℕ) : ℝ)) by norm_num,
      Real.rpow_natCast, ← abs_pow, abs_of_nonneg]
    rw [mul_comm 2 p, pow_mul]
    exact sq_nonneg _
  have h := weighted_labelled_sum_le π hπ 0 k T hk hper hprob
    (n := 3) (by norm_num) ![0, 0, ((2 * (p : ℝ)))]
    (fun i y => |latticeDot y (![0, 0, u] i)|)
    (by intro i; fin_cases i <;> norm_num)
    (fun i y => abs_nonneg _) (fun i => by fin_cases i <;> simp)
    (fun i a b => by fin_cases i <;> simp [abs_latticeDot_add_le])
  norm_num [Fin.prod_univ_three, Fin.sum_univ_three, habs, VolumeMoments.M] at h
  have hmean : (∑' y, T y) = M.cutMoment 1 r := by
    change I417.meanVol (M.cutProbAt M.betaCrit r) 0 = M.cutMoment 1 r
    rw [I417.meanVol, I417.tsum_connSet_eq_lintegral, SourceModelData.cutMoment,
      SourceModelData.cutLaw, longRangeMeasure]
    simp only [pow_one]
    rfl
  have hT (y : M.V) : T y = M.cutTwoPointE r (0 : M.V) y := rfl
  have hsup : (Finset.univ.sup fun i : Fin 3 => ∑' y : M.V,
      ENNReal.ofReal ((latticeDot y (![0, 0, u] i)) ^ (2 * p)) * T y) =
      M2.displacementMoment M p r u := by
    rw [M2.displacementMoment_eq_tsum]
    apply le_antisymm
    · apply Finset.sup_le
      intro i hi
      fin_cases i <;>
        simp [hT, M2.cutTwoPointE_eq_production, latticeDot, M2.dot, toVec, mul_comm]
      all_goals
        apply ENNReal.tsum_le_tsum
        intro y
        apply mul_le_mul_of_nonneg_right _ zero_le
        rw [← ENNReal.ofReal_zero,
          ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 0)]
        apply ENNReal.ofReal_le_ofReal
        by_cases hp : p = 0
        · subst p
          simp
        · rw [zero_pow (by omega : p * 2 ≠ 0), Nat.mul_comm p 2, pow_mul]
          exact pow_nonneg (sq_nonneg _) p
    · have hle := Finset.le_sup (f := fun i : Fin 3 => ∑' y : M.V,
        ENNReal.ofReal ((latticeDot y (![0, 0, u] i)) ^ (2 * p)) * T y)
        (Finset.mem_univ (2 : Fin 3))
      simpa [hT, M2.cutTwoPointE_eq_production, latticeDot, M2.dot, toVec, mul_comm] using hle
  rw [hmean, hsup, ← lintegral_clusterWeightedSum] at h
  have hvol (ω : Config M.V) : Percolation.cardFun (cluster ω (0 : M.V)) =
      clusterVol ω (0 : M.V) := cardFun_cluster_eq_clusterVol' M ω 0
  have hsp (ω : Config M.V) :
      clusterSpatialSum
          (fun y => ENNReal.ofReal (latticeDot y u ^ (2 * p))) 0 ω =
        spatialMomentENN (fun x => M2.dot (toVec x) u ^ (2 * p)) 0 ω := by
    unfold clusterSpatialSum spatialMomentENN
    apply tsum_congr
    intro y
    by_cases hy : y ∈ cluster ω (0 : M.V) <;>
      simp [Set.indicator, hy, latticeDot, M2.dot, toVec, mul_comm]
  calc
    _ = ∫⁻ ω, clusterWeightedSum 0 (fun x : Fin 3 → M.V =>
        ENNReal.ofReal (latticeDot (x 2) u ^ (2 * p))) ω ∂(M.cutLaw r) := by
      apply lintegral_congr
      intro ω
      rw [I527.clusterWeightedSum_single (0 : M.V) (2 : Fin 3)
        (fun y => ENNReal.ofReal (latticeDot y u ^ (2 * p))) ω]
      rw [hvol, hsp]
    _ ≤ _ := h

/-- The actual arbitrary-order windowed mixed spatial remainder has the same
`C_p χ⁴ F_p` upper bound as in the source's strict `d>3α` argument. -/
theorem higherMixedSpatialRemainder_le_treeGraph (M : SourceModelData) (r : ℝ)
    (p : ℕ) (u : Fin M.d → ℝ) :
    (∫⁻ ω, clusterVol ω (0 : M.V) * clusterVolIn ω (0 : M.V) (M.ball r) *
        spatialMomentENN (fun x => M2.dot (toVec x) u ^ (2 * p)) (0 : M.V) ω
      ∂(M.cutLaw r)) ≤
      3 * ENNReal.ofReal ((3 : ℝ) ^ (max (2 * (p : ℝ)) 1)) *
        (M.cutMoment 1 r) ^ 4 * M2.displacementMoment M p r u := by
  calc
    _ ≤ ∫⁻ ω, clusterVol ω (0 : M.V) ^ 2 *
        spatialMomentENN (fun x => M2.dot (toVec x) u ^ (2 * p)) (0 : M.V) ω
      ∂(M.cutLaw r) := by
        apply lintegral_mono
        intro ω
        calc
          clusterVol ω (0 : M.V) * clusterVolIn ω (0 : M.V) (M.ball r) *
              spatialMomentENN (fun x => M2.dot (toVec x) u ^ (2 * p)) (0 : M.V) ω ≤
            (clusterVol ω (0 : M.V) * clusterVol ω (0 : M.V)) *
              spatialMomentENN (fun x => M2.dot (toVec x) u ^ (2 * p)) (0 : M.V) ω :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left
                (Percolation.clusterVolIn_le_clusterVol ω (0 : M.V) (M.ball r)) zero_le)
              zero_le
          _ = _ := by ring
    _ ≤ _ := clusterVol_sq_mul_higherSpatialMomentENN_le M r p u


/-- Scalar cancellation with the order-dependent tree-graph constant. -/
theorem div_le_const_mul_cube_div_of_le {A H χ F D C : ℝ}
    (hC : 0 ≤ C) (hA : 0 < A) (hχ : 0 < χ) (hD : 0 < D)
    (hFD : F ≤ D) (hH : H ≤ C * χ ^ 4 * F) :
    H / (A * χ * D) ≤ C * χ ^ 3 / A := by
  apply (div_le_iff₀ (mul_pos (mul_pos hA hχ) hD)).2
  have hcoef : 0 ≤ C * χ ^ 4 := mul_nonneg hC (by positivity)
  have hcancel : (C * χ ^ 3 / A) * (A * χ * D) = C * χ ^ 4 * D := by
    field_simp [hA.ne']
  calc
    H ≤ C * χ ^ 4 * F := hH
    _ ≤ C * χ ^ 4 * D := mul_le_mul_of_nonneg_left hFD hcoef
    _ = (C * χ ^ 3 / A) * (A * χ * D) := hcancel.symm

/-- Pointwise normalized bound for the actual `2p`-th mixed spatial error.
The denominator is the exact maximum normalization from Lemma I.5.18. -/
theorem higherMixedSpatialRatio_le_of_one (M : SourceModelData) {r : ℝ}
    (hr : 0 < r) (p : ℕ) (u : Fin M.d → ℝ) (h1 : M.cutMoment 1 r ≠ ⊤) :
    (∫⁻ ω, clusterVol ω (0 : M.V) * clusterVolIn ω (0 : M.V) (M.ball r) *
        spatialMomentENN (fun x => M2.dot (toVec x) u ^ (2 * p)) (0 : M.V) ω
      ∂(M.cutLaw r)).toReal /
        (r ^ M.d * (M.cutMoment 1 r).toReal *
          max (M2.displacementMoment M p r u).toReal
            (r ^ (2 * p) * (M.cutMoment 1 r).toReal)) ≤
      (3 * (3 : ℝ) ^ (max (2 * (p : ℝ)) 1)) *
        (M.cutMoment 1 r).toReal ^ 3 / r ^ M.d := by
  have hF : M2.displacementMoment M p r u ≠ ⊤ :=
    higher_displacementMoment_ne_top_of_one M p r hr.le u h1
  have hRfin : (3 : ℝ≥0∞) * ENNReal.ofReal ((3 : ℝ) ^ (max (2 * (p : ℝ)) 1)) *
      (M.cutMoment 1 r) ^ 4 * M2.displacementMoment M p r u ≠ ⊤ :=
    ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top)
        (ENNReal.pow_ne_top h1)) hF
  have hH := ENNReal.toReal_mono hRfin (higherMixedSpatialRemainder_le_treeGraph M r p u)
  have hHreal : (∫⁻ ω, clusterVol ω (0 : M.V) *
      clusterVolIn ω (0 : M.V) (M.ball r) *
      spatialMomentENN (fun x => M2.dot (toVec x) u ^ (2 * p)) (0 : M.V) ω
      ∂(M.cutLaw r)).toReal ≤
      (3 * (3 : ℝ) ^ (max (2 * (p : ℝ)) 1)) * (M.cutMoment 1 r).toReal ^ 4 *
        (M2.displacementMoment M p r u).toReal := by
    simpa [ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) _)] using hH
  have hχ : 0 < (M.cutMoment 1 r).toReal :=
    lt_of_lt_of_le one_pos (M.one_le_cutMoment_one_toReal r h1)
  have hsecond : 0 < r ^ (2 * p) * (M.cutMoment 1 r).toReal :=
    mul_pos (pow_pos hr _) hχ
  exact div_le_const_mul_cube_div_of_le
    (mul_nonneg (by norm_num) (Real.rpow_nonneg (by norm_num) _)) (pow_pos hr M.d) hχ
    (lt_of_lt_of_le hsecond (le_max_right _ _)) (le_max_left _ _) hHreal

/-- The normalized higher mixed error is eventually bounded by a negative
power law whenever `d>3α`. -/
theorem eventually_higherMixedSpatialRatio_le_of_firstMomentUpper
    (M : SourceModelData) (p : ℕ) (u : Fin M.d → ℝ) {C : ℝ}
    (h1 : ∀ᶠ r : ℝ in atTop, M.cutMoment 1 r ≠ ⊤)
    (hup : M.FirstMomentUpperAt C) :
    ∀ᶠ r : ℝ in atTop,
      (∫⁻ ω, clusterVol ω (0 : M.V) * clusterVolIn ω (0 : M.V) (M.ball r) *
          spatialMomentENN (fun x => M2.dot (toVec x) u ^ (2 * p)) (0 : M.V) ω
        ∂(M.cutLaw r)).toReal /
          (r ^ M.d * (M.cutMoment 1 r).toReal *
            max (M2.displacementMoment M p r u).toReal
              (r ^ (2 * p) * (M.cutMoment 1 r).toReal)) ≤
        (3 * (3 : ℝ) ^ (max (2 * (p : ℝ)) 1)) * C ^ 3 * r ^ (3 * M.α - M.d) := by
  filter_upwards [hup, h1, eventually_gt_atTop (0 : ℝ)] with r hupr h1r hr
  refine (higherMixedSpatialRatio_le_of_one M hr p u h1r).trans ?_
  have hcube : (M.cutMoment 1 r).toReal ^ 3 ≤ (C * r ^ M.α) ^ 3 :=
    pow_le_pow_left₀ ENNReal.toReal_nonneg hupr 3
  have hstep := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hcube
        (by positivity : 0 ≤ 3 * (3 : ℝ) ^ (max (2 * (p : ℝ)) 1)))
      (pow_pos hr M.d).le
  have hpow3 : (r ^ M.α) ^ 3 = r ^ (3 * M.α) := by
    rw [← Real.rpow_natCast (r ^ M.α) 3, ← Real.rpow_mul hr.le]
    push_cast
    ring_nf
  have hid : (3 * (3 : ℝ) ^ (max (2 * (p : ℝ)) 1)) * (C * r ^ M.α) ^ 3 / r ^ M.d =
      (3 * (3 : ℝ) ^ (max (2 * (p : ℝ)) 1)) * C ^ 3 * r ^ (3 * M.α - M.d) := by
    rw [mul_pow, hpow3, ← Real.rpow_natCast r M.d]
    calc
      (3 * (3 : ℝ) ^ (max (2 * (p : ℝ)) 1)) *
          (C ^ 3 * r ^ (3 * M.α)) / r ^ (M.d : ℝ) =
        (3 * (3 : ℝ) ^ (max (2 * (p : ℝ)) 1)) * C ^ 3 *
          (r ^ (3 * M.α) / r ^ (M.d : ℝ)) := by ring
      _ = (3 * (3 : ℝ) ^ (max (2 * (p : ℝ)) 1)) * C ^ 3 *
          r ^ (3 * M.α - M.d) := by rw [← Real.rpow_sub hr]
  exact hstep.trans_eq hid

/-- **Strict Case-1 mixed-window estimate for every `p`.** The genuine
normalized `2p`-th mixed spatial remainder is `o(1)` under the normalized
first-moment upper bound. -/
theorem tendsto_higherMixedSpatialRatio_of_firstMomentUpper
    (M : SourceModelData) (p : ℕ) (u : Fin M.d → ℝ)
    (h3α : 3 * M.α < (M.d : ℝ)) {C : ℝ}
    (h1 : ∀ᶠ r : ℝ in atTop, M.cutMoment 1 r ≠ ⊤)
    (hup : M.FirstMomentUpperAt C) :
    Tendsto (fun r : ℝ =>
      (∫⁻ ω, clusterVol ω (0 : M.V) * clusterVolIn ω (0 : M.V) (M.ball r) *
          spatialMomentENN (fun x => M2.dot (toVec x) u ^ (2 * p)) (0 : M.V) ω
        ∂(M.cutLaw r)).toReal /
        (r ^ M.d * (M.cutMoment 1 r).toReal *
          max (M2.displacementMoment M p r u).toReal
            (r ^ (2 * p) * (M.cutMoment 1 r).toReal))) atTop (𝓝 0) := by
  have hb := eventually_higherMixedSpatialRatio_le_of_firstMomentUpper M p u h1 hup
  have hnn : ∀ᶠ r : ℝ in atTop, 0 ≤
      (∫⁻ ω, clusterVol ω (0 : M.V) * clusterVolIn ω (0 : M.V) (M.ball r) *
          spatialMomentENN (fun x => M2.dot (toVec x) u ^ (2 * p)) (0 : M.V) ω
        ∂(M.cutLaw r)).toReal /
        (r ^ M.d * (M.cutMoment 1 r).toReal *
          max (M2.displacementMoment M p r u).toReal
            (r ^ (2 * p) * (M.cutMoment 1 r).toReal)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    apply div_nonneg ENNReal.toReal_nonneg
    exact mul_nonneg (mul_nonneg (pow_pos hr M.d).le ENNReal.toReal_nonneg)
      (le_trans ENNReal.toReal_nonneg (le_max_left _ _))
  have hg : Tendsto (fun r : ℝ =>
      (3 * (3 : ℝ) ^ (max (2 * (p : ℝ)) 1)) * C ^ 3 * r ^ (3 * M.α - M.d))
      atTop (𝓝 0) := by
    have h := (TriangleAverage.tendsto_rpow_neg_atTop_zero
      (a := 3 * M.α - M.d) (by linarith)).const_mul
        ((3 * (3 : ℝ) ^ (max (2 * (p : ℝ)) 1)) * C ^ 3)
    simpa only [mul_zero] using h
  exact squeeze_zero' hnn hb hg

/-- Strict Case 1 of Proposition I.4.2 supplies the normalized first-moment
comparison, yielding the higher mixed-window limit at its named source inputs. -/
theorem tendsto_higherMixedSpatialRatio_of_caseOne
    (M : SourceModelData) (p : ℕ) (u : Fin M.d → ℝ)
    (h3α : 3 * M.α < (M.d : ℝ))
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤) :
    Tendsto (fun r : ℝ =>
      (∫⁻ ω, clusterVol ω (0 : M.V) * clusterVolIn ω (0 : M.V) (M.ball r) *
          spatialMomentENN (fun x => M2.dot (toVec x) u ^ (2 * p)) (0 : M.V) ω
        ∂(M.cutLaw r)).toReal /
        (r ^ M.d * (M.cutMoment 1 r).toReal *
          max (M2.displacementMoment M p r u).toReal
            (r ^ (2 * p) * (M.cutMoment 1 r).toReal))) atTop (𝓝 0) := by
  obtain ⟨_, hP, _⟩ := PropositionI42Source.caseOne M h3α hsub htop
  have h1 : ∀ᶠ r : ℝ in atTop, M.cutMoment 1 r ≠ ⊤ :=
    Filter.Eventually.of_forall (fun r => M.cutMoment_one_ne_top_of_asymptotic hP r)
  exact tendsto_higherMixedSpatialRatio_of_firstMomentUpper M p u h3α h1
    (CaseOne.firstMomentUpperAt_of_hP M M.hα hP)


/-- The companion volume-window ratio has the same `3χ³/r^d` bound, now in
the arbitrary-order `max(F_p,r^(2p)χ)` normalization. -/
theorem higherVolumeWindowRatio_le_of_one (M : SourceModelData) {r : ℝ}
    (hr : 0 < r) (p : ℕ) (u : Fin M.d → ℝ) (h1 : M.cutMoment 1 r ≠ ⊤) :
    r ^ (2 * p) * (E1Sign.connMass M r).toReal /
        (r ^ M.d * (M.cutMoment 1 r).toReal *
          max (M2.displacementMoment M p r u).toReal
            (r ^ (2 * p) * (M.cutMoment 1 r).toReal)) ≤
      3 * (M.cutMoment 1 r).toReal ^ 3 / r ^ M.d := by
  have hχ : 0 < (M.cutMoment 1 r).toReal :=
    lt_of_lt_of_le one_pos (M.one_le_cutMoment_one_toReal r h1)
  have hsecond : 0 < r ^ (2 * p) * (M.cutMoment 1 r).toReal :=
    mul_pos (pow_pos hr _) hχ
  have hnum := M.connMass_toReal_le_three_mul_cutMoment_one_pow_five h1
  have hH : r ^ (2 * p) * (E1Sign.connMass M r).toReal ≤
      3 * (M.cutMoment 1 r).toReal ^ 4 *
        (r ^ (2 * p) * (M.cutMoment 1 r).toReal) := by
    calc
      r ^ (2 * p) * (E1Sign.connMass M r).toReal ≤
          r ^ (2 * p) * (3 * (M.cutMoment 1 r).toReal ^ 5) :=
        mul_le_mul_of_nonneg_left hnum (pow_nonneg hr.le _)
      _ = 3 * (M.cutMoment 1 r).toReal ^ 4 *
          (r ^ (2 * p) * (M.cutMoment 1 r).toReal) := by ring
  exact div_le_const_mul_cube_div_of_le (by norm_num) (pow_pos hr M.d) hχ
    (lt_of_lt_of_le hsecond (le_max_right _ _)) (le_max_right _ _) hH

/-- **Strict Case-1 volume-window estimate for every `p`.** This is the second
of the two mixed error groups in the proof of Lemma I.5.18. -/
theorem tendsto_higherVolumeWindowRatio_of_caseOne
    (M : SourceModelData) (p : ℕ) (u : Fin M.d → ℝ)
    (h3α : 3 * M.α < (M.d : ℝ))
    (hsub : M.SubcriticalFiniteMean) (htop : M.uncutMean M.betaCrit = ⊤) :
    Tendsto (fun r : ℝ => r ^ (2 * p) * (E1Sign.connMass M r).toReal /
      (r ^ M.d * (M.cutMoment 1 r).toReal *
        max (M2.displacementMoment M p r u).toReal
          (r ^ (2 * p) * (M.cutMoment 1 r).toReal))) atTop (𝓝 0) := by
  obtain ⟨_, hP, _⟩ := PropositionI42Source.caseOne M h3α hsub htop
  have h1 : ∀ᶠ r : ℝ in atTop, M.cutMoment 1 r ≠ ⊤ :=
    Filter.Eventually.of_forall (fun r => M.cutMoment_one_ne_top_of_asymptotic hP r)
  have hup := CaseOne.firstMomentUpperAt_of_hP M M.hα hP
  have hb : ∀ᶠ r : ℝ in atTop,
      r ^ (2 * p) * (E1Sign.connMass M r).toReal /
        (r ^ M.d * (M.cutMoment 1 r).toReal *
          max (M2.displacementMoment M p r u).toReal
            (r ^ (2 * p) * (M.cutMoment 1 r).toReal)) ≤
        3 * (2 * (M.α / (M.betaCrit : ℝ))) ^ 3 * r ^ (3 * M.α - M.d) := by
    filter_upwards [hup, h1, eventually_gt_atTop (0 : ℝ)] with r hupr h1r hr
    refine (higherVolumeWindowRatio_le_of_one M hr p u h1r).trans ?_
    have hcube : (M.cutMoment 1 r).toReal ^ 3 ≤
        ((2 * (M.α / (M.betaCrit : ℝ))) * r ^ M.α) ^ 3 :=
      pow_le_pow_left₀ ENNReal.toReal_nonneg hupr 3
    have hstep : 3 * (M.cutMoment 1 r).toReal ^ 3 / r ^ M.d ≤
        3 * ((2 * (M.α / (M.betaCrit : ℝ))) * r ^ M.α) ^ 3 / r ^ M.d :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcube (by norm_num)) (pow_pos hr M.d).le
    have hpow3 : (r ^ M.α) ^ 3 = r ^ (3 * M.α) := by
      rw [← Real.rpow_natCast (r ^ M.α) 3, ← Real.rpow_mul hr.le]
      push_cast
      ring_nf
    have hid : 3 * ((2 * (M.α / (M.betaCrit : ℝ))) * r ^ M.α) ^ 3 / r ^ M.d =
        3 * (2 * (M.α / (M.betaCrit : ℝ))) ^ 3 * r ^ (3 * M.α - M.d) := by
      rw [mul_pow, hpow3, ← Real.rpow_natCast r M.d]
      calc
        3 * ((2 * (M.α / (M.betaCrit : ℝ))) ^ 3 * r ^ (3 * M.α)) / r ^ (M.d : ℝ) =
          3 * (2 * (M.α / (M.betaCrit : ℝ))) ^ 3 *
            (r ^ (3 * M.α) / r ^ (M.d : ℝ)) := by ring
        _ = 3 * (2 * (M.α / (M.betaCrit : ℝ))) ^ 3 *
            r ^ (3 * M.α - M.d) := by rw [← Real.rpow_sub hr]
    exact hstep.trans_eq hid
  have hnn : ∀ᶠ r : ℝ in atTop, 0 ≤
      r ^ (2 * p) * (E1Sign.connMass M r).toReal /
        (r ^ M.d * (M.cutMoment 1 r).toReal *
          max (M2.displacementMoment M p r u).toReal
            (r ^ (2 * p) * (M.cutMoment 1 r).toReal)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    apply div_nonneg (mul_nonneg (pow_nonneg hr.le _) ENNReal.toReal_nonneg)
    exact mul_nonneg (mul_nonneg (pow_pos hr M.d).le ENNReal.toReal_nonneg)
      (le_trans ENNReal.toReal_nonneg (le_max_left _ _))
  have hg : Tendsto (fun r : ℝ =>
      3 * (2 * (M.α / (M.betaCrit : ℝ))) ^ 3 * r ^ (3 * M.α - M.d))
      atTop (𝓝 0) := by
    have h := (TriangleAverage.tendsto_rpow_neg_atTop_zero
      (a := 3 * M.α - M.d) (by linarith)).const_mul
        (3 * (2 * (M.α / (M.betaCrit : ℝ))) ^ 3)
    simpa only [mul_zero] using h
  exact squeeze_zero' hnn hb hg

end PercLib.CriticalLRP.I518
