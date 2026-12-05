module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I57HydroMixed.FourPoint.Spatial
public import PercLib.CriticalLRP.Analysis.GyrationMoments.I57HydroMixed.WindowLimit

/-! # Exact product reduction for the marginal mixed spatial remainder -/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.hashCommand false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Topology BigOperators Asymptotics

namespace PercLib.CriticalLRP.I57CaseFour

open PercLib.CriticalLRP Orchestration
open MeasureTheory PercLib.Probability PercLib.Percolation.Bond
open PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS

/-- The actual mixed numerator splits by Cauchy--Schwarz into the full-volume
weighted moment and the windowed weighted moment.  All factors remain in
`ℝ≥0∞`; no real finiteness or signed cancellation is used. -/
theorem mixedSpatialRemainder_le_sqrt_mul_sqrt (M : SourceModelData) (r : ℝ)
    (u : Fin M.d → ℝ) :
    (∫⁻ ω, clusterVol ω (0 : M.V) * clusterVolIn ω (0 : M.V) (M.ball r) *
        spatialMomentENN (fun x => M2.dot (toVec x) u ^ 2) (0 : M.V) ω
      ∂(M.cutLaw r)) ≤
    (∫⁻ ω, clusterVol ω (0 : M.V) ^ 2 *
        spatialMomentENN (fun x => M2.dot (toVec x) u ^ 2) (0 : M.V) ω
      ∂(M.cutLaw r)) ^ (1 / 2 : ℝ) *
    (∫⁻ ω, clusterVolIn ω (0 : M.V) (M.ball r) ^ 2 *
        spatialMomentENN (fun x => M2.dot (toVec x) u ^ 2) (0 : M.V) ω
      ∂(M.cutLaw r)) ^ (1 / 2 : ℝ) := by
  let S : Config M.V → ℝ≥0∞ := fun ω =>
    spatialMomentENN (fun x => M2.dot (toVec x) u ^ 2) (0 : M.V) ω
  let f : Config M.V → ℝ≥0∞ := fun ω => clusterVol ω (0 : M.V) * S ω ^ (1 / 2 : ℝ)
  let g : Config M.V → ℝ≥0∞ := fun ω =>
    clusterVolIn ω (0 : M.V) (M.ball r) * S ω ^ (1 / 2 : ℝ)
  have hf : AEMeasurable f (M.cutLaw r) := by
    exact ((measurable_clusterVol (0 : M.V)).mul
      ((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).measurable.comp
        (measurable_spatialMomentENN _ _))).aemeasurable
  have hg : AEMeasurable g (M.cutLaw r) := by
    exact ((measurable_clusterVolIn (0 : M.V) (M.ball r)).mul
      ((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).measurable.comp
        (measurable_spatialMomentENN _ _))).aemeasurable
  have hcs := Analysis.I420Case2.lintegral_mul_le_rpow_half (M.cutLaw r) hf hg
  have hfg (ω : Config M.V) : f ω * g ω =
      clusterVol ω (0 : M.V) * clusterVolIn ω (0 : M.V) (M.ball r) * S ω := by
    dsimp [f, g]
    calc
      _ = clusterVol ω (0 : M.V) * clusterVolIn ω (0 : M.V) (M.ball r) *
          (S ω ^ (1 / 2 : ℝ) * S ω ^ (1 / 2 : ℝ)) := by ring
      _ = _ := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
        norm_num
  have hf2 (ω : Config M.V) : f ω ^ (2 : ℝ) =
      clusterVol ω (0 : M.V) ^ 2 * S ω := by
    dsimp [f]
    simp only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2),
      ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have hg2 (ω : Config M.V) : g ω ^ (2 : ℝ) =
      clusterVolIn ω (0 : M.V) (M.ball r) ^ 2 * S ω := by
    dsimp [g]
    simp only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2),
      ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  dsimp [S] at hfg hf2 hg2
  simp_rw [hfg] at hcs
  simp_rw [hf2, hg2] at hcs
  exact hcs


/-- Joint connection follows from connection of every vertex to one selected
root.  This orientation is convenient for the four indicator functions. -/
theorem mem_jointConn_of_root_connects {V : Type*} [Countable V] {S : Set V} {ω : Config V}
    {o : V} (ho : o ∈ S) (h : ∀ a ∈ S, Connects ω o a) : ω ∈ jointConn S := by
  intro a ha b hb
  exact connects_trans (connects_symm (h a ha)) (h b hb)

/-- The windowed weighted second factor is exactly the weighted four-point
sum with both window terminals ranging over the finite ball. -/
theorem windowedSpatialSecond_eq_weighted_fourPointSum (M : SourceModelData) (r : ℝ)
    (u : Fin M.d → ℝ) :
    (∫⁻ ω, clusterVolIn ω (0 : M.V) (M.ball r) ^ 2 *
        spatialMomentENN (fun x => M2.dot (toVec x) u ^ 2) (0 : M.V) ω
      ∂(M.cutLaw r)) =
      ∑ y ∈ (M.finite_ball r).toFinset, ∑ z ∈ (M.finite_ball r).toFinset,
        ∑' x : M.V, ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
          M.cutLaw r (jointConn (↑({0, y, z, x} : Finset M.V) : Set M.V)) := by
  let B : Finset M.V := (M.finite_ball r).toFinset
  let I : Config M.V → M.V → ℝ≥0∞ := fun ω y =>
    ((cluster ω (0 : M.V)) ∩ (B : Set M.V)).indicator (fun _ => (1 : ℝ≥0∞)) y
  let J : Config M.V → M.V → ℝ≥0∞ := fun ω x =>
    (cluster ω (0 : M.V)).indicator
      (fun _ => ENNReal.ofReal (M2.dot (toVec x) u ^ 2)) x
  have hB : (B : Set M.V) = M.ball r := (M.finite_ball r).coe_toFinset
  have hvol (ω : Config M.V) : clusterVolIn ω (0 : M.V) (M.ball r) = ∑ y ∈ B, I ω y := by
    rw [clusterVolIn_eq_tsum, ← hB]
    change (∑' y : M.V, I ω y) = ∑ y ∈ B, I ω y
    apply tsum_eq_sum (s := B)
    intro y hy
    simp [I, hy]
  have hterm (ω : Config M.V) {y z : M.V} (hy : y ∈ B) (hz : z ∈ B) (x : M.V) :
      I ω y * I ω z * J ω x =
        (jointConn (↑({0, y, z, x} : Finset M.V) : Set M.V)).indicator
          (fun _ => ENNReal.ofReal (M2.dot (toVec x) u ^ 2)) ω := by
    by_cases hyK : y ∈ cluster ω (0 : M.V)
    · have hoy : Connects ω (0 : M.V) y := mem_cluster_iff.mp hyK
      by_cases hzK : z ∈ cluster ω (0 : M.V)
      · have hoz : Connects ω (0 : M.V) z := mem_cluster_iff.mp hzK
        by_cases hxK : x ∈ cluster ω (0 : M.V)
        · have hox : Connects ω (0 : M.V) x := mem_cluster_iff.mp hxK
          have hmem : ω ∈ jointConn (↑({0, y, z, x} : Finset M.V) : Set M.V) := by
            apply mem_jointConn_of_root_connects (o := (0 : M.V)) (by simp)
            intro a ha
            simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.coe_singleton,
              Set.mem_singleton_iff] at ha
            rcases ha with rfl | rfl | rfl | rfl
            · exact connects_refl ω 0
            · exact hoy
            · exact hoz
            · exact hox
          rw [Set.indicator_of_mem hmem]
          simp [I, J, hy, hz, hyK, hzK, hxK]
        · have hnmem : ω ∉ jointConn (↑({0, y, z, x} : Finset M.V) : Set M.V) := by
            intro h
            exact hxK (mem_cluster_iff.mpr (h 0 (by simp) x (by simp)))
          rw [Set.indicator_of_notMem hnmem]
          simp [I, J, hy, hz, hyK, hzK, hxK]
      · have hnmem : ω ∉ jointConn (↑({0, y, z, x} : Finset M.V) : Set M.V) := by
          intro h
          exact hzK (mem_cluster_iff.mpr (h 0 (by simp) z (by simp)))
        rw [Set.indicator_of_notMem hnmem]
        simp [I, J, hy, hz, hyK, hzK]
    · have hnmem : ω ∉ jointConn (↑({0, y, z, x} : Finset M.V) : Set M.V) := by
        intro h
        exact hyK (mem_cluster_iff.mpr (h 0 (by simp) y (by simp)))
      rw [Set.indicator_of_notMem hnmem]
      simp [I, J, hy, hz, hyK]
  have hpoint (ω : Config M.V) :
      clusterVolIn ω (0 : M.V) (M.ball r) ^ 2 *
          spatialMomentENN (fun x => M2.dot (toVec x) u ^ 2) (0 : M.V) ω =
        ∑ yz ∈ B ×ˢ B, ∑' x : M.V,
          (jointConn (↑({0, yz.1, yz.2, x} : Finset M.V) : Set M.V)).indicator
            (fun _ => ENNReal.ofReal (M2.dot (toVec x) u ^ 2)) ω := by
    calc
      _ = (∑ y ∈ B, I ω y) * (∑ z ∈ B, I ω z) *
          spatialMomentENN (fun x => M2.dot (toVec x) u ^ 2) (0 : M.V) ω := by
          rw [hvol, pow_two]
      _ = (∑ y ∈ B, ∑ z ∈ B, I ω y * I ω z) *
          spatialMomentENN (fun x => M2.dot (toVec x) u ^ 2) (0 : M.V) ω := by
          rw [Finset.sum_mul_sum]
      _ = ∑ y ∈ B, ∑ z ∈ B, I ω y * I ω z *
          spatialMomentENN (fun x => M2.dot (toVec x) u ^ 2) (0 : M.V) ω := by
          simp only [Finset.sum_mul]
      _ = ∑ y ∈ B, ∑ z ∈ B, ∑' x : M.V, I ω y * I ω z * J ω x := by
          apply Finset.sum_congr rfl
          intro y hy
          apply Finset.sum_congr rfl
          intro z hz
          rw [spatialMomentENN, ← ENNReal.tsum_mul_left]
          rfl
      _ = ∑ y ∈ B, ∑ z ∈ B, ∑' x : M.V,
          (jointConn (↑({0, y, z, x} : Finset M.V) : Set M.V)).indicator
            (fun _ => ENNReal.ofReal (M2.dot (toVec x) u ^ 2)) ω := by
          apply Finset.sum_congr rfl
          intro y hy
          apply Finset.sum_congr rfl
          intro z hz
          exact tsum_congr (hterm ω hy hz)
      _ = _ := by rw [Finset.sum_product]
  rw [show (fun ω : Config M.V =>
      clusterVolIn ω (0 : M.V) (M.ball r) ^ 2 *
        spatialMomentENN (fun x => M2.dot (toVec x) u ^ 2) (0 : M.V) ω) = _ from
    funext hpoint]
  change (∫⁻ ω, ∑ yz ∈ B ×ˢ B, ∑' x : M.V,
    (jointConn (↑({0, yz.1, yz.2, x} : Finset M.V) : Set M.V)).indicator
      (fun _ => ENNReal.ofReal (M2.dot (toVec x) u ^ 2)) ω ∂(M.cutLaw r)) = _
  have hmeas (y z x : M.V) : Measurable (fun ω : Config M.V =>
      (jointConn (↑({0, y, z, x} : Finset M.V) : Set M.V)).indicator
        (fun _ => ENNReal.ofReal (M2.dot (toVec x) u ^ 2)) ω) :=
    measurable_const.indicator
      (Correlation.Gladkov.Higher.measurableSet_jointConn_finite (by simp))
  rw [lintegral_finsetSum]
  · simp only [Finset.sum_product]
    apply Finset.sum_congr rfl
    intro y hy
    apply Finset.sum_congr rfl
    intro z hz
    rw [lintegral_tsum]
    · apply tsum_congr
      intro x
      rw [lintegral_indicator_const
        (Correlation.Gladkov.Higher.measurableSet_jointConn_finite (by simp))
        (ENNReal.ofReal (M2.dot (toVec x) u ^ 2))]
    · intro x
      exact (hmeas y z x).aemeasurable
  · intro yz hyz
    exact Measurable.tsum (fun x => hmeas yz.1 yz.2 x)



/-- Subadditivity of the square root on three extended nonnegative reals. -/
theorem rpow_half_add_three_le (a b c : ℝ≥0∞) :
    (a + b + c) ^ (1 / 2 : ℝ) ≤
      a ^ (1 / 2 : ℝ) + b ^ (1 / 2 : ℝ) + c ^ (1 / 2 : ℝ) := by
  calc
    (a + b + c) ^ (1 / 2 : ℝ) ≤
        (a + b) ^ (1 / 2 : ℝ) + c ^ (1 / 2 : ℝ) :=
      ENNReal.rpow_add_le_add_rpow (p := (1 / 2 : ℝ)) _ _ (by norm_num) (by norm_num)
    _ ≤ (a ^ (1 / 2 : ℝ) + b ^ (1 / 2 : ℝ)) + c ^ (1 / 2 : ℝ) :=
      add_le_add (ENNReal.rpow_add_le_add_rpow (p := (1 / 2 : ℝ)) _ _
        (by norm_num) (by norm_num)) (le_refl _)

/-- The three missing-`x` rooted splits are bounded by the usual maximum
normalization times their three external window factors.  Here both perched
terminals and the root really are in `B_r`; no retained-weight partition is
silently included. -/
theorem weighted_missingXThreeSplit_le (M : SourceModelData) {r : ℝ} (hr : 0 ≤ r)
    (u : Fin M.d → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hCle : ∀ v : Fin M.d → ℝ, M2.dot v u ^ 2 ≤ C * M.S.ρ v ^ 2) :
    (∑ y ∈ (M.finite_ball r).toFinset, ∑ z ∈ (M.finite_ball r).toFinset,
      ∑' x : M.V, ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
        (∑ i : Fin 3, rootedFourPointSplit (M.cutProb r) 0 y z x i) ^ (1 / 2 : ℝ)) ≤
      ∑ y ∈ (M.finite_ball r).toFinset, ∑ z ∈ (M.finite_ball r).toFinset,
        (8 : ℝ≥0∞) ^ (1 / 4 : ℝ) *
          (4 * max (M2.displacementMoment M 1 r u)
            (ENNReal.ofReal (C * r ^ 2) * M.cutMoment 1 r)) *
          ∑ i : Fin 3, rootedSpatialExternal M r 0 y z 0 i := by
  let B : Finset M.V := (M.finite_ball r).toFinset
  let D : ℝ≥0∞ := max (M2.displacementMoment M 1 r u)
    (ENNReal.ofReal (C * r ^ 2) * M.cutMoment 1 r)
  have hB : (B : Set M.V) = M.ball r := (M.finite_ball r).coe_toFinset
  have hper {y z : M.V} (hy : y ∈ B) (hz : z ∈ B) :
      (∑' x : M.V, ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
        (∑ i : Fin 3, rootedFourPointSplit (M.cutProb r) 0 y z x i) ^ (1 / 2 : ℝ)) ≤
      (8 : ℝ≥0∞) ^ (1 / 4 : ℝ) * (4 * D) *
        ∑ i : Fin 3, rootedSpatialExternal M r 0 y z 0 i := by
    have hy' : y ∈ M.ball r := by rwa [← hB]
    have hz' : z ∈ M.ball r := by rwa [← hB]
    calc
      _ ≤ ∑' x : M.V, ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
          ∑ i : Fin 3, (rootedFourPointSplit (M.cutProb r) 0 y z x i) ^ (1 / 2 : ℝ) := by
        apply ENNReal.tsum_le_tsum
        intro x
        apply mul_le_mul_of_nonneg_left _ bot_le
        simp only [Fin.sum_univ_three]
        exact rpow_half_add_three_le _ _ _
      _ = ∑' x : M.V, ∑ i : Fin 3, ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
          (rootedFourPointSplit (M.cutProb r) 0 y z x i) ^ (1 / 2 : ℝ) := by
        apply tsum_congr
        intro x
        rw [Finset.mul_sum]
      _ = ∑ i : Fin 3, ∑' x : M.V, ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
          (rootedFourPointSplit (M.cutProb r) 0 y z x i) ^ (1 / 2 : ℝ) := by
        exact Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)
      _ ≤ ∑ i : Fin 3, (8 : ℝ≥0∞) ^ (1 / 4 : ℝ) *
          rootedSpatialExternal M r 0 y z 0 i * (4 * D) := by
        apply Finset.sum_le_sum
        intro i hi
        exact weighted_rootedSpatialSplit_le M r u hC hCle 0 y z 0
          (CaseTwo.zero_mem_ball M hr) hy' hz' i
      _ = (8 : ℝ≥0∞) ^ (1 / 4 : ℝ) * (4 * D) *
          ∑ i : Fin 3, rootedSpatialExternal M r 0 y z 0 i := by
        simp only [Fin.sum_univ_three, rootedSpatialExternal]
        ring
  change (∑ y ∈ B, ∑ z ∈ B, _) ≤ ∑ y ∈ B, ∑ z ∈ B, _
  exact Finset.sum_le_sum fun y hy => Finset.sum_le_sum fun z hz => hper hy hz


/-- Every external split factor is finite: its constituents are probabilities
and cutoff two-point probabilities. -/
theorem rootedSpatialExternal_ne_top (M : SourceModelData) (r : ℝ)
    (o a b x : M.V) (i : Fin 3) : rootedSpatialExternal M r o a b x i ≠ ⊤ := by
  fin_cases i <;> simp only [rootedSpatialExternal]
  all_goals
    apply ENNReal.mul_ne_top
    · exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _)
    · exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _)

/-- The external factor of the missing-`x` three-split family really is
little-`o` of `r^(4α)` in the marginal Hydro regime. -/
theorem tendsto_missingXExternal_toReal_div_fourAlpha (M : SourceModelData)
    (hP : Tendsto (fun r : ℝ => (M.cutMassAt r 0).toReal /
      ((M.α / (M.betaCrit : ℝ)) * r ^ M.α)) atTop (𝓝 1))
    (hd : (M.d : ℝ) = 3 * M.α) (hH : Hydro M) :
    Tendsto (fun r : ℝ =>
      (∑ y ∈ (M.finite_ball r).toFinset, ∑ z ∈ (M.finite_ball r).toFinset,
        ∑ i : Fin 3, rootedSpatialExternal M r 0 y z 0 i).toReal /
        r ^ (4 * M.α)) atTop (𝓝 0) := by
  have htwo := tendsto_twoPoint_windowDiagram_toReal_div_fourAlpha M hP hd hH
  have hleft := tendsto_originLeft_windowDiagram_toReal_div_fourAlpha M hP hd hH
  have hright := tendsto_originRight_windowDiagram_toReal_div_fourAlpha M hP hd hH
  have hlim := htwo.add (hleft.add hright)
  have ht (r : ℝ) (y z : M.V) :
      law (M.cutProb r) (jointConn ({0, y, z} : Set M.V)) =
        M.cutLaw r (connSet (0 : M.V) y ∩ connSet (0 : M.V) z) := by
    have hconn (a b : M.V) : connSet a b = Percolation.Bond.conn a b := by
      ext ω
      change Connects ω a b ↔ b ∈ Percolation.Bond.cluster ω a
      exact mem_cluster_iff.symm
    rw [jointConn_triple_eq_conn_inter, ← hconn, ← hconn,
      M.cutLaw_eq_edgeMeasure]
  have heq (r : ℝ) :
      (∑ y ∈ (M.finite_ball r).toFinset, ∑ z ∈ (M.finite_ball r).toFinset,
        ∑ i : Fin 3, rootedSpatialExternal M r 0 y z 0 i) =
      (∑ y ∈ (M.finite_ball r).toFinset, ∑ z ∈ (M.finite_ball r).toFinset,
        (M.cutLaw r (connSet (0 : M.V) y ∩ connSet (0 : M.V) z)) ^ (1 / 2 : ℝ) *
          M.cutTwoPointE r y z ^ (1 / 4 : ℝ)) +
      (∑ y ∈ (M.finite_ball r).toFinset, ∑ z ∈ (M.finite_ball r).toFinset,
        (M.cutLaw r (connSet (0 : M.V) y ∩ connSet (0 : M.V) z)) ^ (1 / 2 : ℝ) *
          M.cutTwoPointE r 0 y ^ (1 / 4 : ℝ)) +
      (∑ y ∈ (M.finite_ball r).toFinset, ∑ z ∈ (M.finite_ball r).toFinset,
        (M.cutLaw r (connSet (0 : M.V) y ∩ connSet (0 : M.V) z)) ^ (1 / 2 : ℝ) *
          M.cutTwoPointE r 0 z ^ (1 / 4 : ℝ)) := by
    simp only [Fin.sum_univ_three, rootedSpatialExternal]
    simp_rw [ht]
    simp only [Finset.sum_add_distrib]
    ring
  have hfin (r : ℝ) (i : Fin 3) :
      (∑ y ∈ (M.finite_ball r).toFinset, ∑ z ∈ (M.finite_ball r).toFinset,
        rootedSpatialExternal M r 0 y z 0 i) ≠ ⊤ := by
    apply ENNReal.sum_ne_top.mpr
    intro y hy
    apply ENNReal.sum_ne_top.mpr
    intro z hz
    exact rootedSpatialExternal_ne_top M r 0 y z 0 i
  simp only [add_zero, zero_add] at hlim
  apply hlim.congr'
  filter_upwards [] with r
  rw [heq]
  have h2 := hfin r 2
  have h1 := hfin r 1
  have h0 := hfin r 0
  simp only [Fin.sum_univ_three, rootedSpatialExternal] at h2 h1 h0
  simp_rw [ht] at h2 h1 h0
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨h2, h1⟩) h0,
    ENNReal.toReal_add h2 h1]
  ring


/-- For four distinct points, the actual four-point probability is bounded by
the square root of the corrected nine-term rooted majorant.  This is a bound on
one summand, not the still-missing summed second-window estimate. -/
theorem cutLaw_jointConn_four_le_sqrt_nine (M : SourceModelData) (r : ℝ)
    {y z x : M.V} (h0y : (0 : M.V) ≠ y) (h0z : (0 : M.V) ≠ z)
    (h0x : (0 : M.V) ≠ x) (hyz : y ≠ z) (hyx : y ≠ x) (hzx : z ≠ x) :
    M.cutLaw r (jointConn (↑({0, y, z, x} : Finset M.V) : Set M.V)) ≤
      (54 : ℝ≥0∞) ^ (1 / 2 : ℝ) *
        (rootedFourPointNineBound (M.cutProb r) 0 y z x) ^ (1 / 2 : ℝ) := by
  let P : ℝ≥0∞ := law (M.cutProb r)
    (jointConn (↑({0, y, z, x} : Finset M.V) : Set M.V))
  have hsq : P ^ 2 ≤ 54 * rootedFourPointNineBound (M.cutProb r) 0 y z x :=
    higherGladkov_four_sq_le_54_rootedNineBound (M.cutProb r) 0 y z x
      h0y h0z h0x hyz hyx hzx
  change P ≤ _
  calc
    P = (P ^ (2 : ℕ)) ^ (1 / 2 : ℝ) := by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    _ ≤ (54 * rootedFourPointNineBound (M.cutProb r) 0 y z x) ^ (1 / 2 : ℝ) :=
      ENNReal.rpow_le_rpow hsq (by norm_num)
    _ = _ := ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)

end PercLib.CriticalLRP.I57CaseFour
