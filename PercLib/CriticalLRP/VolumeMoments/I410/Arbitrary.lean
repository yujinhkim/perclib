/- Arbitrary-intensity maximum-cluster medians and marginal error estimates. -/
module

public import PercLib.CriticalLRP.Analysis.Cutoff.AllSubcritical.Basic
public import PercLib.CriticalLRP.VolumeMoments.I410.Model

/-!
# Hutchcroft Lemma I.4.10: supporting analysis in Arbitrary.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Topology Asymptotics

namespace PercLib.CriticalLRP.LemmaI410Model

open Orchestration

/-- The maximum-cluster functional is increasing in the edge configuration. -/
theorem clusterMaxVol_monotone {V : Type*} [Countable V]
    {ω ω' : Config V} (hωω' : ω ⊆ ω') (W : Finset V) :
    Percolation.clusterMaxVol ω W ≤ Percolation.clusterMaxVol ω' W := by
  classical
  unfold Percolation.clusterMaxVol
  refine Finset.sup_le fun w hw => ?_
  have hcluster : cluster ω w ⊆ cluster ω' w := cluster_mono hωω' w
  have hvol : clusterVolIn ω w (W : Set V) ≤ clusterVolIn ω' w (W : Set V) := by
    unfold clusterVolIn
    exact_mod_cast Set.encard_mono (Set.inter_subset_inter hcluster Set.Subset.rfl)
  exact hvol.trans (Percolation.clusterVolIn_le_clusterMaxVol ω' hw)

/-- The maximum-cluster edian at intensity `β` is at most its critical value.
The comparison uses stochastic domination for the actual cutoff family. -/
theorem edianMaxVol_cutoff_le_critical (M : SourceModelData)
    {β : ℝ≥0} (hβ : β ≤ M.betaCrit) (r : ℝ) :
    Percolation.edianMaxVol
        (longRangeMeasure (M.cutKernel r) (M.cutKernel_nonneg r) β)
        (E1Sign.ballF M r) (Percolation.exists_edianMaxVol (E1Sign.ballF M r)) ≤
      Percolation.edianMaxVol (M.cutLaw r) (E1Sign.ballF M r)
        (Percolation.exists_edianMaxVol (E1Sign.ballF M r)) := by
  classical
  apply Nat.find_min'
  have hc := Nat.find_spec
    (Percolation.exists_edianMaxVol (μ := M.cutLaw r) (E1Sign.ballF M r))
  refine (longRangeMeasure_mono_apply (M.cutKernel_nonneg r) hβ ?_ ?_).trans hc
  · exact Percolation.measurable_clusterMaxVol (E1Sign.ballF M r) measurableSet_Ici
  · intro ω ω' hωω' hω
    exact hω.trans (clusterMaxVol_monotone hωω' (E1Sign.ballF M r))

end PercLib.CriticalLRP.LemmaI410Model


namespace PercLib.CriticalLRP.LemmaI410Model

open Orchestration

/-- The tree fourth-moment estimate at an arbitrary cutoff intensity. -/
theorem cutFourthAt_le (M : SourceModelData) (β : ℝ≥0) (r : ℝ) :
    cutFourthAt M β r ≤ 15 * (M.cutMassAtBeta β r 0) ^ 7 := by
  let π := bernoulliEdgeProb (M.cutKernel r) (M.cutKernel_nonneg r) β
  have hq : ∀ x y g : M.V, π s(x + g, y + g) = π s(x, y) := by
    intro x y g
    simpa only [Sym2.map_mk] using
      bernoulliEdgeProb_shift (KernelPower.cutKernel_shift M r)
        (M.cutKernel_nonneg r) β g s(x, y)
  have h := TreeExpansion.FivePoint.fourth_moment_all_k_le π hq 0 (by norm_num)
  simpa only [cutFourthAt, π, SourceModelData.cutMassAtBeta, longRangeMeasure,
    edgeMeasure_eq_law, clusterVol, Percolation.cardFun_eq_encard, pow_zero, one_mul,
    mul_one, mul_zero, Nat.sub_zero] using h

/-- The arbitrary-intensity connected mass is the `p = 1` joint moment. -/
theorem connMassAt_eq_joint_integrand (M : SourceModelData) (β : ℝ≥0) (r : ℝ) :
    E1Sign.connMassAt M β r = ∫⁻ ω, clusterVol ω (0 : M.V) ^ 2 *
      clusterVolIn ω (0 : M.V) (M.ball r)
        ∂(longRangeMeasure (M.cutKernel r) (M.cutKernel_nonneg r) β) := by
  rw [E1Sign.connMassAt]
  refine lintegral_congr fun ω => ?_
  congr 1
  have hinter : ∑ y ∈ E1Sign.ballF M r,
      (cluster ω (0 : M.V)).indicator (fun _ => (1 : ℝ≥0∞)) y =
        clusterVolIn ω (0 : M.V) (M.ball r) := by
    rw [clusterVolIn_eq_tsum]
    rw [tsum_eq_sum (s := E1Sign.ballF M r) ?_]
    · refine Finset.sum_congr rfl fun y hy => ?_
      have hy' : y ∈ M.ball r := (E1Sign.mem_ballF M).mp hy
      by_cases hyK : y ∈ cluster ω (0 : M.V)
      · rw [Set.indicator_of_mem hyK (fun (_ : M.V) => (1 : ℝ≥0∞)),
          Set.indicator_of_mem (Set.mem_inter hyK hy') (fun (_ : M.V) => (1 : ℝ≥0∞))]
      · have h : y ∉ cluster ω (0 : M.V) ∩ M.ball r := fun hh => hyK hh.1
        rw [Set.indicator_of_notMem hyK (fun (_ : M.V) => (1 : ℝ≥0∞)),
          Set.indicator_of_notMem h (fun (_ : M.V) => (1 : ℝ≥0∞))]
    · intro y hy
      have hy' : y ∉ cluster ω (0 : M.V) ∩ M.ball r :=
        fun h => hy ((E1Sign.mem_ballF M).mpr h.2)
      exact Set.indicator_of_notMem hy' (fun (_ : M.V) => (1 : ℝ≥0∞))
  exact hinter

/-- Cauchy–Schwarz for the arbitrary-intensity connected mass. -/
theorem connMassAt_le_cs (M : SourceModelData) (β : ℝ≥0) (r : ℝ) :
    E1Sign.connMassAt M β r ≤ (cutFourthAt M β r) ^ (1 / 2 : ℝ) *
      (interSecondAt M β r) ^ (1 / 2 : ℝ) := by
  let μ := longRangeMeasure (M.cutKernel r) (M.cutKernel_nonneg r) β
  have hf : AEMeasurable (fun ω : Config M.V => clusterVol ω (0 : M.V) ^ 2) μ :=
    ((measurable_clusterVol (0 : M.V)).pow_const 2).aemeasurable
  have hg : AEMeasurable (fun ω : Config M.V =>
      clusterVolIn ω (0 : M.V) (M.ball r)) μ :=
    (measurable_clusterVolIn (0 : M.V) (M.ball r)).aemeasurable
  have hHolder := Analysis.I420Case2.lintegral_mul_le_rpow_half μ hf hg
  have h1 : (∫⁻ ω : Config M.V, (clusterVol ω (0 : M.V) ^ 2) ^ (2 : ℝ) ∂μ) =
      cutFourthAt M β r := by
    rw [cutFourthAt]
    refine lintegral_congr fun ω => ?_
    rw [← ENNReal.rpow_natCast (clusterVol ω (0 : M.V)) 2, ← ENNReal.rpow_mul,
      ← ENNReal.rpow_natCast (clusterVol ω (0 : M.V)) 4]
    congr 1
    norm_num
  have h2 : (∫⁻ ω : Config M.V, (clusterVolIn ω (0 : M.V) (M.ball r)) ^ (2 : ℝ) ∂μ) =
      interSecondAt M β r := by
    rw [interSecondAt]
    refine lintegral_congr fun ω => ?_
    rw [ENNReal.rpow_two]
  rw [connMassAt_eq_joint_integrand]
  change (∫⁻ ω : Config M.V, clusterVol ω (0 : M.V) ^ 2 *
      clusterVolIn ω (0 : M.V) (M.ball r) ∂μ) ≤ _
  calc
    _ ≤ (∫⁻ ω : Config M.V, (clusterVol ω (0 : M.V) ^ 2) ^ (2 : ℝ) ∂μ) ^
          (1 / 2 : ℝ) *
        (∫⁻ ω : Config M.V, (clusterVolIn ω (0 : M.V) (M.ball r)) ^ (2 : ℝ) ∂μ) ^
          (1 / 2 : ℝ) := hHolder
    _ = (cutFourthAt M β r) ^ (1 / 2 : ℝ) *
        (interSecondAt M β r) ^ (1 / 2 : ℝ) := by rw [h1, h2]

end PercLib.CriticalLRP.LemmaI410Model


namespace PercLib.CriticalLRP.LemmaI410Model

open Orchestration

/-- Universal tightness at arbitrary intensity, with the critical maximum-cluster
median supplied by stochastic domination. -/
theorem interSecondAt_le_critical_edian (M : SourceModelData)
    {β : ℝ≥0} (hβ : β ≤ M.betaCrit) {r : ℝ} (hr : 0 ≤ r) :
    interSecondAt M β r ≤ ENNReal.ofReal (Tightness.momentConst 1 1) *
      ENNReal.ofReal (M.Mr r : ℝ) * M.cutMassAtBeta β r 0 := by
  classical
  let μ := longRangeMeasure (M.cutKernel r) (M.cutKernel_nonneg r) β
  let W := E1Sign.ballF M r
  have hzero : (0 : M.V) ∈ W := (E1Sign.mem_ballF M).mpr (CaseTwo.zero_mem_ball M hr)
  have hne : W.Nonempty := ⟨0, hzero⟩
  have h28 : Percolation.Display28 μ (fun ω => Percolation.clusterMaxVol ω W) := by
    change Percolation.Display28
      (edgeMeasure (bernoulliEdgeProb (M.cutKernel r) (M.cutKernel_nonneg r) β)) _
    exact Percolation.display28_edgeMeasure _ hne
      (bernoulliEdgeProb (M.cutKernel r) (M.cutKernel_nonneg r) β)
      (bernoulliEdgeProb_lt_one (M.cutKernel_nonneg r) β)
  have h29 : Percolation.Display29 μ (fun ω => Percolation.clusterMaxVol ω W)
      (fun ω => clusterVolIn ω (0 : M.V) (W : Set M.V)) := by
    change Percolation.Display29
      (edgeMeasure (bernoulliEdgeProb (M.cutKernel r) (M.cutKernel_nonneg r) β)) _ _
    exact Percolation.display29_edgeMeasure _ hne 0
      (bernoulliEdgeProb (M.cutKernel r) (M.cutKernel_nonneg r) β)
      (bernoulliEdgeProb_lt_one (M.cutKernel_nonneg r) β)
  have hI23 : Percolation.UniversalTightnessI23 μ
      (fun ω => Percolation.clusterMaxVol ω W)
      (fun ω => clusterVolIn ω (0 : M.V) (W : Set M.V))
      (Percolation.edianMaxVol μ W (Percolation.exists_edianMaxVol W)) :=
    Percolation.universalTightnessI23_of_displays _ 0 h28 h29
  have h := Percolation.corollary_I_2_5_at_edian (μ := μ) (0 : M.V) W hzero hI23
    1 1 le_rfl
  dsimp [W] at h
  rw [CaseTwo.coe_ballF M r] at h
  simp only [pow_one] at h
  have hLHS : (∫⁻ ω, clusterVolIn ω (0 : M.V) (M.ball r) ^ (1 + 1) ∂μ) =
      interSecondAt M β r := by
    simp only [interSecondAt, μ]
  rw [hLHS] at h
  have hstep : (∫⁻ ω, clusterVolIn ω (0 : M.V) (M.ball r) ∂μ) ≤
      M.cutMassAtBeta β r 0 := by
    rw [SourceModelData.cutMassAtBeta]
    exact lintegral_mono fun ω => by
      simpa only [pow_one] using Percolation.clusterVolIn_le_clusterVol ω 0 (M.ball r)
  have hmedian : Percolation.edianMaxVol μ W (Percolation.exists_edianMaxVol W) ≤ M.Mr r := by
    have hmono : Percolation.edianMaxVol μ W (Percolation.exists_edianMaxVol W) ≤
        Percolation.edianMaxVol (M.cutLaw r) W (Percolation.exists_edianMaxVol W) := by
      exact edianMaxVol_cutoff_le_critical M hβ r
    exact hmono.trans_eq (CaseTwo.Mr_eq_edianMaxVol M r).symm
  have hmedianReal : (Percolation.edianMaxVol μ W
      (Percolation.exists_edianMaxVol W) : ℝ) ≤ (M.Mr r : ℝ) := by exact_mod_cast hmedian
  calc
    interSecondAt M β r ≤ ENNReal.ofReal (Tightness.momentConst 1 1) *
        ENNReal.ofReal ((Percolation.edianMaxVol μ W
          (Percolation.exists_edianMaxVol W) : ℝ)) *
        (∫⁻ ω, clusterVolIn ω (0 : M.V) (M.ball r) ∂μ) := h
    _ ≤ ENNReal.ofReal (Tightness.momentConst 1 1) *
        ENNReal.ofReal ((Percolation.edianMaxVol μ W
          (Percolation.exists_edianMaxVol W) : ℝ)) * M.cutMassAtBeta β r 0 :=
      mul_le_mul_of_nonneg_left hstep bot_le
    _ ≤ ENNReal.ofReal (Tightness.momentConst 1 1) *
        ENNReal.ofReal (M.Mr r : ℝ) * M.cutMassAtBeta β r 0 := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hmedianReal) bot_le) bot_le

/-- Sharpness makes every fixed-positive-radius cutoff first moment finite up
to and including the critical intensity. -/
theorem cutMassAtBeta_ne_top_of_le_critical (M : SourceModelData)
    (hβc : 0 < M.betaCrit) (hsub : M.SubcriticalFiniteMean)
    {β : ℝ≥0} (hβ : β ≤ M.betaCrit) {r : ℝ} (hr : 0 < r) :
    M.cutMassAtBeta β r 0 ≠ ⊤ := by
  rcases hβ.eq_or_lt with rfl | hlt
  · rw [M.cutMassAtBeta_betaCrit, M.cutMassAt_zero_eq_cutMoment]
    exact cutMoment_one_ne_top_of_sharpness M hβc hsub hr
  · rw [I49AllSubcritical.cutMassAtBeta_eq_cutMomentAt]
    exact M.cutMomentAt_ne_top_of_le_betaCrit_of_subcritical hβc hsub hlt.le 1 hr

end PercLib.CriticalLRP.LemmaI410Model


namespace PercLib.CriticalLRP.LemmaI410Model

open Orchestration

/-- The real connected-mass estimate at every intensity up to criticality. -/
theorem connMassAt_toReal_le (M : SourceModelData)
    (hβc : 0 < M.betaCrit) (hsub : M.SubcriticalFiniteMean)
    {β : ℝ≥0} (hβ : β ≤ M.betaCrit) {r : ℝ} (hr : 0 < r) :
    (E1Sign.connMassAt M β r).toReal ≤
      Real.sqrt (15 * Tightness.momentConst 1 1) *
        (M.cutMassAtBeta β r 0).toReal ^ 4 * Real.sqrt (M.Mr r : ℝ) := by
  have h1 : M.cutMassAtBeta β r 0 ≠ ⊤ :=
    cutMassAtBeta_ne_top_of_le_critical M hβc hsub hβ hr
  have hC : 0 < Tightness.momentConst 1 1 := by
    rw [Tightness.momentConst]
    positivity
  have h4rhs : 15 * (M.cutMassAtBeta β r 0) ^ 7 ≠ ⊤ :=
    ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top h1)
  have h4 : cutFourthAt M β r ≠ ⊤ :=
    ne_top_of_le_ne_top h4rhs (cutFourthAt_le M β r)
  have h4real : (cutFourthAt M β r).toReal ≤
      15 * (M.cutMassAtBeta β r 0).toReal ^ 7 := by
    have h := ENNReal.toReal_mono h4rhs (cutFourthAt_le M β r)
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat] using h
  have hI := interSecondAt_le_critical_edian M hβ hr.le
  have hIrhs : ENNReal.ofReal (Tightness.momentConst 1 1) *
      ENNReal.ofReal (M.Mr r : ℝ) * M.cutMassAtBeta β r 0 ≠ ⊤ :=
    ENNReal.mul_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) h1
  have hIreal : (interSecondAt M β r).toReal ≤
      Tightness.momentConst 1 1 * (M.Mr r : ℝ) *
        (M.cutMassAtBeta β r 0).toReal := by
    have h := ENNReal.toReal_mono hIrhs hI
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal,
      ENNReal.toReal_ofReal] at h
    · exact h
    · positivity
    · rw [Tightness.momentConst]
      positivity
  have hIfin : interSecondAt M β r ≠ ⊤ := ne_top_of_le_ne_top hIrhs hI
  have hcsrhs : (cutFourthAt M β r) ^ (1 / 2 : ℝ) *
      (interSecondAt M β r) ^ (1 / 2 : ℝ) ≠ ⊤ :=
    ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) h4)
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hIfin)
  have hcs := ENNReal.toReal_mono hcsrhs (connMassAt_le_cs M β r)
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow] at hcs
  have hmono : (cutFourthAt M β r).toReal ^ (1 / 2 : ℝ) *
      (interSecondAt M β r).toReal ^ (1 / 2 : ℝ) ≤
        (15 * (M.cutMassAtBeta β r 0).toReal ^ 7) ^ (1 / 2 : ℝ) *
          (Tightness.momentConst 1 1 * (M.Mr r : ℝ) *
            (M.cutMassAtBeta β r 0).toReal) ^ (1 / 2 : ℝ) := by
    apply mul_le_mul
    · exact Real.rpow_le_rpow (by positivity) h4real (by norm_num)
    · exact Real.rpow_le_rpow (by positivity) hIreal (by norm_num)
    · positivity
    · positivity
  have hbound := hcs.trans hmono
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hbound
  refine hbound.trans (le_of_eq ?_)
  rw [← Real.sqrt_mul (by positivity :
    0 ≤ 15 * (M.cutMassAtBeta β r 0).toReal ^ 7)]
  have hfactor : 15 * (M.cutMassAtBeta β r 0).toReal ^ 7 *
      (Tightness.momentConst 1 1 * (M.Mr r : ℝ) *
        (M.cutMassAtBeta β r 0).toReal) =
        (15 * Tightness.momentConst 1 1) *
          ((M.cutMassAtBeta β r 0).toReal ^ 4) ^ 2 * (M.Mr r : ℝ) := by ring
  rw [hfactor, Real.sqrt_mul (by positivity : 0 ≤
      (15 * Tightness.momentConst 1 1) *
        ((M.cutMassAtBeta β r 0).toReal ^ 4) ^ 2),
    Real.sqrt_mul (by positivity : 0 ≤ 15 * Tightness.momentConst 1 1),
    Real.sqrt_sq (by positivity : 0 ≤ (M.cutMassAtBeta β r 0).toReal ^ 4)]

/-- Finiteness of the arbitrary-intensity connected mass. -/
theorem connMassAt_ne_top (M : SourceModelData)
    (hβc : 0 < M.betaCrit) (hsub : M.SubcriticalFiniteMean)
    {β : ℝ≥0} (hβ : β ≤ M.betaCrit) {r : ℝ} (hr : 0 < r) :
    E1Sign.connMassAt M β r ≠ ⊤ := by
  have h1 := cutMassAtBeta_ne_top_of_le_critical M hβc hsub hβ hr
  have h4 := ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (by norm_num : (15 : ℝ≥0∞) ≠ ⊤) (ENNReal.pow_ne_top h1))
    (cutFourthAt_le M β r)
  have hI := interSecondAt_le_critical_edian M hβ hr.le
  have hIfin := ne_top_of_le_ne_top
    (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) h1) hI
  exact ne_top_of_le_ne_top
    (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) h4)
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hIfin)) (connMassAt_le_cs M β r)

end PercLib.CriticalLRP.LemmaI410Model


namespace PercLib.CriticalLRP.LemmaI410Model

open Orchestration

/-- Lemma I.4.7 at every intensity up to criticality, retaining the connected
mass numerator rather than weakening it to a third-moment estimate. -/
theorem cutE1At_nonneg_and_le_conn (M : SourceModelData)
    (hβc : 0 < M.betaCrit) (hsub : M.SubcriticalFiniteMean)
    {β : ℝ≥0} (hβ : β ≤ M.betaCrit) {r : ℝ} (hr : 0 < r) :
    0 ≤ PivotFlux.cutE1At M β r ∧
      PivotFlux.cutE1At M β r ≤ (E1Sign.connMassAt M β r).toReal /
        (((M.ball r).ncard : ℝ) * (M.cutMassAtBeta β r 0).toReal ^ 2) := by
  classical
  let π := bernoulliEdgeProb (M.cutKernel r) (M.cutKernel_nonneg r) β
  let A := M.cutMassAtBeta β r 0
  let := Encodable.ofCountable (Sym2 M.V)
  have hAfin : A ≠ ⊤ := cutMassAtBeta_ne_top_of_le_critical M hβc hsub hβ hr
  have hshift : ∀ (a : M.V) (e : Sym2 M.V), π (Sym2.map (fun x => x + a) e) = π e :=
    bernoulliEdgeProb_shift (KernelPower.cutKernel_shift M r) (M.cutKernel_nonneg r) β
  have hA : (∫⁻ ω, Percolation.cardFun (cluster ω (0 : M.V)) ∂(edgeMeasure π)) = A := by
    simp only [π, A, SourceModelData.cutMassAtBeta, longRangeMeasure,
      edgeMeasure_eq_law, clusterVol, Percolation.cardFun_eq_encard]
  have hvol : ∀ y ∈ E1Sign.ballF M r,
      (∫⁻ ω, Percolation.cardFun (cluster ω y) ∂(edgeMeasure π)) = A := by
    intro y _hy
    calc
      (∫⁻ ω, Percolation.cardFun (cluster ω y) ∂(edgeMeasure π)) =
          ∫⁻ ω, Percolation.cardFun (cluster ω (0 : M.V)) ∂(edgeMeasure π) :=
        Hvol.hvol_cardFun hshift 0 y
      _ = A := hA
  have hTfin : (∫⁻ ω, (((E1Sign.ballF M r).filter fun y => y ∈ cluster ω (0 : M.V)).card :
        ℝ≥0∞) * (Percolation.cardFun (cluster ω (0 : M.V)) *
          Percolation.cardFun (cluster ω (0 : M.V))) ∂(edgeMeasure π)) ≠ ⊤ := by
    rw [← E1Sign.connMassAt_eq_cardFun]
    exact connMassAt_ne_top M hβc hsub hβ hr
  have h := Hrest.lemma_I_4_7_of_finite
    (π := π) (bernoulliEdgeProb_lt_one (M.cutKernel_nonneg r) β)
    (0 : M.V) (E1Sign.ballF M r)
    (by
      rw [← Finset.card_pos, E1Sign.card_ballF]
      exact M.ball_ncard_pos r hr.le)
    (Percolation.edgeExhaustion (E := Sym2 M.V))
    Percolation.edgeExhaustion_mono Percolation.edgeExhaustion_cover
    A hA hvol hAfin hTfin
  dsimp only at h
  simpa only [PivotFlux.cutE1At, E1Sign.pairMassAt_eq_cardFun,
    E1Sign.connMassAt_eq_cardFun, E1Sign.card_ballF, π, A] using h

end PercLib.CriticalLRP.LemmaI410Model


namespace PercLib.CriticalLRP.LemmaI410Model

open Orchestration

/-- The normalized marginal coefficient vanishes under the printed hypotheses. -/
theorem tendsto_normalizedMarginalCoeff (M : SourceModelData)
    (hd : (M.d : ℝ) = 3 * M.α) (hH : Hydro M) :
    Tendsto (normalizedMarginalCoeff M) atTop (𝓝 0) := by
  have hE0 : Tendsto (fun r => 1 - PivotFlux.cutE0 M r) atTop (𝓝 (1 - 0)) := by
    exact Tendsto.const_sub 1 (PivotFlux.tendsto_cutE0 M)
  have habs : Tendsto (fun r => |1 - PivotFlux.cutE0 M r|) atTop (𝓝 1) := by
    simpa using hE0.abs
  have hD : Tendsto (marginalDriver M) atTop (𝓝 0) := by
    change Tendsto (fun r : ℝ => Real.sqrt (M.Mr r : ℝ) / r ^ M.α *
      (r ^ (M.d : ℝ) / ((M.ball r).ncard : ℝ))) atTop (𝓝 0)
    exact tendsto_marginal_driver M hd hH
  have hprod := habs.mul hD
  unfold normalizedMarginalCoeff
  simpa only [mul_comm, mul_left_comm, mul_assoc, one_mul, mul_zero, zero_mul] using
    hprod.const_mul (Real.sqrt (15 * Tightness.momentConst 1 1) *
      (2 * M.α / (M.betaCrit : ℝ)) ^ 2)

/-- The arbitrary-intensity `E₁` bound in normalized form. -/
theorem cutE1At_le_normalized_marginal (M : SourceModelData)
    (hβc : 0 < (M.betaCrit : ℝ)) (hsub : M.SubcriticalFiniteMean)
    (hd : (M.d : ℝ) = 3 * M.α)
    {β : ℝ} (hβlo : (M.betaCrit : ℝ) / 2 ≤ β) (hβhi : β ≤ (M.betaCrit : ℝ))
    {r : ℝ} (hr : 1 ≤ r) :
    PivotFlux.cutE1At M β.toNNReal r ≤
      Real.sqrt (15 * Tightness.momentConst 1 1) *
        (2 * M.α / (M.betaCrit : ℝ)) ^ 2 * marginalDriver M r *
          ((M.cutMassAtBeta β.toNNReal r 0).toReal /
            (M.α / β * r ^ M.α)) ^ (2 : ℝ) := by
  have hrpos : 0 < r := zero_lt_one.trans_le hr
  have hβpos : 0 < β := by linarith
  have hβc : 0 < M.betaCrit := by exact_mod_cast hβc
  have hβ : β.toNNReal ≤ M.betaCrit := Real.toNNReal_le_iff_le_coe.2 hβhi
  let K : ℝ := Real.sqrt (15 * Tightness.momentConst 1 1)
  let A : ℝ := (M.cutMassAtBeta β.toNNReal r 0).toReal
  let b : ℝ := ((M.ball r).ncard : ℝ)
  let c : ℝ := M.α / β * r ^ M.α
  let Q : ℝ := A / c
  have hAfin : M.cutMassAtBeta β.toNNReal r 0 ≠ ⊤ :=
    cutMassAtBeta_ne_top_of_le_critical M hβc hsub hβ hrpos
  have hApos : 0 < A := by
    have hone : (1 : ℝ≥0∞) ≤ M.cutMassAtBeta β.toNNReal r 0 :=
      M.one_le_cutMassAtBeta β.toNNReal r 0
    have h := ENNReal.toReal_mono hAfin hone
    rw [ENNReal.toReal_one] at h
    dsimp [A]
    linarith
  have hb : 0 < b := by
    dsimp [b]
    exact_mod_cast M.ball_ncard_pos r hrpos.le
  have hc : 0 < c := by
    dsimp [c]
    exact mul_pos (div_pos M.hα hβpos) (Real.rpow_pos_of_pos hrpos M.α)
  have hQ : 0 < Q := div_pos hApos hc
  have hden : 0 < b * A ^ 2 := by positivity
  have hE1 := cutE1At_nonneg_and_le_conn M hβc hsub hβ hrpos
  have hconn := connMassAt_toReal_le M hβc hsub hβ hrpos
  have hE1upper := hE1.2
  change (E1Sign.connMassAt M β.toNNReal r).toReal ≤ K * A ^ 4 *
    Real.sqrt (M.Mr r : ℝ) at hconn
  change PivotFlux.cutE1At M β.toNNReal r ≤
    (E1Sign.connMassAt M β.toNNReal r).toReal / (b * A ^ 2) at hE1upper
  have hraw : PivotFlux.cutE1At M β.toNNReal r ≤
      K * A ^ 2 * Real.sqrt (M.Mr r : ℝ) / b := by
    calc
      PivotFlux.cutE1At M β.toNNReal r ≤
          (E1Sign.connMassAt M β.toNNReal r).toReal / (b * A ^ 2) := hE1upper
      _ ≤ (K * A ^ 4 * Real.sqrt (M.Mr r : ℝ)) / (b * A ^ 2) :=
        div_le_div_of_nonneg_right hconn hden.le
      _ = K * A ^ 2 * Real.sqrt (M.Mr r : ℝ) / b := by field_simp
  have hA : A = c * Q := by
    dsimp [Q]
    field_simp
  have hexp : r ^ (M.d : ℝ) = r ^ (2 * M.α) * r ^ M.α := by
    rw [hd, ← Real.rpow_add hrpos]
    congr 1
    ring
  have hrsq : (r ^ M.α) ^ 2 = r ^ (2 * M.α) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hrpos.le]
    congr 1
    ring
  have hrewrite : K * A ^ 2 * Real.sqrt (M.Mr r : ℝ) / b =
      K * (M.α / β) ^ 2 * marginalDriver M r * Q ^ 2 := by
    rw [hA]
    dsimp [c, marginalDriver, b]
    rw [hexp, ← hrsq]
    field_simp
  have hcoefdiv : M.α / β ≤ M.α / ((M.betaCrit : ℝ) / 2) :=
    div_le_div_of_nonneg_left M.hα.le (by positivity) hβlo
  have hcoef : (M.α / β) ^ 2 ≤ (2 * M.α / (M.betaCrit : ℝ)) ^ 2 := by
    calc
      (M.α / β) ^ 2 ≤ (M.α / ((M.betaCrit : ℝ) / 2)) ^ 2 :=
        pow_le_pow_left₀ (div_pos M.hα hβpos).le hcoefdiv 2
      _ = (2 * M.α / (M.betaCrit : ℝ)) ^ 2 := by
        congr 1
        field_simp
  have hK : 0 ≤ K := Real.sqrt_nonneg _
  have hdrive : 0 ≤ marginalDriver M r := by
    dsimp [marginalDriver, b]
    positivity
  have hQ2 : 0 ≤ Q ^ 2 := sq_nonneg Q
  calc
    PivotFlux.cutE1At M β.toNNReal r ≤ K * A ^ 2 * Real.sqrt (M.Mr r : ℝ) / b := hraw
    _ = K * (M.α / β) ^ 2 * marginalDriver M r * Q ^ 2 := hrewrite
    _ ≤ K * (2 * M.α / (M.betaCrit : ℝ)) ^ 2 * marginalDriver M r * Q ^ 2 := by
      have hKcoef := mul_le_mul_of_nonneg_left hcoef hK
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hKcoef hdrive) hQ2
    _ = Real.sqrt (15 * Tightness.momentConst 1 1) *
        (2 * M.α / (M.betaCrit : ℝ)) ^ 2 * marginalDriver M r *
          ((M.cutMassAtBeta β.toNNReal r 0).toReal /
            (M.α / β * r ^ M.α)) ^ (2 : ℝ) := by
      simp only [K, Q, A, c, Real.rpow_two]

end PercLib.CriticalLRP.LemmaI410Model


namespace PercLib.CriticalLRP.LemmaI410Model

open Orchestration

/-- Absolute composite error bound with an additive `E₀` term and a normalized
quadratic marginal term. -/
theorem abs_cutErrorAt_le_add_marginal (M : SourceModelData)
    (hβc : 0 < (M.betaCrit : ℝ)) (hsub : M.SubcriticalFiniteMean)
    (hd : (M.d : ℝ) = 3 * M.α)
    {β : ℝ} (hβlo : (M.betaCrit : ℝ) / 2 ≤ β) (hβhi : β ≤ (M.betaCrit : ℝ))
    {r : ℝ} (hr : 1 ≤ r) :
    |PivotFlux.cutErrorAt M β.toNNReal r| ≤ |PivotFlux.cutE0 M r| +
      normalizedMarginalCoeff M r *
        ((M.cutMassAtBeta β.toNNReal r 0).toReal /
          (M.α / β * r ^ M.α)) ^ (2 : ℝ) := by
  have hrpos : 0 < r := zero_lt_one.trans_le hr
  have hβc' : 0 < M.betaCrit := by exact_mod_cast hβc
  have hβ : β.toNNReal ≤ M.betaCrit := Real.toNNReal_le_iff_le_coe.2 hβhi
  have hsign := cutE1At_nonneg_and_le_conn M hβc' hsub hβ hrpos
  have hnorm := cutE1At_le_normalized_marginal M hβc hsub hd hβlo hβhi hr
  let K : ℝ := Real.sqrt (15 * Tightness.momentConst 1 1) *
    (2 * M.α / (M.betaCrit : ℝ)) ^ 2
  let D : ℝ := marginalDriver M r
  let Q : ℝ := (M.cutMassAtBeta β.toNNReal r 0).toReal /
    (M.α / β * r ^ M.α)
  have habs : 0 ≤ |1 - PivotFlux.cutE0 M r| := abs_nonneg _
  have hE1 : 0 ≤ PivotFlux.cutE1At M β.toNNReal r := hsign.1
  calc
    |PivotFlux.cutErrorAt M β.toNNReal r| =
        |PivotFlux.cutE0 M r + (1 - PivotFlux.cutE0 M r) *
          PivotFlux.cutE1At M β.toNNReal r| := by
      congr 1
      unfold PivotFlux.cutErrorAt
      ring
    _ ≤ |PivotFlux.cutE0 M r| + |(1 - PivotFlux.cutE0 M r) *
          PivotFlux.cutE1At M β.toNNReal r| := abs_add_le _ _
    _ = |PivotFlux.cutE0 M r| + |1 - PivotFlux.cutE0 M r| *
          PivotFlux.cutE1At M β.toNNReal r := by rw [abs_mul, abs_of_nonneg hE1]
    _ ≤ |PivotFlux.cutE0 M r| + |1 - PivotFlux.cutE0 M r| * (K * D * Q ^ (2 : ℝ)) := by
      apply add_le_add (le_refl _)
      exact mul_le_mul_of_nonneg_left hnorm habs
    _ = |PivotFlux.cutE0 M r| + normalizedMarginalCoeff M r * Q ^ (2 : ℝ) := by
      dsimp [K, D, normalizedMarginalCoeff]
      ring
    _ = |PivotFlux.cutE0 M r| + normalizedMarginalCoeff M r *
        ((M.cutMassAtBeta β.toNNReal r 0).toReal /
          (M.α / β * r ^ M.α)) ^ (2 : ℝ) := rfl

/-- The complete uniform error input for the marginal bootstrap. -/
theorem exists_uniform_cutErrorAt_add_delta (M : SourceModelData)
    (hβc : 0 < (M.betaCrit : ℝ)) (hsub : M.SubcriticalFiniteMean)
    (hd : (M.d : ℝ) = 3 * M.α) (hH : Hydro M) :
    ∃ δ₀ δ₁ : ℝ → ℝ, Tendsto δ₀ atTop (𝓝 0) ∧ Tendsto δ₁ atTop (𝓝 0) ∧
      ∀ β r, (M.betaCrit : ℝ) / 2 ≤ β → β ≤ (M.betaCrit : ℝ) → 1 ≤ r →
        |PivotFlux.cutErrorAt M β.toNNReal r| ≤ δ₀ r + δ₁ r *
          ((M.cutMassAtBeta β.toNNReal r 0).toReal /
            (M.α / β * r ^ M.α)) ^ (2 : ℝ) := by
  refine ⟨fun r => |PivotFlux.cutE0 M r|, normalizedMarginalCoeff M, ?_,
    tendsto_normalizedMarginalCoeff M hd hH, ?_⟩
  · exact (tendsto_zero_iff_abs_tendsto_zero (PivotFlux.cutE0 M)).1
      (PivotFlux.tendsto_cutE0 M)
  · intro β r hβlo hβhi hr
    exact abs_cutErrorAt_le_add_marginal M hβc hsub hd hβlo hβhi hr

end PercLib.CriticalLRP.LemmaI410Model
