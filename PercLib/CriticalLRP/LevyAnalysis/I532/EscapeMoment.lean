/-
Integrated from member packet `smx9gn1vj/m8` after coordinator source review
and independent strict compilation. The full member-relative source mapping is
retained in this batch's integration documentation. This is PARTIAL support,
not a FULL numbered-row promotion.
-/
/-
Source: T. Hutchcroft, *Critical long-range percolation I*, arXiv:2508.18807v1,
Lemma I.5.32, especially the stochastic-domination step and display (I.5.52).
-/
module

public import PercLib.CriticalLRP.Analysis.Route3.Percolation
public import PercLib.CriticalLRP.Analysis.LatticeConvolution.NormShell
public import PercLib.CriticalLRP.Analysis.GyrationMoments.I58Untruncated.Basic

/-!
# Source-model spatial escape bounds for Lemma I.5.32

This file proves two clauses of the proof of Lemma I.5.32 on the actual
`SourceModelData` laws. First, the joint outside-mass/total-mass event is
increasing, so its cutoff probability is bounded by its critical uncut
probability. Second, outside mass at source-radius `L` is controlled by the
full radial gyration moment through the explicit comparison of the source norm
with the Euclidean quadratic form. Markov's inequality then gives the exact
cutoff escape bound underlying (I.5.52).

No added-mass comparison, volume-tail estimate, asymptotic, or full tightness
statement is asserted here. In particular, this is a source-faithful component
of I.5.32, not a proof of the whole lemma.
-/

set_option autoImplicit false
set_option linter.hashCommand false

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace PercLib.CriticalLRP.Orchestration.I532

open PercLib.CriticalLRP
open PercLib.CriticalLRP.Orchestration
open PercLib.CriticalLRP.Orchestration.M2
open CriticalLRPConv

/-- The squared supremum norm is bounded by the Euclidean quadratic form used in
`gyrationMoment`. -/
theorem supNorm_sq_le_dot_self {d : ℕ} (v : Fin d → ℝ) :
    ‖v‖ ^ 2 ≤ dot v v := by
  have hdot : 0 ≤ dot v v := dot_self_nonneg v
  have hnorm : ‖v‖ ≤ Real.sqrt (dot v v) := by
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro i
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    have hi : v i ^ 2 ≤ ∑ j, v j ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)
    simpa [dot, pow_two] using hi
  calc
    ‖v‖ ^ 2 ≤ (Real.sqrt (dot v v)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ = dot v v := Real.sq_sqrt hdot

/-- The source radius squared is bounded by an explicit constant times the
Euclidean quadratic form. -/
theorem sourceRadius_sq_le_upper_sq_mul_dot {d : ℕ} (S : SourceNormData d)
    (v : Fin d → ℝ) :
    S.ρ v ^ 2 ≤ (srcUpperConst S) ^ 2 * dot v v := by
  have hρ : 0 ≤ S.ρ v := src_nonneg S v
  have hu := srcNorm_le_upper S v
  calc
    S.ρ v ^ 2 ≤ (srcUpperConst S * ‖v‖) ^ 2 :=
      pow_le_pow_left₀ hρ hu 2
    _ = (srcUpperConst S) ^ 2 * ‖v‖ ^ 2 := by ring
    _ ≤ (srcUpperConst S) ^ 2 * dot v v :=
      mul_le_mul_of_nonneg_left (supNorm_sq_le_dot_self v) (sq_nonneg _)

/-- On the complement of the source-radius `L` ball, the rescaled Euclidean
quadratic form is at least `(L / srcUpperConst S)^2`. -/
theorem scaledRadius_sq_le_dot_of_sourceRadius_le {d : ℕ} (S : SourceNormData d)
    {L : ℝ} (hL : 0 < L) (v : Fin d → ℝ) (hv : L ≤ S.ρ v) :
    (L / srcUpperConst S) ^ 2 ≤ dot v v := by
  have hsq : L ^ 2 ≤ (srcUpperConst S) ^ 2 * dot v v :=
    (pow_le_pow_left₀ hL.le hv 2).trans (sourceRadius_sq_le_upper_sq_mul_dot S v)
  rw [div_pow]
  exact (div_le_iff₀ (sq_pos_of_pos (srcUpperConst_pos S))).2 (by simpa [mul_comm] using hsq)

/-- Windowed cluster cardinality is increasing in the bond configuration. -/
theorem clusterVolIn_mono_config {V : Type*} [Countable V]
    {ω η : Config V} (hωη : ω ⊆ η) (v : V) (W : Set V) :
    clusterVolIn ω v W ≤ clusterVolIn η v W := by
  unfold clusterVolIn
  exact_mod_cast Set.encard_le_encard
    (Set.inter_subset_inter_left W (cluster_mono hωη v))

/-- The joint source-radius escape and total-mass event is measurable and
increasing. The thresholds are already multiplied by the mass normalization;
thus this formulation does not divide by a possibly zero normalizer. -/
theorem measurableSet_isIncreasing_escape_or_mass {V : Type*} [Countable V]
    (o : V) (W : Set V) (z m : ℝ≥0∞) :
    MeasurableSet {ω : Config V |
      z ≤ clusterVolIn ω o W ∨ m ≤ clusterVol ω o} ∧
    IsIncreasing {ω : Config V |
      z ≤ clusterVolIn ω o W ∨ m ≤ clusterVol ω o} := by
  constructor
  · exact (measurableSet_le measurable_const (measurable_clusterVolIn o W)).union
      (measurableSet_le measurable_const (measurable_clusterVol o))
  · intro ω η hωη hω
    rcases hω with hω | hω
    · exact Or.inl (hω.trans (clusterVolIn_mono_config hωη o W))
    · exact Or.inr (hω.trans (clusterVol_mono hωη o))

/-- **The first inequality in Lemma I.5.32, at actual thresholds.** The cutoff
probability of the joint escape/total-mass event is dominated by the uncut
critical probability. -/
theorem cutLaw_escape_or_mass_le_criticalLaw (M : SourceModelData)
    {r L : ℝ} (hr : 0 < r) (z m : ℝ≥0∞) :
    M.cutLaw r {ω : Config M.V |
        z ≤ clusterVolIn ω (0 : M.V) {y | L ≤ M.S.ρ (toVec y)} ∨
        m ≤ clusterVol ω (0 : M.V)} ≤
      M.criticalLaw {ω : Config M.V |
        z ≤ clusterVolIn ω (0 : M.V) {y | L ≤ M.S.ρ (toVec y)} ∨
        m ≤ clusterVol ω (0 : M.V)} := by
  exact cutLaw_le_criticalLaw M hr
    (measurableSet_isIncreasing_escape_or_mass (0 : M.V)
      {y | L ≤ M.S.ρ (toVec y)} z m).1
    (measurableSet_isIncreasing_escape_or_mass (0 : M.V)
      {y | L ≤ M.S.ρ (toVec y)} z m).2

/-- The normalized form of the first inequality in I.5.32.  The same
nonnegative `η` normalizer occurs on both sides, and no positivity or finiteness
assumption on that normalizer is needed. -/
theorem cutLaw_escape_or_mass_div_le_criticalLaw_div (M : SourceModelData)
    {r L : ℝ} (hr : 0 < r) (z m η : ℝ≥0∞) :
    M.cutLaw r {ω : Config M.V |
        z ≤ clusterVolIn ω (0 : M.V) {y | L ≤ M.S.ρ (toVec y)} ∨
        m ≤ clusterVol ω (0 : M.V)} / η ≤
      M.criticalLaw {ω : Config M.V |
        z ≤ clusterVolIn ω (0 : M.V) {y | L ≤ M.S.ρ (toVec y)} ∨
        m ≤ clusterVol ω (0 : M.V)} / η := by
  exact ENNReal.div_le_div_right (cutLaw_escape_or_mass_le_criticalLaw M hr z m) η

/-- Pointwise domination of the outside cluster mass by the full radial spatial
moment. Only vertices outside the source-radius `L` ball contribute to the
left-hand side; the right-hand side is the full, untruncated cluster sum. -/
theorem ofReal_scaledRadius_mul_clusterVolIn_le_spatialMoment
    (M : SourceModelData) (L : ℝ) (hL : 0 < L) (ω : Config M.V) :
    ENNReal.ofReal ((L / srcUpperConst M.S) ^ 2) *
        clusterVolIn ω (0 : M.V) {y | L ≤ M.S.ρ (toVec y)} ≤
      spatialMomentENN (fun y : M.V => dot (toVec y) (toVec y)) (0 : M.V) ω := by
  rw [clusterVolIn_eq_tsum, spatialMomentENN, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun y => ?_
  by_cases hyc : y ∈ cluster ω (0 : M.V)
  · by_cases hyo : L ≤ M.S.ρ (toVec y)
    · have hmem : y ∈ cluster ω (0 : M.V) ∩ {y | L ≤ M.S.ρ (toVec y)} :=
        ⟨hyc, hyo⟩
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hyc]
      simpa using ENNReal.ofReal_le_ofReal
        (scaledRadius_sq_le_dot_of_sourceRadius_le M.S hL (toVec y) hyo)
    · have hn : y ∉ cluster ω (0 : M.V) ∩ {y | L ≤ M.S.ρ (toVec y)} :=
        fun h => hyo h.2
      simp [Set.indicator_of_mem hyc, Set.indicator_of_notMem hn]
  · have hn : y ∉ cluster ω (0 : M.V) ∩ {y | L ≤ M.S.ρ (toVec y)} :=
      fun h => hyc h.1
    simp [Set.indicator_of_notMem hyc, Set.indicator_of_notMem hn]

/-- **Exact cutoff escape Markov bound behind (I.5.52).** The normalization is
kept in nonnegative extended-real form, so the inequality is valid without any
finiteness or nonzero-moment assumption. -/
theorem mul_cutLaw_escape_le_gyrationMoment (M : SourceModelData)
    (r z L : ℝ) (hL : 0 < L) :
    (ENNReal.ofReal z * ENNReal.ofReal ((L / srcUpperConst M.S) ^ 2)) *
        M.cutLaw r {ω : Config M.V | ENNReal.ofReal z ≤
          clusterVolIn ω (0 : M.V) {y | L ≤ M.S.ρ (toVec y)}} ≤
      M2.gyrationMoment M r := by
  let q : M.V → ℝ := fun y => dot (toVec y) (toVec y)
  let W : Set M.V := {y | L ≤ M.S.ρ (toVec y)}
  let a : ℝ≥0∞ := ENNReal.ofReal z * ENNReal.ofReal ((L / srcUpperConst M.S) ^ 2)
  have hpoint (ω : Config M.V) (hω : ENNReal.ofReal z ≤ clusterVolIn ω (0 : M.V) W) :
      a ≤ spatialMomentENN q (0 : M.V) ω := by
    calc
      a = ENNReal.ofReal ((L / srcUpperConst M.S) ^ 2) * ENNReal.ofReal z := by
        simp only [a, mul_comm]
      _ ≤ ENNReal.ofReal ((L / srcUpperConst M.S) ^ 2) * clusterVolIn ω (0 : M.V) W :=
        mul_le_mul_of_nonneg_left hω zero_le
      _ ≤ spatialMomentENN q (0 : M.V) ω := by
        simpa only [q, W] using ofReal_scaledRadius_mul_clusterVolIn_le_spatialMoment M L hL ω
  have hmarkov := mul_meas_ge_le_lintegral (μ := M.cutLaw r)
    (measurable_spatialMomentENN q (0 : M.V)) a
  calc
    a * M.cutLaw r {ω : Config M.V | ENNReal.ofReal z ≤ clusterVolIn ω (0 : M.V) W}
        ≤ a * M.cutLaw r {ω : Config M.V | a ≤ spatialMomentENN q (0 : M.V) ω} := by
          exact mul_le_mul_of_nonneg_left
            (measure_mono fun ω hω => hpoint ω hω) zero_le
    _ ≤ ∫⁻ ω, spatialMomentENN q (0 : M.V) ω ∂(M.cutLaw r) := hmarkov
    _ = M2.gyrationMoment M r := by
      rfl

/-- Division form of the cutoff escape Markov bound, with the exact source-norm
comparison constant retained. -/
theorem cutLaw_escape_le_gyrationMoment_div (M : SourceModelData)
    (r z L : ℝ) (hz : 0 < z) (hL : 0 < L) :
    M.cutLaw r {ω : Config M.V | ENNReal.ofReal z ≤
        clusterVolIn ω (0 : M.V) {y | L ≤ M.S.ρ (toVec y)}} ≤
      M2.gyrationMoment M r /
        (ENNReal.ofReal z * ENNReal.ofReal ((L / srcUpperConst M.S) ^ 2)) := by
  have hw : 0 < (L / srcUpperConst M.S) ^ 2 :=
    sq_pos_of_pos (div_pos hL (srcUpperConst_pos M.S))
  have ha0 : ENNReal.ofReal z * ENNReal.ofReal ((L / srcUpperConst M.S) ^ 2) ≠ 0 :=
    (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hz).ne' (ENNReal.ofReal_pos.mpr hw).ne').ne'
  have haTop : ENNReal.ofReal z * ENNReal.ofReal ((L / srcUpperConst M.S) ^ 2) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  apply (ENNReal.le_div_iff_mul_le (Or.inl ha0) (Or.inl haTop)).2
  rw [mul_comm]
  exact mul_cutLaw_escape_le_gyrationMoment M r z L hL

/-- The same escape bound after division by an arbitrary nonnegative
normalization, as in the `η(R)⁻¹`-normalized statement of I.5.32. -/
theorem cutLaw_escape_div_le_gyrationMoment_div (M : SourceModelData)
    (r z L : ℝ) (η : ℝ≥0∞) (hz : 0 < z) (hL : 0 < L) :
    M.cutLaw r {ω : Config M.V | ENNReal.ofReal z ≤
        clusterVolIn ω (0 : M.V) {y | L ≤ M.S.ρ (toVec y)}} / η ≤
      (M2.gyrationMoment M r /
        (ENNReal.ofReal z * ENNReal.ofReal ((L / srcUpperConst M.S) ^ 2))) / η := by
  exact ENNReal.div_le_div_right (cutLaw_escape_le_gyrationMoment_div M r z L hz hL) η

#print axioms PercLib.CriticalLRP.Orchestration.I532.supNorm_sq_le_dot_self
#print axioms PercLib.CriticalLRP.Orchestration.I532.sourceRadius_sq_le_upper_sq_mul_dot
#print axioms PercLib.CriticalLRP.Orchestration.I532.scaledRadius_sq_le_dot_of_sourceRadius_le
#print axioms PercLib.CriticalLRP.Orchestration.I532.clusterVolIn_mono_config
#print axioms PercLib.CriticalLRP.Orchestration.I532.measurableSet_isIncreasing_escape_or_mass
#print axioms PercLib.CriticalLRP.Orchestration.I532.cutLaw_escape_or_mass_le_criticalLaw
#print axioms PercLib.CriticalLRP.Orchestration.I532.cutLaw_escape_or_mass_div_le_criticalLaw_div
#print axioms
  PercLib.CriticalLRP.Orchestration.I532.ofReal_scaledRadius_mul_clusterVolIn_le_spatialMoment
#print axioms PercLib.CriticalLRP.Orchestration.I532.mul_cutLaw_escape_le_gyrationMoment
#print axioms PercLib.CriticalLRP.Orchestration.I532.cutLaw_escape_le_gyrationMoment_div
#print axioms PercLib.CriticalLRP.Orchestration.I532.cutLaw_escape_div_le_gyrationMoment_div

end I532
end Orchestration
end CriticalLRP
end PercLib

end
