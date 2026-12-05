/-
Integrated from member packet `smx9k2mqq/m14` after coordinator source review
and independent strict compilation. This is PARTIAL support, not a FULL
numbered-row promotion.
-/
/-
Source: T. Hutchcroft, *Critical long-range percolation I*, arXiv:2508.18807v1,
Lemma I.5.32, the union-bound step following (I.5.51).
-/
module

public import PercLib.CriticalLRP.LevyAnalysis.I532.AddedMass.Basic
public import PercLib.CriticalLRP.LevyAnalysis.I532.EscapeMoment
public import PercLib.CriticalLRP.Analysis.Route3.Main

/-!
# Uncut union assembly for Lemma I.5.32

The two clusters in the independent shift coupling give an exact disjoint
partition of the uncut cluster into the cutoff cluster and the added vertices.
This file proves the resulting volume identities and the set inclusion behind
the final union bound. It also transfers that inclusion to the actual source
laws. The capped-mass, gyration, regular-variation and tail estimates needed
to make the resulting probabilities small are deliberately not assumed here.
-/

set_option autoImplicit false
set_option linter.hashCommand false

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace PercLib.CriticalLRP.Orchestration.I532.Assembly

open PercLib.CriticalLRP
open PercLib.CriticalLRP.Orchestration
open PercLib.CriticalLRP.Orchestration.I532.AddedMass
open CriticalLRPConv

/-- The uncut cluster volume is exactly the cutoff volume plus the volume of
all added vertices. Finiteness is not needed: this is an identity of extended
cardinals, valid also when either cluster is infinite. -/
theorem clusterVol_unionConf_eq {V : Type*} [Countable V]
    (p : Config V × Config V) (o : V) :
    clusterVol (unionConf p) o = clusterVol p.1 o + addedClusterVol p o := by
  have hsub : cluster p.1 o ⊆ cluster (unionConf p) o :=
    cluster_mono (fun _ he => Set.mem_union_left _ he) o
  rw [clusterVol_eq_encard, clusterVol_eq_encard, addedClusterVol, addedVertices]
  norm_cast
  simpa only [add_comm] using (Set.encard_sdiff_add_encard_of_subset hsub).symm

/-- Windowed uncut volume is at most the cutoff windowed volume plus the total
added volume. The coarser added-volume term is what (I.5.51) controls. -/
theorem clusterVolIn_unionConf_le {V : Type*} [Countable V]
    (p : Config V × Config V) (o : V) (W : Set V) :
    clusterVolIn (unionConf p) o W ≤
      clusterVolIn p.1 o W + addedClusterVol p o := by
  have hset : cluster (unionConf p) o ∩ W ⊆
      (cluster p.1 o ∩ W) ∪ (cluster (unionConf p) o \ cluster p.1 o) := by
    intro x hx
    by_cases hxcut : x ∈ cluster p.1 o
    · exact Or.inl ⟨hxcut, hx.2⟩
    · exact Or.inr ⟨hx.1, hxcut⟩
  change (((cluster (unionConf p) o ∩ W).encard : ℕ∞) : ℝ≥0∞) ≤
    (((cluster p.1 o ∩ W).encard : ℕ∞) : ℝ≥0∞) +
      (((cluster (unionConf p) o \ cluster p.1 o).encard : ℕ∞) : ℝ≥0∞)
  rw [← ENat.toENNReal_add]
  exact ENat.toENNReal_le.mpr <|
    (Set.encard_mono hset).trans (Set.encard_union_le _ _)

/-- The pointwise escape/total-mass union inclusion. The two thresholds for
uncut mass are split between the cutoff cluster and the added vertices. -/
theorem uncut_bad_subset {V : Type*} [Countable V] (o : V) (W : Set V)
    {z zc za m mc ma : ℝ≥0∞} (hz : zc + za ≤ z) (hm : mc + ma ≤ m) :
    {p : Config V × Config V |
      z ≤ clusterVolIn (unionConf p) o W ∨ m ≤ clusterVol (unionConf p) o} ⊆
    {p : Config V × Config V | zc ≤ clusterVolIn p.1 o W} ∪
    {p : Config V × Config V | mc ≤ clusterVol p.1 o} ∪
    {p : Config V × Config V | za ≤ addedClusterVol p o} ∪
    {p : Config V × Config V | ma ≤ addedClusterVol p o} := by
  intro p hp
  have hescape : z ≤ clusterVolIn (unionConf p) o W →
      zc ≤ clusterVolIn p.1 o W ∨ za ≤ addedClusterVol p o := by
    intro hze
    by_cases hcut : zc ≤ clusterVolIn p.1 o W
    · exact Or.inl hcut
    · refine Or.inr ?_
      by_contra hadd
      have hlt : clusterVolIn p.1 o W + addedClusterVol p o < zc + za :=
        ENNReal.add_lt_add (lt_of_not_ge hcut) (lt_of_not_ge hadd)
      have hzz : z < z := (hze.trans (clusterVolIn_unionConf_le p o W)).trans_lt
        (hlt.trans_le hz)
      exact hzz.false
  have hmass : m ≤ clusterVol (unionConf p) o →
      mc ≤ clusterVol p.1 o ∨ ma ≤ addedClusterVol p o := by
    intro hzm
    by_cases hcut : mc ≤ clusterVol p.1 o
    · exact Or.inl hcut
    · refine Or.inr ?_
      by_contra hadd
      have hlt : clusterVol p.1 o + addedClusterVol p o < mc + ma :=
        ENNReal.add_lt_add (lt_of_not_ge hcut) (lt_of_not_ge hadd)
      have hzz : m < m := (hzm.trans_eq (clusterVol_unionConf_eq p o)).trans_lt
        (hlt.trans_le hm)
      exact hzz.false
  rcases hp with hp | hp
  · rcases hescape hp with hcut | hadd
    · exact Or.inl (Or.inl (Or.inl hcut))
    · exact Or.inl (Or.inr hadd)
  · rcases hmass hp with hcut | hadd
    · exact Or.inl (Or.inl (Or.inr hcut))
    · exact Or.inr hadd

/-- Union-bound form of `uncut_bad_subset`, on an arbitrary pair measure. -/
theorem pairMeasure_uncut_bad_le {V : Type*} [Countable V]
    (μ : Measure (Config V × Config V)) (o : V) (W : Set V)
    {z zc za m mc ma : ℝ≥0∞} (hz : zc + za ≤ z) (hm : mc + ma ≤ m) :
    μ {p : Config V × Config V |
      z ≤ clusterVolIn (unionConf p) o W ∨ m ≤ clusterVol (unionConf p) o} ≤
    μ {p : Config V × Config V | zc ≤ clusterVolIn p.1 o W} +
    μ {p : Config V × Config V | mc ≤ clusterVol p.1 o} +
    μ {p : Config V × Config V | za ≤ addedClusterVol p o} +
    μ {p : Config V × Config V | ma ≤ addedClusterVol p o} := by
  calc
    μ {p : Config V × Config V |
      z ≤ clusterVolIn (unionConf p) o W ∨ m ≤ clusterVol (unionConf p) o} ≤
      μ ({p : Config V × Config V | zc ≤ clusterVolIn p.1 o W} ∪
        {p : Config V × Config V | mc ≤ clusterVol p.1 o} ∪
        {p : Config V × Config V | za ≤ addedClusterVol p o} ∪
        {p : Config V × Config V | ma ≤ addedClusterVol p o}) :=
      measure_mono (uncut_bad_subset o W hz hm)
    _ ≤ μ ({p : Config V × Config V | zc ≤ clusterVolIn p.1 o W} ∪
          {p : Config V × Config V | mc ≤ clusterVol p.1 o} ∪
          {p : Config V × Config V | za ≤ addedClusterVol p o}) +
        μ {p : Config V × Config V | ma ≤ addedClusterVol p o} :=
      measure_union_le _ _
    _ ≤ (μ ({p : Config V × Config V | zc ≤ clusterVolIn p.1 o W} ∪
          {p : Config V × Config V | mc ≤ clusterVol p.1 o}) +
          μ {p : Config V × Config V | za ≤ addedClusterVol p o}) +
        μ {p : Config V × Config V | ma ≤ addedClusterVol p o} :=
      add_le_add (measure_union_le _ _) le_rfl
    _ ≤ μ {p : Config V × Config V | zc ≤ clusterVolIn p.1 o W} +
        μ {p : Config V × Config V | mc ≤ clusterVol p.1 o} +
        μ {p : Config V × Config V | za ≤ addedClusterVol p o} +
        μ {p : Config V × Config V | ma ≤ addedClusterVol p o} :=
      add_le_add (add_le_add (measure_union_le _ _) le_rfl) le_rfl

/-- The exact finite layer-cake sum for a naturally capped integer-valued
random variable is bounded directly by the source's `n^{-1/2}` tail envelope.
No second moment is used beyond the cutoff: the sum has only `N` terms. -/
theorem lintegral_min_natCast_le_of_tail
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ≥0∞}
    (hX : Measurable X) (hint : ∀ ω, X ω = ⊤ ∨ ∃ m : ℕ, X ω = (m : ℝ≥0∞))
    {C : ℝ} (hC : 0 ≤ C)
    (hTail : ∀ n : ℕ, 1 ≤ n →
      μ {ω | (n : ℝ≥0∞) ≤ X ω} ≤ Analysis.Route3.tailEnvelope C n)
    {N : ℕ} :
    (∫⁻ ω, min (X ω) (N : ℝ≥0∞) ∂μ) ≤
      ENNReal.ofReal (2 * C * Real.sqrt N) := by
  have hmeas (j : ℕ) : MeasurableSet {ω | ((j : ℝ≥0∞) + 1) ≤ X ω} :=
    hX measurableSet_Ici
  have hpt (ω : Ω) : min (X ω) (N : ℝ≥0∞) =
      ∑ j ∈ Finset.range N, Tightness.ind {ω | ((j : ℝ≥0∞) + 1) ≤ X ω} ω := by
    rw [Tightness.min_eq_sum_ite (hint ω) N]
    refine Finset.sum_congr rfl fun j _ => ?_
    classical
    simp only [Tightness.ind_apply, Set.indicator_apply]
    by_cases hj : ((j : ℝ≥0∞) + 1) ≤ X ω <;> simp [hj]
  calc
    (∫⁻ ω, min (X ω) (N : ℝ≥0∞) ∂μ) =
        ∫⁻ ω, ∑ j ∈ Finset.range N,
          Tightness.ind {ω | ((j : ℝ≥0∞) + 1) ≤ X ω} ω ∂μ :=
      lintegral_congr hpt
    _ = ∑ j ∈ Finset.range N,
        ∫⁻ ω, Tightness.ind {ω | ((j : ℝ≥0∞) + 1) ≤ X ω} ω ∂μ := by
      rw [lintegral_finsetSum]
      exact fun j _ => Tightness.measurable_ind (hmeas j)
    _ = ∑ j ∈ Finset.range N, μ {ω | ((j : ℝ≥0∞) + 1) ≤ X ω} :=
      Finset.sum_congr rfl fun j _ => Tightness.lintegral_ind (hmeas j)
    _ ≤ ENNReal.ofReal (2 * C * Real.sqrt N) := by
      have hhead := Analysis.Route3.sum_filter_head_le (μ := μ) (X := X) (N := N) hC hTail N
      rw [Tightness.filter_range_succ_le, min_self] at hhead
      exact hhead

/-- Natural-scale capped first moment under an actual `n^{-1/2}` tail law.
This is the capped expectation estimate behind (I.5.50), with the integer
normalization kept exact rather than replacing the infinite law by a finite
window. -/
theorem lintegral_min_one_inv_natCast_mul_le_of_tail
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ≥0∞}
    (hX : Measurable X) (hint : ∀ ω, X ω = ⊤ ∨ ∃ m : ℕ, X ω = (m : ℝ≥0∞))
    {C : ℝ} (hC : 0 ≤ C)
    (hTail : ∀ n : ℕ, 1 ≤ n →
      μ {ω | (n : ℝ≥0∞) ≤ X ω} ≤ Analysis.Route3.tailEnvelope C n)
    {N : ℕ} (hN : 1 ≤ N) :
    (∫⁻ ω, min 1 ((N : ℝ≥0∞)⁻¹ * X ω) ∂μ) ≤
      (N : ℝ≥0∞)⁻¹ * ENNReal.ofReal (2 * C * Real.sqrt N) := by
  have hN0 : (N : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt hN))
  have hNt : (N : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top N
  have hpoint (ω : Ω) : min 1 ((N : ℝ≥0∞)⁻¹ * X ω) =
      (N : ℝ≥0∞)⁻¹ * min (X ω) (N : ℝ≥0∞) := by
    rw [← min_mul_mul_left, ENNReal.inv_mul_cancel hN0 hNt, min_comm]
  rw [lintegral_congr hpoint, lintegral_const_mul _ (hX.min measurable_const)]
  exact mul_le_mul' le_rfl
    (lintegral_min_natCast_le_of_tail hX hint hC hTail)

/-- The preceding capped-moment estimate specialized to the genuine cutoff
cluster and to `cappedClusterMass`. The cutoff tail is bounded by the actual
uncut critical tail through the existing increasing-event comparison. -/
theorem cutLaw_cappedClusterMass_inv_nat_le
    (M : SourceModelData) {r : ℝ} (hr : 0 < r) {C : ℝ} (hC : 0 ≤ C)
    (hTail : ∀ n : ℕ, 1 ≤ n → M.criticalLaw {ω : Config M.V |
      (n : ℝ≥0∞) ≤ clusterVol ω (0 : M.V)} ≤ Analysis.Route3.tailEnvelope C n)
    {N : ℕ} (hN : 1 ≤ N) (D G : ℝ≥0∞) (hDG : D * G = (N : ℝ≥0∞)⁻¹) :
    (∫⁻ ω, cappedClusterMass D G ω (0 : M.V) ∂(M.cutLaw r)) ≤
      (N : ℝ≥0∞)⁻¹ * ENNReal.ofReal (2 * C * Real.sqrt N) := by
  have hcutTail : ∀ n : ℕ, 1 ≤ n → M.cutLaw r {ω : Config M.V |
      (n : ℝ≥0∞) ≤ clusterVol ω (0 : M.V)} ≤ Analysis.Route3.tailEnvelope C n :=
    fun n hn => (cutLaw_tail_le_criticalLaw (M := M) hr n).trans (hTail n hn)
  have hfun : (fun ω => cappedClusterMass D G ω (0 : M.V)) =
      (fun ω => min 1 ((N : ℝ≥0∞)⁻¹ * clusterVol ω (0 : M.V))) := by
    funext ω
    simp only [cappedClusterMass]
    rw [show D * clusterVol ω (0 : M.V) * G = (D * G) * clusterVol ω (0 : M.V) by
      ac_rfl, hDG]
  rw [hfun]
  exact lintegral_min_one_inv_natCast_mul_le_of_tail
    (measurable_clusterVol (0 : M.V)) (fun ω => clusterVol_eq_top_or_nat ω _)
    hC hcutTail hN

/-- Algebraic normalization of the natural capped-moment bound. -/
theorem inv_natCast_mul_ofReal_sqrt {C : ℝ} {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ≥0∞)⁻¹ * ENNReal.ofReal (2 * C * Real.sqrt N) =
      ENNReal.ofReal (2 * C / Real.sqrt N) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_lt_of_lt hN)
  rw [← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_inv_of_pos hNr,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hNs : (0 : ℝ) < Real.sqrt N := Real.sqrt_pos.2 hNr
  have hsquare : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt hNr.le
  field_simp
  rw [hsquare]
  ring

/-- Direct `2C / √N` form of the actual cutoff capped-mass estimate. -/
theorem cutLaw_cappedClusterMass_inv_nat_div_sqrt_le
    (M : SourceModelData) {r : ℝ} (hr : 0 < r) {C : ℝ} (hC : 0 ≤ C)
    (hTail : ∀ n : ℕ, 1 ≤ n → M.criticalLaw {ω : Config M.V |
      (n : ℝ≥0∞) ≤ clusterVol ω (0 : M.V)} ≤ Analysis.Route3.tailEnvelope C n)
    {N : ℕ} (hN : 1 ≤ N) (D G : ℝ≥0∞) (hDG : D * G = (N : ℝ≥0∞)⁻¹) :
    (∫⁻ ω, cappedClusterMass D G ω (0 : M.V) ∂(M.cutLaw r)) ≤
      ENNReal.ofReal (2 * C / Real.sqrt N) :=
  (cutLaw_cappedClusterMass_inv_nat_le M hr hC hTail hN D G hDG).trans_eq
    (inv_natCast_mul_ofReal_sqrt hN)

/-- **Source-law uncut union assembly.** The left side is the literal uncut
critical probability of the joint escape/total-mass event. The two cutoff
terms have the literal cutoff law, while the last two terms are precisely the
added-mass tails controlled by the capped ghost estimate. -/
theorem source_critical_bad_le (M : SourceModelData) {r L : ℝ} (hr : 0 < r)
    {z zc za m mc ma : ℝ≥0∞} (hz : zc + za ≤ z) (hm : mc + ma ≤ m) :
    M.criticalLaw {ω : Config M.V |
        z ≤ clusterVolIn ω (0 : M.V) {y | L ≤ M.S.ρ (toVec y)} ∨
        m ≤ clusterVol ω (0 : M.V)} ≤
      M.cutLaw r {ω : Config M.V |
        zc ≤ clusterVolIn ω (0 : M.V) {y | L ≤ M.S.ρ (toVec y)}} +
      M.cutLaw r {ω : Config M.V | mc ≤ clusterVol ω (0 : M.V)} +
      ((M.cutLaw r).prod (edgeMeasure (shiftProb
        (bernoulliEdgeProb M.kernel M.kernel_nonneg M.betaCrit)
        (bernoulliEdgeProb (M.cutKernel r) (M.cutKernel_nonneg r) M.betaCrit))))
        {p : Config M.V × Config M.V | za ≤ addedClusterVol p (0 : M.V)} +
      ((M.cutLaw r).prod (edgeMeasure (shiftProb
        (bernoulliEdgeProb M.kernel M.kernel_nonneg M.betaCrit)
        (bernoulliEdgeProb (M.cutKernel r) (M.cutKernel_nonneg r) M.betaCrit))))
        {p : Config M.V × Config M.V | ma ≤ addedClusterVol p (0 : M.V)} := by
  let μ : Measure (Config M.V × Config M.V) :=
    (M.cutLaw r).prod (edgeMeasure (shiftProb
      (bernoulliEdgeProb M.kernel M.kernel_nonneg M.betaCrit)
      (bernoulliEdgeProb (M.cutKernel r) (M.cutKernel_nonneg r) M.betaCrit)))
  let W : Set M.V := {y | L ≤ M.S.ρ (toVec y)}
  have hA : MeasurableSet {ω : Config M.V |
      z ≤ clusterVolIn ω (0 : M.V) W ∨ m ≤ clusterVol ω (0 : M.V)} :=
    (measurableSet_le measurable_const (measurable_clusterVolIn _ _)).union
      (measurableSet_le measurable_const (measurable_clusterVol _))
  have hAc : MeasurableSet {ω : Config M.V |
      zc ≤ clusterVolIn ω (0 : M.V) W} :=
    measurableSet_le measurable_const (measurable_clusterVolIn _ _)
  have hAm : MeasurableSet {ω : Config M.V | mc ≤ clusterVol ω (0 : M.V)} :=
    measurableSet_le measurable_const (measurable_clusterVol _)
  calc
    M.criticalLaw {ω : Config M.V |
        z ≤ clusterVolIn ω (0 : M.V) {y | L ≤ M.S.ρ (toVec y)} ∨
        m ≤ clusterVol ω (0 : M.V)} =
        μ (unionConf ⁻¹' {ω : Config M.V |
          z ≤ clusterVolIn ω (0 : M.V) W ∨ m ≤ clusterVol ω (0 : M.V)}) := by
      rw [← source_union_law M hr, Measure.map_apply measurable_unionConf hA]
    _ = μ {p : Config M.V × Config M.V |
        z ≤ clusterVolIn (unionConf p) (0 : M.V) W ∨
        m ≤ clusterVol (unionConf p) (0 : M.V)} := rfl
    _ ≤ μ {p : Config M.V × Config M.V | zc ≤ clusterVolIn p.1 (0 : M.V) W} +
        μ {p : Config M.V × Config M.V | mc ≤ clusterVol p.1 (0 : M.V)} +
        μ {p : Config M.V × Config M.V | za ≤ addedClusterVol p (0 : M.V)} +
        μ {p : Config M.V × Config M.V | ma ≤ addedClusterVol p (0 : M.V)} :=
      pairMeasure_uncut_bad_le μ (0 : M.V) W hz hm
    _ = M.cutLaw r {ω : Config M.V |
          zc ≤ clusterVolIn ω (0 : M.V) {y | L ≤ M.S.ρ (toVec y)}} +
        M.cutLaw r {ω : Config M.V | mc ≤ clusterVol ω (0 : M.V)} +
        μ {p : Config M.V × Config M.V | za ≤ addedClusterVol p (0 : M.V)} +
        μ {p : Config M.V × Config M.V | ma ≤ addedClusterVol p (0 : M.V)} := by
      rw [show {p : Config M.V × Config M.V |
          zc ≤ clusterVolIn p.1 (0 : M.V) W} = Prod.fst ⁻¹'
          {ω : Config M.V | zc ≤ clusterVolIn ω (0 : M.V) W} from rfl,
        show {p : Config M.V × Config M.V | mc ≤ clusterVol p.1 (0 : M.V)} =
          Prod.fst ⁻¹' {ω : Config M.V | mc ≤ clusterVol ω (0 : M.V)} from rfl,
        ← Measure.map_apply measurable_fst hAc, ← Measure.map_apply measurable_fst hAm,
        source_fst_law]
    _ = _ := rfl

/-- **Capped-ghost control of the uncut bad event.** This theorem performs the
complete probabilistic assembly for I.5.32. No stochastic domination replaces
the coupling: the two cutoff terms come from its first marginal, the uncut term
from its union marginal, and the added terms use the genuine capped ghost
estimate. The common ghost factor is retained on the left so that no division
by a possibly zero restoration probability occurs. -/
theorem source_minGhostFactor_mul_critical_bad_le
    (M : SourceModelData) {r L : ℝ} (hr : 0 < r)
    (h : ℝ≥0) (zc za mc ma : ℝ) (hzc : 0 ≤ zc) (hza : 0 ≤ za)
    (hmc : 0 ≤ mc) (hma : 0 ≤ ma) (D G : ℝ≥0∞)
    (hD : ∀ x : M.V, (∑' y : M.V, ENNReal.ofReal ((shiftProb
      (bernoulliEdgeProb M.kernel M.kernel_nonneg M.betaCrit)
      (bernoulliEdgeProb (M.cutKernel r) (M.cutKernel_nonneg r) M.betaCrit)
      (s(x, y)) : unitInterval) : ℝ)) ≤ D)
    (hG : ∀ y : M.V, ghostHits
      (bernoulliEdgeProb M.kernel M.kernel_nonneg M.betaCrit) h y ≤ G)
    (hfin : ∀ᵐ ω ∂(M.cutLaw r), clusterVol ω (0 : M.V) ≠ ⊤) :
    min (1 - ghostW h ^ Nat.ceil za) (1 - ghostW h ^ Nat.ceil ma) *
        M.criticalLaw {ω : Config M.V |
          ENNReal.ofReal (zc + za) ≤
            clusterVolIn ω (0 : M.V) {y | L ≤ M.S.ρ (toVec y)} ∨
          ENNReal.ofReal (mc + ma) ≤ clusterVol ω (0 : M.V)} ≤
      min (1 - ghostW h ^ Nat.ceil za) (1 - ghostW h ^ Nat.ceil ma) *
        (M.cutLaw r {ω : Config M.V |
          ENNReal.ofReal zc ≤
            clusterVolIn ω (0 : M.V) {y | L ≤ M.S.ρ (toVec y)}} +
        M.cutLaw r {ω : Config M.V |
          ENNReal.ofReal mc ≤ clusterVol ω (0 : M.V)}) +
      (∫⁻ ω, cappedClusterMass D G ω (0 : M.V) ∂(M.cutLaw r)) +
      (∫⁻ ω, cappedClusterMass D G ω (0 : M.V) ∂(M.cutLaw r)) := by
  let μ : Measure (Config M.V × Config M.V) :=
    (M.cutLaw r).prod (edgeMeasure (shiftProb
      (bernoulliEdgeProb M.kernel M.kernel_nonneg M.betaCrit)
      (bernoulliEdgeProb (M.cutKernel r) (M.cutKernel_nonneg r) M.betaCrit)))
  let q : ℝ≥0∞ := min (1 - ghostW h ^ Nat.ceil za) (1 - ghostW h ^ Nat.ceil ma)
  let I : ℝ≥0∞ := ∫⁻ ω, cappedClusterMass D G ω (0 : M.V) ∂(M.cutLaw r)
  have hz : ENNReal.ofReal zc + ENNReal.ofReal za ≤ ENNReal.ofReal (zc + za) := by
    rw [ENNReal.ofReal_add hzc hza]
  have hm : ENNReal.ofReal mc + ENNReal.ofReal ma ≤ ENNReal.ofReal (mc + ma) := by
    rw [ENNReal.ofReal_add hmc hma]
  have hbase : M.criticalLaw {ω : Config M.V |
        ENNReal.ofReal (zc + za) ≤
          clusterVolIn ω (0 : M.V) {y | L ≤ M.S.ρ (toVec y)} ∨
        ENNReal.ofReal (mc + ma) ≤ clusterVol ω (0 : M.V)} ≤
      M.cutLaw r {ω : Config M.V |
        ENNReal.ofReal zc ≤
          clusterVolIn ω (0 : M.V) {y | L ≤ M.S.ρ (toVec y)}} +
      M.cutLaw r {ω : Config M.V |
        ENNReal.ofReal mc ≤ clusterVol ω (0 : M.V)} +
      μ {p : Config M.V × Config M.V |
        ENNReal.ofReal za ≤ addedClusterVol p (0 : M.V)} +
      μ {p : Config M.V × Config M.V |
        ENNReal.ofReal ma ≤ addedClusterVol p (0 : M.V)} := by
    exact source_critical_bad_le M hr hz hm
  have hzI : q * μ {p : Config M.V × Config M.V |
      ENNReal.ofReal za ≤ addedClusterVol p (0 : M.V)} ≤ I := by
    exact (mul_le_mul' (min_le_left _ _) le_rfl).trans
      (source_mul_addedClusterVol_realTail_le M hr h za D G hD hG hfin)
  have hmI : q * μ {p : Config M.V × Config M.V |
      ENNReal.ofReal ma ≤ addedClusterVol p (0 : M.V)} ≤ I := by
    exact (mul_le_mul' (min_le_right _ _) le_rfl).trans
      (source_mul_addedClusterVol_realTail_le M hr h ma D G hD hG hfin)
  calc
    q * M.criticalLaw {ω : Config M.V |
        ENNReal.ofReal (zc + za) ≤
          clusterVolIn ω (0 : M.V) {y | L ≤ M.S.ρ (toVec y)} ∨
        ENNReal.ofReal (mc + ma) ≤ clusterVol ω (0 : M.V)} ≤
      q * (M.cutLaw r {ω : Config M.V |
        ENNReal.ofReal zc ≤
          clusterVolIn ω (0 : M.V) {y | L ≤ M.S.ρ (toVec y)}} +
        M.cutLaw r {ω : Config M.V |
          ENNReal.ofReal mc ≤ clusterVol ω (0 : M.V)} +
        μ {p : Config M.V × Config M.V |
          ENNReal.ofReal za ≤ addedClusterVol p (0 : M.V)} +
        μ {p : Config M.V × Config M.V |
          ENNReal.ofReal ma ≤ addedClusterVol p (0 : M.V)}) :=
      mul_le_mul' le_rfl hbase
    _ = q * (M.cutLaw r {ω : Config M.V |
        ENNReal.ofReal zc ≤
          clusterVolIn ω (0 : M.V) {y | L ≤ M.S.ρ (toVec y)}} +
        M.cutLaw r {ω : Config M.V |
          ENNReal.ofReal mc ≤ clusterVol ω (0 : M.V)}) +
        q * μ {p : Config M.V × Config M.V |
          ENNReal.ofReal za ≤ addedClusterVol p (0 : M.V)} +
        q * μ {p : Config M.V × Config M.V |
          ENNReal.ofReal ma ≤ addedClusterVol p (0 : M.V)} := by ring
    _ ≤ q * (M.cutLaw r {ω : Config M.V |
        ENNReal.ofReal zc ≤
          clusterVolIn ω (0 : M.V) {y | L ≤ M.S.ρ (toVec y)}} +
        M.cutLaw r {ω : Config M.V |
          ENNReal.ofReal mc ≤ clusterVol ω (0 : M.V)}) + I + I :=
      add_le_add (add_le_add le_rfl hzI) hmI

#print axioms PercLib.CriticalLRP.Orchestration.I532.Assembly.clusterVol_unionConf_eq
#print axioms PercLib.CriticalLRP.Orchestration.I532.Assembly.clusterVolIn_unionConf_le
#print axioms PercLib.CriticalLRP.Orchestration.I532.Assembly.uncut_bad_subset
#print axioms PercLib.CriticalLRP.Orchestration.I532.Assembly.pairMeasure_uncut_bad_le
#print axioms PercLib.CriticalLRP.Orchestration.I532.Assembly.lintegral_min_natCast_le_of_tail
#print axioms
  PercLib.CriticalLRP.Orchestration.I532.Assembly.lintegral_min_one_inv_natCast_mul_le_of_tail
#print axioms PercLib.CriticalLRP.Orchestration.I532.Assembly.cutLaw_cappedClusterMass_inv_nat_le
#print axioms PercLib.CriticalLRP.Orchestration.I532.Assembly.inv_natCast_mul_ofReal_sqrt
#print axioms
  PercLib.CriticalLRP.Orchestration.I532.Assembly.cutLaw_cappedClusterMass_inv_nat_div_sqrt_le
#print axioms PercLib.CriticalLRP.Orchestration.I532.Assembly.source_critical_bad_le
#print axioms
  PercLib.CriticalLRP.Orchestration.I532.Assembly.source_minGhostFactor_mul_critical_bad_le

end Assembly
end I532
end Orchestration
end CriticalLRP
end PercLib

end
