/-
Conditional capstone for Lemma I.5.32. Production sources are read-only;
this file is a member packet for independent review and integration.
-/
/-
Source: T. Hutchcroft, *Critical long-range percolation I*, arXiv:2508.18807v1,
Lemma I.5.32 and displays (I.3.4), (I.5.51), and (I.5.52).
-/
module

public import PercLib.CriticalLRP.LevyAnalysis.I532.TightnessAssembly

/-!
# Conditional uniform two-parameter tightness for Lemma I.5.32

This file assembles the literal `η(R)⁻¹`-weighted cutoff and uncut
escape/total-mass estimate. It uses the exact independent-shift coupling, not
stochastic domination by an invented coupling. The uncut joint event is split
into a cutoff escape, an added-mass escape, and the uncut total-mass tail.
Consequently no splitting of the total-mass threshold is necessary.

The three remaining inputs are deliberately the preceding source estimates,
not the target joint tightness statement:

* `hI551` is the coupled added-cluster tail (I.5.51);
* `hI552` is the raw gyration-moment/scale bound behind (I.5.52), with the
  source-norm comparison denominator and `C / t^2` dependence retained;
* `hI34` is the uncut total-volume tail at the `ζ(R)` scale from (I.3.4).

The proof supplies the normalized union bound and the common choices of
`s₀`, `M`, and `R₀`. It does not prove any of those three source inputs on a
canonical model, and it does not assert any subsequent superprocess limit.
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
open PercLib.CriticalLRP.Orchestration.M2
open PercLib.CriticalLRP.Orchestration.I532.AddedMass
open CriticalLRPConv

/-- Escape-only union bound in the exact cutoff/added-cluster coupling. The
windowed uncut mass is at most cutoff windowed mass plus total added mass. -/
theorem pairMeasure_uncut_escape_le {V : Type*} [Countable V]
    (μ : Measure (Config V × Config V)) (o : V) (W : Set V)
    {z zc za : ℝ≥0∞} (hz : zc + za ≤ z) :
    μ {p : Config V × Config V | z ≤ clusterVolIn (unionConf p) o W} ≤
      μ {p : Config V × Config V | zc ≤ clusterVolIn p.1 o W} +
        μ {p : Config V × Config V | za ≤ addedClusterVol p o} := by
  have hsub : {p : Config V × Config V | z ≤ clusterVolIn (unionConf p) o W} ⊆
      {p : Config V × Config V | zc ≤ clusterVolIn p.1 o W} ∪
        {p : Config V × Config V | za ≤ addedClusterVol p o} := by
    intro p hp
    by_cases hcut : zc ≤ clusterVolIn p.1 o W
    · exact Or.inl hcut
    · refine Or.inr ?_
      by_contra hadd
      have hlt : clusterVolIn p.1 o W + addedClusterVol p o < zc + za :=
        ENNReal.add_lt_add (lt_of_not_ge hcut) (lt_of_not_ge hadd)
      have hzz : z < z := hp.trans (clusterVolIn_unionConf_le p o W) |>.trans_lt
        (hlt.trans_le hz)
      exact hzz.false
  exact (measure_mono hsub).trans (measure_union_le _ _)

/-- Escape-only source-law assembly through the two exact marginals of the
independent-shift coupling. -/
theorem source_critical_escape_le (M : SourceModelData) {r L : ℝ} (hr : 0 < r)
    {z zc za : ℝ≥0∞} (hz : zc + za ≤ z) :
    M.criticalLaw {ω : Config M.V | z ≤
        clusterVolIn ω (0 : M.V) {y | L ≤ M.S.ρ (toVec y)}} ≤
      M.cutLaw r {ω : Config M.V | zc ≤
        clusterVolIn ω (0 : M.V) {y | L ≤ M.S.ρ (toVec y)}} +
      ((M.cutLaw r).prod (edgeMeasure (shiftProb
        (bernoulliEdgeProb M.kernel M.kernel_nonneg M.betaCrit)
        (bernoulliEdgeProb (M.cutKernel r) (M.cutKernel_nonneg r) M.betaCrit))))
        {p : Config M.V × Config M.V | za ≤ addedClusterVol p (0 : M.V)} := by
  let μ : Measure (Config M.V × Config M.V) :=
    (M.cutLaw r).prod (edgeMeasure (shiftProb
      (bernoulliEdgeProb M.kernel M.kernel_nonneg M.betaCrit)
      (bernoulliEdgeProb (M.cutKernel r) (M.cutKernel_nonneg r) M.betaCrit)))
  let W : Set M.V := {y | L ≤ M.S.ρ (toVec y)}
  have hA : MeasurableSet {ω : Config M.V | z ≤ clusterVolIn ω (0 : M.V) W} :=
    measurableSet_le measurable_const (measurable_clusterVolIn _ _)
  have hAc : MeasurableSet {ω : Config M.V | zc ≤ clusterVolIn ω (0 : M.V) W} :=
    measurableSet_le measurable_const (measurable_clusterVolIn _ _)
  calc
    M.criticalLaw {ω : Config M.V | z ≤ clusterVolIn ω (0 : M.V) W} =
        μ (unionConf ⁻¹' {ω : Config M.V | z ≤ clusterVolIn ω (0 : M.V) W}) := by
      rw [← source_union_law M hr, Measure.map_apply measurable_unionConf hA]
    _ = μ {p : Config M.V × Config M.V |
        z ≤ clusterVolIn (unionConf p) (0 : M.V) W} := rfl
    _ ≤ μ {p : Config M.V × Config M.V | zc ≤ clusterVolIn p.1 (0 : M.V) W} +
        μ {p : Config M.V × Config M.V | za ≤ addedClusterVol p (0 : M.V)} :=
      pairMeasure_uncut_escape_le μ (0 : M.V) W hz
    _ = M.cutLaw r {ω : Config M.V | zc ≤ clusterVolIn ω (0 : M.V) W} +
        μ {p : Config M.V × Config M.V | za ≤ addedClusterVol p (0 : M.V)} := by
      rw [show {p : Config M.V × Config M.V | zc ≤ clusterVolIn p.1 (0 : M.V) W} =
          Prod.fst ⁻¹' {ω : Config M.V | zc ≤ clusterVolIn ω (0 : M.V) W} from rfl,
        ← Measure.map_apply measurable_fst hAc, source_fst_law]
    _ = _ := rfl

/-- The three-term normalized bound for the complete uncut bad event. Total
mass is controlled directly on the uncut law, exactly as in the final sentence
of the source proof of I.5.32. -/
theorem source_critical_bad_div_le_three (M : SourceModelData) {r L : ℝ}
    (hr : 0 < r) {z zc za m η : ℝ≥0∞} (hz : zc + za ≤ z) :
    M.criticalLaw {ω : Config M.V |
        z ≤ clusterVolIn ω (0 : M.V) {y | L ≤ M.S.ρ (toVec y)} ∨
        m ≤ clusterVol ω (0 : M.V)} / η ≤
      M.cutLaw r {ω : Config M.V | zc ≤
          clusterVolIn ω (0 : M.V) {y | L ≤ M.S.ρ (toVec y)}} / η +
      (((M.cutLaw r).prod (edgeMeasure (shiftProb
        (bernoulliEdgeProb M.kernel M.kernel_nonneg M.betaCrit)
        (bernoulliEdgeProb (M.cutKernel r) (M.cutKernel_nonneg r) M.betaCrit))))
        {p : Config M.V × Config M.V | za ≤ addedClusterVol p (0 : M.V)}) / η +
      M.criticalLaw {ω : Config M.V | m ≤ clusterVol ω (0 : M.V)} / η := by
  let μ : Measure (Config M.V × Config M.V) :=
    (M.cutLaw r).prod (edgeMeasure (shiftProb
      (bernoulliEdgeProb M.kernel M.kernel_nonneg M.betaCrit)
      (bernoulliEdgeProb (M.cutKernel r) (M.cutKernel_nonneg r) M.betaCrit)))
  let W : Set M.V := {y | L ≤ M.S.ρ (toVec y)}
  have hescape : M.criticalLaw {ω : Config M.V | z ≤ clusterVolIn ω (0 : M.V) W} ≤
      M.cutLaw r {ω : Config M.V | zc ≤ clusterVolIn ω (0 : M.V) W} +
        μ {p : Config M.V × Config M.V | za ≤ addedClusterVol p (0 : M.V)} := by
    simpa only [W, μ] using
      (source_critical_escape_le M (r := r) (L := L) hr
        (z := z) (zc := zc) (za := za) hz)
  have hraw : M.criticalLaw {ω : Config M.V |
      z ≤ clusterVolIn ω (0 : M.V) W ∨ m ≤ clusterVol ω (0 : M.V)} ≤
      M.cutLaw r {ω : Config M.V | zc ≤ clusterVolIn ω (0 : M.V) W} +
        μ {p : Config M.V × Config M.V | za ≤ addedClusterVol p (0 : M.V)} +
        M.criticalLaw {ω : Config M.V | m ≤ clusterVol ω (0 : M.V)} := by
    calc
      M.criticalLaw ({ω : Config M.V | z ≤ clusterVolIn ω (0 : M.V) W} ∪
          {ω : Config M.V | m ≤ clusterVol ω (0 : M.V)}) ≤
          M.criticalLaw {ω : Config M.V | z ≤ clusterVolIn ω (0 : M.V) W} +
            M.criticalLaw {ω : Config M.V | m ≤ clusterVol ω (0 : M.V)} :=
        measure_union_le _ _
      _ ≤ (M.cutLaw r {ω : Config M.V | zc ≤ clusterVolIn ω (0 : M.V) W} +
          μ {p : Config M.V × Config M.V | za ≤ addedClusterVol p (0 : M.V)}) +
          M.criticalLaw {ω : Config M.V | m ≤ clusterVol ω (0 : M.V)} :=
        add_le_add hescape le_rfl
      _ = _ := by rw [add_assoc]
  exact (ENNReal.div_le_div_right hraw η).trans_eq (by
    simp only [ENNReal.add_div]
    ac_rfl)

/-- The source norm after the spatial rescaling `x ↦ R⁻¹x`. -/
theorem sourceRadius_inv_smul (M : SourceModelData) {R : ℝ} (hR : 0 < R)
    (y : M.V) :
    M.S.ρ ((R⁻¹ : ℝ) • toVec y) = M.S.ρ (toVec y) / R := by
  rw [M.S.ρ_smul, abs_inv, abs_of_pos hR, inv_mul_eq_div]

/-- The lattice form of the source event `‖x/R‖ ≥ s₀`, using the actual
normalized source norm. -/
theorem scaled_sourceRadius_escape_iff (M : SourceModelData) {s₀ R : ℝ}
    (hR : 0 < R) (y : M.V) :
    s₀ ≤ M.S.ρ ((R⁻¹ : ℝ) • toVec y) ↔ s₀ * R ≤ M.S.ρ (toVec y) := by
  rw [sourceRadius_inv_smul M hR, le_div_iff₀ hR]

/-- For positive real normalizers, the cardinality threshold `a * ζ` is exactly
the normalized mass threshold `a ≤ ζ⁻¹ * X`, including when `X = ⊤`. -/
theorem ofReal_le_inv_ofReal_mul_iff {a ζ : ℝ} (ha : 0 < a) (hζ : 0 < ζ)
    (X : ℝ≥0∞) :
    ENNReal.ofReal a ≤ (ENNReal.ofReal ζ)⁻¹ * X ↔ ENNReal.ofReal (a * ζ) ≤ X := by
  rw [mul_comm ((ENNReal.ofReal ζ)⁻¹) X, ← div_eq_mul_inv,
    ENNReal.le_div_iff_mul_le
      (Or.inl (ENNReal.ofReal_pos.mpr hζ).ne') (Or.inl ENNReal.ofReal_ne_top),
    ENNReal.ofReal_mul ha.le]

/-- Arithmetic used to make the gyration error at most one third of the final
budget. It is stated separately to keep the two-parameter choice explicit. -/
theorem div_sq_le_third_of_large {C δ t : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ)
    (ht1 : 1 ≤ t) (htC : 3 * C / δ ≤ t) : C / t ^ 2 ≤ δ / 3 := by
  have ht : 0 < t := zero_lt_one.trans_le ht1
  have hCt : C ≤ C * t := by
    have hnonneg : 0 ≤ C * (t - 1) := mul_nonneg hC (sub_nonneg.mpr ht1)
    nlinarith
  have hCdelta : 3 * C ≤ t * δ := (div_le_iff₀ hδ).mp htC
  have hCt' : C ≤ (δ / 3) * t := by nlinarith
  apply (div_le_iff₀ (sq_pos_of_pos ht)).2
  calc
    C ≤ C * t := hCt
    _ ≤ ((δ / 3) * t) * t := mul_le_mul_of_nonneg_right hCt' ht.le
    _ = (δ / 3) * t ^ 2 := by ring

/-- **Lemma I.5.32, at explicit conditional source-assembly scope.**

For every positive `ε` and `δ`, one common positive cutoff multiplier `s₀`,
total-mass multiplier `M`, and radius `R₀` work for every `R ≥ R₀` and every
`s ≥ s₀`. The cutoff law is evaluated at `σInv (sR)`, while the spatial
escape window has the fixed source radius `s₀R`. The event uses the literal
normalized masses `ζ(R)⁻¹ |K ∩ Bₙ|` and `ζ(R)⁻¹ |K|` at thresholds `ε` and
`M`; the proof internally multiplies these thresholds by the positive scale
`ζ(R)`. Both probabilities are divided by the same `η(R)`, and the conclusion
gives the literal chain `cutoff ≤ uncut ≤ δ`.

The hypotheses `hI551`, `hI552`, and `hI34` are the three named predecessor
estimates described in the module docstring. In particular, none is a
hypothesis on the joint bad event, and no internal `R`-limit is assumed. -/
theorem lemma_I_5_32_conditional
    (M : SourceModelData) (σInv ζ η : ℝ → ℝ)
    (hσInv : ∀ t R : ℝ, 0 < t → 0 < R → 0 < σInv (t * R))
    (hζ : ∀ R : ℝ, 0 < R → 0 < ζ R)
    (hη : ∀ R : ℝ, 0 < R → 0 < η R)
    (hI551 : ∀ a q : ℝ, 0 < a → 0 < q →
      ∃ t₀ R₀ : ℝ, 0 < t₀ ∧ 0 < R₀ ∧
        ∀ R : ℝ, R₀ ≤ R → ∀ t : ℝ, t₀ ≤ t →
          (((M.cutLaw (σInv (t * R))).prod (edgeMeasure (shiftProb
            (bernoulliEdgeProb M.kernel M.kernel_nonneg M.betaCrit)
            (bernoulliEdgeProb (M.cutKernel (σInv (t * R)))
              (M.cutKernel_nonneg (σInv (t * R))) M.betaCrit))))
            {p : Config M.V × Config M.V | ENNReal.ofReal (a * ζ R) ≤
              addedClusterVol p (0 : M.V)}) / ENNReal.ofReal (η R) ≤
            ENNReal.ofReal q)
    (hI552 : ∀ a : ℝ, 0 < a →
      ∃ C t₀ R₀ : ℝ, 0 < C ∧ 0 < t₀ ∧ 0 < R₀ ∧
        ∀ R : ℝ, R₀ ≤ R → ∀ t : ℝ, t₀ ≤ t →
          (M2.gyrationMoment M (σInv (t * R)) /
            (ENNReal.ofReal (a * ζ R) *
              ENNReal.ofReal ((t * R / srcUpperConst M.S) ^ 2))) /
            ENNReal.ofReal (η R) ≤ ENNReal.ofReal (C / t ^ 2))
    (hI34 : ∀ q : ℝ, 0 < q →
      ∃ mass R₀ : ℝ, 0 < mass ∧ 0 < R₀ ∧
        ∀ R : ℝ, R₀ ≤ R →
          M.criticalLaw {ω : Config M.V | ENNReal.ofReal (mass * ζ R) ≤
            clusterVol ω (0 : M.V)} / ENNReal.ofReal (η R) ≤ ENNReal.ofReal q) :
    ∀ ε δ : ℝ, 0 < ε → 0 < δ →
      ∃ s₀ mass R₀ : ℝ, 0 < s₀ ∧ 0 < mass ∧ 0 < R₀ ∧
        ∀ R : ℝ, R₀ ≤ R → ∀ s : ℝ, s₀ ≤ s →
          (M.cutLaw (σInv (s * R)) {ω : Config M.V |
              ENNReal.ofReal ε ≤ (ENNReal.ofReal (ζ R))⁻¹ *
                clusterVolIn ω (0 : M.V) {y | s₀ * R ≤ M.S.ρ (toVec y)} ∨
              ENNReal.ofReal mass ≤ (ENNReal.ofReal (ζ R))⁻¹ *
                clusterVol ω (0 : M.V)} / ENNReal.ofReal (η R)) ≤
          (M.criticalLaw {ω : Config M.V |
              ENNReal.ofReal ε ≤ (ENNReal.ofReal (ζ R))⁻¹ *
                clusterVolIn ω (0 : M.V) {y | s₀ * R ≤ M.S.ρ (toVec y)} ∨
              ENNReal.ofReal mass ≤ (ENNReal.ofReal (ζ R))⁻¹ *
                clusterVol ω (0 : M.V)} / ENNReal.ofReal (η R)) ∧
          (M.criticalLaw {ω : Config M.V |
              ENNReal.ofReal ε ≤ (ENNReal.ofReal (ζ R))⁻¹ *
                clusterVolIn ω (0 : M.V) {y | s₀ * R ≤ M.S.ρ (toVec y)} ∨
              ENNReal.ofReal mass ≤ (ENNReal.ofReal (ζ R))⁻¹ *
                clusterVol ω (0 : M.V)} / ENNReal.ofReal (η R)) ≤
            ENNReal.ofReal δ := by
  intro ε δ hε hδ
  obtain ⟨C, tG, RG, hC, htG, hRG, hG⟩ := hI552 (ε / 2) (half_pos hε)
  obtain ⟨tA, RA, htA, hRA, hA⟩ := hI551 (ε / 2) (δ / 3) (half_pos hε)
    (by positivity)
  obtain ⟨mass, RV, hmass, hRV, hV⟩ := hI34 (δ / 3) (by positivity)
  let s₀ : ℝ := max tG (max tA (max 1 (3 * C / δ)))
  let R₀ : ℝ := max RG (max RA RV)
  have hsG : tG ≤ s₀ := le_max_left _ _
  have hsA : tA ≤ s₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hs1 : 1 ≤ s₀ :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hsC : 3 * C / δ ≤ s₀ :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hs₀ : 0 < s₀ := zero_lt_one.trans_le hs1
  have hRG' : RG ≤ R₀ := le_max_left _ _
  have hRA' : RA ≤ R₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hRV' : RV ≤ R₀ := (le_max_right _ _).trans (le_max_right _ _)
  have hR₀ : 0 < R₀ := hRG.trans_le hRG'
  have hCs : C / s₀ ^ 2 ≤ δ / 3 := div_sq_le_third_of_large hC.le hδ hs1 hsC
  refine ⟨s₀, mass, R₀, hs₀, hmass, hR₀, ?_⟩
  intro R hR s hs
  have hRpos : 0 < R := hR₀.trans_le hR
  have hspos : 0 < s := hs₀.trans_le hs
  have hζpos : 0 < ζ R := hζ R hRpos
  have hηpos : 0 < η R := hη R hRpos
  have hza : ENNReal.ofReal (ε / 2 * ζ R) + ENNReal.ofReal (ε / 2 * ζ R) =
      ENNReal.ofReal (ε * ζ R) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  have hfirst := cutLaw_escape_or_mass_div_le_criticalLaw_div M
    (r := σInv (s * R)) (L := s₀ * R) (hσInv s R hspos hRpos)
    (ENNReal.ofReal (ε * ζ R)) (ENNReal.ofReal (mass * ζ R)) (ENNReal.ofReal (η R))
  refine ⟨?_, ?_⟩
  · simpa only [ofReal_le_inv_ofReal_mul_iff hε hζpos,
      ofReal_le_inv_ofReal_mul_iff hmass hζpos] using hfirst
  have hescape0 := cutLaw_escape_div_le_gyrationMoment_div M
    (r := σInv (s₀ * R)) (z := ε / 2 * ζ R) (L := s₀ * R)
    (ENNReal.ofReal (η R)) (by positivity) (by positivity)
  have hescape : M.cutLaw (σInv (s₀ * R)) {ω : Config M.V |
      ENNReal.ofReal (ε / 2 * ζ R) ≤ clusterVolIn ω (0 : M.V)
        {y | s₀ * R ≤ M.S.ρ (toVec y)}} / ENNReal.ofReal (η R) ≤
      ENNReal.ofReal (δ / 3) :=
    hescape0.trans ((hG R (hRG'.trans hR) s₀ hsG).trans
      (ENNReal.ofReal_le_ofReal hCs))
  have hadded := hA R (hRA'.trans hR) s₀ hsA
  have hvolume := hV R (hRV'.trans hR)
  have hthree := source_critical_bad_div_le_three M
    (r := σInv (s₀ * R)) (L := s₀ * R) (hσInv s₀ R hs₀ hRpos)
    (z := ENNReal.ofReal (ε * ζ R))
    (zc := ENNReal.ofReal (ε / 2 * ζ R))
    (za := ENNReal.ofReal (ε / 2 * ζ R))
    (m := ENNReal.ofReal (mass * ζ R)) (η := ENNReal.ofReal (η R)) hza.le
  have hbudget : ENNReal.ofReal (δ / 3) + ENNReal.ofReal (δ / 3) +
      ENNReal.ofReal (δ / 3) = ENNReal.ofReal δ := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  simpa only [ofReal_le_inv_ofReal_mul_iff hε hζpos,
    ofReal_le_inv_ofReal_mul_iff hmass hζpos] using
    hthree.trans ((add_le_add (add_le_add hescape hadded) hvolume).trans_eq hbudget)

#print axioms PercLib.CriticalLRP.Orchestration.I532.Assembly.pairMeasure_uncut_escape_le
#print axioms PercLib.CriticalLRP.Orchestration.I532.Assembly.source_critical_escape_le
#print axioms PercLib.CriticalLRP.Orchestration.I532.Assembly.source_critical_bad_div_le_three
#print axioms PercLib.CriticalLRP.Orchestration.I532.Assembly.sourceRadius_inv_smul
#print axioms PercLib.CriticalLRP.Orchestration.I532.Assembly.scaled_sourceRadius_escape_iff
#print axioms PercLib.CriticalLRP.Orchestration.I532.Assembly.ofReal_le_inv_ofReal_mul_iff
#print axioms PercLib.CriticalLRP.Orchestration.I532.Assembly.div_sq_le_third_of_large
#print axioms PercLib.CriticalLRP.Orchestration.I532.Assembly.lemma_I_5_32_conditional

end Assembly
end I532
end Orchestration
end CriticalLRP
end PercLib

end
