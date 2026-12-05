/- Exact per-edge Russo flux for an ordinary cluster-volume power. -/
module

public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.Russo.Ghosts

/-!
# Higher-moment integrated Russo analysis: PerEdge.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Topology BigOperators

namespace PercLib.CriticalLRP.HigherMomentRusso

open Orchestration

variable (M : SourceModelData)

attribute [local instance] Classical.propDecidable

/-- Measurability of the excluded edge weight. -/
theorem measurable_paperEdgeWeight (p : ℕ) (r : ℝ) (e : Sym2 M.V) :
    Measurable fun ω : Config M.V => paperEdgeWeight M p r ω e := by
  induction e using Sym2.ind with
  | h x y =>
    exact (PivotFlux.measurable_binomWeight M p r 0 x y).add
      (PivotFlux.measurable_binomWeight M p r 0 y x)

/-- The excluded edge weight is finite at every configuration. -/
theorem paperEdgeWeight_ne_top (p : ℕ) (r : ℝ) (ω : Config M.V) (e : Sym2 M.V) :
    paperEdgeWeight M p r ω e ≠ ⊤ := by
  induction e using Sym2.ind with
  | h x y =>
    rw [paperEdgeWeight_mk]
    apply ENNReal.add_ne_top.mpr
    constructor <;>
      simp only [PivotFlux.binomWeight] <;>
      exact ENNReal.mul_ne_top
        (ENNReal.mul_ne_top (ENNReal.mul_ne_top
          (by rw [configIndicator_eq_ite]; split_ifs <;> simp)
          (by split_ifs <;> simp))
          (by rw [configIndicator_eq_ite]; split_ifs <;> simp)) ENNReal.ofReal_ne_top

/-- An open edge makes both excluded orientations vanish. -/
theorem paperEdgeWeight_eq_zero_of_mem (p : ℕ) (r : ℝ) {x y : M.V} (hxy : x ≠ y)
    {ω : Config M.V} (he : s(x, y) ∈ ω) :
    paperEdgeWeight M p r ω s(x, y) = 0 := by
  have hc : Connects ω x y :=
    SimpleGraph.Adj.reachable ((openGraph_adj (ω := ω)).2 ⟨hxy, he⟩)
  rw [paperEdgeWeight_mk]
  simp [PivotFlux.binomWeight, configIndicator_eq_ite, hc, connects_symm hc]

/-- Closed form of the flip difference. -/
theorem flipDiff_volPow_eq (p : ℕ) (e : Sym2 M.V) (ω : Config M.V) :
    flipDiff (volPow M p) e ω =
      (clusterVol (ω ∪ {e}) (0 : M.V)).toReal ^ p -
        (clusterVol (ω \ {e}) (0 : M.V)).toReal ^ p := by
  rw [flipDiff, forceOn_singleton_open_eq, forceOn_singleton_closed_eq]
  rfl

/-- On the single-orientation merge event, the real increment is exactly the
paper's extended-real binomial weight converted back to `ℝ`. -/
theorem open_sub_pow_eq_ofReal {p : ℕ} {ω : Config M.V} {x y : M.V} (hxy : x ≠ y)
    (hx : x ∈ cluster ω (0 : M.V)) (hy : y ∉ cluster ω (0 : M.V))
    (hfin : ∀ v : M.V, clusterVol ω v ≠ ⊤) :
    (clusterVol (ω ∪ {s(x, y)}) (0 : M.V)).toReal ^ p -
        (clusterVol ω (0 : M.V)).toReal ^ p =
      (ENNReal.ofReal ((clusterVolR ω (0 : M.V) + clusterVolR ω y) ^ p -
        clusterVolR ω (0 : M.V) ^ p)).toReal := by
  have hvol := clusterVol_union_pair_eq (ω := ω) (o := (0 : M.V)) hxy hx hy
  have hto := congrArg ENNReal.toReal hvol
  rw [ENNReal.toReal_add (hfin 0) (hfin y)] at hto
  have hnn : 0 ≤ ((clusterVol ω (0 : M.V)).toReal + (clusterVol ω y).toReal) ^ p -
      (clusterVol ω (0 : M.V)).toReal ^ p := by
    apply sub_nonneg.mpr
    apply pow_le_pow_left₀ ENNReal.toReal_nonneg
    exact le_add_of_nonneg_right ENNReal.toReal_nonneg
  rw [hto, clusterVolR_eq_toReal, clusterVolR_eq_toReal, ENNReal.toReal_ofReal hnn]

/-- The symmetric single-orientation merge computation. -/
theorem open_sub_pow_eq_ofReal_symm {p : ℕ} {ω : Config M.V} {x y : M.V} (hxy : x ≠ y)
    (hy : y ∈ cluster ω (0 : M.V)) (hx : x ∉ cluster ω (0 : M.V))
    (hfin : ∀ v : M.V, clusterVol ω v ≠ ⊤) :
    (clusterVol (ω ∪ {s(x, y)}) (0 : M.V)).toReal ^ p -
        (clusterVol ω (0 : M.V)).toReal ^ p =
      (ENNReal.ofReal ((clusterVolR ω (0 : M.V) + clusterVolR ω x) ^ p -
        clusterVolR ω (0 : M.V) ^ p)).toReal := by
  have hvol := clusterVol_union_pair_eq_symm (ω := ω) (o := (0 : M.V)) hxy hy hx
  have hto := congrArg ENNReal.toReal hvol
  rw [ENNReal.toReal_add (hfin 0) (hfin x)] at hto
  have hnn : 0 ≤ ((clusterVol ω (0 : M.V)).toReal + (clusterVol ω x).toReal) ^ p -
      (clusterVol ω (0 : M.V)).toReal ^ p := by
    apply sub_nonneg.mpr
    apply pow_le_pow_left₀ ENNReal.toReal_nonneg
    exact le_add_of_nonneg_right ENNReal.toReal_nonneg
  rw [hto, clusterVolR_eq_toReal, clusterVolR_eq_toReal, ENNReal.toReal_ofReal hnn]

/-- The exact flip difference at a genuine edge is the paper edge ghost at the
closed configuration. -/
theorem flipDiff_volPow_eq_paperEdgeWeight (p : ℕ) (r : ℝ) {x y : M.V} (hxy : x ≠ y)
    (hdist : M.S.dist x y ≤ r) {ω : Config M.V}
    (hfin : ∀ v : M.V, clusterVol ω v ≠ ⊤) :
    flipDiff (volPow M p) s(x, y) ω =
      (paperEdgeWeight M p r (ω \ {s(x, y)}) s(x, y)).toReal := by
  let γ : Config M.V := ω \ {s(x, y)}
  have hsub : γ ⊆ ω := fun _ ha => Set.mem_of_mem_sdiff ha
  have hfinγ : ∀ v : M.V, clusterVol γ v ≠ ⊤ := fun v =>
    ne_top_of_le_ne_top (hfin v) (clusterVol_mono hsub v)
  have hunion : γ ∪ {s(x, y)} = ω ∪ {s(x, y)} := sdiff_singleton_union s(x, y) ω
  have hdist' : M.S.dist y x ≤ r := by rwa [M.S.dist_comm]
  rw [flipDiff_volPow_eq, show ω \ {s(x, y)} = γ from rfl, ← hunion]
  by_cases hx : x ∈ cluster γ (0 : M.V)
  · by_cases hy : y ∈ cluster γ (0 : M.V)
    · have hx0 : Connects γ (0 : M.V) x := (mem_cluster_iff (v := (0 : M.V)) (w := x)).mp hx
      have hy0 : Connects γ (0 : M.V) y := (mem_cluster_iff (v := (0 : M.V)) (w := y)).mp hy
      have hc : Connects γ x y := connects_trans (connects_symm hx0) hy0
      have hzero : paperEdgeWeight M p r γ s(x, y) = 0 := by
        rw [paperEdgeWeight_mk]
        simp [PivotFlux.binomWeight, configIndicator_eq_ite, hc, connects_symm hc]
      rw [clusterVol_union_pair_eq_of_mem_cluster hxy hx hy, hzero]
      simp
    · have hx0 : Connects γ (0 : M.V) x := (mem_cluster_iff (v := (0 : M.V)) (w := x)).mp hx
      have hy0 : ¬ Connects γ (0 : M.V) y := fun h => hy (mem_cluster_iff.mpr h)
      have hxc : ¬ Connects γ x y := fun h => hy (mem_cluster_iff.mpr (connects_trans hx0 h))
      have hxV : clusterVolR γ x = clusterVolR γ (0 : M.V) := by
        rw [clusterVolR_eq_toReal, clusterVolR_eq_toReal, clusterVol_eq_of_connects hx0]
      have hfirst : PivotFlux.binomWeight M p r γ (0 : M.V) x y =
          ENNReal.ofReal ((clusterVolR γ 0 + clusterVolR γ y) ^ p - clusterVolR γ 0 ^ p) := by
        simp [PivotFlux.binomWeight, configIndicator_eq_ite, hx0, hxc, hdist', hxV]
      have hsecond : PivotFlux.binomWeight M p r γ (0 : M.V) y x = 0 := by
        simp [PivotFlux.binomWeight, configIndicator_eq_ite, hy0]
      rw [open_sub_pow_eq_ofReal M hxy hx hy hfinγ, paperEdgeWeight_mk,
        hfirst, hsecond, add_zero]
  · by_cases hy : y ∈ cluster γ (0 : M.V)
    · have hy0 : Connects γ (0 : M.V) y := (mem_cluster_iff (v := (0 : M.V)) (w := y)).mp hy
      have hx0 : ¬ Connects γ (0 : M.V) x := fun h => hx (mem_cluster_iff.mpr h)
      have hyc : ¬ Connects γ y x := fun h => hx (mem_cluster_iff.mpr (connects_trans hy0 h))
      have hyV : clusterVolR γ y = clusterVolR γ (0 : M.V) := by
        rw [clusterVolR_eq_toReal, clusterVolR_eq_toReal, clusterVol_eq_of_connects hy0]
      have hfirst : PivotFlux.binomWeight M p r γ (0 : M.V) y x =
          ENNReal.ofReal ((clusterVolR γ 0 + clusterVolR γ x) ^ p - clusterVolR γ 0 ^ p) := by
        simp [PivotFlux.binomWeight, configIndicator_eq_ite, hy0, hyc, hdist, hyV]
      have hsecond : PivotFlux.binomWeight M p r γ (0 : M.V) x y = 0 := by
        simp [PivotFlux.binomWeight, configIndicator_eq_ite, hx0]
      rw [open_sub_pow_eq_ofReal_symm M hxy hy hx hfinγ, paperEdgeWeight_mk,
        hfirst, hsecond, zero_add]
    · have hx0 : ¬ Connects γ (0 : M.V) x := fun h => hx (mem_cluster_iff.mpr h)
      have hy0 : ¬ Connects γ (0 : M.V) y := fun h => hy (mem_cluster_iff.mpr h)
      have hcluster : cluster (γ ∪ {s(x, y)}) (0 : M.V) = cluster γ (0 : M.V) :=
        cluster_union_singleton_eq (notMem_touchSet_pair hx hy)
      have hzero : paperEdgeWeight M p r γ s(x, y) = 0 := by
        rw [paperEdgeWeight_mk]
        simp [PivotFlux.binomWeight, configIndicator_eq_ite, hx0, hy0]
      rw [show (clusterVol (γ ∪ {s(x, y)}) (0 : M.V)) = clusterVol γ 0 by
        rw [clusterVol_eq_encard, clusterVol_eq_encard, hcluster], hzero]
      simp

/-- Per-edge closed-coordinate resampling for the ordinary power. -/
theorem one_sub_cutProb_mul_pivotalFlux_volPow (p : ℕ) (r : ℝ) {x y : M.V}
    (hxy : x ≠ y) (hdist : M.S.dist x y ≤ r) (h1 : M.cutMassAt r (0 : M.V) ≠ ⊤) :
    (1 - ((M.cutProb r s(x, y) : unitInterval) : ℝ)) *
        pivotalFlux (M.cutLaw r) (volPow M p) s(x, y) =
      ∫ ω, (paperEdgeWeight M p r ω s(x, y)).toReal ∂(M.cutLaw r) := by
  let G : Config M.V → ℝ := fun ω => (paperEdgeWeight M p r (ω \ {s(x, y)}) s(x, y)).toReal
  have hGmeas : Measurable G := ENNReal.measurable_toReal.comp
    ((measurable_paperEdgeWeight M p r s(x, y)).comp
      (PercLib.Probability.measurable_diff_singleton s(x, y)))
  have hGdet : ∀ ω : Config M.V, G ω = G (ω \ {s(x, y)}) := fun ω => by
    simp only [G]
    rw [sdiff_singleton_idem]
  have hGnn : ∀ ω : Config M.V, 0 ≤ G ω := fun _ => ENNReal.toReal_nonneg
  have hfac : (∫ ω, (if s(x, y) ∈ ω then 0 else G ω) ∂(M.cutLaw r)) =
      (1 - ((M.cutProb r s(x, y) : unitInterval) : ℝ)) * ∫ ω, G ω ∂(M.cutLaw r) := by
    rw [M.cutLaw_eq_edgeMeasure]
    exact integral_compl_indicator_mul_of_sdiff_determined (M.cutProb r) s(x, y)
      hGmeas hGdet hGnn
  have hflux : pivotalFlux (M.cutLaw r) (volPow M p) s(x, y) = ∫ ω, G ω ∂(M.cutLaw r) := by
    rw [pivotalFlux]
    apply integral_congr_ae
    filter_upwards [PivotFlux.ae_clusterVol_ne_top M r h1] with ω hω
    exact flipDiff_volPow_eq_paperEdgeWeight M p r hxy hdist hω
  have hdrop : (∫ ω, (if s(x, y) ∈ ω then 0 else G ω) ∂(M.cutLaw r)) =
      ∫ ω, (paperEdgeWeight M p r ω s(x, y)).toReal ∂(M.cutLaw r) := by
    apply integral_congr_ae
    filter_upwards with ω
    by_cases he : s(x, y) ∈ ω
    · rw [ite_eq_left he, paperEdgeWeight_eq_zero_of_mem M p r hxy he, ENNReal.toReal_zero]
    · rw [ite_eq_right he]
      simp only [G, sdiff_singleton_of_notMem he]
  calc
    _ = (1 - ((M.cutProb r s(x, y) : unitInterval) : ℝ)) * ∫ ω, G ω ∂(M.cutLaw r) := by rw [hflux]
    _ = (∫ ω, (if s(x, y) ∈ ω then 0 else G ω) ∂(M.cutLaw r)) := hfac.symm
    _ = _ := hdrop

/-- The derivative coefficient times the per-edge pivotal flux is the mean of
the excluded paper ghost, at every edge. -/
theorem cutEdgeClosedWeight_mul_pivotalFlux_volPow (p : ℕ) (r : ℝ)
    (h1 : M.cutMassAt r (0 : M.V) ≠ ⊤) (e : Sym2 M.V) :
    M.cutEdgeClosedWeight r e * pivotalFlux (M.cutLaw r) (volPow M p) e =
      ∫ ω, (paperEdgeWeight M p r ω e).toReal ∂(M.cutLaw r) := by
  induction e using Sym2.ind with
  | h x y =>
    by_cases hxy : x = y
    · subst hxy
      rw [M.cutEdgeClosedWeight_loop, zero_mul]
      have hzero : (fun ω : Config M.V =>
          (paperEdgeWeight M p r ω s(x, x)).toReal) = fun _ => 0 := by
        funext ω
        rw [paperEdgeWeight_diag, ENNReal.toReal_zero]
      rw [hzero]
      simp
    · by_cases hdist : M.S.dist x y ≤ r
      · rw [M.cutEdgeClosedWeight_eq_one_sub_cutProb hxy hdist]
        exact one_sub_cutProb_mul_pivotalFlux_volPow M p r hxy hdist h1
      · have hgt : r < M.S.dist x y := not_le.mp hdist
        rw [M.cutEdgeClosedWeight_eq_zero_of_dist_gt hgt, zero_mul]
        have hzero : (fun ω : Config M.V =>
          (paperEdgeWeight M p r ω s(x, y)).toReal) = fun _ => 0 := by
          funext ω
          rw [paperEdgeWeight_mk]
          have hgt' : r < M.S.dist y x := by rwa [M.S.dist_comm]
          simp [PivotFlux.binomWeight, not_le.mpr hgt, not_le.mpr hgt']
        rw [hzero]
        simp

end PercLib.CriticalLRP.HigherMomentRusso
