/-
Integrated from member packet `smx9hs04l/m5` after coordinator source review
and independent strict compilation. Detailed source mappings are retained in
the batch documentation. This is PARTIAL support, not a FULL promotion.
-/
/-
Source: T. Hutchcroft, *Critical long-range percolation I*, arXiv:2508.18807v1,
displays (I.5.49)--(I.5.51), and the last-exit argument preceding them.
-/
module

public import PercLib.CriticalLRP.CountableProduct.GhostRestoration
public import PercLib.CriticalLRP.Analysis.Route3.Percolation

/-!
# Added cluster mass in the cutoff-to-uncut coupling

The shift coupling represents the uncut configuration as `ω ∪ η`, with `ω`
having the cutoff law and `η` an independent fresh-edge law. This file treats
the ghost event on the *whole added cluster* `K(ω ∪ η) \ K(ω)`, not merely the
strictly smaller event on which the ghost misses `K(ω)`.

The last-exit blocks below therefore contain no ghost-avoidance condition on
the cutoff cluster. This distinction is essential for (I.5.51): the estimate
sought is linear in the cutoff mass, without the factor `e^{-h|K(ω)|}` occurring
in the older restoration estimate for new ghost hits. The probabilistic bound
and its capped assembly are proved below; no regular-variation or scale
asymptotic is asserted.
-/

set_option autoImplicit false
set_option linter.hashCommand false

@[expose] public section

noncomputable section

open MeasureTheory Measure ProbabilityTheory unitInterval
open scoped ENNReal NNReal

namespace PercLib.CriticalLRP.Orchestration.I532.AddedMass

open PercLib.CriticalLRP
open PercLib.CriticalLRP.Orchestration

variable {V : Type*} [Countable V]

attribute [local instance] Classical.propDecidable

/-- The ghost meets a vertex added to the origin cluster when the independent
fresh-edge configuration is inserted. Unlike `exitEvent`, this event does not
require the ghost to avoid the cutoff cluster. -/
def addedGhostSet (o : V) : Set ((Config V × Config V) × (V → Prop)) :=
  {z | ∃ v : V, (v ∈ cluster (unionConf z.1) o ∧ v ∉ cluster z.1.1 o) ∧ z.2 v}

/-- The added-cluster ghost event is measurable. -/
theorem measurableSet_addedGhostSet (o : V) : MeasurableSet (addedGhostSet (V := V) o) := by
  have h : addedGhostSet (V := V) o = ⋃ v : V,
      ({z : (Config V × Config V) × (V → Prop) | v ∈ cluster (unionConf z.1) o} ∩
        {z | v ∉ cluster z.1.1 o}) ∩ {z | z.2 v} := by
    ext z
    simp only [addedGhostSet, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
  rw [h]
  refine MeasurableSet.iUnion fun v => ?_
  have hfull : MeasurableSet {z : (Config V × Config V) × (V → Prop) |
      v ∈ cluster (unionConf z.1) o} :=
    (measurableSet_cluster_mem o v).preimage (measurable_unionConf.comp measurable_fst)
  have hcut : MeasurableSet {z : (Config V × Config V) × (V → Prop) |
      v ∈ cluster z.1.1 o} :=
    (measurableSet_cluster_mem o v).preimage (measurable_fst.comp measurable_fst)
  have hghost : MeasurableSet {z : (Config V × Config V) × (V → Prop) | z.2 v} := by
    have hm : Measurable fun z : (Config V × Config V) × (V → Prop) => z.2 v :=
      (measurable_pi_apply v).comp measurable_snd
    simpa using hm (measurableSet_singleton True)
  exact (hfull.inter hcut.compl).inter hghost

omit [Countable V] in
/-- Every added-cluster ghost hit is in particular a ghost hit of the uncut
origin cluster. -/
theorem addedGhostSet_subset_fullGhostSet (o : V) :
    addedGhostSet (V := V) o ⊆ fullGhostSet o := by
  rintro z ⟨v, ⟨hv, -⟩, hGv⟩
  exact ⟨v, hv, hGv⟩

/-- A last-exit block for the added-cluster event. The cutoff cluster is the
fixed finite set `K`, the edge `{x,y}` is fresh, and an off-`K` walk from `y`
reaches a ghost mark. No ghost-avoidance condition is imposed on `K`. -/
def addedBlockSet (o : V) (K : Finset V) (x y : V) :
    Set ((Config V × Config V) × (V → Prop)) :=
  {z | (cluster z.1.1 o = (K : Set V) ∧ s(x, y) ∈ z.1.2) ∧
    offCluster (K : Set V) y (unionConf z.1, z.2)}

/-- The added-mass last-exit blocks are measurable. -/
theorem measurableSet_addedBlockSet (o : V) (K : Finset V) (x y : V) :
    MeasurableSet (addedBlockSet (V := V) o K x y) := by
  have h1 : MeasurableSet {z : (Config V × Config V) × (V → Prop) |
      cluster z.1.1 o = (K : Set V)} :=
    (measurableSet_cluster_eq_finset o K).preimage (measurable_fst.comp measurable_fst)
  have h2 : MeasurableSet {z : (Config V × Config V) × (V → Prop) |
      s(x, y) ∈ z.1.2} :=
    (measurableSet_mem (s(x, y))).preimage (measurable_snd.comp measurable_fst)
  have h3 : MeasurableSet {z : (Config V × Config V) × (V → Prop) |
      offCluster (K : Set V) y (unionConf z.1, z.2)} :=
    (measurableSet_offCluster (K : Set V) y).preimage
      ((measurable_unionConf.comp measurable_fst).prodMk measurable_snd)
  exact (h1.inter h2).inter h3

/-- Deterministic last-exit decomposition for an added-cluster ghost hit. A
walk from the origin to the marked added vertex is cut at its last exit from
the cutoff cluster; the remaining walk avoids that cluster. -/
theorem exists_addedBlock_of_mem {o : V} {z : (Config V × Config V) × (V → Prop)}
    (hz : z ∈ addedGhostSet o) (hfin : (cluster z.1.1 o).Finite) :
    ∃ (K : Finset V) (x y : V), o ∈ K ∧ x ∈ K ∧ z ∈ addedBlockSet o K x y := by
  classical
  rcases z with ⟨⟨ω, η⟩, G⟩
  rcases hz with ⟨v, ⟨hvfull, hvcut⟩, hGv⟩
  obtain ⟨x, hxK, y, hyK, hfull, hnot, q, hq⟩ :=
    exists_fresh_exit (ω := ω) (θ := unionConf (ω, η))
      (fun _ he => Or.inl he) hvfull hvcut
  have hfresh : s(x, y) ∈ η := by
    rcases hfull with h | h
    · exact absurd h hnot
    · exact h
  have hoff : offCluster (cluster ω o) y (unionConf (ω, η), G) := by
    obtain ⟨q', hq'⟩ := exists_walk_top_of_walk q
    have hq'edges : ∀ e ∈ q'.edges, e ∈ restrictConf (cluster ω o) (unionConf (ω, η)) := by
      intro e he
      have he' : e ∈ q.edges := by rw [← hq']; exact he
      rw [mem_restrictConf]
      exact ⟨edgeSet_openGraph_subset (q.edges_subset_edgeSet he'),
        hq.not_mem_edgeTouch e he'⟩
    obtain ⟨q'', hq''⟩ := exists_walk_openGraph_of_walk_top q' hq'edges
    exact ⟨v, hq.end_notMem, hGv, mem_cluster_iff.mpr q''.reachable⟩
  refine ⟨hfin.toFinset, x, y, hfin.mem_toFinset.mpr (cluster_mem_self ω o),
    hfin.mem_toFinset.mpr hxK, ?_⟩
  exact ⟨⟨hfin.coe_toFinset.symm, hfresh⟩, by rwa [hfin.coe_toFinset]⟩

/-- Pointwise edge-probability comparison for the actual source model. -/
theorem sourceCutProb_le_sourceFullProb (M : SourceModelData) {r : ℝ} (hr : 0 < r)
    (e : Sym2 M.V) :
    bernoulliEdgeProb (M.cutKernel r) (M.cutKernel_nonneg r) M.betaCrit e ≤
      bernoulliEdgeProb M.kernel M.kernel_nonneg M.betaCrit e :=
  bernoulliEdgeProb_mono_kernel M (M.cutKernel_nonneg r) M.kernel_nonneg
    (fun e => cutKernel_le_kernel (M := M) hr e) M.betaCrit e

/-- The union marginal of the explicit independent shift coupling is exactly
the uncut critical law of `SourceModelData`. -/
theorem source_union_law (M : SourceModelData) {r : ℝ} (hr : 0 < r) :
    ((M.cutLaw r).prod (edgeMeasure (shiftProb
      (bernoulliEdgeProb M.kernel M.kernel_nonneg M.betaCrit)
      (bernoulliEdgeProb (M.cutKernel r) (M.cutKernel_nonneg r) M.betaCrit)))).map
        unionConf = M.criticalLaw := by
  exact unionMeasure_eq_edgeMeasure (fun e => sourceCutProb_le_sourceFullProb M hr e)

/-- The first marginal of the explicit independent shift coupling is exactly
the cutoff critical law. -/
theorem source_fst_law (M : SourceModelData) (r : ℝ) :
    ((M.cutLaw r).prod (edgeMeasure (shiftProb
      (bernoulliEdgeProb M.kernel M.kernel_nonneg M.betaCrit)
      (bernoulliEdgeProb (M.cutKernel r) (M.cutKernel_nonneg r) M.betaCrit)))).map
        Prod.fst = M.cutLaw r := by
  simp

/-- **Per-shape added-mass estimate.** Condition on the finite cutoff cluster
shape `K` and sum over a fresh exit edge. The cluster event and the fresh exit
edge use edges touching `K`; the off-cluster connection uses the complementary
edge block. Thus the independent-product factorization gives at most
`P_ρ(K_ρ = K) q_{xy} G`, with no ghost-avoidance factor on `K`. -/
theorem addedBlockSet_measure_le (π ρ : Sym2 V → unitInterval) (h : ℝ≥0)
    (hρπ : ∀ e, ρ e ≤ π e) (o : V) (G : ℝ≥0∞)
    (hG : ∀ y : V, ghostHits π h y ≤ G) (K : Finset V) (x y : V) (hx : x ∈ K) :
    coupledMeasure π ρ h (addedBlockSet o K x y) ≤
      edgeMeasure ρ {ω : Config V | cluster ω o = (K : Set V)} *
        ENNReal.ofReal ((shiftProb π ρ (s(x, y)) : unitInterval) : ℝ) * G := by
  classical
  set q : Sym2 V → unitInterval := shiftProb π ρ with hq
  set S : Set (Sym2 V) := edgeTouch (K : Set V) with hS
  set AK : Set (Config V) := {ω : Config V | cluster ω o = (K : Set V)} with hAK
  set a : Sym2 V := s(x, y) with ha
  set T : Set ((Config V × Config V) × (V → Prop)) := addedBlockSet o K x y with hT
  have hTmeas : MeasurableSet T := measurableSet_addedBlockSet o K x y
  have hoffmeas : MeasurableSet (offCluster (K : Set V) y) := measurableSet_offCluster _ _
  have hAKmeas : MeasurableSet AK := measurableSet_cluster_eq_finset o K
  have haK : a ∈ S := by
    rw [ha, hS]
    exact ⟨x, Finset.mem_coe.mpr hx, Sym2.mem_mk_left x y⟩
  have haK : a ∈ S := by
    rw [ha, hS]
    exact ⟨x, Finset.mem_coe.mpr hx, Sym2.mem_mk_left x y⟩
  have hifmeas : Measurable fun η : Config V => (if η a then (1 : ℝ≥0∞) else 0) :=
    Measurable.ite (measurableSet_mem a) measurable_const measurable_const
  have hmaster : Measurable fun p : Config V × (V → Prop) =>
      (offCluster (K : Set V) y).indicator (fun _ => (1 : ℝ≥0∞)) p :=
    Measurable.indicator measurable_const hoffmeas
  have hAKm : Measurable fun ω : Config V => AK.indicator (fun _ => (1 : ℝ≥0∞)) ω :=
    Measurable.indicator measurable_const hAKmeas
  have hTind : ∀ (ω η : Config V) (m : V → Prop),
      T.indicator (fun _ => (1 : ℝ≥0∞)) ((ω, η), m) =
        (AK.indicator (fun _ => (1 : ℝ≥0∞)) ω * (if η a then (1 : ℝ≥0∞) else 0)) *
          (offCluster (K : Set V) y).indicator (fun _ => (1 : ℝ≥0∞))
            (unionConf (ω, η), m) := by
    intro ω η m
    change ((({z : (Config V × Config V) × (V → Prop) |
        cluster z.1.1 o = (K : Set V)} ∩ {z | s(x, y) ∈ z.1.2}) ∩
        {z | offCluster (K : Set V) y (unionConf z.1, z.2)}).indicator
        (fun _ => (1 : ℝ≥0∞)) ((ω, η), m)) = _
    rw [indicator_inter_one, indicator_inter_one]
    rfl
  set gfun : Config V → ℝ≥0∞ := fun ω =>
    ∫⁻ η, ∫⁻ m, (offCluster (K : Set V) y).indicator (fun _ => (1 : ℝ≥0∞))
      (unionConf (ω, η), m) ∂(ghostLaw h) ∂(edgeMeasure q) with hgfun
  have hstep1 : coupledMeasure π ρ h T = ∫⁻ z, T.indicator (fun _ => (1 : ℝ≥0∞)) z
      ∂(coupledMeasure π ρ h) := by
    rw [lintegral_indicator hTmeas (fun _ => (1 : ℝ≥0∞)), setLIntegral_one]
  have hTindmeas : Measurable fun z : (Config V × Config V) × (V → Prop) =>
      T.indicator (fun _ => (1 : ℝ≥0∞)) z := Measurable.indicator measurable_const hTmeas
  have hstep2 : ∫⁻ z, T.indicator (fun _ => (1 : ℝ≥0∞)) z ∂(coupledMeasure π ρ h) =
      ∫⁻ ω, ∫⁻ η, ∫⁻ m, T.indicator (fun _ => (1 : ℝ≥0∞)) ((ω, η), m)
        ∂(ghostLaw h) ∂(edgeMeasure q) ∂(edgeMeasure ρ) := by
    rw [lintegral_prod (μ := (edgeMeasure ρ).prod (edgeMeasure q)) (ν := ghostLaw h)
      _ hTindmeas.aemeasurable]
    exact lintegral_prod (μ := edgeMeasure ρ) (ν := edgeMeasure q)
      (f := fun p : Config V × Config V => ∫⁻ m,
        T.indicator (fun _ => (1 : ℝ≥0∞)) ((p.1, p.2), m) ∂(ghostLaw h))
      (Measurable.lintegral_prod_right'
        (hTindmeas.comp (measurable_fst.prodMk measurable_snd))).aemeasurable
  have hstep3 : ∀ ω η : Config V,
      ∫⁻ m, T.indicator (fun _ => (1 : ℝ≥0∞)) ((ω, η), m) ∂(ghostLaw h) =
        (AK.indicator (fun _ => (1 : ℝ≥0∞)) ω * (if η a then (1 : ℝ≥0∞) else 0)) *
          ∫⁻ m, (offCluster (K : Set V) y).indicator (fun _ => (1 : ℝ≥0∞))
            (unionConf (ω, η), m) ∂(ghostLaw h) := by
    intro ω η
    have hm : Measurable fun m : V → Prop =>
        (offCluster (K : Set V) y).indicator (fun _ => (1 : ℝ≥0∞))
          (unionConf (ω, η), m) := hmaster.comp (measurable_const.prodMk measurable_id)
    simp only [hTind]
    rw [lintegral_const_mul _ hm]
  have hstep4 : ∀ ω : Config V,
      ∫⁻ η, (∫⁻ m, T.indicator (fun _ => (1 : ℝ≥0∞)) ((ω, η), m) ∂(ghostLaw h))
          ∂(edgeMeasure q) =
        AK.indicator (fun _ => (1 : ℝ≥0∞)) ω *
          (ENNReal.ofReal ((q a : unitInterval) : ℝ) * gfun ω) := by
    intro ω
    have hoffint : Measurable fun η : Config V =>
        ∫⁻ m, (offCluster (K : Set V) y).indicator (fun _ => (1 : ℝ≥0∞))
          (unionConf (ω, η), m) ∂(ghostLaw h) := measurable_off_integral_eta h (K : Set V) y ω
    have hinvη : ∀ η' η : Config V,
        (∫⁻ m, (offCluster (K : Set V) y).indicator (fun _ => (1 : ℝ≥0∞))
          (unionConf (ω, forceOn ({a} : Set (Sym2 V)) η' η), m) ∂(ghostLaw h)) =
        ∫⁻ m, (offCluster (K : Set V) y).indicator (fun _ => (1 : ℝ≥0∞))
          (unionConf (ω, η), m) ∂(ghostLaw h) := by
      intro η' η
      refine lintegral_congr fun m => ?_
      have hagree : ∀ e, e ∉ S →
          (e ∈ unionConf (ω, forceOn ({a} : Set (Sym2 V)) η' η) ↔ e ∈ unionConf (ω, η)) := by
        intro e he
        have hne : e ≠ a := fun hh => he (hh ▸ haK)
        exact unionConf_forceOn_of_notMem (S := ({a} : Set (Sym2 V)))
          (by intro hh; simp only [Set.mem_singleton_iff] at hh; exact he (hh ▸ haK)) ω η' η
      have hiff := offCluster_congr_conf (K := (K : Set V)) (y := y)
        (θ := unionConf (ω, η)) (θ' := unionConf (ω, forceOn ({a} : Set (Sym2 V)) η' η))
        (G := m) (by rw [← hS]; exact hagree)
      by_cases h4 : (unionConf (ω, η), m) ∈ offCluster (K : Set V) y
      · have h4' : (unionConf (ω, forceOn ({a} : Set (Sym2 V)) η' η), m) ∈
            offCluster (K : Set V) y := hiff.mpr h4
        rw [Set.indicator_of_mem h4, Set.indicator_of_mem h4']
      · have h4' : (unionConf (ω, forceOn ({a} : Set (Sym2 V)) η' η), m) ∉
            offCluster (K : Set V) y := fun hh => h4 (hiff.mp hh)
        rw [Set.indicator_of_notMem h4, Set.indicator_of_notMem h4']
    have hcoord := lintegral_coord_mul q a (f := fun c : Prop => if c then (1 : ℝ≥0∞) else 0)
      hoffint hinvη
    rw [lintegral_coord_true q a] at hcoord
    calc
      ∫⁻ η, (∫⁻ m, T.indicator (fun _ => (1 : ℝ≥0∞)) ((ω, η), m) ∂(ghostLaw h))
          ∂(edgeMeasure q) =
          ∫⁻ η, AK.indicator (fun _ => (1 : ℝ≥0∞)) ω *
            ((if η a then (1 : ℝ≥0∞) else 0) *
              ∫⁻ m, (offCluster (K : Set V) y).indicator (fun _ => (1 : ℝ≥0∞))
                (unionConf (ω, η), m) ∂(ghostLaw h)) ∂(edgeMeasure q) := by
            refine lintegral_congr fun η => ?_
            rw [hstep3 ω η, mul_assoc]
      _ = AK.indicator (fun _ => (1 : ℝ≥0∞)) ω *
          ∫⁻ η, ((if η a then (1 : ℝ≥0∞) else 0) *
            ∫⁻ m, (offCluster (K : Set V) y).indicator (fun _ => (1 : ℝ≥0∞))
              (unionConf (ω, η), m) ∂(ghostLaw h)) ∂(edgeMeasure q) := by
            rw [lintegral_const_mul
              (f := fun η : Config V => (if η a then (1 : ℝ≥0∞) else 0) *
                ∫⁻ m, (offCluster (K : Set V) y).indicator (fun _ => (1 : ℝ≥0∞))
                  (unionConf (ω, η), m) ∂(ghostLaw h))
              (AK.indicator (fun _ => (1 : ℝ≥0∞)) ω) (hifmeas.mul hoffint)]
      _ = AK.indicator (fun _ => (1 : ℝ≥0∞)) ω *
          (ENNReal.ofReal ((q a : unitInterval) : ℝ) * gfun ω) := by
            rw [hcoord]
  have hoffintg : Measurable fun ω : Config V =>
      ∫⁻ η, ∫⁻ m, (offCluster (K : Set V) y).indicator (fun _ => (1 : ℝ≥0∞))
        (unionConf (ω, η), m) ∂(ghostLaw h) ∂(edgeMeasure q) := by
    rw [hq]
    exact measurable_off_integral_omega h (K : Set V) y
  have hgfunblock : Measurable[blockSigma Sᶜ] gfun := by
    refine measurable_blockSigma_compl_of_forget hoffintg ?_
    intro ω ω' hag
    simp only [hgfun]
    have hagree : ∀ η : Config V, ∀ e, e ∉ S →
        (e ∈ unionConf (ω', η) ↔ e ∈ unionConf (ω, η)) := by
      intro η e he
      exact unionConf_congr_of_forget (S := S) (e := e) hag (by rwa [hS] at he)
    refine lintegral_congr fun η => lintegral_congr fun m => ?_
    have hiff := offCluster_congr_conf (K := (K : Set V)) (y := y)
      (θ := unionConf (ω, η)) (θ' := unionConf (ω', η)) (G := m)
      (by rw [← hS]; exact hagree η)
    by_cases h4 : (unionConf (ω, η), m) ∈ offCluster (K : Set V) y
    · have h4' : (unionConf (ω', η), m) ∈ offCluster (K : Set V) y := hiff.mpr h4
      rw [Set.indicator_of_mem h4, Set.indicator_of_mem h4']
    · have h4' : (unionConf (ω', η), m) ∉ offCluster (K : Set V) y :=
        fun hh => h4 (hiff.mp hh)
      rw [Set.indicator_of_notMem h4, Set.indicator_of_notMem h4']
  have hAKblock : Measurable[blockSigma S] (AK.indicator (fun _ => (1 : ℝ≥0∞))) :=
    Measurable.indicator measurable_const (by
      rw [hAK, hS]
      exact measurableSet_cluster_eq_finset_blockSigma o K)
  have hstep5 : ∫⁻ ω, AK.indicator (fun _ => (1 : ℝ≥0∞)) ω *
        (ENNReal.ofReal ((q a : unitInterval) : ℝ) * gfun ω) ∂(edgeMeasure ρ) =
      ENNReal.ofReal ((q a : unitInterval) : ℝ) *
        (edgeMeasure ρ AK * ∫⁻ ω, gfun ω ∂(edgeMeasure ρ)) := by
    have hfac : ∀ ω : Config V, AK.indicator (fun _ => (1 : ℝ≥0∞)) ω *
        (ENNReal.ofReal ((q a : unitInterval) : ℝ) * gfun ω) =
        ENNReal.ofReal ((q a : unitInterval) : ℝ) *
          (AK.indicator (fun _ => (1 : ℝ≥0∞)) ω * gfun ω) := by
      intro ω
      ac_rfl
    simp only [hfac]
    rw [lintegral_const_mul
      (f := fun ω : Config V => AK.indicator (fun _ => (1 : ℝ≥0∞)) ω * gfun ω)
      _ (hAKm.mul hoffintg), lintegral_mul_of_indep_blocks ρ S hAKblock hgfunblock,
      lintegral_indicator hAKmeas (fun _ => (1 : ℝ≥0∞)), setLIntegral_one]
  have hstep6 : ∫⁻ ω, gfun ω ∂(edgeMeasure ρ) ≤ G := by
    have h1 : ∫⁻ ω, gfun ω ∂(edgeMeasure ρ) =
        ∫⁻ p : Config V × Config V,
          ∫⁻ m, (offCluster (K : Set V) y).indicator (fun _ => (1 : ℝ≥0∞))
            (unionConf p, m) ∂(ghostLaw h) ∂((edgeMeasure ρ).prod (edgeMeasure q)) := by
      rw [hgfun]
      exact (lintegral_prod (μ := edgeMeasure ρ) (ν := edgeMeasure q)
        (f := fun p : Config V × Config V =>
          ∫⁻ m, (offCluster (K : Set V) y).indicator (fun _ => (1 : ℝ≥0∞))
            (unionConf p, m) ∂(ghostLaw h))
        (measurable_off_integral_pair h (K : Set V) y).aemeasurable).symm
    have hFmeas : Measurable fun θ : Config V =>
        ∫⁻ m, (offCluster (K : Set V) y).indicator (fun _ => (1 : ℝ≥0∞)) (θ, m)
          ∂(ghostLaw h) := measurable_off_integral_G h (K : Set V) y
    calc
      ∫⁻ ω, gfun ω ∂(edgeMeasure ρ) = _ := h1
      _ = ∫⁻ θ, ∫⁻ m, (offCluster (K : Set V) y).indicator (fun _ => (1 : ℝ≥0∞))
            (θ, m) ∂(ghostLaw h) ∂(edgeMeasure π) := by
          rw [← lintegral_map hFmeas measurable_unionConf, hq,
            unionMeasure_eq_edgeMeasure hρπ]
      _ = ∫⁻ z, (offCluster (K : Set V) y).indicator (fun _ => (1 : ℝ≥0∞)) z
            ∂((edgeMeasure π).prod (ghostLaw h)) :=
          (lintegral_prod (μ := edgeMeasure π) (ν := ghostLaw h)
            (f := fun z : Config V × (V → Prop) =>
              (offCluster (K : Set V) y).indicator (fun _ => (1 : ℝ≥0∞)) z)
            (measurable_off_indicator (K : Set V) y).aemeasurable).symm
      _ ≤ ghostHits π h y := offCluster_integral_le_ghostHits π h (K : Set V) y
      _ ≤ G := hG y
  have hmain : coupledMeasure π ρ h T = ENNReal.ofReal ((q a : unitInterval) : ℝ) *
      (edgeMeasure ρ AK * ∫⁻ ω, gfun ω ∂(edgeMeasure ρ)) := by
    rw [hstep1, hstep2]
    simp only [hstep4]
    exact hstep5
  rw [hT] at hmain
  rw [hmain]
  calc
    ENNReal.ofReal ((q a : unitInterval) : ℝ) *
        (edgeMeasure ρ AK * ∫⁻ ω, gfun ω ∂(edgeMeasure ρ)) ≤
      ENNReal.ofReal ((q a : unitInterval) : ℝ) * (edgeMeasure ρ AK * G) :=
        mul_le_mul' le_rfl (mul_le_mul' le_rfl hstep6)
    _ = edgeMeasure ρ {ω : Config V | cluster ω o = (K : Set V)} *
        ENNReal.ofReal ((shiftProb π ρ (s(x, y)) : unitInterval) : ℝ) * G := by
      rw [hAK, ha, hq]
      ac_rfl

/-- The cutoff-coordinate marginal of the full triple coupling. -/
theorem coupledMeasure_map_cutoff (π ρ : Sym2 V → unitInterval) (h : ℝ≥0) :
    (coupledMeasure π ρ h).map (Prod.fst ∘ Prod.fst) = edgeMeasure ρ := by
  change (((edgeMeasure ρ).prod (edgeMeasure (shiftProb π ρ))).prod (ghostLaw h)).map
    (Prod.fst ∘ Prod.fst) = edgeMeasure ρ
  rw [← Measure.map_map measurable_fst measurable_fst]
  simp

/-- The part of the added ghost event carried by one prescribed finite cutoff
shape. -/
def shapeGhostSet (o : V) (K : Finset V) : Set ((Config V × Config V) × (V → Prop)) :=
  addedGhostSet o ∩ {z | cluster z.1.1 o = (K : Set V)}

/-- Shape-restricted added ghost events are measurable. -/
theorem measurableSet_shapeGhostSet (o : V) (K : Finset V) :
    MeasurableSet (shapeGhostSet (V := V) o K) :=
  (measurableSet_addedGhostSet o).inter
    ((measurableSet_cluster_eq_finset o K).preimage (measurable_fst.comp measurable_fst))

/-- A finite-shape added ghost hit lies in one of the last-exit blocks for that
same shape. -/
theorem shapeGhostSet_subset_union_blocks (o : V) (K : Finset V) :
    shapeGhostSet (V := V) o K ⊆
      ⋃ (x : {x : V // x ∈ K}) (y : V), addedBlockSet o K x.1 y := by
  rintro z ⟨hzadd, hzK⟩
  have hfin : (cluster z.1.1 o).Finite := by
    rw [hzK]
    exact K.finite_toSet
  obtain ⟨K', x, y, -, hx, hzblock⟩ := exists_addedBlock_of_mem hzadd hfin
  have hKK : K' = K := by
    apply Finset.ext
    intro v
    have hcl : cluster z.1.1 o = (K' : Set V) := hzblock.1.1
    rw [← Finset.mem_coe, ← hcl, hzK, Finset.mem_coe]
  subst K'
  exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Set.mem_iUnion.mpr ⟨y, hzblock⟩⟩

omit [Countable V] in
/-- The one-shape fresh-exit sum has exactly the cardinality multiplicity of
possible exit origins in the shape. -/
theorem tsum_addedExitEdges_le (P D G : ℝ≥0∞) (K : Finset V) (q : V → V → ℝ≥0∞)
    (hD : ∀ x : V, (∑' y : V, q x y) ≤ D) :
    (∑' (x : {x : V // x ∈ K}) (y : V), (P * G) * q x.1 y) ≤
      D * ((K.card : ℝ≥0∞) * P) * G := by
  calc
    (∑' (x : {x : V // x ∈ K}) (y : V), (P * G) * q x.1 y) =
        ∑' x : {x : V // x ∈ K}, (P * G) * (∑' y : V, q x.1 y) := by
      refine tsum_congr fun x => ?_
      exact ENNReal.tsum_mul_left
    _ ≤ ∑' _x : {x : V // x ∈ K}, (P * G) * D := by
      refine ENNReal.tsum_le_tsum fun x => ?_
      exact mul_le_mul_right (hD x.1) _
    _ = (K.card : ℝ≥0∞) * (P * G * D) := by
      rw [tsum_fintype, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_coe]
    _ = D * ((K.card : ℝ≥0∞) * P) * G := by ac_rfl

/-- The shape restriction is bounded by the probability of that cutoff shape. -/
theorem shapeGhostSet_le_probability (π ρ : Sym2 V → unitInterval) (h : ℝ≥0)
    (o : V) (K : Finset V) :
    coupledMeasure π ρ h (shapeGhostSet o K) ≤
      edgeMeasure ρ {ω : Config V | cluster ω o = (K : Set V)} := by
  have hA : MeasurableSet {ω : Config V | cluster ω o = (K : Set V)} :=
    measurableSet_cluster_eq_finset o K
  calc
    coupledMeasure π ρ h (shapeGhostSet o K) ≤
        coupledMeasure π ρ h ((fun z => z.1.1) ⁻¹'
          {ω : Config V | cluster ω o = (K : Set V)}) :=
      measure_mono fun _ hz => hz.2
    _ = edgeMeasure ρ {ω : Config V | cluster ω o = (K : Set V)} := by
      change coupledMeasure π ρ h ((Prod.fst ∘ Prod.fst) ⁻¹'
        {ω : Config V | cluster ω o = (K : Set V)}) = _
      rw [← Measure.map_apply (measurable_fst.comp measurable_fst) hA,
        coupledMeasure_map_cutoff]

/-- The last-exit bound for one fixed cutoff shape. -/
theorem shapeGhostSet_le_exitBound (π ρ : Sym2 V → unitInterval) (h : ℝ≥0)
    (hρπ : ∀ e, ρ e ≤ π e) (o : V) (D G : ℝ≥0∞)
    (hD : ∀ x : V, (∑' y : V,
      ENNReal.ofReal ((shiftProb π ρ (s(x, y)) : unitInterval) : ℝ)) ≤ D)
    (hG : ∀ y : V, ghostHits π h y ≤ G) (K : Finset V) :
    coupledMeasure π ρ h (shapeGhostSet o K) ≤
      D * ((K.card : ℝ≥0∞) *
        edgeMeasure ρ {ω : Config V | cluster ω o = (K : Set V)}) * G := by
  let P : ℝ≥0∞ := edgeMeasure ρ {ω : Config V | cluster ω o = (K : Set V)}
  let q : V → V → ℝ≥0∞ := fun x y =>
    ENNReal.ofReal ((shiftProb π ρ (s(x, y)) : unitInterval) : ℝ)
  calc
    coupledMeasure π ρ h (shapeGhostSet o K) ≤
        coupledMeasure π ρ h (⋃ (x : {x : V // x ∈ K}) (y : V),
          addedBlockSet o K x.1 y) := measure_mono (shapeGhostSet_subset_union_blocks o K)
    _ ≤ ∑' x : {x : V // x ∈ K}, coupledMeasure π ρ h
        (⋃ y : V, addedBlockSet o K x.1 y) := measure_iUnion_le _
    _ ≤ ∑' (x : {x : V // x ∈ K}) (y : V),
        coupledMeasure π ρ h (addedBlockSet o K x.1 y) :=
      ENNReal.tsum_le_tsum fun _ => measure_iUnion_le _
    _ ≤ ∑' (x : {x : V // x ∈ K}) (y : V), (P * G) * q x.1 y := by
      refine ENNReal.tsum_le_tsum fun x => ENNReal.tsum_le_tsum fun y => ?_
      calc
        coupledMeasure π ρ h (addedBlockSet o K x.1 y) ≤
            edgeMeasure ρ {ω : Config V | cluster ω o = (K : Set V)} * q x.1 y * G :=
          addedBlockSet_measure_le π ρ h hρπ o G hG K x.1 y x.2
        _ = (P * G) * q x.1 y := by
          simp only [P, q]
          ac_rfl
    _ ≤ D * ((K.card : ℝ≥0∞) * P) * G := tsum_addedExitEdges_le P D G K q hD

/-- The capped coefficient multiplying a cutoff cluster shape in the added-mass
estimate. -/
def cappedClusterMass (D G : ℝ≥0∞) (ω : Config V) (o : V) : ℝ≥0∞ :=
  min 1 (D * clusterVol ω o * G)

/-- Measurability of the capped cluster-mass coefficient. -/
theorem measurable_cappedClusterMass (D G : ℝ≥0∞) (o : V) :
    Measurable fun ω : Config V => cappedClusterMass D G ω o := by
  exact measurable_const.min
    ((measurable_const.mul (measurable_clusterVol o)).mul measurable_const)

/-- **Finite-shape identity for the capped mass.** On the almost-sure event of a
finite cutoff cluster, integrating the capped mass is the same as summing, over
all finite shapes, the minimum of the shape probability and its last-exit bound. -/
theorem lintegral_cappedClusterMass_eq_tsum (ρ : Sym2 V → unitInterval) (o : V)
    (D G : ℝ≥0∞) (hfin : ∀ᵐ ω ∂(edgeMeasure ρ), clusterVol ω o ≠ ⊤) :
    (∫⁻ ω, cappedClusterMass D G ω o ∂(edgeMeasure ρ)) =
      ∑' K : Finset V,
        min (edgeMeasure ρ {ω : Config V | cluster ω o = (K : Set V)})
          (D * ((K.card : ℝ≥0∞) *
            edgeMeasure ρ {ω : Config V | cluster ω o = (K : Set V)}) * G) := by
  classical
  have hpoint : ∀ᵐ ω ∂(edgeMeasure ρ), cappedClusterMass D G ω o =
      ∑' K : Finset V, if cluster ω o = (K : Set V) then
        min 1 (D * (K.card : ℝ≥0∞) * G) else 0 := by
    filter_upwards [hfin] with ω hω
    have hset : (cluster ω o).Finite := by
      by_contra hinf
      exact hω ((clusterVol_eq_top_iff ω o).mpr hinf)
    have hK : cluster ω o = ((hset.toFinset : Finset V) : Set V) := by
      rw [hset.coe_toFinset]
    rw [tsum_eq_single hset.toFinset]
    · rw [ite_eq_left hK, cappedClusterMass]
      have hvol : clusterVol ω o = (hset.toFinset.card : ℝ≥0∞) := by
        rw [clusterVol_eq_encard, hset.encard_eq_coe_toFinset_card]
        norm_cast
      rw [hvol]
    · intro K hKne
      rw [ite_eq_right]
      intro hcontra
      refine hKne (Finset.ext fun v => ?_)
      have hmem : v ∈ (K : Set V) ↔ v ∈ (hset.toFinset : Set V) := by
        rw [← hcontra, hset.coe_toFinset]
      simpa using hmem
  calc
    (∫⁻ ω, cappedClusterMass D G ω o ∂(edgeMeasure ρ)) =
        ∫⁻ ω, ∑' K : Finset V, if cluster ω o = (K : Set V) then
          min 1 (D * (K.card : ℝ≥0∞) * G) else 0 ∂(edgeMeasure ρ) :=
      lintegral_congr_ae hpoint
    _ = ∑' K : Finset V, ∫⁻ ω, (if cluster ω o = (K : Set V) then
          min 1 (D * (K.card : ℝ≥0∞) * G) else 0) ∂(edgeMeasure ρ) := by
      refine lintegral_tsum fun K => ?_
      exact (Measurable.ite (measurableSet_cluster_eq_finset o K)
        measurable_const measurable_const).aemeasurable
    _ = ∑' K : Finset V,
        edgeMeasure ρ {ω : Config V | cluster ω o = (K : Set V)} *
          min 1 (D * (K.card : ℝ≥0∞) * G) := by
      refine tsum_congr fun K => ?_
      have hind : (fun ω : Config V => if cluster ω o = (K : Set V) then
          min 1 (D * (K.card : ℝ≥0∞) * G) else 0) =
          {ω : Config V | cluster ω o = (K : Set V)}.indicator
            (fun _ => min 1 (D * (K.card : ℝ≥0∞) * G)) := by
        funext ω
        by_cases hω : cluster ω o = (K : Set V) <;> simp [hω]
      rw [hind, lintegral_indicator (measurableSet_cluster_eq_finset o K), setLIntegral_const]
      ac_rfl
    _ = ∑' K : Finset V,
        min (edgeMeasure ρ {ω : Config V | cluster ω o = (K : Set V)})
          (D * ((K.card : ℝ≥0∞) *
            edgeMeasure ρ {ω : Config V | cluster ω o = (K : Set V)}) * G) := by
      refine tsum_congr fun K => ?_
      let P : ℝ≥0∞ := edgeMeasure ρ {ω : Config V | cluster ω o = (K : Set V)}
      calc
        P * min 1 (D * (K.card : ℝ≥0∞) * G) =
            min P (P * (D * (K.card : ℝ≥0∞) * G)) := by
          simpa using (min_mul_mul_left P 1 (D * (K.card : ℝ≥0∞) * G)).symm
        _ = min P (D * ((K.card : ℝ≥0∞) * P) * G) := by
          congr 1
          ac_rfl

/-- **Capped added-mass ghost estimate in the genuine shift coupling.** The
cap is taken shape by shape before integrating, so no finite first cutoff moment
is required. `hfin` is only the almost-sure finiteness needed to exhaust the
coupling by finite cutoff shapes. -/
theorem coupledMeasure_addedGhostSet_le_lintegral_cappedClusterMass
    (π ρ : Sym2 V → unitInterval) (h : ℝ≥0) (hρπ : ∀ e, ρ e ≤ π e) (o : V)
    (D G : ℝ≥0∞)
    (hD : ∀ x : V, (∑' y : V,
      ENNReal.ofReal ((shiftProb π ρ (s(x, y)) : unitInterval) : ℝ)) ≤ D)
    (hG : ∀ y : V, ghostHits π h y ≤ G)
    (hfin : ∀ᵐ ω ∂(edgeMeasure ρ), clusterVol ω o ≠ ⊤) :
    coupledMeasure π ρ h (addedGhostSet o) ≤
      ∫⁻ ω, cappedClusterMass D G ω o ∂(edgeMeasure ρ) := by
  let T : Set ((Config V × Config V) × (V → Prop)) :=
    {z | clusterVol z.1.1 o = ⊤}
  have hnull : coupledMeasure π ρ h T = 0 := by
    have hzero : edgeMeasure ρ {ω : Config V | clusterVol ω o = ⊤} = 0 := by
      simpa only [not_not] using ae_iff.mp hfin
    have htop : MeasurableSet {ω : Config V | clusterVol ω o = ⊤} :=
      measurable_clusterVol o (measurableSet_singleton ⊤)
    calc
      coupledMeasure π ρ h T = edgeMeasure ρ {ω : Config V | clusterVol ω o = ⊤} := by
        change coupledMeasure π ρ h ((Prod.fst ∘ Prod.fst) ⁻¹'
          {ω : Config V | clusterVol ω o = ⊤}) = _
        rw [← Measure.map_apply (measurable_fst.comp measurable_fst) htop,
          coupledMeasure_map_cutoff]
      _ = 0 := hzero
  have hsub : addedGhostSet (V := V) o ⊆ (⋃ K : Finset V, shapeGhostSet o K) ∪ T := by
    intro z hz
    by_cases htop : clusterVol z.1.1 o = ⊤
    · exact Or.inr htop
    · apply Or.inl
      have hset : (cluster z.1.1 o).Finite := by
        by_contra hinf
        exact htop ((clusterVol_eq_top_iff z.1.1 o).mpr hinf)
      refine Set.mem_iUnion.mpr ⟨hset.toFinset, ?_⟩
      exact ⟨hz, hset.coe_toFinset.symm⟩
  calc
    coupledMeasure π ρ h (addedGhostSet o) ≤
        coupledMeasure π ρ h ((⋃ K : Finset V, shapeGhostSet o K) ∪ T) := measure_mono hsub
    _ ≤ coupledMeasure π ρ h (⋃ K : Finset V, shapeGhostSet o K) +
        coupledMeasure π ρ h T := measure_union_le _ _
    _ = coupledMeasure π ρ h (⋃ K : Finset V, shapeGhostSet o K) := by rw [hnull, add_zero]
    _ ≤ ∑' K : Finset V, coupledMeasure π ρ h (shapeGhostSet o K) := measure_iUnion_le _
    _ ≤ ∑' K : Finset V,
        min (edgeMeasure ρ {ω : Config V | cluster ω o = (K : Set V)})
          (D * ((K.card : ℝ≥0∞) *
            edgeMeasure ρ {ω : Config V | cluster ω o = (K : Set V)}) * G) := by
      refine ENNReal.tsum_le_tsum fun K => ?_
      exact le_min (shapeGhostSet_le_probability π ρ h o K)
        (shapeGhostSet_le_exitBound π ρ h hρπ o D G hD hG K)
    _ = ∫⁻ ω, cappedClusterMass D G ω o ∂(edgeMeasure ρ) :=
      (lintegral_cappedClusterMass_eq_tsum ρ o D G hfin).symm

/-- The capped added-mass estimate specialized to the actual source-model
cutoff and uncut edge laws. The standard coupling's two configuration marginals
are `M.cutLaw r` and `M.criticalLaw`, as proved by `source_fst_law` and
`source_union_law`. -/
theorem source_addedGhostSet_le (M : SourceModelData) {r : ℝ} (hr : 0 < r)
    (h : ℝ≥0) (D G : ℝ≥0∞)
    (hD : ∀ x : M.V, (∑' y : M.V, ENNReal.ofReal ((shiftProb
      (bernoulliEdgeProb M.kernel M.kernel_nonneg M.betaCrit)
      (bernoulliEdgeProb (M.cutKernel r) (M.cutKernel_nonneg r) M.betaCrit)
      (s(x, y)) : unitInterval) : ℝ)) ≤ D)
    (hG : ∀ y : M.V, ghostHits
      (bernoulliEdgeProb M.kernel M.kernel_nonneg M.betaCrit) h y ≤ G)
    (hfin : ∀ᵐ ω ∂(M.cutLaw r), clusterVol ω (0 : M.V) ≠ ⊤) :
    coupledMeasure (bernoulliEdgeProb M.kernel M.kernel_nonneg M.betaCrit)
      (bernoulliEdgeProb (M.cutKernel r) (M.cutKernel_nonneg r) M.betaCrit) h
      (addedGhostSet (0 : M.V)) ≤ ∫⁻ ω, cappedClusterMass D G ω (0 : M.V) ∂(M.cutLaw r) := by
  exact coupledMeasure_addedGhostSet_le_lintegral_cappedClusterMass _ _ _
    (fun e => sourceCutProb_le_sourceFullProb M hr e) (0 : M.V) D G hD hG hfin

/-- The vertices added to the origin cluster by the fresh-edge layer. -/
def addedVertices (p : Config V × Config V) (o : V) : Set V :=
  cluster (unionConf p) o \ cluster p.1 o

/-- Extended cardinality of the added vertices. -/
def addedClusterVol (p : Config V × Config V) (o : V) : ℝ≥0∞ :=
  ((addedVertices p o).encard : ℕ∞)

/-- Added-cardinality as the explicit sum of vertex indicators. -/
theorem addedClusterVol_eq_tsum (p : Config V × Config V) (o : V) :
    addedClusterVol p o = ∑' v : V, if v ∈ addedVertices p o then (1 : ℝ≥0∞) else 0 := by
  rw [addedClusterVol]
  change ((addedVertices p o).encard : ℕ∞) =
    ∑' v : V, (addedVertices p o).indicator (fun _ => (1 : ℝ≥0∞)) v
  exact (tsum_indicator_eq_encard (addedVertices p o)).symm

/-- The added cardinality is measurable on the pair of bond configurations. -/
theorem measurable_addedClusterVol (o : V) : Measurable fun p : Config V × Config V =>
    addedClusterVol p o := by
  have hfull (v : V) : MeasurableSet {p : Config V × Config V |
      v ∈ cluster (unionConf p) o} :=
    (measurableSet_cluster_mem o v).preimage measurable_unionConf
  have hcut (v : V) : MeasurableSet {p : Config V × Config V | v ∈ cluster p.1 o} :=
    (measurableSet_cluster_mem o v).preimage measurable_fst
  have heq : (fun p : Config V × Config V => addedClusterVol p o) = fun p =>
      ∑' v : V, {p : Config V × Config V | v ∈ addedVertices p o}.indicator
        (fun _ => (1 : ℝ≥0∞)) p := by
    funext p
    rw [addedClusterVol_eq_tsum]
    refine tsum_congr fun v => ?_
    by_cases hv : v ∈ addedVertices p o <;> simp [hv]
  rw [heq]
  refine Measurable.tsum fun v => ?_
  exact Measurable.indicator measurable_const ((hfull v).inter (hcut v).compl)

omit [Countable V] in
/-- If a set has at least `n` elements, its ghost-avoidance product is at most
`ghostW h ^ n`. The argument uses a finite subset of cardinality `n`, hence also
works when the original set is infinite. -/
theorem tprod_ghostW_le_of_card_le (h : ℝ≥0) {A : Set V} {n : ℕ}
    (hn : (n : ℕ∞) ≤ A.encard) :
    (∏' _ : A, ghostW h) ≤ ghostW h ^ n := by
  classical
  have hn' : (n : ℕ∞) ≤ (Set.univ : Set A).encard := by
    rw [Set.encard_univ]
    exact hn
  obtain ⟨t : Set A, -, ht⟩ := Set.exists_subset_encard_eq hn'
  have htfin : t.Finite := by
    apply Set.finite_of_encard_le_coe (k := n)
    rw [ht]
  rw [ENNReal.tprod_eq_iInf_prod (fun _ => ghostW_le_one h)]
  calc
    (⨅ s : Finset A, ∏ _i ∈ s, ghostW h) ≤ ∏ _i ∈ htfin.toFinset, ghostW h :=
      iInf_le _ htfin.toFinset
    _ = ghostW h ^ htfin.toFinset.card := Finset.prod_const _
    _ = ghostW h ^ n := by
      rw [htfin.encard_eq_coe_toFinset_card] at ht
      have hc : htfin.toFinset.card = n := by exact_mod_cast ht
      rw [hc]

/-- **Exact ghost-section form of the natural added-mass tail bound.** At mass
at least `n`, the conditional ghost-hit probability is at least
`1 - ghostW h ^ n`. Tonelli therefore bounds the pair-law tail by the coupled
added ghost probability. -/
theorem mul_addedClusterVol_tail_le_addedGhost (π ρ : Sym2 V → unitInterval)
    (h : ℝ≥0) (o : V) (n : ℕ) :
    (1 - ghostW h ^ n) *
        ((edgeMeasure ρ).prod (edgeMeasure (shiftProb π ρ)))
          {p : Config V × Config V | (n : ℝ≥0∞) ≤ addedClusterVol p o} ≤
      coupledMeasure π ρ h (addedGhostSet o) := by
  let μ : Measure (Config V × Config V) := (edgeMeasure ρ).prod (edgeMeasure (shiftProb π ρ))
  let T : Set (Config V × Config V) :=
    {p : Config V × Config V | (n : ℝ≥0∞) ≤ addedClusterVol p o}
  have hT : MeasurableSet T := measurableSet_le measurable_const (measurable_addedClusterVol o)
  have hpoint : ∀ p : Config V × Config V,
      T.indicator (fun _ => (1 - ghostW h ^ n)) p ≤
        (ghostLaw h) (Prod.mk p ⁻¹' addedGhostSet o) := by
    intro p
    by_cases hp : p ∈ T
    · rw [Set.indicator_of_mem hp]
      change (n : ℝ≥0∞) ≤ addedClusterVol p o at hp
      have hn : (n : ℕ∞) ≤ (addedVertices p o).encard := by
        apply ENat.toENNReal_le.mp
        simpa only [addedClusterVol, ENat.toENNReal_coe] using hp
      have hsec : Prod.mk p ⁻¹' addedGhostSet o =
          {m : V → Prop | ∃ v ∈ addedVertices p o, m v} := by
        ext m
        rfl
      rw [hsec, ghostLaw_hits]
      exact tsub_le_tsub_left (tprod_ghostW_le_of_card_le h hn) 1
    · rw [Set.indicator_of_notMem hp]
      exact zero_le
  calc
    (1 - ghostW h ^ n) * μ T = ∫⁻ p, T.indicator (fun _ => (1 - ghostW h ^ n)) p ∂μ := by
      rw [lintegral_indicator hT, setLIntegral_const, mul_comm]
    _ ≤ ∫⁻ p, (ghostLaw h) (Prod.mk p ⁻¹' addedGhostSet o) ∂μ :=
      lintegral_mono hpoint
    _ = (μ.prod (ghostLaw h)) (addedGhostSet o) :=
      (Measure.prod_apply (measurableSet_addedGhostSet o)).symm
    _ = coupledMeasure π ρ h (addedGhostSet o) := rfl

/-- **Natural-threshold added-mass estimate in the standard coupling.** The
left side is the tail of `|K(ω ∪ η) \ K(ω)|`; the right side is the exact capped
cutoff-mass integral. This is the coupling/probability component needed before
the regular-variation and scale identifications in (I.5.49)--(I.5.51). -/
theorem mul_addedClusterVol_tail_le_cappedClusterMass
    (π ρ : Sym2 V → unitInterval) (h : ℝ≥0) (hρπ : ∀ e, ρ e ≤ π e) (o : V)
    (n : ℕ) (D G : ℝ≥0∞)
    (hD : ∀ x : V, (∑' y : V,
      ENNReal.ofReal ((shiftProb π ρ (s(x, y)) : unitInterval) : ℝ)) ≤ D)
    (hG : ∀ y : V, ghostHits π h y ≤ G)
    (hfin : ∀ᵐ ω ∂(edgeMeasure ρ), clusterVol ω o ≠ ⊤) :
    (1 - ghostW h ^ n) *
        ((edgeMeasure ρ).prod (edgeMeasure (shiftProb π ρ)))
          {p : Config V × Config V | (n : ℝ≥0∞) ≤ addedClusterVol p o} ≤
      ∫⁻ ω, cappedClusterMass D G ω o ∂(edgeMeasure ρ) :=
  (mul_addedClusterVol_tail_le_addedGhost π ρ h o n).trans
    (coupledMeasure_addedGhostSet_le_lintegral_cappedClusterMass
      π ρ h hρπ o D G hD hG hfin)

/-- The natural-threshold added-mass tail estimate at the actual source-model
cutoff law. -/
theorem source_mul_addedClusterVol_tail_le (M : SourceModelData) {r : ℝ} (hr : 0 < r)
    (h : ℝ≥0) (n : ℕ) (D G : ℝ≥0∞)
    (hD : ∀ x : M.V, (∑' y : M.V, ENNReal.ofReal ((shiftProb
      (bernoulliEdgeProb M.kernel M.kernel_nonneg M.betaCrit)
      (bernoulliEdgeProb (M.cutKernel r) (M.cutKernel_nonneg r) M.betaCrit)
      (s(x, y)) : unitInterval) : ℝ)) ≤ D)
    (hG : ∀ y : M.V, ghostHits
      (bernoulliEdgeProb M.kernel M.kernel_nonneg M.betaCrit) h y ≤ G)
    (hfin : ∀ᵐ ω ∂(M.cutLaw r), clusterVol ω (0 : M.V) ≠ ⊤) :
    (1 - ghostW h ^ n) *
        ((M.cutLaw r).prod (edgeMeasure (shiftProb
          (bernoulliEdgeProb M.kernel M.kernel_nonneg M.betaCrit)
          (bernoulliEdgeProb (M.cutKernel r) (M.cutKernel_nonneg r) M.betaCrit))))
          {p : Config M.V × Config M.V | (n : ℝ≥0∞) ≤ addedClusterVol p (0 : M.V)} ≤
      ∫⁻ ω, cappedClusterMass D G ω (0 : M.V) ∂(M.cutLaw r) := by
  exact mul_addedClusterVol_tail_le_cappedClusterMass _ _ _
    (fun e => sourceCutProb_le_sourceFullProb M hr e) (0 : M.V) n D G hD hG hfin

/-- **Real-threshold form of the source-model added-mass estimate.** The literal
real event `t ≤ |K₂ \ K₁|` is contained in the natural-threshold event at
`Nat.ceil t`; no truncation or finite-window replacement is made. -/
theorem source_mul_addedClusterVol_realTail_le (M : SourceModelData) {r : ℝ} (hr : 0 < r)
    (h : ℝ≥0) (t : ℝ) (D G : ℝ≥0∞)
    (hD : ∀ x : M.V, (∑' y : M.V, ENNReal.ofReal ((shiftProb
      (bernoulliEdgeProb M.kernel M.kernel_nonneg M.betaCrit)
      (bernoulliEdgeProb (M.cutKernel r) (M.cutKernel_nonneg r) M.betaCrit)
      (s(x, y)) : unitInterval) : ℝ)) ≤ D)
    (hG : ∀ y : M.V, ghostHits
      (bernoulliEdgeProb M.kernel M.kernel_nonneg M.betaCrit) h y ≤ G)
    (hfin : ∀ᵐ ω ∂(M.cutLaw r), clusterVol ω (0 : M.V) ≠ ⊤) :
    (1 - ghostW h ^ Nat.ceil t) *
        ((M.cutLaw r).prod (edgeMeasure (shiftProb
          (bernoulliEdgeProb M.kernel M.kernel_nonneg M.betaCrit)
          (bernoulliEdgeProb (M.cutKernel r) (M.cutKernel_nonneg r) M.betaCrit))))
          {p : Config M.V × Config M.V |
            ENNReal.ofReal t ≤ addedClusterVol p (0 : M.V)} ≤
      ∫⁻ ω, cappedClusterMass D G ω (0 : M.V) ∂(M.cutLaw r) := by
  let μ : Measure (Config M.V × Config M.V) :=
    (M.cutLaw r).prod (edgeMeasure (shiftProb
      (bernoulliEdgeProb M.kernel M.kernel_nonneg M.betaCrit)
      (bernoulliEdgeProb (M.cutKernel r) (M.cutKernel_nonneg r) M.betaCrit)))
  have hsub : {p : Config M.V × Config M.V | ENNReal.ofReal t ≤ addedClusterVol p (0 : M.V)} ⊆
      {p : Config M.V × Config M.V | (Nat.ceil t : ℝ≥0∞) ≤ addedClusterVol p (0 : M.V)} := by
    intro p hp
    change ENNReal.ofReal t ≤ ((addedVertices p (0 : M.V)).encard : ℕ∞) at hp
    change (Nat.ceil t : ℝ≥0∞) ≤ ((addedVertices p (0 : M.V)).encard : ℕ∞)
    rcases eq_or_ne (addedVertices p (0 : M.V)).encard (⊤ : ℕ∞) with htop | hne
    · simp [htop]
    · obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hne
      rw [← hm] at hp ⊢
      have hreal : t ≤ (m : ℝ) := ENNReal.ofReal_le_natCast.mp hp
      have hceil : Nat.ceil t ≤ m := Nat.ceil_le.mpr hreal
      rw [← ENat.toENNReal_coe (Nat.ceil t)]
      exact ENat.toENNReal_le.mpr (ENat.natCast_le_natCast.mpr hceil)
  calc
    (1 - ghostW h ^ Nat.ceil t) * μ
        {p : Config M.V × Config M.V | ENNReal.ofReal t ≤ addedClusterVol p (0 : M.V)} ≤
      (1 - ghostW h ^ Nat.ceil t) * μ
        {p : Config M.V × Config M.V | (Nat.ceil t : ℝ≥0∞) ≤ addedClusterVol p (0 : M.V)} :=
      mul_le_mul' le_rfl (measure_mono hsub)
    _ ≤ ∫⁻ ω, cappedClusterMass D G ω (0 : M.V) ∂(M.cutLaw r) :=
      source_mul_addedClusterVol_tail_le M hr h (Nat.ceil t) D G hD hG hfin

end AddedMass
end I532
end Orchestration
end CriticalLRP
end PercLib

end
