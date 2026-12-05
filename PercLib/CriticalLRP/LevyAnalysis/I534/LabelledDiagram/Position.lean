/-
Integrated from member packet `smx9fpg1a/m7` after coordinator source review
and independent strict compilation. The full member-relative source mapping is
retained in this batch's integration documentation. This is PARTIAL support,
not a FULL numbered-row promotion.
-/
module

public import PercLib.CriticalLRP.LevyAnalysis.I534.LabelledDiagram.Basic

/-!
# Labelled source trees and source-rooted Riesz diagrams

This file proves the Tonelli/recursion bridge between source-labelled diagrams and
their independent leaf-position form.  It retains every source label and the
root-parent Green edge.  The final estimate is for the actual non-plane source
class of (I.1.11), not for a plane-tree superset.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal BigOperators

namespace PercLib.CriticalLRP.Orchestration.I534Canonical

open PercLib.CriticalLRP.Orchestration
open PercLib.CriticalLRP.TreeExpansion

variable {E : Type*} [MeasurableSpace E]

/-- Joint measurability of the extended-real Riesz kernel. -/
theorem measurable_rieszKernel_pair
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    (β : ℝ) : Measurable (fun z : E × E => I534.rieszKernel β z.1 z.2) := by
  simp only [I534.rieszKernel]
  fun_prop

/-- The leaf-position weight is jointly measurable in all leaf positions and the
parent position.  This is the hypothesis needed for the subsequent Tonelli splits. -/
theorem measurable_posSubtreeWeight {α : Type*}
    (μ : Measure E) [SigmaFinite μ] (G : E → E → ℝ≥0∞) (f : E → ℝ≥0∞)
    (hG : Measurable (fun z : E × E => G z.1 z.2)) (hf : Measurable f) :
    ∀ t : RTree α,
      Measurable (fun z : (RTree.LeafPos t → E) × E =>
        posSubtreeWeight μ G f t z.1 z.2) := by
  intro t
  induction t with
  | leaf a =>
      simp only [posSubtreeWeight]
      apply Measurable.mul
      · simpa only [Function.comp_def] using
          hG.comp (f := fun z : (RTree.LeafPos (.leaf a) → E) × E =>
            (z.2, z.1 PUnit.unit)) (by fun_prop)
      · exact hf.comp (by fun_prop)
  | node l r ihl ihr =>
      simp only [posSubtreeWeight]
      apply Measurable.lintegral_prod_right
      apply Measurable.mul
      · apply Measurable.mul
        · simpa only [Function.comp_def] using
            hG.comp (f := fun z : (((RTree.LeafPos (.node l r) → E) × E) × E) =>
              (z.1.2, z.2)) (by fun_prop)
        · simpa only [Function.comp_def] using
            ihl.comp (f := fun z : (((RTree.LeafPos (.node l r) → E) × E) × E) =>
              ((fun q => z.1.1 (Sum.inl q)), z.2)) (by fun_prop)
      · simpa only [Function.comp_def] using
          ihr.comp (f := fun z : (((RTree.LeafPos (.node l r) → E) × E) × E) =>
            ((fun q => z.1.1 (Sum.inr q)), z.2)) (by fun_prop)


/-- The one-leaf leaf-position integral is the literal Green/test integral. -/
theorem posTreeIntegral_leaf {α : Type*} (μ : Measure E) [SigmaFinite μ]
    (G : E → E → ℝ≥0∞) (f : E → ℝ≥0∞)
    (hG : Measurable (fun z : E × E => G z.1 z.2)) (hf : Measurable f)
    (a : α) (v : E) :
    posTreeIntegral μ G f (.leaf a) v = ∫⁻ x, G v x * f x ∂μ := by
  have hmp := measurePreserving_piUnique (fun _ : PUnit => μ)
  have hGv : Measurable (fun x => G v x) :=
    hG.comp (f := fun x => (v, x)) (by fun_prop)
  have hcomp := hmp.lintegral_comp (f := fun x => G v x * f x) (hGv.mul hf)
  change (∫⁻ y : PUnit → E, G v (y PUnit.unit) * f (y PUnit.unit)
    ∂Measure.pi (fun _ : PUnit => μ)) = _
  simpa only [MeasurableEquiv.piUnique_apply, Function.comp_def,
    PUnit.default_eq_unit] using hcomp

/-- Tonelli at a binary node: independent leaf-position variables split into the
left and right product measures, with no measurability or finiteness assumption on
the tree itself. -/
theorem posTreeIntegral_node {α : Type*} (μ : Measure E) [SigmaFinite μ]
    (G : E → E → ℝ≥0∞) (f : E → ℝ≥0∞)
    (hG : Measurable (fun z : E × E => G z.1 z.2)) (hf : Measurable f)
    (l r : RTree α) (v : E) :
    posTreeIntegral μ G f (.node l r) v =
      ∫⁻ w, G v w * (posTreeIntegral μ G f l w * posTreeIntegral μ G f r w) ∂μ := by
  let F : (((RTree.LeafPos l → E) × (RTree.LeafPos r → E)) × E) → ℝ≥0∞ :=
    fun z => G v z.2 * posSubtreeWeight μ G f l z.1.1 z.2 *
      posSubtreeWeight μ G f r z.1.2 z.2
  have hWl : Measurable (fun z : (((RTree.LeafPos l → E) ×
      (RTree.LeafPos r → E)) × E) => posSubtreeWeight μ G f l z.1.1 z.2) :=
    (measurable_posSubtreeWeight μ G f hG hf l).comp
      (f := fun z : (((RTree.LeafPos l → E) × (RTree.LeafPos r → E)) × E) =>
        (z.1.1, z.2)) (by fun_prop)
  have hWr : Measurable (fun z : (((RTree.LeafPos l → E) ×
      (RTree.LeafPos r → E)) × E) => posSubtreeWeight μ G f r z.1.2 z.2) :=
    (measurable_posSubtreeWeight μ G f hG hf r).comp
      (f := fun z : (((RTree.LeafPos l → E) × (RTree.LeafPos r → E)) × E) =>
        (z.1.2, z.2)) (by fun_prop)
  have hGv : Measurable (fun z : (((RTree.LeafPos l → E) ×
      (RTree.LeafPos r → E)) × E) => G v z.2) :=
    hG.comp (f := fun z : (((RTree.LeafPos l → E) ×
      (RTree.LeafPos r → E)) × E) => (v, z.2)) (by fun_prop)
  have hF : Measurable F := by
    convert (hGv.mul hWl).mul hWr using 1
  have hmp := measurePreserving_sumPiEquivProdPi
    (fun _ : RTree.LeafPos l ⊕ RTree.LeafPos r => μ)
  have hcomp := hmp.lintegral_comp_emb
    (MeasurableEquiv.sumPiEquivProdPi
      (fun _ : RTree.LeafPos l ⊕ RTree.LeafPos r => E)).measurableEmbedding
    (fun p : (RTree.LeafPos l → E) × (RTree.LeafPos r → E) =>
      ∫⁻ w, G v w * posSubtreeWeight μ G f l p.1 w *
        posSubtreeWeight μ G f r p.2 w ∂μ)
  calc
    posTreeIntegral μ G f (.node l r) v =
        ∫⁻ p : (RTree.LeafPos l → E) × (RTree.LeafPos r → E),
          (∫⁻ w, F (p, w) ∂μ) ∂((Measure.pi (fun _ : RTree.LeafPos l => μ)).prod
            (Measure.pi (fun _ : RTree.LeafPos r => μ))) := by
      change (∫⁻ y : RTree.LeafPos l ⊕ RTree.LeafPos r → E,
        ∫⁻ w, G v w * posSubtreeWeight μ G f l (fun q => y (Sum.inl q)) w *
          posSubtreeWeight μ G f r (fun q => y (Sum.inr q)) w ∂μ
        ∂Measure.pi (fun _ : RTree.LeafPos l ⊕ RTree.LeafPos r => μ)) = _
      simpa only [F, Function.comp_def, MeasurableEquiv.coe_sumPiEquivProdPi,
        Equiv.sumPiEquivProdPi_apply] using hcomp
    _ = ∫⁻ z, F z ∂((Measure.pi (fun _ : RTree.LeafPos l => μ)).prod
          (Measure.pi (fun _ : RTree.LeafPos r => μ))).prod μ :=
      (lintegral_prod F hF.aemeasurable).symm
    _ = ∫⁻ w, (∫⁻ p : (RTree.LeafPos l → E) × (RTree.LeafPos r → E),
          F (p, w) ∂((Measure.pi (fun _ : RTree.LeafPos l => μ)).prod
            (Measure.pi (fun _ : RTree.LeafPos r => μ)))) ∂μ :=
      lintegral_prod_symm F hF.aemeasurable
    _ = ∫⁻ w, G v w * (posTreeIntegral μ G f l w * posTreeIntegral μ G f r w) ∂μ := by
      apply lintegral_congr
      intro w
      have hL : Measurable (fun y : RTree.LeafPos l → E =>
          posSubtreeWeight μ G f l y w) :=
        (measurable_posSubtreeWeight μ G f hG hf l).comp
          (f := fun y => (y, w)) (by fun_prop)
      have hR : Measurable (fun y : RTree.LeafPos r → E =>
          posSubtreeWeight μ G f r y w) :=
        (measurable_posSubtreeWeight μ G f hG hf r).comp
          (f := fun y => (y, w)) (by fun_prop)
      have hGL : Measurable (fun y : RTree.LeafPos l → E =>
          G v w * posSubtreeWeight μ G f l y w) := measurable_const.mul hL
      simp only [F]
      rw [lintegral_prod_mul hGL.aemeasurable hR.aemeasurable,
        lintegral_const_mul'' (G v w) hL.aemeasurable]
      simp only [posTreeIntegral]
      ring


/-- The independent leaf-position integral is exactly the source-rooted diagram of
the erased plane shape. -/
theorem posTreeIntegral_eq_diagramWeight
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    {α : Type*} (μ : Measure E) [SigmaFinite μ] (G : E → E → ℝ≥0∞) (f : E → ℝ≥0∞)
    (hG : Measurable (fun z : E × E => G z.1 z.2)) (hf : Measurable f)
    (hμ : μ = MeasureTheory.volume) :
    ∀ (t : RTree α) (v : E),
      posTreeIntegral μ G f t v = I534.diagramWeight G f (eraseLabels t) v := by
  subst μ
  intro t
  induction t with
  | leaf a =>
      intro v
      simpa only [eraseLabels, I534.diagramWeight] using
        posTreeIntegral_leaf volume G f hG hf a v
  | node l r ihl ihr =>
      intro v
      rw [posTreeIntegral_node volume G f hG hf l r v]
      simp only [eraseLabels, I534.diagramWeight]
      apply lintegral_congr
      intro w
      rw [ihl w, ihr w]

/-- With a common test at every leaf, `I111.subtreeWeight` is the leaf-position
weight after evaluating the assignment at `RTree.leafOfPos`. -/
theorem subtreeWeight_eq_posSubtreeWeight {n : ℕ}
    (μ : Measure E) (G : E → E → ℝ≥0∞) (f : E → ℝ≥0∞) :
    ∀ (t : RTree (Fin n)) (x : Fin n → E) (v : E),
      I111.subtreeWeight μ G (fun _ => f) t x v =
        posSubtreeWeight μ G f t (fun q => x (RTree.leafOfPos t q)) v := by
  intro t
  induction t with
  | leaf a =>
      intro x v
      rfl
  | node l r ihl ihr =>
      intro x v
      simp only [I111.subtreeWeight, posSubtreeWeight]
      apply lintegral_congr
      intro w
      rw [ihl x w, ihr x w]
      rfl

/-- A child-swap orbit representative is fully labelled. -/
theorem fullyLabelled_orbitRep {n : ℕ}
    (S : {S : Finset (RTree (Fin n)) // S ∈ RTree.swapOrbits (Fin n)}) :
    RTree.FullyLabelled (RTree.orbitRep (Fin n) S) := by
  have hex : ∃ t : RTree.LT (Fin n),
      RTree.swapFiber t.val = (S : Finset (RTree (Fin n))) := by
    have h := S.2
    simpa only [RTree.swapOrbits, Finset.mem_image, Finset.mem_univ, true_and] using h
  obtain ⟨t, ht⟩ := hex
  have hmem : RTree.orbitRep (Fin n) S ∈ RTree.swapFiber t.val := by
    rw [ht, ← RTree.orbitRep_spec S]
    exact RTree.swapFiber_self _
  have hperm : (RTree.orbitRep (Fin n) S).leaves.Perm t.val.leaves :=
    RTree.perm_of_mem_swapFiber hmem
  refine ⟨hperm.nodup_iff.mpr t.2.1, ?_⟩
  rw [hperm.length_eq]
  exact t.2.2

/-- For a fully labelled source tree, measure-preserving reindexing by `leafOfPos`
identifies `treeDiagram` with the independent leaf-position integral. -/
theorem treeDiagram_eq_posTreeIntegral_of_fullyLabelled {n : ℕ}
    (μ : Measure E) [SigmaFinite μ] [Zero E] (G : E → E → ℝ≥0∞) (f : E → ℝ≥0∞)
    (t : RTree (Fin n)) (ht : RTree.FullyLabelled t) :
    I111.treeDiagram μ G (fun _ => f) t = posTreeIntegral μ G f t 0 := by
  have hbij : Function.Bijective (RTree.leafOfPos t) :=
    ⟨RTree.leafOfPos_injective ht.1,
      fun a => RTree.exists_leafOfPos t a (RTree.mem_leaves_of_fullyLabelled ht a)⟩
  let e : RTree.LeafPos t ≃ Fin n := Equiv.ofBijective (RTree.leafOfPos t) hbij
  have hmp := measurePreserving_piCongrLeft (fun _ : RTree.LeafPos t => μ) e.symm
  have hcomp := hmp.lintegral_comp_emb
    (MeasurableEquiv.piCongrLeft (fun _ : RTree.LeafPos t => E) e.symm).measurableEmbedding
    (fun y : RTree.LeafPos t → E => posSubtreeWeight μ G f t y 0)
  unfold I111.treeDiagram posTreeIntegral
  simp_rw [subtreeWeight_eq_posSubtreeWeight μ G f t]
  simp only [MeasurableEquiv.coe_piCongrLeft] at hcomp
  have hfun : ∀ x : Fin n → E,
      Equiv.piCongrLeft (fun _ : RTree.LeafPos t => E) e.symm x =
        (fun q => x (RTree.leafOfPos t q)) := by
    intro x
    funext q
    change (Equiv.piCongrLeft (fun _ : RTree.LeafPos t => E) e.symm x) q = x (e q)
    calc
      (Equiv.piCongrLeft (fun _ : RTree.LeafPos t => E) e.symm x) q =
          (Equiv.piCongrLeft (fun _ : RTree.LeafPos t => E) e.symm x) (e.symm (e q)) := by
        rw [e.symm_apply_apply]
      _ = x (e q) :=
        Equiv.piCongrLeft_apply_apply (fun _ : RTree.LeafPos t => E) e.symm x (e q)
  simp_rw [hfun] at hcomp
  exact hcomp


/-- **Uniform bound for one genuine labelled source tree.**  The proof preserves
all labels, uses Tonelli on the independent leaf positions, and then applies the
accepted source-rooted Riesz estimate to the erased shape. -/
theorem treeDiagram_le_riesz_of_fullyLabelled
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    {n : ℕ} (t : RTree (Fin n)) (ht : RTree.FullyLabelled t)
    {β : ℝ} (hβ0 : 0 < β) (hβ2 : 2 * β < (Module.finrank ℝ E : ℝ))
    {A : ℝ≥0∞} (hA : 1 ≤ A) {f : E → ℝ≥0∞} (hf : Measurable f)
    (hfbound : ∀ y, f y ≤ A * I534.decayWeight
      (2 * ((Module.finrank ℝ E : ℝ) - β)) y) :
    I111.treeDiagram MeasureTheory.volume (I534.rieszKernel β) (fun _ => f) t ≤
      (A * ENNReal.ofReal (I534.convK (E := E)
        ((Module.finrank ℝ E : ℝ) - β))) ^ n *
        (ENNReal.ofReal (I534.convK (E := E)
          ((Module.finrank ℝ E : ℝ) - β))) ^ (n - 1) := by
  have hleaves : t.numLeaves = n := by
    simpa only [RTree.numLeaves, Fintype.card_fin] using ht.2
  calc
    I111.treeDiagram MeasureTheory.volume (I534.rieszKernel β) (fun _ => f) t =
        posTreeIntegral MeasureTheory.volume (I534.rieszKernel β) f t 0 :=
      treeDiagram_eq_posTreeIntegral_of_fullyLabelled
        MeasureTheory.volume (I534.rieszKernel β) f t ht
    _ = I534.diagramWeight (I534.rieszKernel β) f (eraseLabels t) 0 :=
      posTreeIntegral_eq_diagramWeight MeasureTheory.volume
        (I534.rieszKernel β) f (measurable_rieszKernel_pair β) hf rfl t 0
    _ = I534.sourceRootDiagram (I534.rieszKernel β) f (eraseLabels t) := rfl
    _ ≤ (A * ENNReal.ofReal (I534.convK (E := E)
          ((Module.finrank ℝ E : ℝ) - β))) ^ (eraseLabels t).leafCount *
        (ENNReal.ofReal (I534.convK (E := E)
          ((Module.finrank ℝ E : ℝ) - β))) ^ (eraseLabels t).nodeCount :=
      I534.sourceRootDiagram_le_riesz (f := f) hβ0 hβ2 hA hfbound (eraseLabels t)
    _ = (A * ENNReal.ofReal (I534.convK (E := E)
          ((Module.finrank ℝ E : ℝ) - β))) ^ n *
        (ENNReal.ofReal (I534.convK (E := E)
          ((Module.finrank ℝ E : ℝ) - β))) ^ (n - 1) := by
      rw [leafCount_eraseLabels, nodeCount_eraseLabels, hleaves]

/-- **Canonical non-plane source moment estimate.**  For a common measurable leaf
weight in the accepted Riesz decay class, the exact right-hand side of (I.1.11)
has factorial growth.  This is not an estimate for a plane-tree superset and does
not assert the existence of a canonical excursion measure. -/
theorem canonicalMomentDiagram_factorial_le_riesz
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    {n : ℕ} (hn : 1 ≤ n) {β : ℝ} (hβ0 : 0 < β)
    (hβ2 : 2 * β < (Module.finrank ℝ E : ℝ))
    {A K : ℝ≥0∞} (hA : 1 ≤ A)
    (hK : ENNReal.ofReal (I534.convK (E := E)
      ((Module.finrank ℝ E : ℝ) - β)) ≤ K) (hK1 : 1 ≤ K)
    {f : E → ℝ≥0∞} (hf : Measurable f)
    (hfbound : ∀ y, f y ≤ A * I534.decayWeight
      (2 * ((Module.finrank ℝ E : ℝ) - β)) y) :
    I111.canonicalMomentDiagram MeasureTheory.volume (I534.rieszKernel β) (fun _ : Fin n => f) ≤
      (8 * A * K * K) ^ n * (n.factorial : ℝ≥0∞) := by
  apply canonicalMomentDiagram_factorial_le_of_tree_bound hn MeasureTheory.volume
    (I534.rieszKernel β) (fun _ : Fin n => f) A K hK1
  intro S hS
  have htree := treeDiagram_le_riesz_of_fullyLabelled
    (RTree.orbitRep (Fin n) S) (fullyLabelled_orbitRep S)
    hβ0 hβ2 hA hf hfbound
  exact htree.trans (by
    apply mul_le_mul'
    · exact pow_le_pow_left' (mul_le_mul_of_nonneg_left hK zero_le) n
    · exact pow_le_pow_left' hK (n - 1))


/-- Every nonnegative continuous compactly supported source test has a finite
constant multiple of the Riesz decay weight as an envelope. -/
theorem sourceTest_exists_decayEnvelope
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    (φ : I111.SourceTest E) {s : ℝ} (hs0 : 0 < s) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ 1 ≤ A ∧
      ∀ y, (φ.toFun y : ℝ≥0∞) ≤ A * I534.decayWeight (2 * s) y := by
  obtain ⟨C, hC⟩ := φ.continuous_toFun.bddAbove_range_of_hasCompactSupport
    φ.hasCompactSupport_toFun
  obtain ⟨R, hR, hzero⟩ := φ.hasCompactSupport_toFun.exists_pos_le_norm
  let B : ℝ≥0∞ := ENNReal.ofReal ((1 + R) ^ (2 * s))
  let A : ℝ≥0∞ := 1 + (C : ℝ≥0∞) * B
  refine ⟨A, ?_, ?_, ?_⟩
  · dsimp only [A, B]
    finiteness
  · dsimp only [A]
    exact le_add_of_nonneg_right zero_le
  · intro y
    have hball := I534.indicator_ball_le_decayWeight (E := E) hs0 hR.le y
    by_cases hy : ‖y‖ < R
    · have hyball : y ∈ Metric.ball (0 : E) R := by
        rw [Metric.mem_ball, dist_zero_right]
        exact hy
      have hyC : (φ.toFun y : ℝ≥0∞) ≤ (C : ℝ≥0∞) := by
        exact_mod_cast hC (Set.mem_range_self y)
      calc
        (φ.toFun y : ℝ≥0∞) ≤ (C : ℝ≥0∞) := hyC
        _ = (C : ℝ≥0∞) *
            (Metric.ball (0 : E) R).indicator (fun _ => (1 : ℝ≥0∞)) y := by
          rw [Set.indicator_of_mem hyball]
          simp
        _ ≤ (C : ℝ≥0∞) * (B * I534.decayWeight (2 * s) y) := by
          exact mul_le_mul_of_nonneg_left hball zero_le
        _ ≤ A * I534.decayWeight (2 * s) y := by
          rw [← mul_assoc]
          apply mul_le_mul_of_nonneg_right _ zero_le
          dsimp only [A]
          exact le_add_of_nonneg_left zero_le
    · have hyR : R ≤ ‖y‖ := le_of_not_gt hy
      rw [hzero y hyR]
      simp


/-- **Conditional canonical-moment estimate at the source test.**  If a candidate
excursion measure satisfies the exact formula (I.1.11) for the Riesz Green kernel,
then every nonnegative continuous compactly supported test has one finite constant
giving factorial bounds for its repeated moments at every order.  No canonical
measure existence theorem is hidden in this statement: `hN` is the explicit input. -/
theorem exists_repeatedSourceTestMoment_factorial_bound_riesz
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    {β : ℝ} (hβ0 : 0 < β) (hβ2 : 2 * β < (Module.finrank ℝ E : ℝ))
    (N : Measure (I111.ExcursionCarrier E))
    (hN : I111.HasCanonicalMomentFormula N MeasureTheory.volume (I534.rieszKernel β))
    (φ : I111.SourceTest E) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ n : ℕ, 1 ≤ n →
      I111.randomProductMoment N (fun _ : Fin n => φ) ≤
        C ^ n * (n.factorial : ℝ≥0∞) := by
  let s : ℝ := (Module.finrank ℝ E : ℝ) - β
  have hs0 : 0 < s := by dsimp only [s]; linarith
  obtain ⟨A, hAfin, hA1, hA⟩ := sourceTest_exists_decayEnvelope φ hs0
  let K0 : ℝ≥0∞ := ENNReal.ofReal (I534.convK (E := E) s)
  let K : ℝ≥0∞ := max 1 K0
  let C : ℝ≥0∞ := 8 * A * K * K
  have hK0 : K0 ≠ ⊤ := by
    dsimp only [K0, s]
    exact I534.convK_ofReal_ne_top β
  have hKfin : K ≠ ⊤ := by
    dsimp only [K]
    finiteness
  have hK : ENNReal.ofReal (I534.convK (E := E)
      ((Module.finrank ℝ E : ℝ) - β)) ≤ K := by
    exact le_max_right _ _
  have hK1 : 1 ≤ K := le_max_left _ _
  have hCfin : C ≠ ⊤ := by
    dsimp only [C]
    finiteness
  refine ⟨C, hCfin, ?_⟩
  intro n hn
  let f : E → ℝ≥0∞ := fun y => (φ.toFun y : ℝ≥0∞)
  have hf : Measurable f := φ.continuous_toFun.measurable.coe_nnreal_ennreal
  have hfbound : ∀ y, f y ≤ A * I534.decayWeight
      (2 * ((Module.finrank ℝ E : ℝ) - β)) y := by
    simpa only [f, s] using hA
  have hdiag := canonicalMomentDiagram_factorial_le_riesz (E := E) (n := n) hn
    hβ0 hβ2 hA1 hK hK1 hf hfbound
  calc
    I111.randomProductMoment N (fun _ : Fin n => φ) =
        I111.canonicalMomentDiagram MeasureTheory.volume (I534.rieszKernel β)
          (I111.testWeight (fun _ : Fin n => φ)) := hN n hn (fun _ : Fin n => φ)
    _ = I111.canonicalMomentDiagram MeasureTheory.volume (I534.rieszKernel β)
          (fun _ : Fin n => f) := rfl
    _ ≤ (8 * A * K * K) ^ n * (n.factorial : ℝ≥0∞) := hdiag
    _ = C ^ n * (n.factorial : ℝ≥0∞) := rfl

end PercLib.CriticalLRP.Orchestration.I534Canonical

end
