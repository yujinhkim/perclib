/-
Product-Haar invariance of the arbitrary-tree source edge chart.
-/
module
public import PercLib.CriticalLRP.LevyAnalysis.I536.VertexChart.Basic
public import PercLib.CriticalLRP.LevyAnalysis.I536.LeafWeighted

/-! Product-Haar invariance of the arbitrary-tree source edge chart. -/

@[expose] public section

namespace PercLib.CriticalLRP.I536.VertexChart

open MeasureTheory Filter
open scoped BigOperators
open PercLib.CriticalLRP.TreeExpansion

set_option autoImplicit false
set_option linter.style.haveILetI false

/-- Joint measurability in the parent position and all intrinsic vertex positions. -/
theorem measurable_vertexChart_uncurry {α : Type*} {d : ℕ} (t : RTree α) :
    Measurable (fun p : UltraM6.Ec d × (RTree.Pos t → UltraM6.Ec d) =>
      vertexChart t p.1 p.2) := by
  induction t with
  | leaf a =>
      apply Measurable.of_eval
      intro q
      change Measurable (fun p : UltraM6.Ec d × (RTree.Pos (.leaf a) → UltraM6.Ec d) =>
        p.1 - p.2 PUnit.unit)
      fun_prop
  | node l r ihl ihr =>
      apply Measurable.of_eval
      intro q
      rcases q with q | q
      · have hm : Measurable (fun c : UltraM6.Ec d ×
            (RTree.Pos (.node l r) → UltraM6.Ec d) =>
            (c.2 (rootVertex l r), fun a : RTree.Pos l => c.2 (Sum.inl a))) :=
          ((measurable_pi_apply (rootVertex l r)).comp measurable_snd).prodMk
            (Measurable.of_eval (fun a =>
              (measurable_pi_apply (Sum.inl a)).comp measurable_snd))
        simpa only [Function.comp_def, vertexChart_node_inl] using
          (Measurable.eval (a := q) ihl).comp hm
      · rcases q with q | u
        · have hm : Measurable (fun c : UltraM6.Ec d ×
              (RTree.Pos (.node l r) → UltraM6.Ec d) =>
              (c.2 (rootVertex l r), fun a : RTree.Pos r => c.2 (Sum.inr (Sum.inl a)))) :=
            ((measurable_pi_apply (rootVertex l r)).comp measurable_snd).prodMk
              (Measurable.of_eval (fun a =>
                (measurable_pi_apply (Sum.inr (Sum.inl a))).comp measurable_snd))
          simpa only [Function.comp_def, vertexChart_node_inr_inl] using
            (Measurable.eval (a := q) ihr).comp hm
        · change Measurable (fun p : UltraM6.Ec d × (RTree.Pos (.node l r) → UltraM6.Ec d) =>
            p.1 - p.2 (rootVertex l r))
          fun_prop

/-- The root/left/right coordinate equivalence preserves product Haar measure. -/
theorem measurePreserving_nodeCoord {α : Type*} {d : ℕ} (l r : RTree α) :
    MeasurePreserving (nodeCoord l r)
      (Measure.pi (fun _ : RTree.Pos (.node l r) =>
        (volume : Measure (UltraM6.Ec d))))
      ((volume : Measure (UltraM6.Ec d)).prod
        ((Measure.pi (fun _ : RTree.Pos l => (volume : Measure (UltraM6.Ec d)))).prod
          (Measure.pi (fun _ : RTree.Pos r => (volume : Measure (UltraM6.Ec d)))))) := by
  have h1 := measurePreserving_sumPiEquivProdPi
    (fun _ : RTree.Pos l ⊕ (RTree.Pos r ⊕ PUnit) => (volume : Measure (UltraM6.Ec d)))
  have hr := measurePreserving_sumPiEquivProdPi
    (fun _ : RTree.Pos r ⊕ PUnit => (volume : Measure (UltraM6.Ec d)))
  have h2 := (MeasurePreserving.id
    (Measure.pi (fun _ : RTree.Pos l => (volume : Measure (UltraM6.Ec d))))).prod hr
  have h3 := (MeasureTheory.volume_preserving_prodAssoc).symm
    (MeasurableEquiv.prodAssoc : ((RTree.Pos l → UltraM6.Ec d) ×
      (RTree.Pos r → UltraM6.Ec d)) × (PUnit → UltraM6.Ec d) ≃ᵐ _)
  have h4 : MeasurePreserving (Prod.swap :
      (((RTree.Pos l → UltraM6.Ec d) × (RTree.Pos r → UltraM6.Ec d)) ×
        (PUnit → UltraM6.Ec d)) →
      ((PUnit → UltraM6.Ec d) ×
        ((RTree.Pos l → UltraM6.Ec d) × (RTree.Pos r → UltraM6.Ec d))))
      (((Measure.pi (fun _ : RTree.Pos l => (volume : Measure (UltraM6.Ec d)))).prod
        (Measure.pi (fun _ : RTree.Pos r => (volume : Measure (UltraM6.Ec d))))).prod
        (Measure.pi (fun _ : PUnit => (volume : Measure (UltraM6.Ec d)))))
      ((Measure.pi (fun _ : PUnit => (volume : Measure (UltraM6.Ec d)))).prod
        ((Measure.pi (fun _ : RTree.Pos l => (volume : Measure (UltraM6.Ec d)))).prod
          (Measure.pi (fun _ : RTree.Pos r => (volume : Measure (UltraM6.Ec d)))))) :=
    MeasureTheory.Measure.measurePreserving_swap
  have hu := measurePreserving_piUnique
    (fun _ : PUnit => (volume : Measure (UltraM6.Ec d)))
  have h5 := hu.prod (MeasurePreserving.id
    ((Measure.pi (fun _ : RTree.Pos l => (volume : Measure (UltraM6.Ec d)))).prod
      (Measure.pi (fun _ : RTree.Pos r => (volume : Measure (UltraM6.Ec d))))))
  exact h5.comp (h4.comp (h3.comp (h2.comp h1)))

/-- **Arbitrary-tree edge chart.** For every rooted binary source tree and every
supplied parent position, sending all intrinsic vertex positions to their parent-edge
increments preserves the full product-Haar measure. The child maps share the new root
position and are handled by a skew product, not by an independent-product shortcut. -/
theorem measurePreserving_vertexChart {α : Type*} {d : ℕ} (t : RTree α)
    (v : UltraM6.Ec d) :
    MeasurePreserving (vertexChart t v)
      (Measure.pi (fun _ : RTree.Pos t => (volume : Measure (UltraM6.Ec d))))
      (Measure.pi (fun _ : RTree.Pos t => (volume : Measure (UltraM6.Ec d)))) := by
  induction t generalizing v with
  | leaf a =>
      letI : Unique (RTree.Pos (.leaf a)) := inferInstanceAs (Unique PUnit)
      have h1 := measurePreserving_piUnique
        (fun _ : RTree.Pos (.leaf a) => (volume : Measure (UltraM6.Ec d)))
      have h2 := (volume : Measure (UltraM6.Ec d)).measurePreserving_sub_left v
      have hc := (MeasurePreserving.symm
        (MeasurableEquiv.piUnique (fun _ : RTree.Pos (.leaf a) => UltraM6.Ec d)) h1).comp
          (h2.comp h1)
      have heq : vertexChart (.leaf a) v =
          (MeasurableEquiv.piUnique (fun _ : RTree.Pos (.leaf a) => UltraM6.Ec d)).symm ∘
            (fun z => v - z) ∘
            (MeasurableEquiv.piUnique (fun _ : RTree.Pos (.leaf a) => UltraM6.Ec d)) := by
        funext x q
        rfl
      rw [heq]
      exact hc
  | node l r ihl ihr =>
      have hcoord := measurePreserving_nodeCoord (d := d) l r
      have hf := (volume : Measure (UltraM6.Ec d)).measurePreserving_sub_left v
      have hgm : Measurable (Function.uncurry (fun w (q : (RTree.Pos l → UltraM6.Ec d) ×
          (RTree.Pos r → UltraM6.Ec d)) =>
          (vertexChart l w q.1, vertexChart r w q.2))) :=
        ((measurable_vertexChart_uncurry l).comp
          (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
          ((measurable_vertexChart_uncurry r).comp
            (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
      have hg : ∀ᵐ w : UltraM6.Ec d, Measure.map
          (fun q : (RTree.Pos l → UltraM6.Ec d) × (RTree.Pos r → UltraM6.Ec d) =>
            (vertexChart l w q.1, vertexChart r w q.2))
          ((Measure.pi (fun _ : RTree.Pos l => volume)).prod
            (Measure.pi (fun _ : RTree.Pos r => volume))) =
          (Measure.pi (fun _ : RTree.Pos l => volume)).prod
            (Measure.pi (fun _ : RTree.Pos r => volume)) := by
        filter_upwards [] with w
        exact ((ihl w).prod (ihr w)).map_eq
      have hs := hf.skew_product hgm hg
      have hcomp := (MeasurePreserving.symm (nodeCoord l r) hcoord).comp
        (hs.comp hcoord)
      convert hcomp using 1
      funext x
      apply (nodeCoord l r).injective
      simp only [Function.comp_apply, MeasurableEquiv.apply_symm_apply, nodeCoord_apply]
      rfl

end PercLib.CriticalLRP.I536.VertexChart
