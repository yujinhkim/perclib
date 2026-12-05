/-
Integrated from member packet `smx9hs04l/m6` after coordinator source review
and independent strict compilation. Detailed source mappings are retained in
the batch documentation. This is PARTIAL support, not a FULL promotion.
-/
/-
The minimal non-trivial canonical RTree/TreeShape coding identity. It makes the
untested internal coordinate explicit before any integration or limiting input.
-/
module
public import PercLib.CriticalLRP.LevyAnalysis.I536.CanonicalCoding.LeafTests

/-!
An explicit two-leaf RTree/TreeShape chart identity with one untested internal coordinate.
-/

@[expose] public section

namespace UltraM6

open MeasureTheory Filter
open scoped ENNReal Topology BigOperators
open PercLib.CriticalLRP.TreeExpansion

set_option autoImplicit false
set_option linter.style.longLine false

@[simp] theorem twoLeaf_chart_zero {d : ℕ} (x : Fin 3 → Ec d) :
    twoLeafShape.chart x 0 = 0 - x 0 := rfl

@[simp] theorem twoLeaf_chart_one {d : ℕ} (x : Fin 3 → Ec d) :
    twoLeafShape.chart x 1 = x 0 - x 1 := rfl

@[simp] theorem twoLeaf_chart_two {d : ℕ} (x : Fin 3 → Ec d) :
    twoLeafShape.chart x 2 = x 0 - x 2 := rfl

/-- The charted two-leaf diagram is literally the source integrand: the internal
coordinate is `x 0`, and only `x 1` and `x 2` are tested. -/
theorem twoLeaf_charted_weight {M : Type*} [CommMonoid M] {d : ℕ}
    (K : Ec d → M) (φ : Fin 2 → Ec d → M) (x : Fin 3 → Ec d) :
    (∏ i, K (twoLeafShape.chart x i)) * leafWeight twoLeafLeaf φ x =
      (K (0 - x 0) * K (x 0 - x 1) * K (x 0 - x 2)) *
        (φ 0 (x 1) * φ 1 (x 2)) := by
  classical
  simp only [Fin.prod_univ_three, Fin.prod_univ_two, leafWeight, twoLeaf_chart_zero,
    twoLeaf_chart_one, twoLeaf_chart_two, twoLeafLeaf, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]

/-- The actual production `I111.treeDiagram` for the two-leaf source tree is the
`TreeShape` chart integral. The non-root chart coordinates are ordered as internal
vertex, first labelled leaf, second labelled leaf. No finiteness hypothesis is needed. -/
theorem treeDiagram_twoLeaf_eq_chart {d : ℕ} (K : Ec d → ℝ≥0∞)
    (φ : Fin 2 → Ec d → ℝ≥0∞) (hK : Measurable K) (hφ : ∀ a, Measurable (φ a)) :
    PercLib.CriticalLRP.Orchestration.I111.treeDiagram MeasureTheory.volume
      (fun a b => K (a - b)) φ twoLeafRTree =
      ∫⁻ x : Fin 3 → Ec d,
        (∏ i, K (twoLeafShape.chart x i)) * leafWeight twoLeafLeaf φ x := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => Ec d) (0 : Fin 3)
  let Q : Ec d × (Fin 2 → Ec d) → ℝ≥0∞ := fun p =>
    (K (0 - p.1) * K (p.1 - p.2 0) * K (p.1 - p.2 1)) *
      (φ 0 (p.2 0) * φ 1 (p.2 1))
  have hK0 : Measurable (fun p : Ec d × (Fin 2 → Ec d) => K (0 - p.1)) :=
    hK.comp (measurable_const.sub measurable_fst)
  have hK1 : Measurable (fun p : Ec d × (Fin 2 → Ec d) => K (p.1 - p.2 0)) :=
    hK.comp (measurable_fst.sub ((measurable_pi_apply 0).comp measurable_snd))
  have hK2 : Measurable (fun p : Ec d × (Fin 2 → Ec d) => K (p.1 - p.2 1)) :=
    hK.comp (measurable_fst.sub ((measurable_pi_apply 1).comp measurable_snd))
  have hφ0 : Measurable (fun p : Ec d × (Fin 2 → Ec d) => φ 0 (p.2 0)) :=
    (hφ 0).comp ((measurable_pi_apply 0).comp measurable_snd)
  have hφ1 : Measurable (fun p : Ec d × (Fin 2 → Ec d) => φ 1 (p.2 1)) :=
    (hφ 1).comp ((measurable_pi_apply 1).comp measurable_snd)
  have hQ : Measurable Q := ((hK0.mul hK1).mul hK2).mul (hφ0.mul hφ1)
  have hcomp := (measurePreserving_piFinSuccAbove
    (fun _ : Fin 3 => (volume : Measure (Ec d))) (0 : Fin 3)).lintegral_comp hQ
  have heq : ∀ x : Fin 3 → Ec d, Q (e x) =
      (∏ i, K (twoLeafShape.chart x i)) * leafWeight twoLeafLeaf φ x := by
    intro x
    rw [twoLeaf_charted_weight]
    have htail : Fin.tail x = ![x 1, x 2] := by
      funext j
      fin_cases j <;> rfl
    simp only [Q, e, MeasurableEquiv.piFinSuccAbove_apply,
      Fin.insertNthEquiv_zero, Fin.consEquiv_symm_apply, htail,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hsource :
      PercLib.CriticalLRP.Orchestration.I111.treeDiagram MeasureTheory.volume
        (fun a b => K (a - b)) φ twoLeafRTree =
        ∫⁻ z : Fin 2 → Ec d, ∫⁻ w : Ec d, Q (w, z) := by
    simp only [PercLib.CriticalLRP.Orchestration.I111.treeDiagram,
      PercLib.CriticalLRP.Orchestration.I111.subtreeWeight, twoLeafRTree]
    apply lintegral_congr
    intro z
    apply lintegral_congr
    intro w
    dsimp only [Q]
    ac_rfl
  calc
    _ = ∫⁻ z : Fin 2 → Ec d, ∫⁻ w : Ec d, Q (w, z) := hsource
    _ = ∫⁻ w : Ec d, ∫⁻ z : Fin 2 → Ec d, Q (w, z) :=
      lintegral_lintegral_swap hQ.aemeasurable |>.symm
    _ = ∫⁻ p : Ec d × (Fin 2 → Ec d), Q p :=
      (lintegral_prod Q hQ.aemeasurable).symm
    _ = ∫⁻ x : Fin 3 → Ec d, Q (e x) := hcomp.symm
    _ = _ := lintegral_congr heq

/-- At two leaves, the printed non-plane canonical moment diagram, including its
`2^(2n-2) = 4` prefactor, is exactly four copies of the explicit parent-chart integral.
This reconciles both plane presentations and the single child-swap class. -/
theorem canonicalMomentDiagram_twoLeaf_eq_chart {d : ℕ} (K : Ec d → ℝ≥0∞)
    (φ : Fin 2 → Ec d → ℝ≥0∞) (hK : Measurable K) (hφ : ∀ a, Measurable (φ a)) :
    PercLib.CriticalLRP.Orchestration.I111.canonicalMomentDiagram MeasureTheory.volume
      (fun a b => K (a - b)) φ =
      4 * ∫⁻ x : Fin 3 → Ec d,
        (∏ i, K (twoLeafShape.chart x i)) * leafWeight twoLeafLeaf φ x := by
  let D := PercLib.CriticalLRP.Orchestration.I111.treeDiagram MeasureTheory.volume
    (fun a b => K (a - b)) φ twoLeafRTree
  have hdiag : ∀ t : RTree.LT (Fin 2),
      PercLib.CriticalLRP.Orchestration.I111.treeDiagram MeasureTheory.volume
        (fun a b => K (a - b)) φ t.1 = D := by
    intro t
    rcases RTree.LT_fin_two_cases t with rfl | rfl
    · rfl
    · dsimp only [D, RTree.tR, twoLeafRTree,
        PercLib.CriticalLRP.Orchestration.I111.treeDiagram,
        PercLib.CriticalLRP.Orchestration.I111.subtreeWeight]
      apply lintegral_congr
      intro z
      apply lintegral_congr
      intro w
      ac_rfl
  have hcard : Fintype.card (RTree.LT (Fin 2)) = 2 := by
    simpa using RTree.card_LT_fin_eq 1
  have hplane : PercLib.CriticalLRP.Orchestration.I111.planeLabelledDiagramSum
      MeasureTheory.volume (fun a b => K (a - b)) φ = 2 * D := by
    unfold PercLib.CriticalLRP.Orchestration.I111.planeLabelledDiagramSum
    calc
      _ = ∑ _t : RTree.LT (Fin 2), D := Finset.sum_congr rfl (fun t _ => hdiag t)
      _ = (Fintype.card (RTree.LT (Fin 2))) • D := by simp
      _ = 2 * D := by rw [hcard, nsmul_eq_mul]; norm_num
  rw [PercLib.CriticalLRP.Orchestration.I111.canonicalMomentDiagram_eq_plane, hplane,
    ← treeDiagram_twoLeaf_eq_chart K φ hK hφ]
  norm_num only [Nat.reduceSub, pow_one]
  change (2 : ℝ≥0∞) * (2 * D) = 4 * D
  rw [← mul_assoc]
  norm_num

end UltraM6
