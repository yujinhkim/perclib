/-
Integrated from member packet `smx9hs04l/m8` after coordinator source review
and independent strict compilation. Detailed source mappings are retained in
the batch documentation. This is PARTIAL support, not a FULL promotion.
-/
module

public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I521.SignedDiagram.Basic

/-!
# Real Fubini factorization at a joined source-tree node

The finite root-cut identity in `I521.Basic` is combinatorial.  This file proves
the additional analytic identity for a node joining trees on two disjoint label
types.  Its sole substantial premise is joint integrability of the complete
three-factor integrand.  The factorization itself and both changes of integration
order are proved, not assumed.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open MeasureTheory Finset
open scoped BigOperators

namespace PercLib.CriticalLRP.I521.SignedDiagram

open PercLib.CriticalLRP.TreeExpansion

variable {E : Type*} [MeasurableSpace E]
variable (μ : Measure E) (G : E → E → ℝ)

/-- Restricting a joined test family to the left labels commutes with the
recursive real subtree weight. -/
theorem subtreeWeight_mapLabel_inl {β γ : Type*} [Zero E]
    (φ : β → E → ℝ) (ψ : γ → E → ℝ) (l : RTree β)
    (x : β ⊕ γ → E) (v : E) :
    subtreeWeight μ G (Sum.elim φ ψ) (l.mapLabel Sum.inl) x v =
      subtreeWeight μ G φ l (fun a => x (Sum.inl a)) v := by
  induction l generalizing v with
  | leaf a => rfl
  | node l r ihl ihr =>
      simp only [RTree.mapLabel, subtreeWeight_node]
      exact integral_congr_ae (Filter.Eventually.of_forall fun w => by
        dsimp only
        rw [ihl w, ihr w])

/-- Restricting a joined test family to the right labels commutes with the
recursive real subtree weight. -/
theorem subtreeWeight_mapLabel_inr {β γ : Type*} [Zero E]
    (φ : β → E → ℝ) (ψ : γ → E → ℝ) (r : RTree γ)
    (x : β ⊕ γ → E) (v : E) :
    subtreeWeight μ G (Sum.elim φ ψ) (r.mapLabel Sum.inr) x v =
      subtreeWeight μ G ψ r (fun a => x (Sum.inr a)) v := by
  induction r generalizing v with
  | leaf a => rfl
  | node l r ihl ihr =>
      simp only [RTree.mapLabel, subtreeWeight_node]
      exact integral_congr_ae (Filter.Eventually.of_forall fun w => by
        dsimp only
        rw [ihl w, ihr w])

section GenericFubini

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable (ν : Measure X) (ξ : Measure Y)
variable [SFinite μ] [SFinite ν] [SFinite ξ]

/-- Exchange the parent position with two independent labelled position spaces,
then factor the latter.  Joint integrability of the whole three-factor integrand
is exactly what justifies Fubini; no separate product formula is hypothesized. -/
theorem integral_rootCut_product (g : E → ℝ)
    (L : X → E → ℝ) (R : Y → E → ℝ)
    (hint : Integrable
      (fun q : (X × Y) × E => g q.2 * L q.1.1 q.2 * R q.1.2 q.2)
      ((ν.prod ξ).prod μ)) :
    (∫ z : X × Y, ∫ w, g w * L z.1 w * R z.2 w ∂μ ∂(ν.prod ξ)) =
      ∫ w, g w * (∫ x, L x w ∂ν) * (∫ y, R y w ∂ξ) ∂μ := by
  let f : (X × Y) × E → ℝ := fun q => g q.2 * L q.1.1 q.2 * R q.1.2 q.2
  calc
    (∫ z : X × Y, ∫ w, g w * L z.1 w * R z.2 w ∂μ ∂(ν.prod ξ)) =
        ∫ q, f q ∂((ν.prod ξ).prod μ) := (integral_prod f hint).symm
    _ = ∫ w, ∫ z, f (z, w) ∂(ν.prod ξ) ∂μ := integral_prod_symm f hint
    _ = ∫ w, g w * (∫ x, L x w ∂ν) * (∫ y, R y w ∂ξ) ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with w
      simp only [f, mul_assoc, integral_const_mul]
      exact congrArg (fun z : ℝ => g w * z)
        (integral_prod_mul (μ := ν) (ν := ξ)
          (fun x => L x w) (fun y => R y w))

end GenericFubini

section JoinedNode

variable {β γ : Type*} [Fintype β] [Fintype γ] [Zero E] [SigmaFinite μ]

/-- The signed continuum integral at a node joining independent left and right
label types factors into the two parent-dependent subtree integrals.  This is
the analytic content needed after each combinatorial root cut. -/
theorem positionIntegral_joined_node
    (φ : β → E → ℝ) (ψ : γ → E → ℝ) (l : RTree β) (r : RTree γ)
    (hint : Integrable
      (fun q : ((β → E) × (γ → E)) × E =>
        G 0 q.2 * subtreeWeight μ G φ l q.1.1 q.2 *
          subtreeWeight μ G ψ r q.1.2 q.2)
      (((Measure.pi fun _ : β => μ).prod (Measure.pi fun _ : γ => μ)).prod μ)) :
    positionIntegral μ G (Sum.elim φ ψ)
        (.node (l.mapLabel Sum.inl) (r.mapLabel Sum.inr)) =
      ∫ w, G 0 w * (∫ x, subtreeWeight μ G φ l x w
          ∂Measure.pi (fun _ : β => μ)) *
        (∫ y, subtreeWeight μ G ψ r y w ∂Measure.pi (fun _ : γ => μ)) ∂μ := by
  let ρβ : Measure (β → E) := Measure.pi fun _ => μ
  let ργ : Measure (γ → E) := Measure.pi fun _ => μ
  let e := MeasurableEquiv.sumPiEquivProdPi (fun _ : β ⊕ γ => E)
  have hmp : MeasurePreserving e.symm (ρβ.prod ργ)
      (Measure.pi fun _ : β ⊕ γ => μ) := by
    exact measurePreserving_sumPiEquivProdPi_symm (fun _ : β ⊕ γ => μ)
  unfold positionIntegral
  rw [← hmp.integral_comp' (fun x =>
    subtreeWeight μ G (Sum.elim φ ψ)
      (.node (l.mapLabel Sum.inl) (r.mapLabel Sum.inr)) x 0)]
  change (∫ z : (β → E) × (γ → E), ∫ w,
      G 0 w * subtreeWeight μ G (Sum.elim φ ψ) (l.mapLabel Sum.inl)
          (e.symm z) w *
        subtreeWeight μ G (Sum.elim φ ψ) (r.mapLabel Sum.inr) (e.symm z) w
      ∂μ ∂(ρβ.prod ργ)) = _
  simp only [subtreeWeight_mapLabel_inl, subtreeWeight_mapLabel_inr,
    e, MeasurableEquiv.coe_sumPiEquivProdPi_symm,
    Equiv.sumPiEquivProdPi_symm_apply]
  exact integral_rootCut_product μ ρβ ργ (G 0)
    (fun x w => subtreeWeight μ G φ l x w)
    (fun y w => subtreeWeight μ G ψ r y w) hint

end JoinedNode

end PercLib.CriticalLRP.I521.SignedDiagram
