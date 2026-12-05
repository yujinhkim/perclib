/-
Integrated from
`.ultramath/smx9u3mr3/m7/src/PercLib/CriticalLRP/LevyAnalysis/I536/SignedBridge/Basic.lean`.
Production base: 02feb43807cc159ad3ae2fb37bae8b8dfab7a480; Lean 4.35.0.
Imported from the reviewed smx9u3mr3 packet; remaining source inputs stay explicit.
-/

/-
Signed independent-leaf/all-vertex bridge for the I.5.36 source diagrams.
-/
module
public import PercLib.CriticalLRP.LevyAnalysis.I536.SignedBridge.Defs

/-! Signed independent-leaf/all-vertex bridge for the I.5.36 source diagrams. -/

@[expose] public section

noncomputable section

namespace PercLib.CriticalLRP.I536.SignedBridge

open MeasureTheory Filter
open scoped BigOperators Topology
open PercLib.CriticalLRP.TreeExpansion
open PercLib.CriticalLRP.I536.VertexChart

set_option autoImplicit false
set_option linter.style.haveILetI false

variable {E : Type*} [MeasurableSpace E]

/-- The recursive labelled-position weight is the independent-leaf weight after
reindexing the leaf assignment by `RTree.leafOfPos`. -/
theorem signedSubtreeWeight_eq_posSubtreeWeight (μ : Measure E) (G : E → E → ℝ)
    {α : Type*} (φ : α → E → ℝ) :
    ∀ (t : RTree α) (x : α → E) (v : E),
      I521.SignedDiagram.subtreeWeight μ G φ t x v =
        posSubtreeWeight μ G φ t (fun q => x (RTree.leafOfPos t q)) v := by
  intro t
  induction t with
  | leaf a => intro x v; rfl
  | node l r ihl ihr =>
      intro x v
      simp only [I521.SignedDiagram.subtreeWeight_node, posSubtreeWeight]
      apply integral_congr_ae
      filter_upwards [] with w
      rw [ihl x w, ihr x w]
      rfl

/-- Fully labelled source trees: product-Haar reindexing identifies the
recursive labelled-position integral with the independent-leaf integral. -/
theorem integral_signedSubtreeWeight_eq_posTreeIntegral_of_fullyLabelled
    (μ : Measure E) [SigmaFinite μ] (G : E → E → ℝ)
    {α : Type*} [Fintype α] (φ : α → E → ℝ)
    (t : RTree α) (ht : RTree.FullyLabelled t) (v : E) :
    (∫ x, I521.SignedDiagram.subtreeWeight μ G φ t x v
        ∂Measure.pi (fun _ : α => μ)) = posTreeIntegral μ G φ t v := by
  have hbij : Function.Bijective (RTree.leafOfPos t) :=
    ⟨RTree.leafOfPos_injective ht.1,
      fun a => RTree.exists_leafOfPos t a (RTree.mem_leaves_of_fullyLabelled ht a)⟩
  let e : RTree.LeafPos t ≃ α := Equiv.ofBijective (RTree.leafOfPos t) hbij
  have hmp := measurePreserving_piCongrLeft (fun _ : RTree.LeafPos t => μ) e.symm
  have hcomp := hmp.integral_comp'
    (fun y : RTree.LeafPos t → E => posSubtreeWeight μ G φ t y v)
  have hfun : ∀ x : α → E,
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
  simp only [MeasurableEquiv.coe_piCongrLeft] at hcomp
  simp_rw [hfun] at hcomp
  calc
    _ = ∫ x, posSubtreeWeight μ G φ t (fun q => x (RTree.leafOfPos t q)) v
          ∂Measure.pi (fun _ : α => μ) := by
      apply integral_congr_ae
      filter_upwards [] with x
      exact signedSubtreeWeight_eq_posSubtreeWeight μ G φ t x v
    _ = posTreeIntegral μ G φ t v := hcomp

/-- Source-rooted form of the fully labelled reindexing identity. -/
theorem signedPositionIntegral_eq_posTreeIntegral_of_fullyLabelled
    (μ : Measure E) [SigmaFinite μ] [Zero E] (G : E → E → ℝ)
    {α : Type*} [Fintype α] (φ : α → E → ℝ)
    (t : RTree α) (ht : RTree.FullyLabelled t) :
    I521.SignedDiagram.positionIntegral μ G φ t = posTreeIntegral μ G φ t 0 := by
  exact integral_signedSubtreeWeight_eq_posTreeIntegral_of_fullyLabelled
    μ G φ t ht 0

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

/-- **Recursive signed Fubini bridge.** Under precisely the recursive joint
integrability domain, the independent-leaf source integral is the arbitrary
intrinsic-vertex chart integral. No kernel or test positivity is assumed. -/
theorem posTreeIntegral_eq_vertexDiagram {α : Type*} {d : ℕ}
    (K : UltraM6.Ec d → ℝ) (φ : α → UltraM6.Ec d → ℝ)
    (t : RTree α) (v : UltraM6.Ec d)
    (hready : SignedFubiniReady volume K φ t v) :
    posTreeIntegral volume (fun a b => K (a - b)) φ t v =
      vertexDiagram volume K φ t v := by
  induction t generalizing v with
  | leaf a =>
      change (∫ y : PUnit → UltraM6.Ec d,
        K (v - y PUnit.unit) * φ a (y PUnit.unit)
          ∂Measure.pi (fun _ : PUnit => volume)) =
        ∫ x : PUnit → UltraM6.Ec d,
          (∏ _p : PUnit, K (v - x PUnit.unit)) *
            (∏ _q : PUnit, φ a (x PUnit.unit))
          ∂Measure.pi (fun _ : PUnit => volume)
      simp only [Fintype.prod_unique]
  | node l r ihl ihr =>
      rcases hready with ⟨hv, hp, hl, hr⟩
      have hleft : posTreeIntegral volume (fun a b => K (a - b)) φ (.node l r) v =
          ∫ w, K (v - w) *
            (posTreeIntegral volume (fun a b => K (a - b)) φ l w) *
            (posTreeIntegral volume (fun a b => K (a - b)) φ r w) := by
        let ρl := Measure.pi (fun _ : RTree.LeafPos l =>
          (volume : Measure (UltraM6.Ec d)))
        let ρr := Measure.pi (fun _ : RTree.LeafPos r =>
          (volume : Measure (UltraM6.Ec d)))
        have hcomp := (measurePreserving_sumPiEquivProdPi
          (fun _ : RTree.LeafPos l ⊕ RTree.LeafPos r =>
            (volume : Measure (UltraM6.Ec d)))).integral_comp'
          (fun z : (RTree.LeafPos l → UltraM6.Ec d) ×
              (RTree.LeafPos r → UltraM6.Ec d) =>
            ∫ w, posJoinIntegrand volume (fun a b => K (a - b)) φ l r v (z, w))
        calc
          _ = ∫ z : (RTree.LeafPos l → UltraM6.Ec d) ×
                (RTree.LeafPos r → UltraM6.Ec d),
              ∫ w, posJoinIntegrand volume (fun a b => K (a - b)) φ l r v (z, w)
                ∂volume ∂(ρl.prod ρr) := by
              simp only [posTreeIntegral, posSubtreeWeight, posJoinIntegrand,
                RTree.LeafPos]
              simp only [posJoinIntegrand, MeasurableEquiv.coe_sumPiEquivProdPi,
                Equiv.sumPiEquivProdPi_apply, ρl, ρr] at hcomp ⊢
              convert hcomp using 1
              rfl
          _ = _ := by
              simpa only [posTreeIntegral, posJoinIntegrand] using
                (I521.SignedDiagram.integral_rootCut_product volume ρl ρr
                  (fun w => K (v - w))
                  (fun x w => posSubtreeWeight volume (fun a b => K (a - b)) φ l x w)
                  (fun y w => posSubtreeWeight volume (fun a b => K (a - b)) φ r y w) hp)
      have hcoord := measurePreserving_nodeCoord (d := d) l r
      have hcomp := hcoord.integral_comp' (vertexJoinIntegrand K φ l r v)
      calc
        _ = ∫ w, K (v - w) *
              (posTreeIntegral volume (fun a b => K (a - b)) φ l w) *
              (posTreeIntegral volume (fun a b => K (a - b)) φ r w) := hleft
        _ = ∫ w, K (v - w) * (vertexDiagram volume K φ l w) *
              (vertexDiagram volume K φ r w) := by
            apply integral_congr_ae
            filter_upwards [] with w
            rw [ihl w (hl w), ihr w (hr w)]
        _ = ∫ p, vertexJoinIntegrand K φ l r v p
              ∂(volume.prod ((Measure.pi fun _ : RTree.Pos l => volume).prod
                (Measure.pi fun _ : RTree.Pos r => volume))) := by
            rw [integral_prod _ hv]
            apply integral_congr_ae
            filter_upwards [] with w
            simp only [vertexJoinIntegrand]
            symm
            calc
              _ = K (v - w) * (∫ z, vertexWeight K φ l w z.1 *
                  vertexWeight K φ r w z.2
                  ∂((Measure.pi fun _ : RTree.Pos l => volume).prod
                    (Measure.pi fun _ : RTree.Pos r => volume))) := by
                simp_rw [mul_assoc]
                exact integral_const_mul _ _
              _ = K (v - w) * ((∫ x, vertexWeight K φ l w x
                    ∂Measure.pi (fun _ : RTree.Pos l => volume)) *
                  (∫ y, vertexWeight K φ r w y
                    ∂Measure.pi (fun _ : RTree.Pos r => volume))) := by
                rw [integral_prod_mul]
              _ = K (v - w) * (vertexDiagram volume K φ l w *
                  vertexDiagram volume K φ r w) := rfl
              _ = _ := (mul_assoc _ _ _).symm
        _ = vertexDiagram volume K φ (.node l r) v := by
            rw [← hcomp]
            apply integral_congr_ae
            filter_upwards [] with x
            simp only [nodeCoord_apply, vertexJoinIntegrand,
              vertexWeight, vertexKernel_node, vertexLeafWeight_node]
            ring

/-- The recursive signed source `positionIntegral` and the arbitrary vertex
chart agree for every fully labelled tree, with exactly the recursive Fubini
domain retained as a premise. -/
theorem signedPositionIntegral_eq_vertexDiagram_of_fullyLabelled {α : Type*}
    [Fintype α] {d : ℕ} (K : UltraM6.Ec d → ℝ) (φ : α → UltraM6.Ec d → ℝ)
    (t : RTree α) (ht : RTree.FullyLabelled t)
    (hready : SignedFubiniReady volume K φ t 0) :
    I521.SignedDiagram.positionIntegral volume (fun a b => K (a - b)) φ t =
      vertexDiagram volume K φ t 0 := by
  rw [signedPositionIntegral_eq_posTreeIntegral_of_fullyLabelled
    volume (fun a b => K (a - b)) φ t ht]
  exact posTreeIntegral_eq_vertexDiagram K φ t 0 hready

end PercLib.CriticalLRP.I536.SignedBridge

end
