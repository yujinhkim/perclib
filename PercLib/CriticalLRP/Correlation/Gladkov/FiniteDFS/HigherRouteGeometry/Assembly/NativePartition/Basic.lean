/-
Coordinator composition for `smx5its8m`: root-free realization and exact partition.
Source: Theorem II.3.1 of arXiv:2508.18808v1, final square/max comparison.
Original formalization. No source-domain or probability claim is weakened.
-/

module

public import
  PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.HigherRouteGeometry.HostSplit.RootFree.Basic
public import
  PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.HigherRouteGeometry.Partition.Basic

/-!
# Almost-everywhere native host realization and terminal assembly

The deterministic root-free realization needs both original configurations to be
supported on the host graph. Under a host-supported Bernoulli profile these
hypotheses hold almost everywhere. This module transports the adaptive union/vdBK
estimates through that null-set restriction, without claiming off-host geometry.

Combined with the exact missing-terminal route partition and the real native
continuation, this yields the full finite-host terminal square/max bound with the
sharper intermediate coefficient 2. At four terminals the coefficient is 54.
The final source's two-shape, infinite-lattice, and superprocess statements are
separate: this is a finite-host result over all three partition factors.
-/

set_option autoImplicit false
set_option linter.hashCommand false

@[expose] public section

namespace PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS

open MeasureTheory PercLib.Probability PercLib.Percolation.Bond Set
open PercLib.GladkovAmalgam PercLib.GladkovAmalgam.FiniteTree.GladkovCS
open scoped ENNReal BigOperators

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Almost-everywhere adaptive realization bound: the native joint numerator is
at most twice the complete higher terminal split sum. -/
theorem nativeJoint_le_two_higherSplitSum_of_rootFree
    (G : SimpleGraph V) (A : Finset V) (root missing : V)
    (q : Sym2 V → unitInterval)
    (hrootA : root ∈ A) (hnonroot : ((A.erase missing).erase root).Nonempty)
    (hmissing : missing ∈ A.erase root)
    (hq : ∀ e, e ∉ G.edgeSet → q e = 0) :
    let T := nativeHigherDfsContinuation G root A missing
    let B := higherRouteAt G root A missing ∩ jointConn (↑A : Set V)
    prodBernoulli (PercLib.GladkovAmalgam.twoProfile q)
        (FiniteTree.joint T B B) ≤ 2 * higherSplitSum q A root missing := by
  let T := nativeHigherDfsContinuation G root A missing
  let B := higherRouteAt G root A missing ∩ jointConn (↑A : Set V)
  let μ := prodBernoulli (PercLib.GladkovAmalgam.twoProfile q)
  let U := ((A.erase root).erase missing).powerset.erase ∅
  let C : Finset V → Set (Config V) := fun S => jointConn (↑(insert missing S) : Set V)
  let E : Finset V → Set (Config V) := fun S => jointConn (↑(A \ S) : Set V)
  have hfalse : ∀ᵐ ν ∂μ, copy false ν ⊆ G.edgeSet := by
    apply (ae_map_iff (measurable_copy false).aemeasurable
      (MeasurableSet.of_discrete : MeasurableSet {ω : Config V | ω ⊆ G.edgeSet})).1
    rw [map_copy q false]
    exact ae_config_subset_host G q hq
  have htrue : ∀ᵐ ν ∂μ, copy true ν ⊆ G.edgeSet := by
    apply (ae_map_iff (measurable_copy true).aemeasurable
      (MeasurableSet.of_discrete : MeasurableSet {ω : Config V | ω ⊆ G.edgeSet})).1
    rw [map_copy q true]
    exact ae_config_subset_host G q hq
  have hsub : FiniteTree.joint T B B ≤ᵐ[μ]
      ⋃ S ∈ U, (FiniteTree.vdbkEvent T (C S) (E S) ∪
        FiniteTree.vdbkEvent T (E S) (C S)) := by
    filter_upwards [hfalse, htrue] with ν hfalseν htrueν
    intro hν
    obtain ⟨S, hSU, hr⟩ := exists_source_realization_nativeHigherDfsContinuation_rootFree
      (G := G) hfalseν htrueν hrootA hnonroot hν
    have hcomp : insert missing (↑((A \ S).erase missing) : Set V) =
        (↑(A \ S) : Set V) := by
      exact_mod_cast insert_missing_erase_sdiff A S root missing hmissing
        (by simpa [U] using hSU)
    have hleft (hr : SharedTreeSplitRealization G T ν (↑S : Set V)
        (↑((A \ S).erase missing) : Set V) missing) :
        ν ∈ FiniteTree.vdbkEvent T (C S) (E S) := by
      have hv := mem_vdbk_of_sharedTreeSplitRealization hr
      simpa only [C, E, Finset.coe_insert, hcomp] using hv
    have hright (hr : SharedTreeSplitRealization G T ν
        (↑((A \ S).erase missing) : Set V) (↑S : Set V) missing) :
        ν ∈ FiniteTree.vdbkEvent T (E S) (C S) := by
      have hv := mem_vdbk_of_sharedTreeSplitRealization hr
      simpa only [C, E, Finset.coe_insert, hcomp] using hv
    simp only [Set.mem_iUnion]
    rcases hr with hr | hr
    · exact ⟨S, hSU, Or.inl (hleft hr)⟩
    · exact ⟨S, hSU, Or.inr (hright hr)⟩
  have hupper : μ (FiniteTree.joint T B B) ≤
      2 * ∑ S ∈ U, law q (C S) * law q (E S) := by
    calc
      μ (FiniteTree.joint T B B) ≤
          μ (⋃ S ∈ U, (FiniteTree.vdbkEvent T (C S) (E S) ∪
            FiniteTree.vdbkEvent T (E S) (C S))) := measure_mono_ae hsub
      _ ≤ ∑ S ∈ U, μ (FiniteTree.vdbkEvent T (C S) (E S) ∪
          FiniteTree.vdbkEvent T (E S) (C S)) := measure_biUnion_finset_le _ _
      _ ≤ ∑ S ∈ U, 2 * (law q (C S) * law q (E S)) := by
        apply Finset.sum_le_sum
        intro S hSU
        have hcomp : insert missing (↑((A \ S).erase missing) : Set V) =
            (↑(A \ S) : Set V) := by
          exact_mod_cast insert_missing_erase_sdiff A S root missing hmissing
            (by simpa [U] using hSU)
        have hCE : μ (FiniteTree.vdbkEvent T (C S) (E S)) ≤
            law q (C S) * law q (E S) := by
          have h := jointConn_vdbk_le T
            (nativeHigherDfsContinuation_wellFormed G root A missing) q
            (↑S : Set V) (↑((A \ S).erase missing) : Set V) missing
          simpa only [C, E, μ, law, Finset.coe_insert, hcomp] using h
        have hEC : μ (FiniteTree.vdbkEvent T (E S) (C S)) ≤
            law q (C S) * law q (E S) := by
          have h := jointConn_vdbk_le T
            (nativeHigherDfsContinuation_wellFormed G root A missing) q
            (↑((A \ S).erase missing) : Set V) (↑S : Set V) missing
          have h' : μ (FiniteTree.vdbkEvent T (E S) (C S)) ≤
              law q (E S) * law q (C S) := by
            simpa only [C, E, μ, law, Finset.coe_insert, hcomp] using h
          exact h'.trans_eq (mul_comm _ _)
        calc
          μ (FiniteTree.vdbkEvent T (C S) (E S) ∪
              FiniteTree.vdbkEvent T (E S) (C S)) ≤
              μ (FiniteTree.vdbkEvent T (C S) (E S)) +
                μ (FiniteTree.vdbkEvent T (E S) (C S)) := measure_union_le _ _
          _ ≤ law q (C S) * law q (E S) + law q (C S) * law q (E S) :=
            add_le_add hCE hEC
          _ = 2 * (law q (C S) * law q (E S)) := by ring
      _ = 2 * ∑ S ∈ U, law q (C S) * law q (E S) := by rw [Finset.mul_sum]
  change μ (FiniteTree.joint T B B) ≤ 2 * higherSplitSum q A root missing
  calc
    μ (FiniteTree.joint T B B) ≤
        2 * ∑ S ∈ U, law q (C S) * law q (E S) := hupper
    _ = 2 * higherSplitSum q A root missing := by rw [higherSplitSum]

/-- The per-route square bound obtained from the actual root-free realization,
with the accepted native continuation/HK supplying the lower bound. -/
theorem routeJoint_sq_le_two_mul_route_mul_higherSplitSum_of_native_rootFree
    (G : SimpleGraph V) (A : Finset V) (root missing : V)
    (q : Sym2 V → unitInterval)
    (hrootA : root ∈ A) (hnonroot : ((A.erase missing).erase root).Nonempty)
    (hmissing : missing ∈ A.erase root)
    (hq : ∀ e, e ∉ G.edgeSet → q e = 0) :
    law q (higherRouteAt G root A missing ∩ jointConn (↑A : Set V)) ^ 2 ≤
      2 * law q (higherRouteAt G root A missing) * higherSplitSum q A root missing := by
  apply routeJoint_sq_le_two_mul_route_mul_higherSplitSum_of_joint_le
    (higherDfsTree G root A missing) (nativeHigherDfsContinuation G root A missing)
    (higherRouteAt G root A missing) A root missing q
    (higherDfsTree_continues_nativeHigherDfsContinuation G root A missing)
    (higherDfsTree_allS G root A missing)
    (higherDfsTree_wellFormed G root A missing)
    (nativeHigherDfsContinuation_wellFormed G root A missing)
    (higherDfsTree_gladkovCS_decides_higherRouteAt G root A missing)
    (evalRevealed_nativeHigherDfsContinuation G root A missing)
  exact nativeJoint_le_two_higherSplitSum_of_rootFree G A root missing q
    hrootA hnonroot hmissing hq

set_option linter.unusedFintypeInType false in
/-- Full finite-host higher-Gladkov assembly at four terminals. This is the
sharper constant 54 from Theorem II.3.1's proof, not its looser headline 108. -/
theorem higherGladkov_four_sq_le_54_majorant_native
    (G : SimpleGraph V) (q : Sym2 V → unitInterval) (A : Finset V) (root : V)
    (hrootA : root ∈ A) (hcard : A.card = 4)
    (hq : ∀ e, e ∉ G.edgeSet → q e = 0) :
    law q (jointConn (↑A : Set V)) ^ 2 ≤ 54 * higherGladkovMajorant q A root := by
  apply higherGladkov_four_sq_le_54_majorant G q A root hrootA hcard
  · exact measure_jointConn_eq_sum_higherRouteAt G root A hrootA (by omega) q hq
  · intro missing hmissing
    have hrootA' : root ∈ A.erase missing := by
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hmissing).1.symm, hrootA⟩
    have hnonroot : ((A.erase missing).erase root).Nonempty := by
      apply Finset.card_pos.mp
      have hc : ((A.erase missing).erase root).card = 2 := by
        have hc' : (A.erase missing).card = 3 := by
          rw [Finset.card_erase_of_mem (Finset.mem_of_mem_erase hmissing), hcard]
        rw [Finset.card_erase_of_mem hrootA', hc']
      omega
    exact routeJoint_sq_le_two_mul_route_mul_higherSplitSum_of_native_rootFree
      G A root missing q hrootA hnonroot hmissing hq

end

end PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS

namespace PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS

#print axioms nativeJoint_le_two_higherSplitSum_of_rootFree
#print axioms routeJoint_sq_le_two_mul_route_mul_higherSplitSum_of_native_rootFree
#print axioms higherGladkov_four_sq_le_54_majorant_native

end PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS
