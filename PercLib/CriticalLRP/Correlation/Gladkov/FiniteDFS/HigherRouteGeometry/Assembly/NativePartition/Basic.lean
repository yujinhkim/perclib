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


/-!
General native finite-host higher Gladkov from smx5l86pc m3.
-/

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
/-- Erasing two distinct elements of a finite set with at least three elements
leaves a nonempty set. This is the exact cardinality input needed by the native
root-free higher-DFS realization. -/
theorem nonempty_erase_erase_of_three_le_card {A : Finset V} {root missing : V}
    (hcard : 3 ≤ A.card) (hrootA : root ∈ A)
    (hmissing : missing ∈ A.erase root) :
    ((A.erase missing).erase root).Nonempty := by
  have hrootA' : root ∈ A.erase missing := by
    exact Finset.mem_erase.mpr
      ⟨(Finset.mem_erase.mp hmissing).1.symm, hrootA⟩
  apply Finset.card_pos.mp
  rw [Finset.card_erase_of_mem hrootA',
    Finset.card_erase_of_mem (Finset.mem_of_mem_erase hmissing)]
  omega

set_option linter.unusedFintypeInType false in
/-- Full native finite-host higher-Gladkov assembly for an arbitrary terminal
set with at least three elements. The exact missing-terminal route partition and
the actual root-free native realization discharge all route premises; neither
`hsplit` nor a per-route realization is assumed. -/
theorem higherGladkov_sq_le_two_mul_card_sq_mul_pow_mul_majorant_native
    (G : SimpleGraph V) (q : Sym2 V → unitInterval) (A : Finset V) (root : V)
    (hrootA : root ∈ A) (hcard : 3 ≤ A.card)
    (hq : ∀ e, e ∉ G.edgeSet → q e = 0) :
    law q (jointConn (↑A : Set V)) ^ 2 ≤
      2 * ((A.card - 1 : ℕ) : ℝ≥0∞) ^ 2 *
        ((2 ^ (A.card - 2) - 1 : ℕ) : ℝ≥0∞) *
          higherGladkovMajorant q A root := by
  apply higherGladkov_sq_le_two_mul_card_sq_mul_pow_mul_majorant
    G q A root hrootA
  · exact measure_jointConn_eq_sum_higherRouteAt
      G root A hrootA (by omega) q hq
  · intro missing hmissing
    exact routeJoint_sq_le_two_mul_route_mul_higherSplitSum_of_native_rootFree
      G A root missing q hrootA
      (nonempty_erase_erase_of_three_le_card hcard hrootA hmissing) hmissing hq

set_option linter.unusedFintypeInType false in
/-- The arbitrary-cardinality native estimate recovers the existing coefficient
`54` at four terminals, without changing the retained three-partition majorant. -/
theorem higherGladkov_four_sq_le_54_majorant_native_of_generic
    (G : SimpleGraph V) (q : Sym2 V → unitInterval) (A : Finset V) (root : V)
    (hrootA : root ∈ A) (hcard : A.card = 4)
    (hq : ∀ e, e ∉ G.edgeSet → q e = 0) :
    law q (jointConn (↑A : Set V)) ^ 2 ≤ 54 * higherGladkovMajorant q A root := by
  have h := higherGladkov_sq_le_two_mul_card_sq_mul_pow_mul_majorant_native
    G q A root hrootA (by omega) hq
  norm_num [hcard] at h ⊢
  exact h

set_option linter.unusedFintypeInType false in
/-- At three terminals the same native estimate has coefficient `8`. -/
theorem higherGladkov_three_sq_le_eight_majorant_native
    (G : SimpleGraph V) (q : Sym2 V → unitInterval) (A : Finset V) (root : V)
    (hrootA : root ∈ A) (hcard : A.card = 3)
    (hq : ∀ e, e ∉ G.edgeSet → q e = 0) :
    law q (jointConn (↑A : Set V)) ^ 2 ≤ 8 * higherGladkovMajorant q A root := by
  have h := higherGladkov_sq_le_two_mul_card_sq_mul_pow_mul_majorant_native
    G q A root hrootA (by omega) hq
  norm_num [hcard] at h ⊢
  exact h


/-!
Full ordered three-partition majorant from smx5l86pc m1.
-/

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The ordered three-nonempty-partition majorant of Theorem II.3.1.  Ordered partitions
are harmless because multiplication is commutative, and make the finite supremum explicit. -/
def threePartitionMajorant (q : Sym2 V → unitInterval) (A : Finset V) : ℝ≥0∞ :=
  A.powerset.sup fun A₁ => A.powerset.sup fun A₂ => A.powerset.sup fun A₃ =>
    if A₁.Nonempty ∧ A₂.Nonempty ∧ A₃.Nonempty ∧
        Disjoint A₁ A₂ ∧ Disjoint A₂ A₃ ∧ Disjoint A₃ A₁ ∧
        A₁ ∪ A₂ ∪ A₃ = A then
      law q (jointConn (↑(A₁ ∪ A₂) : Set V)) *
        (law q (jointConn (↑(A₂ ∪ A₃) : Set V)) *
          law q (jointConn (↑(A₃ ∪ A₁) : Set V)))
    else 0

omit [Fintype V] in
/-- Every retained-terminal split in the native finite-host assembly is a three-block
partition: its blocks are `S`, `{missing}`, and the complement of `insert missing S`. -/
theorem weighted_split_le_threePartitionMajorant
    (q : Sym2 V → unitInterval) (A : Finset V) (root missing : V)
    (hroot : root ∈ A) (hmissing : missing ∈ A.erase root) (S : Finset V)
    (hS : S ∈ ((A.erase root).erase missing).powerset.erase ∅) :
    law q (jointConn (↑(A.erase missing) : Set V)) *
        (law q (jointConn (↑(insert missing S) : Set V)) *
          law q (jointConn (↑(A \ S) : Set V))) ≤
      threePartitionMajorant q A := by
  let A₁ := A \ insert missing S
  have hSsub : S ⊆ ((A.erase root).erase missing) :=
    Finset.mem_powerset.mp (Finset.mem_of_mem_erase hS)
  have hSroot : S ⊆ A.erase root := hSsub.trans (Finset.erase_subset _ _)
  have hSA : S ⊆ A := hSroot.trans (Finset.erase_subset _ _)
  have hmS : missing ∉ S := by
    intro hm
    exact (Finset.mem_erase.mp (hSsub hm)).1 rfl
  have hrS : root ∉ S := by
    intro hr
    exact (Finset.mem_erase.mp (hSroot hr)).1 rfl
  have hmA : missing ∈ A := Finset.mem_of_mem_erase hmissing
  have hA₁mem : root ∈ A₁ := by
    exact Finset.mem_sdiff.mpr
      ⟨hroot, by simp [hrS, (Finset.mem_erase.mp hmissing).1.symm]⟩
  have hA₁_ne : A₁.Nonempty := ⟨root, hA₁mem⟩
  have hS_ne : S.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hS).1
  have hA₁A₂ : A₁ ∪ S = A.erase missing := by
    ext v
    simp only [A₁, Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert,
      Finset.mem_erase]
    constructor
    · rintro (⟨hvA, hv⟩ | hvS)
      · exact ⟨fun hvm => hv (Or.inl hvm), hvA⟩
      · exact ⟨fun hvm => hmS (hvm ▸ hvS), hSA hvS⟩
    · rintro ⟨hvm, hvA⟩
      by_cases hvS : v ∈ S
      · exact Or.inr hvS
      · exact Or.inl ⟨hvA, by simp [hvm, hvS]⟩
  have hA₂A₃ : insert missing S = S ∪ {missing} := by
    ext v
    simp
  have hA₃A₁ : {missing} ∪ A₁ = A \ S := by
    ext v
    simp only [A₁, Finset.mem_union, Finset.mem_singleton, Finset.mem_sdiff,
      Finset.mem_insert]
    constructor
    · rintro (rfl | ⟨hvA, hv⟩)
      · exact ⟨hmA, hmS⟩
      · exact ⟨hvA, fun hvS => hv (Or.inr hvS)⟩
    · rintro ⟨hvA, hvS⟩
      by_cases hvm : v = missing
      · exact Or.inl hvm
      · exact Or.inr ⟨hvA, by simp [hvm, hvS]⟩
  have hdisj₁₂ : Disjoint A₁ S := by
    exact Finset.disjoint_left.mpr fun _ hv₁ hvS =>
      (Finset.mem_sdiff.mp hv₁).2 (Finset.mem_insert_of_mem hvS)
  have hdisj₂₃ : Disjoint S {missing} := by
    simpa using Finset.disjoint_singleton_right.mpr hmS
  have hdisj₃₁ : Disjoint {missing} A₁ := by
    refine Finset.disjoint_left.mpr ?_
    intro v hv hm₁
    rw [Finset.mem_singleton.mp hv] at hm₁
    exact (Finset.mem_sdiff.mp hm₁).2 (Finset.mem_insert_self missing S)
  have hunion : A₁ ∪ S ∪ {missing} = A := by
    rw [hA₁A₂]
    ext v
    simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]
    constructor
    · rintro (⟨_, hvA⟩ | rfl)
      · exact hvA
      · exact hmA
    · intro hvA
      by_cases hvm : v = missing
      · exact Or.inr hvm
      · exact Or.inl ⟨hvm, hvA⟩
  have hunion' : A.erase missing ∪ {missing} = A := by
    rw [← hA₁A₂]
    exact hunion
  classical
  unfold threePartitionMajorant
  refine Finset.le_sup_of_le (b := A₁) (Finset.mem_powerset.mpr ?_) ?_
  · exact Finset.sdiff_subset
  refine Finset.le_sup_of_le (b := S) (Finset.mem_powerset.mpr hSA) ?_
  refine Finset.le_sup_of_le (b := {missing}) (Finset.mem_powerset.mpr ?_) ?_
  · exact Finset.singleton_subset_iff.mpr hmA
  · rw [hA₁A₂, ← hA₂A₃, hA₃A₁]
    simp only [hA₁_ne, hS_ne, Finset.singleton_nonempty, hdisj₁₂, hdisj₂₃,
      hdisj₃₁, hunion', and_true, ite_true]
    exact le_rfl

omit [Fintype V] in
/-- The native root-restricted majorant is at most the majorant over all ordered
three-nonempty-block partitions; no split summand is identified with another one. -/
theorem higherGladkovMajorant_le_threePartitionMajorant
    (q : Sym2 V → unitInterval) (A : Finset V) (root : V) (hroot : root ∈ A) :
    higherGladkovMajorant q A root ≤ threePartitionMajorant q A := by
  unfold higherGladkovMajorant
  apply Finset.sup_le
  intro missing hmissing
  apply Finset.sup_le
  intro S hS
  exact weighted_split_le_threePartitionMajorant q A root missing hroot hmissing S hS

set_option linter.unusedFintypeInType false in
/-- Four-terminal finite-host higher Gladkov with the full three-partition majorant and
the sharper constant `54` proved by the native assembly. -/
theorem higherGladkov_four_sq_le_54_threePartitionMajorant_native
    (G : SimpleGraph V) (q : Sym2 V → unitInterval) (A : Finset V) (root : V)
    (hrootA : root ∈ A) (hcard : A.card = 4)
    (hq : ∀ e, e ∉ G.edgeSet → q e = 0) :
    law q (jointConn (↑A : Set V)) ^ 2 ≤ 54 * threePartitionMajorant q A := by
  calc
    law q (jointConn (↑A : Set V)) ^ 2 ≤ 54 * higherGladkovMajorant q A root :=
      higherGladkov_four_sq_le_54_majorant_native G q A root hrootA hcard hq
    _ ≤ 54 * threePartitionMajorant q A := by
      exact mul_le_mul (le_refl _)
        (higherGladkovMajorant_le_threePartitionMajorant q A root hrootA) bot_le bot_le

set_option linter.unusedFintypeInType false in
/-- The same full-partition estimate with the printed headline constant `108 = 4 * 3^2 *
(2^2 - 1)` of Theorem II.3.1.  This remains a finite-host theorem. -/
theorem higherGladkov_four_sq_le_108_threePartitionMajorant_native
    (G : SimpleGraph V) (q : Sym2 V → unitInterval) (A : Finset V) (root : V)
    (hrootA : root ∈ A) (hcard : A.card = 4)
    (hq : ∀ e, e ∉ G.edgeSet → q e = 0) :
    law q (jointConn (↑A : Set V)) ^ 2 ≤ 108 * threePartitionMajorant q A := by
  calc
    law q (jointConn (↑A : Set V)) ^ 2 ≤ 54 * threePartitionMajorant q A :=
      higherGladkov_four_sq_le_54_threePartitionMajorant_native G q A root hrootA hcard hq
    _ ≤ 108 * threePartitionMajorant q A := by
      gcongr
      norm_num

end

end PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS

namespace PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS

#print axioms nativeJoint_le_two_higherSplitSum_of_rootFree
#print axioms routeJoint_sq_le_two_mul_route_mul_higherSplitSum_of_native_rootFree
#print axioms higherGladkov_four_sq_le_54_majorant_native

end PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS
