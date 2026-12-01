/-
Accepted and independently rebuilt from Ultramath `smx434dkv`, member `m6`.
Production review base `e6e1939aa3f80ee19b5a921ee9540a6982690476`;
reviewed scratch source `.ultramath/smx434dkv/m6/BoundedSharpness/Defs.lean`.

Copyright (c) 2026 PercLib contributors. Released under Apache 2.0.

Counterexample objects for the sharpness input of Hutchcroft,
*Critical long-range percolation I: High effective dimension*, arXiv:2508.18807v1,
proof of Lemma I.4.1 (source gap I.4.g3).  These are counterexample objects,
not replacements for the paper's translation-invariant lattice kernel.
-/
module

public import PercLib.CriticalLRP.BushRefute
public import PercLib.CriticalLRP.Models.BinaryTree.CriticalPoint.CriticalPoint
public import PercLib.Percolation.Bond.DisjointUnion

/-!
# Bounded pointwise intensity does not imply sharpness in general

A disjoint union of the finite-bush obstruction and a scaled binary tree
refutes the generic implication from a strict threshold and no infinite
cluster to finite rooted first moment. The example has unbounded row sums and
is not translation invariant; it says nothing against the lattice input.
-/

set_option autoImplicit false
set_option linter.hashCommand false

open MeasureTheory Measure Filter Set
open scoped ENNReal Topology

@[expose] public section

namespace PercLib.CriticalLRP.BoundedSharpness

open PercLib.CriticalLRP
open PercLib.Percolation.Bond

attribute [local instance] Classical.propDecidable

/-- Scale used on the detached binary tree.  At global parameters `2` and `5`
the effective tree parameters are respectively `logTwo / 2` and `5 * logTwo / 4`. -/
noncomputable def treeScale : NNReal := logTwo / 4

/-- The detached tree kernel, with its original parent/child edges retained. -/
noncomputable def scaledTreeKernel (e : Sym2 (List (Fin 2))) : ℝ :=
  (treeScale : ℝ) * binaryTreeKernel e

/-- Vertices of the finite-bush/binary-tree counterexample. -/
abbrev MixedVertex := BushRefute.W ⊕ List (Fin 2)

/-- The finite-bush kernel and an independently scaled binary tree, with zero intensity
on every cross pair.  The type `Sym2.lift` keeps the canonical unordered-pair carrier;
no graph or probability-law replacement is made. -/
noncomputable def mixedProfile : Sym2 MixedVertex → ℝ :=
  Sym2.lift ⟨fun v w => match v, w with
    | Sum.inl a, Sum.inl b => BushRefute.kernel s(a, b)
    | Sum.inr t, Sum.inr u => scaledTreeKernel s(t, u)
    | _, _ => 0, by
      intro v w
      cases v <;> cases w <;>
        simp only [scaledTreeKernel, Sym2.eq_swap]⟩

/-- Each fan weight is at most one. -/
theorem fanWeight_le_one (x : BushRefute.W) : BushRefute.fanWeight x ≤ 1 := by
  cases x with
  | root | leaf => exact zero_le_one
  | hub n =>
      exact pow_le_one₀ (by norm_num) (by norm_num)

/-- A uniform bound for the finite-bush intensity (the looser constant `3` avoids
having to split mutually exclusive support cases). -/
theorem bushKernel_le_three (e : Sym2 BushRefute.W) : BushRefute.kernel e ≤ 3 := by
  obtain ⟨x, y⟩ := e
  rw [BushRefute.kernel_mk]
  have hx := fanWeight_le_one x
  have hy := fanWeight_le_one y
  unfold BushRefute.pairIntensity
  have h₁ : (if ∃ n, x = BushRefute.W.root ∧ y = BushRefute.W.hub n then
      BushRefute.fanWeight y else 0) ≤ 1 := by
    split_ifs
    · exact hy
    · exact zero_le_one
  have h₂ : (if ∃ n, y = BushRefute.W.root ∧ x = BushRefute.W.hub n then
      BushRefute.fanWeight x else 0) ≤ 1 := by
    split_ifs
    · exact hx
    · exact zero_le_one
  have h₃ : (if BushRefute.bushPair x y then (1 : ℝ) else (0 : ℝ)) ≤ 1 := by
    split_ifs <;> norm_num
  calc
    _ ≤ 1 + 1 + 1 := add_le_add (add_le_add h₁ h₂) h₃
    _ = 3 := by norm_num

/-- Nonnegativity of the scaled tree kernel. -/
theorem scaledTreeKernel_nonneg (e : Sym2 (List (Fin 2))) : 0 ≤ scaledTreeKernel e := by
  exact mul_nonneg (NNReal.coe_nonneg _) (binaryTreeKernel_nonneg e)

/-- The tree kernel itself is at most one. -/
theorem binaryTreeKernel_le_one (e : Sym2 (List (Fin 2))) : binaryTreeKernel e ≤ 1 := by
  unfold binaryTreeKernel
  split_ifs <;> norm_num

/-- The scale is at most one. -/
theorem treeScale_coe_le_one : (treeScale : ℝ) ≤ 1 := by
  rw [treeScale, NNReal.coe_div, logTwo_coe]
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  norm_num at h ⊢
  have hlog := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
  linarith

/-- Nonnegativity of the mixed intensity. -/
theorem mixedProfile_nonneg (e : Sym2 MixedVertex) : 0 ≤ mixedProfile e := by
  obtain ⟨v, w⟩ := e
  cases v with
  | inl v =>
      cases w with
      | inl w => exact BushRefute.kernel_nonneg s(v, w)
      | inr w => exact le_rfl
  | inr v =>
      cases w with
      | inl w => exact le_rfl
      | inr w => exact scaledTreeKernel_nonneg s(v, w)

/-- The entire mixed intensity is uniformly bounded by `3`. -/
theorem mixedProfile_le_three (e : Sym2 MixedVertex) : mixedProfile e ≤ 3 := by
  obtain ⟨v, w⟩ := e
  cases v with
  | inl v =>
      cases w with
      | inl w => exact bushKernel_le_three s(v, w)
      | inr w => simp [mixedProfile]
  | inr v =>
      cases w with
      | inl w => simp [mixedProfile]
      | inr w =>
          rw [show mixedProfile s(Sum.inr v, Sum.inr w) = scaledTreeKernel s(v, w) from rfl]
          rw [scaledTreeKernel]
          have h := mul_le_mul_of_nonneg_left (binaryTreeKernel_le_one s(v, w))
            (NNReal.coe_nonneg treeScale)
          have ht := treeScale_coe_le_one
          linarith

/-- No cross pair is open under the mixed law. -/
theorem bernoulliEdgeProb_mixed_cross (β : NNReal) (a : BushRefute.W)
    (t : List (Fin 2)) :
    bernoulliEdgeProb mixedProfile mixedProfile_nonneg β s(Sum.inl a, Sum.inr t) = 0 := by
  apply Subtype.ext
  rw [bernoulliEdgeProb_coe]
  change 1 - Real.exp (-((β : ℝ) * 0)) = 0
  simp

/-- The left marginal is exactly the finite-bush law at the same parameter. -/
theorem bernoulliEdgeProb_mixed_inl (β : NNReal) :
    (fun e => bernoulliEdgeProb mixedProfile mixedProfile_nonneg β (Sym2.map Sum.inl e)) =
      bernoulliEdgeProb BushRefute.kernel BushRefute.kernel_nonneg β := by
  funext e
  obtain ⟨a, b⟩ := e
  apply Subtype.ext
  rw [bernoulliEdgeProb_coe, bernoulliEdgeProb_coe]
  rfl

/-- Scaling intensity commutes with the exponential intensity parametrization. -/
theorem bernoulliEdgeProb_scaledTree (β : NNReal) :
    bernoulliEdgeProb scaledTreeKernel scaledTreeKernel_nonneg β =
      bernoulliEdgeProb binaryTreeKernel binaryTreeKernel_nonneg (β * treeScale) := by
  funext e
  apply Subtype.ext
  rw [bernoulliEdgeProb_coe, bernoulliEdgeProb_coe, scaledTreeKernel,
    NNReal.coe_mul, mul_assoc]

/-- The right marginal is the original binary tree at the effective parameter `β treeScale`. -/
theorem bernoulliEdgeProb_mixed_inr (β : NNReal) :
    (fun e => bernoulliEdgeProb mixedProfile mixedProfile_nonneg β (Sym2.map Sum.inr e)) =
      bernoulliEdgeProb binaryTreeKernel binaryTreeKernel_nonneg (β * treeScale) := by
  rw [← bernoulliEdgeProb_scaledTree]
  funext e
  obtain ⟨t, u⟩ := e
  apply Subtype.ext
  rw [bernoulliEdgeProb_coe, bernoulliEdgeProb_coe]
  rfl

/-- The scaled tree has its literal `longRangeMeasure`. -/
theorem longRangeMeasure_scaledTree (β : NNReal) :
    longRangeMeasure scaledTreeKernel scaledTreeKernel_nonneg β =
      longRangeMeasure binaryTreeKernel binaryTreeKernel_nonneg (β * treeScale) := by
  rw [longRangeMeasure, longRangeMeasure, bernoulliEdgeProb_scaledTree]

/-- Global percolation under the mixed law, with no cutoff or real-valued coercion. -/
theorem mixed_infiniteClusterProb (β : NNReal) :
    infiniteClusterProb mixedProfile mixedProfile_nonneg β =
      1 - (1 - infiniteClusterProb BushRefute.kernel BushRefute.kernel_nonneg β) *
        (1 - infiniteClusterProb binaryTreeKernel binaryTreeKernel_nonneg (β * treeScale)) := by
  have hset : existsInfiniteClusterEvent MixedVertex =
      {ω : Config MixedVertex | ∃ x, (cluster ω x).Infinite} := by
    ext ω
    simp only [mem_existsInfiniteClusterEvent, mem_ofPred_eq]
    exact exists_congr fun x => inInfiniteCluster_iff_infinite ω x
  have hsetL : existsInfiniteClusterEvent BushRefute.W =
      {ω : Config BushRefute.W | ∃ x, (cluster ω x).Infinite} := by
    ext ω
    simp only [mem_existsInfiniteClusterEvent, mem_ofPred_eq]
    exact exists_congr fun x => inInfiniteCluster_iff_infinite ω x
  have hsetR : existsInfiniteClusterEvent (List (Fin 2)) =
      {ω : Config (List (Fin 2)) | ∃ x, (cluster ω x).Infinite} := by
    ext ω
    simp only [mem_existsInfiniteClusterEvent, mem_ofPred_eq]
    exact exists_congr fun x => inInfiniteCluster_iff_infinite ω x
  rw [infiniteClusterProb, infiniteClusterProb, infiniteClusterProb,
    longRangeMeasure, longRangeMeasure, longRangeMeasure, hset, hsetL, hsetR]
  change PercLib.Percolation.Bond.law
    (bernoulliEdgeProb mixedProfile mixedProfile_nonneg β) _ = _
  rw [law_exists_cluster_infinite_sum _
    (bernoulliEdgeProb_mixed_cross β), bernoulliEdgeProb_mixed_inl,
    bernoulliEdgeProb_mixed_inr]

/-- Effective tree parameter at global `β = 2`. -/
theorem two_mul_treeScale : 2 * treeScale = logTwo / 2 := by
  rw [treeScale]
  apply Subtype.ext
  norm_num [logTwo_coe]
  ring

/-- Effective tree parameter at global `β = 5`. -/
theorem five_mul_treeScale : 5 * treeScale = 5 * logTwo / 4 := by
  rw [treeScale]
  ring

/-- The detached tree is subcritical at global parameter `2`. -/
theorem scaledTree_infiniteClusterProb_two_zero :
    infiniteClusterProb scaledTreeKernel scaledTreeKernel_nonneg 2 = 0 := by
  rw [infiniteClusterProb, longRangeMeasure_scaledTree, two_mul_treeScale]
  exact infiniteClusterProb_binaryTreeKernel_eq_zero_of_pos_of_lt_logTwo (logTwo / 2)
    (div_pos zero_lt_logTwo (by norm_num)) (div_lt_self zero_lt_logTwo (by norm_num))

/-- The detached tree percolates at global parameter `5`. -/
theorem scaledTree_infiniteClusterProb_five_one :
    infiniteClusterProb scaledTreeKernel scaledTreeKernel_nonneg 5 = 1 := by
  rw [infiniteClusterProb, longRangeMeasure_scaledTree, five_mul_treeScale]
  have hmem : 5 * logTwo / 4 ∈ criticalBetaSet binaryTreeKernel binaryTreeKernel_nonneg := by
    rw [criticalBetaSet_binaryTreeKernel_eq_Ioi, criticalBeta_binaryTreeKernel_eq_logTwo]
    change logTwo < 5 * logTwo / 4
    rw [← NNReal.coe_lt_coe]
    simp only [NNReal.coe_mul, NNReal.coe_div, NNReal.coe_ofNat, logTwo_coe]
    have hlog := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    nlinarith
  exact hmem

end PercLib.CriticalLRP.BoundedSharpness

namespace PercLib.CriticalLRP.BoundedSharpness

open PercLib.CriticalLRP
open PercLib.Percolation.Bond

attribute [local instance] Classical.propDecidable

/-- Nonvacuity: a cross-section of the fan support has positive intensity. -/
theorem mixedProfile_root_hub_zero :
    mixedProfile s(Sum.inl BushRefute.W.root, Sum.inl (BushRefute.W.hub 0)) = 1 := by
  change BushRefute.kernel s(BushRefute.W.root, BushRefute.W.hub 0) = 1
  rw [BushRefute.kernel_mk, BushRefute.pairIntensity_root_hub]
  norm_num

/-- There is no infinite cluster in the mixed model at `β = 1`. -/
theorem mixed_infiniteClusterProb_one_zero :
    infiniteClusterProb mixedProfile mixedProfile_nonneg 1 = 0 := by
  have htree : infiniteClusterProb binaryTreeKernel binaryTreeKernel_nonneg
      (1 * treeScale) = 0 := by
    rw [one_mul, treeScale]
    exact infiniteClusterProb_binaryTreeKernel_eq_zero_of_pos_of_lt_logTwo (logTwo / 4)
      (div_pos zero_lt_logTwo (by norm_num))
      (div_lt_self zero_lt_logTwo (by norm_num))
  rw [mixed_infiniteClusterProb, BushRefute.infiniteClusterProb_eq_zero, htree]
  norm_num

/-- There is no infinite cluster in the mixed model at `β = 2` either. -/
theorem mixed_infiniteClusterProb_two_zero :
    infiniteClusterProb mixedProfile mixedProfile_nonneg 2 = 0 := by
  have htree := scaledTree_infiniteClusterProb_two_zero
  rw [infiniteClusterProb, longRangeMeasure_scaledTree] at htree
  change infiniteClusterProb binaryTreeKernel binaryTreeKernel_nonneg
    (2 * treeScale) = 0 at htree
  rw [mixed_infiniteClusterProb, BushRefute.infiniteClusterProb_eq_zero, htree]
  norm_num

/-- The tree drives almost-sure mixed percolation at `β = 5`. -/
theorem mixed_infiniteClusterProb_five_one :
    infiniteClusterProb mixedProfile mixedProfile_nonneg 5 = 1 := by
  have htree := scaledTree_infiniteClusterProb_five_one
  rw [infiniteClusterProb, longRangeMeasure_scaledTree] at htree
  change infiniteClusterProb binaryTreeKernel binaryTreeKernel_nonneg
    (5 * treeScale) = 1 at htree
  rw [mixed_infiniteClusterProb, BushRefute.infiniteClusterProb_eq_zero, htree]
  norm_num

/-- The percolating parameter set is genuinely nonempty. -/
theorem mixed_criticalBetaSet_nonempty :
    (criticalBetaSet mixedProfile mixedProfile_nonneg).Nonempty := by
  exact ⟨5, mixed_infiniteClusterProb_five_one⟩

/-- At least `2`: anything smaller would percolate at `2` by monotonicity. -/
theorem two_le_criticalBeta_mixed :
    (2 : NNReal) ≤ criticalBeta mixedProfile mixedProfile_nonneg := by
  refine le_csInf mixed_criticalBetaSet_nonempty ?_
  intro b hb
  by_contra hlt
  have hmem : (2 : NNReal) ∈ criticalBetaSet mixedProfile mixedProfile_nonneg :=
    criticalBetaSet_isUpperSet (le_of_lt (not_le.1 hlt)) hb
  rw [mem_criticalBetaSet_iff, mixed_infiniteClusterProb_two_zero] at hmem
  exact zero_ne_one hmem

/-- In particular the parameter `1`, where the finite-bush mean is infinite, is
strictly subcritical in the literal `criticalBeta` sense. -/
theorem one_lt_criticalBeta_mixed :
    (1 : NNReal) < criticalBeta mixedProfile mixedProfile_nonneg :=
  lt_of_lt_of_le one_lt_two two_le_criticalBeta_mixed

/-- The finite-bush root retains its infinite native first moment in the disjoint union. -/
theorem mixed_lintegral_clusterVol_one_eq_top :
    (∫⁻ ω, clusterVol ω (Sum.inl BushRefute.W.root)
      ∂(longRangeMeasure mixedProfile mixedProfile_nonneg 1)) = ⊤ := by
  change chi (bernoulliEdgeProb mixedProfile mixedProfile_nonneg 1)
    (Sum.inl BushRefute.W.root) = ⊤
  rw [chi_inl _ (bernoulliEdgeProb_mixed_cross 1), bernoulliEdgeProb_mixed_inl]
  exact BushRefute.lintegral_clusterVol_root_eq_top 1 (by norm_num)

/-- **The precise strict-threshold obstruction.**  A uniformly bounded canonical
nonnegative intensity can have `1 < β_c`, no infinite cluster at `β = 1`, and infinite
uncut expected cluster volume at `β = 1`. -/
theorem exists_strictly_subcritical_bounded_intensity_infinite_mean :
    ∃ (J : Sym2 MixedVertex → ℝ) (hJ : ∀ e, 0 ≤ J e) (β : NNReal)
      (v : MixedVertex),
      (∀ e, J e ≤ 3) ∧ β < criticalBeta J hJ ∧
      infiniteClusterProb J hJ β = 0 ∧
      (∫⁻ ω, clusterVol ω v ∂(longRangeMeasure J hJ β)) = ⊤ := by
  exact ⟨mixedProfile, mixedProfile_nonneg, 1, Sum.inl BushRefute.W.root,
    mixedProfile_le_three, one_lt_criticalBeta_mixed,
    mixed_infiniteClusterProb_one_zero, mixed_lintegral_clusterVol_one_eq_top⟩

/-- The general inference used nowhere in the lattice proof is genuinely false, even
with a uniform intensity bound and a strict inequality `β < β_c`. -/
theorem not_forall_strictly_subcritical_bounded_imp_finite_mean :
    ¬ ∀ (V : Type) [Countable V] (J : Sym2 V → ℝ) (hJ : ∀ e, 0 ≤ J e)
      (β : NNReal), (∀ e, J e ≤ 3) → β < criticalBeta J hJ →
      infiniteClusterProb J hJ β = 0 →
      ∀ v : V, (∫⁻ ω, clusterVol ω v ∂(longRangeMeasure J hJ β)) ≠ ⊤ := by
  intro h
  have hfin := h MixedVertex mixedProfile mixedProfile_nonneg 1
    mixedProfile_le_three one_lt_criticalBeta_mixed mixed_infiniteClusterProb_one_zero
    (Sum.inl BushRefute.W.root)
  exact hfin mixed_lintegral_clusterVol_one_eq_top

end PercLib.CriticalLRP.BoundedSharpness

#print axioms PercLib.CriticalLRP.BoundedSharpness.mixedProfile_le_three
#print axioms PercLib.CriticalLRP.BoundedSharpness.mixed_infiniteClusterProb
#print axioms PercLib.CriticalLRP.BoundedSharpness.two_le_criticalBeta_mixed
#print axioms PercLib.CriticalLRP.BoundedSharpness.one_lt_criticalBeta_mixed
#print axioms PercLib.CriticalLRP.BoundedSharpness.mixed_lintegral_clusterVol_one_eq_top
#print axioms
  PercLib.CriticalLRP.BoundedSharpness.exists_strictly_subcritical_bounded_intensity_infinite_mean
#print axioms
  PercLib.CriticalLRP.BoundedSharpness.not_forall_strictly_subcritical_bounded_imp_finite_mean

namespace PercLib.CriticalLRP.BoundedSharpness

open PercLib.CriticalLRP

attribute [local instance] Classical.propDecidable

/-- The detached tree does not repair the bush's unbounded intensity rows: every
finite bound is already exceeded on the left component. -/
theorem mixed_rows_unbounded (M : ℝ≥0∞) (hM : M ≠ ⊤) :
    ∃ v : MixedVertex, M ≤ ∑' w : MixedVertex,
      (if w = v then 0 else ENNReal.ofReal (mixedProfile s(v, w))) := by
  obtain ⟨v, hv⟩ := BushRefute.rows_unbounded M hM
  refine ⟨Sum.inl v, hv.trans ?_⟩
  let g : MixedVertex → ℝ≥0∞ := fun w =>
    if w = Sum.inl v then 0 else ENNReal.ofReal (mixedProfile s(Sum.inl v, w))
  calc
    (∑' w : BushRefute.W,
        (if w = v then 0 else ENNReal.ofReal (BushRefute.kernel s(v, w))))
        = ∑' w : BushRefute.W, g (Sum.inl w) := by
          apply tsum_congr
          intro w
          by_cases h : w = v
          · subst w
            simp [g]
          · simp [g, h, mixedProfile]
    _ ≤ ∑' w : MixedVertex, g w :=
      ENNReal.tsum_comp_le_tsum_of_injective Sum.inl_injective g
    _ = ∑' w : MixedVertex,
        (if w = Sum.inl v then 0 else ENNReal.ofReal (mixedProfile s(Sum.inl v, w))) := rfl

end PercLib.CriticalLRP.BoundedSharpness

#print axioms PercLib.CriticalLRP.BoundedSharpness.mixed_rows_unbounded
