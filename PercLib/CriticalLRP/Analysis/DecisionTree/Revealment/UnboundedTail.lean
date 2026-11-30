/-
m2 / swarm smx3a0vub / direction d3.

# Removing the depth truncation from the revenue side of the adaptive KL bound

The production theorem
`LRP.ClusterReplay.AdaptiveSequence.StreamKL.ofReal_replay_klStream_le_clusterTail`
(`AdaptivePlan/KLRev.lean`, production commit `d26461e7`) bounds the depth-`k` KL between
the intensities `β₁ ≤ β₂` of the *canonical cap-`n` replay tree* by

`C(β₁,β₂) * A * ∑ j ∈ Icc 1 n, P_β₁ { |K_root| ≥ min n j }`,

where `A` is the common incident total `weightAtE lftSym rgtSym J v` and `|K_root|` is the
volume of the cluster of `root` in the *unbounded* configuration; the cap `min n` only
truncates the depth of the cluster-volume tail that the cap-`n` exploration can see.

This file proves that **the truncation on the revenue side is not needed**: for every
`j ≤ n` the event `{j ≤ min n |K_root|}` *is* the event `{j ≤ |K_root|}`, so the cap-`n`
revenue is exactly the `n`-th partial sum of the tail of the unbounded cluster volume

`∑ j ∈ Icc 1 n, P_β₁ {j ≤ min n |K_root|} = ∑ k ∈ range n, P_β₁ {k + 1 ≤ |K_root|}`,

and therefore, for every cap depth `n ≥ 1`, the finite KL bound already holds with the
*uptruncated* cluster-volume tail `∑' k, P_β₁ {k + 1 ≤ |K_root|}` on the right.
The cap-depth revenues are the partial sums of that series
(`sum_cap_clusterTail_eq_sum_range`), hence monotone in `n` (`monotone_cap_clusterTail`),
and their supremum is the untruncated tail (`iSup_capTail_eq_unboundedTail`); so the
resulting bound is uniform in the cap depth `n`.  That untruncated series is the layer-cake
series of the expected cluster volume `χ_{β₁} = E_{β₁}|K_0|` (the integral identity is not
formalised here), which is the revenue object of the source's displayed comparison as quoted by
production's `docs/CRITICAL_LRP_TAIL_COMPARISON.md` (arXiv:2106.06400); the source display also
carries an additive `2/n` term that has no counterpart in this Lean chain, and reconciling the two
is not attempted here.

What this does *not* do (the honest remaining gap, unchanged by this file):

* the revenue tail `∑' k, P_β₁ {k + 1 ≤ |K_root|}` is an `ℝ≥0∞` series and may be `⊤`,
  in which case the bound is vacuous; a finite statement needs the finiteness of that
  series (`mul_tail_ne_top` below records exactly the shape of that obligation);
* the *left* side is still `klStream` of the cap-`n` replay tree.  This file bounds the
  supremum over cap depths of those bounded-model KLs (`iSup_ofReal_klStream_le_...`), but it
  does **not** identify that supremum with the depth-`k` KL of an infinite-depth exploration;
  the `klStream` of a cap-`n` tree is not known to be monotone in `n`, and no supremum may be
  pushed inside `klStream`.  That identification is exactly what remains.

## The revenue is a sum of canonical halting probabilities

`LRP.ClusterReveal.canonical_haltingSet` identifies the halting set of the cap-`j` replay tree
with the cluster-tail event `{|K_root| ≥ j}`.  Transported to `P_β = longRangeMeasure J hJ β`
this gives `longRangeMeasure_clusterTail_eq_halting`, hence
`sum_cap_clusterTail_eq_sum_range_halting` (the cap-`n` revenue is the first `n` halting
probabilities, one per cap level) and `tsum_clusterTail_eq_tsum_halting` (the untruncated
revenue is all of them).  So both sides of `ofReal_replay_klStream_le_haltingTail` are
statements about the same canonical replay family.

## Summability of the real KL series is *derived*, not assumed

`Revealment/AllTimeObstruction.lean` shows that `ENNReal.ofReal` cannot be moved through a `tsum`
of a non-summable real family, so the production all-time bridge has to assume summability of its
real weight series.  For the *divergence* series the revealment bound supplies the majorant: the
bound at depth `m` does not depend on `m`, the per-node divergences are nonnegative
(`stepKL_nonneg`), so the depth-KLs are monotone (`klStream_mono_depth`) with all partial sums
below one constant.  Hence `summable_stepKL` and the all-depth bound
`tsum_stepKL_le_unboundedClusterTail`: the whole relative entropy of the cap-`n` answer stream is
bounded, for every cap depth `n`, by `(β₂-β₁)²/(2β₁) · A · ∑' j P_β₁ {j+1 ≤ |K_root|}`.  What is
still assumed there is only `hAne : A ≠ ⊤` and `hrev : ∑' j P_β₁ {j+1 ≤ |K_root|} ≠ ⊤`, i.e. the
two finiteness items the campaign records as not established at the source.

Compile from the production checkout with
`lake env lean -DwarningAsError=true -DautoImplicit=false -Dweak.linter.mathlibStandardSet=true`.
-/
module

public import PercLib.CriticalLRP.Analysis.DecisionTree.AdaptivePlan.KLRevLE
public import PercLib.CriticalLRP.Analysis.DecisionTree.AdaptivePlan.NonnegKL

/-! # Untruncated cluster revenue and nonnegative all-depth replay KL -/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace LRP.ClusterReplay.AdaptiveSequence.StreamKL

open LRP.ClusterReveal
open LRP.ClusterReplay.RevealmentCharge

variable {V : Type*} [Countable V]

/-! ## The cap in the cluster tail event -/

/-- **The depth cap does not change the cluster-tail event.**  For `j ≤ n` the event
`{ω : j ≤ min n |K_root(ω)|}` is literally the und truncated event `{ω : j ≤ |K_root(ω)|}`,
because `j ≤ min n x ↔ j ≤ n ∧ j ≤ x`.  This is the exact reason the `min n` appearing in
`revealment_budget_clusterTail_le` can be removed from the revenue side. -/
theorem clusterTailEvent_cap_eq (root : V) {j n : ℕ} (hj : j ≤ n) :
    {ω : PercLib.CriticalLRP.Config V |
        (j : ℝ≥0∞) ≤ min (n : ℝ≥0∞) (PercLib.CriticalLRP.clusterVol ω root)}
      = {ω : PercLib.CriticalLRP.Config V |
        (j : ℝ≥0∞) ≤ PercLib.CriticalLRP.clusterVol ω root} := by
  ext ω
  simp only [Set.mem_ofPred_eq, le_min_iff]
  have hjn : (j : ℝ≥0∞) ≤ (n : ℝ≥0∞) := by exact_mod_cast hj
  exact and_iff_right hjn

/-- The side condition `j ≤ n` in `clusterTailEvent_cap_eq` cannot be dropped: at `j = n + 1`
and `|K_root| = ⊤` the capped event is empty while the untruncated one holds, since
`min n ⊤ = n < n + 1`. -/
theorem clusterTailEvent_cap_ne_succ_of_infinite (root : V) {n : ℕ}
    (hinf : ∃ ω : PercLib.CriticalLRP.Config V,
      PercLib.CriticalLRP.clusterVol ω root = ⊤) :
    {ω : PercLib.CriticalLRP.Config V | ((n + 1 : ℕ) : ℝ≥0∞) ≤
        min (n : ℝ≥0∞) (PercLib.CriticalLRP.clusterVol ω root)}
      ≠ {ω : PercLib.CriticalLRP.Config V |
        ((n + 1 : ℕ) : ℝ≥0∞) ≤ PercLib.CriticalLRP.clusterVol ω root} := by
  obtain ⟨ω, hω⟩ := hinf
  intro heq
  have hmem : ω ∈ {ω : PercLib.CriticalLRP.Config V |
      ((n + 1 : ℕ) : ℝ≥0∞) ≤ PercLib.CriticalLRP.clusterVol ω root} := by
    simp [hω]
  rw [← heq] at hmem
  simp only [Set.mem_ofPred_eq] at hmem
  rw [hω, min_eq_left (le_top : (n : ℝ≥0∞) ≤ ⊤)] at hmem
  have hbad : ∀ m : ℕ, ¬ (((m + 1 : ℕ) : ℝ≥0∞) ≤ ((m : ℕ) : ℝ≥0∞)) := by
    intro m h
    exact Nat.not_succ_le_self m (by exact_mod_cast h)
  exact hbad n hmem

/-! ## The cap-`n` revenue as a partial sum of the unbounded tail -/

/-- **The cap-`n` revenue of the production bound is exactly the `n`-th partial sum of the
tail of the unbounded cluster volume.** -/
theorem sum_cap_clusterTail_eq_sum_range
    (μ : Measure (PercLib.CriticalLRP.Config V)) (root : V) (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, μ {ω : PercLib.CriticalLRP.Config V |
        (j : ℝ≥0∞) ≤ min (n : ℝ≥0∞) (PercLib.CriticalLRP.clusterVol ω root)}
      = ∑ k ∈ Finset.range n, μ {ω : PercLib.CriticalLRP.Config V |
          ((k + 1 : ℕ) : ℝ≥0∞) ≤ PercLib.CriticalLRP.clusterVol ω root} := by
  have hcongr : ∀ j ∈ Finset.Icc 1 n, μ {ω : PercLib.CriticalLRP.Config V |
        (j : ℝ≥0∞) ≤ min (n : ℝ≥0∞) (PercLib.CriticalLRP.clusterVol ω root)}
      = μ {ω : PercLib.CriticalLRP.Config V |
        (j : ℝ≥0∞) ≤ PercLib.CriticalLRP.clusterVol ω root} := by
    intro j hj
    rw [clusterTailEvent_cap_eq root (Finset.mem_Icc.1 hj).2]
  rw [Finset.sum_congr rfl hcongr]
  have hIcc : Finset.Icc 1 n = Finset.Ico 1 (n + 1) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [hIcc, ← Nat.Ico_zero_eq_range,
    Finset.sum_Ico_add' (fun j : ℕ => μ {ω : PercLib.CriticalLRP.Config V |
      (j : ℝ≥0∞) ≤ PercLib.CriticalLRP.clusterVol ω root}) 0 n 1]

/-- The cap-`n` revenue is at most the untruncated cluster-volume tail. -/
theorem sum_cap_clusterTail_le_tsum
    (μ : Measure (PercLib.CriticalLRP.Config V)) (root : V) (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, μ {ω : PercLib.CriticalLRP.Config V |
        (j : ℝ≥0∞) ≤ min (n : ℝ≥0∞) (PercLib.CriticalLRP.clusterVol ω root)}
      ≤ ∑' k : ℕ, μ {ω : PercLib.CriticalLRP.Config V |
          ((k + 1 : ℕ) : ℝ≥0∞) ≤ PercLib.CriticalLRP.clusterVol ω root} := by
  rw [sum_cap_clusterTail_eq_sum_range]
  exact ENNReal.sum_le_tsum _

/-- **The untruncated cluster-volume tail is the supremum of the cap-depth revenues.**
So the revenue side of the adaptive KL bound is monotone in the depth `n` with supremum
exactly the unbounded tail; nothing is lost by dropping the cap. -/
theorem iSup_capTail_eq_unboundedTail
    (μ : Measure (PercLib.CriticalLRP.Config V)) (root : V) :
    (⨆ n : ℕ, ∑ j ∈ Finset.Icc 1 n, μ {ω : PercLib.CriticalLRP.Config V |
        (j : ℝ≥0∞) ≤ min (n : ℝ≥0∞) (PercLib.CriticalLRP.clusterVol ω root)})
      = ∑' k : ℕ, μ {ω : PercLib.CriticalLRP.Config V |
          ((k + 1 : ℕ) : ℝ≥0∞) ≤ PercLib.CriticalLRP.clusterVol ω root} := by
  simp only [sum_cap_clusterTail_eq_sum_range]
  exact (ENNReal.tsum_eq_iSup_nat (f := fun k : ℕ =>
    μ {ω : PercLib.CriticalLRP.Config V | ((k + 1 : ℕ) : ℝ≥0∞) ≤
      PercLib.CriticalLRP.clusterVol ω root})).symm

/-- **The cap-depth revenues are monotone in the depth.**  Immediate from the partial-sum
identity: they are the partial sums of the nonnegative cluster-volume tail. -/
theorem monotone_cap_clusterTail
    (μ : Measure (PercLib.CriticalLRP.Config V)) (root : V) :
    Monotone fun n : ℕ => ∑ j ∈ Finset.Icc 1 n, μ {ω : PercLib.CriticalLRP.Config V |
        (j : ℝ≥0∞) ≤ min (n : ℝ≥0∞) (PercLib.CriticalLRP.clusterVol ω root)} := by
  intro m n hmn
  dsimp only
  rw [sum_cap_clusterTail_eq_sum_range, sum_cap_clusterTail_eq_sum_range]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn)
    fun _ _ _ => by positivity

/-! ## The KL bound with the untruncated cluster-volume tail -/

/-- **The adaptive finite KL bound with no truncation on the revenue side (exact `A` form).**
For every cap depth `n ≥ 1` and every depth `k`, the depth-`k` KL of the canonical cap-`n`
replay tree between `β₁ ≤ β₂` is bounded by the same constant against the *untruncated*
cluster-volume tail of the unbounded `P_β₁`-cluster of `root`.  The hypothesis `hA` is
untouched from the production statement; only the `min n` truncation is removed. -/
theorem ofReal_replay_klStream_le_unboundedClusterTail
    [Encodable V] [DecidableEq V] [Encodable (Sym2 V)] [Infinite V]
    (J : Sym2 V → ℝ) (hJ : ∀ e, 0 ≤ J e)
    {β₁ β₂ : ℝ≥0} {A : ℝ≥0∞}
    (hA : ∀ v : V, Budget.weightAtE lftSym rgtSym J v = A)
    (hβ₁ : 0 < (β₁ : ℝ)) (hβ : β₁ ≤ β₂) {n : ℕ} (hn : 1 ≤ n) (root : V) (k : ℕ) :
    ENNReal.ofReal (klStream (LRP.ClusterReplay.replayTree lftSym rgtSym n root)
        J hJ β₁ β₂ k) ≤
      ENNReal.ofReal (((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 / (2 * (β₁ : ℝ))) * A *
        ∑' j : ℕ, PercLib.CriticalLRP.longRangeMeasure J hJ β₁
          {ω : PercLib.CriticalLRP.Config V | ((j + 1 : ℕ) : ℝ≥0∞) ≤
            PercLib.CriticalLRP.clusterVol ω root} := by
  refine le_trans (ofReal_replay_klStream_le_clusterTail_of_nonneg J hJ hA hβ₁ hβ hn root k) ?_
  exact mul_le_mul_of_nonneg_left (sum_cap_clusterTail_le_tsum _ root n) (by positivity)

/-- **The same bound with a uniform upper bound on the incident weight** (the `≤ A` form
matching `weightAtE_lftSym_le_ofReal`), again with no truncation on the revenue side. -/
theorem ofReal_replay_klStream_le_unboundedClusterTail_le
    [Encodable V] [DecidableEq V] [Encodable (Sym2 V)] [Infinite V]
    (J : Sym2 V → ℝ) (hJ : ∀ e, 0 ≤ J e)
    {β₁ β₂ : ℝ≥0} {A : ℝ≥0∞}
    (hA : ∀ v : V, Budget.weightAtE lftSym rgtSym J v ≤ A)
    (hβ₁ : 0 < (β₁ : ℝ)) (hβ : β₁ ≤ β₂) {n : ℕ} (hn : 1 ≤ n) (root : V) (k : ℕ) :
    ENNReal.ofReal (klStream (LRP.ClusterReplay.replayTree lftSym rgtSym n root)
        J hJ β₁ β₂ k) ≤
      ENNReal.ofReal (((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 / (2 * (β₁ : ℝ))) * A *
        ∑' j : ℕ, PercLib.CriticalLRP.longRangeMeasure J hJ β₁
          {ω : PercLib.CriticalLRP.Config V | ((j + 1 : ℕ) : ℝ≥0∞) ≤
            PercLib.CriticalLRP.clusterVol ω root} := by
  refine le_trans
    (ofReal_replay_klStream_le_clusterTail_le_of_nonneg J hJ hA hβ₁ hβ hn root k) ?_
  exact mul_le_mul_of_nonneg_left (sum_cap_clusterTail_le_tsum _ root n) (by positivity)

/-- **Uniformity in the cap depth.**  With the untruncated revenue, the bound does not
depend on the depth of the cap: the supremum over all cap depths `n ≥ 1` of the depth-`k`
KL of the cap-`n` replay tree is bounded by the same constant times the untruncated
cluster-volume tail.  (Note: this is a supremum over *bounded* models; it is *not* the KL
of an infinite-depth exploration.) -/
theorem iSup_ofReal_klStream_le_unboundedClusterTail
    [Encodable V] [DecidableEq V] [Encodable (Sym2 V)] [Infinite V]
    (J : Sym2 V → ℝ) (hJ : ∀ e, 0 ≤ J e)
    {β₁ β₂ : ℝ≥0} {A : ℝ≥0∞}
    (hA : ∀ v : V, Budget.weightAtE lftSym rgtSym J v = A)
    (hβ₁ : 0 < (β₁ : ℝ)) (hβ : β₁ ≤ β₂) (root : V) (k : ℕ) :
    (⨆ n : {n : ℕ // 1 ≤ n}, ENNReal.ofReal
        (klStream (LRP.ClusterReplay.replayTree lftSym rgtSym n.1 root) J hJ β₁ β₂ k)) ≤
      ENNReal.ofReal (((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 / (2 * (β₁ : ℝ))) * A *
        ∑' j : ℕ, PercLib.CriticalLRP.longRangeMeasure J hJ β₁
          {ω : PercLib.CriticalLRP.Config V | ((j + 1 : ℕ) : ℝ≥0∞) ≤
            PercLib.CriticalLRP.clusterVol ω root} :=
  iSup_le fun n => ofReal_replay_klStream_le_unboundedClusterTail
    J hJ hA hβ₁ hβ n.2 root k

/-- **What a finite-valued bound still needs.**  The bound of
`ofReal_replay_klStream_le_unboundedClusterTail` is a genuine finite estimate exactly when
the constant is finite and the unbounded cluster-volume tail is summable in `ℝ≥0∞`; this
lemma records that the only remaining obligation on the revenue side is precisely
`∑' j, P_β₁ {j + 1 ≤ |K_root|} ≠ ⊤`. -/
theorem mul_tail_ne_top (J : Sym2 V → ℝ) (hJ : ∀ e, 0 ≤ J e) (root : V)
    {β₁ β₂ : ℝ≥0} {A : ℝ≥0∞} (hA : A ≠ ⊤)
    (htail : (∑' j : ℕ, PercLib.CriticalLRP.longRangeMeasure J hJ β₁
      {ω : PercLib.CriticalLRP.Config V | ((j + 1 : ℕ) : ℝ≥0∞) ≤
        PercLib.CriticalLRP.clusterVol ω root}) ≠ ⊤) :
    ENNReal.ofReal (((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 / (2 * (β₁ : ℝ))) * A *
      (∑' j : ℕ, PercLib.CriticalLRP.longRangeMeasure J hJ β₁
        {ω : PercLib.CriticalLRP.Config V | ((j + 1 : ℕ) : ℝ≥0∞) ≤
          PercLib.CriticalLRP.clusterVol ω root}) ≠ ⊤ := by
  refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA) htail

#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamKL.clusterTailEvent_cap_eq
#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamKL.clusterTailEvent_cap_ne_succ_of_infinite
#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamKL.sum_cap_clusterTail_eq_sum_range
#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamKL.sum_cap_clusterTail_le_tsum
#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamKL.iSup_capTail_eq_unboundedTail
#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamKL.monotone_cap_clusterTail
#print axioms
  LRP.ClusterReplay.AdaptiveSequence.StreamKL.ofReal_replay_klStream_le_unboundedClusterTail
#print axioms
  LRP.ClusterReplay.AdaptiveSequence.StreamKL.ofReal_replay_klStream_le_unboundedClusterTail_le
#print axioms
  LRP.ClusterReplay.AdaptiveSequence.StreamKL.iSup_ofReal_klStream_le_unboundedClusterTail
/-! ## The exact tail law: the revenue is a sum of halting probabilities

`LRP.ClusterReveal.canonical_haltingSet` says that, for the canonical endpoint maps, the halting set
of the cap-`j` replay tree is *exactly* the cluster-tail event `{|K_root| ≥ j}`.  Transported to the
general long-range law `P_β = longRangeMeasure J hJ β` this identifies each summand of the
untruncated revenue with the halting probability of the cap-`j` canonical replay — the same family
of bounded models whose depth-`k` KL the adaptive bound controls.  So the unbounded cluster enters
the revenue only through the *halting* of the canonical trees at every level, one level per summand;
the cap-`n` revenue is the first `n` of those halting probabilities
(`sum_cap_clusterTail_eq_sum_range_halting`), while the untruncated revenue needs every level
(`tsum_clusterTail_eq_tsum_halting`). -/

/-- **The level-wise canonical tail law for a general long-range law.**  For any nonnegative edge
kernel `J`, intensity `β`, root `root` and level `j`, the `P_β`-probability that `|K_root| ≥ j` is
exactly the probability that the canonical cap-`j` replay tree halts on the configuration. -/
theorem longRangeMeasure_clusterTail_eq_halting
    [Encodable V] [DecidableEq V] [Infinite V] [Encodable (Sym2 V)]
    (J : Sym2 V → ℝ) (hJ : ∀ e, 0 ≤ J e) (β : ℝ≥0) (root : V) (j : ℕ) :
    PercLib.CriticalLRP.longRangeMeasure J hJ β
        {ω : PercLib.CriticalLRP.Config V |
          (j : ℝ≥0∞) ≤ PercLib.CriticalLRP.clusterVol ω root}
      = PercLib.CriticalLRP.longRangeMeasure J hJ β
        {ω : PercLib.CriticalLRP.Config V |
          ∃ k, (LRP.ClusterReplay.replayTree lftSym rgtSym j root).step
            (LRP.Tree.transcriptFrom (LRP.ClusterReplay.replayTree lftSym rgtSym j root)
              (LRP.Window.bitOf ω) [] k) = none} :=
  congrArg (fun s => PercLib.CriticalLRP.longRangeMeasure J hJ β s)
    (LRP.ClusterReveal.canonical_haltingSet j root).symm

/-- **The cap-`n` revenue is the sum of the first `n` halting probabilities.** -/
theorem sum_cap_clusterTail_eq_sum_range_halting
    [Encodable V] [DecidableEq V] [Infinite V] [Encodable (Sym2 V)]
    (J : Sym2 V → ℝ) (hJ : ∀ e, 0 ≤ J e) (β : ℝ≥0) (root : V) (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, PercLib.CriticalLRP.longRangeMeasure J hJ β
        {ω : PercLib.CriticalLRP.Config V |
          (j : ℝ≥0∞) ≤ min (n : ℝ≥0∞) (PercLib.CriticalLRP.clusterVol ω root)}
      = ∑ k ∈ Finset.range n, PercLib.CriticalLRP.longRangeMeasure J hJ β
        {ω : PercLib.CriticalLRP.Config V |
          ∃ k', (LRP.ClusterReplay.replayTree lftSym rgtSym (k + 1) root).step
            (LRP.Tree.transcriptFrom (LRP.ClusterReplay.replayTree lftSym rgtSym (k + 1) root)
              (LRP.Window.bitOf ω) [] k') = none} := by
  rw [sum_cap_clusterTail_eq_sum_range]
  exact Finset.sum_congr rfl fun k _ =>
    longRangeMeasure_clusterTail_eq_halting J hJ β root (k + 1)

/-- **The untruncated revenue is the sum over all levels of the halting probabilities.** -/
theorem tsum_clusterTail_eq_tsum_halting
    [Encodable V] [DecidableEq V] [Infinite V] [Encodable (Sym2 V)]
    (J : Sym2 V → ℝ) (hJ : ∀ e, 0 ≤ J e) (β : ℝ≥0) (root : V) :
    (∑' j : ℕ, PercLib.CriticalLRP.longRangeMeasure J hJ β
        {ω : PercLib.CriticalLRP.Config V | ((j + 1 : ℕ) : ℝ≥0∞) ≤
          PercLib.CriticalLRP.clusterVol ω root})
      = ∑' j : ℕ, PercLib.CriticalLRP.longRangeMeasure J hJ β
        {ω : PercLib.CriticalLRP.Config V |
          ∃ k, (LRP.ClusterReplay.replayTree lftSym rgtSym (j + 1) root).step
            (LRP.Tree.transcriptFrom (LRP.ClusterReplay.replayTree lftSym rgtSym (j + 1) root)
              (LRP.Window.bitOf ω) [] k) = none} :=
  tsum_congr fun j => longRangeMeasure_clusterTail_eq_halting J hJ β root (j + 1)

/-- **The adaptive finite KL bound with the revenue written as halting probabilities.**  This is
`ofReal_replay_klStream_le_unboundedClusterTail` with the untruncated cluster-volume tail replaced,
level by level, by the probability that the canonical cap-`(j + 1)` replay tree halts.  Both sides
of the bound are now statements about the canonical replay family: the left about the cap-`n` tree
at depth `k`, the right about the halting of every cap-level tree. -/
theorem ofReal_replay_klStream_le_haltingTail
    [Encodable V] [DecidableEq V] [Infinite V] [Encodable (Sym2 V)]
    (J : Sym2 V → ℝ) (hJ : ∀ e, 0 ≤ J e)
    {β₁ β₂ : ℝ≥0} {A : ℝ≥0∞}
    (hA : ∀ v : V, Budget.weightAtE lftSym rgtSym J v = A)
    (hβ₁ : 0 < (β₁ : ℝ)) (hβ : β₁ ≤ β₂) {n : ℕ} (hn : 1 ≤ n) (root : V) (k : ℕ) :
    ENNReal.ofReal (klStream (LRP.ClusterReplay.replayTree lftSym rgtSym n root)
        J hJ β₁ β₂ k) ≤
      ENNReal.ofReal (((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 / (2 * (β₁ : ℝ))) * A *
        ∑' j : ℕ, PercLib.CriticalLRP.longRangeMeasure J hJ β₁
          {ω : PercLib.CriticalLRP.Config V |
            ∃ k', (LRP.ClusterReplay.replayTree lftSym rgtSym (j + 1) root).step
              (LRP.Tree.transcriptFrom
                (LRP.ClusterReplay.replayTree lftSym rgtSym (j + 1) root)
                (LRP.Window.bitOf ω) [] k') = none} := by
  rw [← tsum_clusterTail_eq_tsum_halting J hJ β₁ root]
  exact ofReal_replay_klStream_le_unboundedClusterTail J hJ hA hβ₁ hβ hn root k

#print axioms
  LRP.ClusterReplay.AdaptiveSequence.StreamKL.longRangeMeasure_clusterTail_eq_halting
#print axioms
  LRP.ClusterReplay.AdaptiveSequence.StreamKL.sum_cap_clusterTail_eq_sum_range_halting
#print axioms
  LRP.ClusterReplay.AdaptiveSequence.StreamKL.tsum_clusterTail_eq_tsum_halting
#print axioms
  LRP.ClusterReplay.AdaptiveSequence.StreamKL.ofReal_replay_klStream_le_haltingTail
#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamKL.mul_tail_ne_top

/-! ## All-depth relative entropy: summability from the revealment majorant

The production all-time bridge `ofReal_tsum_nextWeight` has to *assume* summability of its real
weight series, and `Revealment/AllTimeObstruction.lean` records that such an assumption cannot be
dropped in general (`tsum` of a non-summable real family is `0`, while the `ℝ≥0∞` side may be `⊤`).

Here the majorant comes from the revealment bound itself: the depth-`m` KL of the cap-`n` canonical
replay is bounded by the *depth-independent* constant `C(β₁,β₂) · A · ∑' j P_β₁ {j+1 ≤ |K_root|}`.
Since the per-step divergences are nonnegative, the depth-KL series is monotone, so that constant
is a majorant for the partial sums and summability of the real series is a **consequence**, not a
hypothesis.  What remains a hypothesis is exactly finiteness of the constant and of the untruncated
revenue (`hAne`, `hrev`), i.e. the two items the campaign records as not established at the source.
-/

/-- The per-node conditional divergence of the two intensities is nonnegative for nonnegative
edge weights. A zero-weight edge gives the same conditional law under both intensities. -/
theorem stepKL_nonneg (T : LRP.Tree.DecisionTree (Sym2 V)) (J : Sym2 V → ℝ) (hJ : ∀ e, 0 ≤ J e)
    {β₁ β₂ : ℝ≥0} (hβ₁ : 0 < (β₁ : ℝ)) (hβ : β₁ ≤ β₂) (i : ℕ)
    (y : Fin i → Option Bool) :
    0 ≤ stepKL T J β₁ β₂ i y := by
  have hβ₂ : 0 < (β₂ : ℝ) := lt_of_lt_of_le hβ₁ (by exact_mod_cast hβ)
  rcases hx : xOf T (n := i) y with _ | L
  · simp [stepKL, hx]
  · cases hs : T.step L with
    | none => simp [stepKL, hx, hs]
    | some e =>
      simp only [stepKL, hx, hs]
      by_cases hJe : J e = 0
      · simp [hJe, LRP.bkl, LRP.openProb]
      · have hpos : 0 < J e := lt_of_le_of_ne (hJ e) (fun h => hJe h.symm)
        exact LRP.bkl_nonneg (le_of_lt (LRP.openProb_pos hpos hβ₁))
          (le_of_lt (LRP.openProb_lt_one (J := J) (β := (β₁ : ℝ)) e))
          (LRP.openProb_pos hpos hβ₂)
          (LRP.openProb_lt_one (J := J) (β := (β₂ : ℝ)) e)

/-- The depth-`n` relative entropy is nonnegative. -/
theorem klStream_nonneg (T : LRP.Tree.DecisionTree (Sym2 V)) (hF : FreshAlong T)
    (J : Sym2 V → ℝ) (hJ : ∀ e, 0 ≤ J e) {β₁ β₂ : ℝ≥0}
    (hβ₁ : 0 < (β₁ : ℝ)) (hβ : β₁ ≤ β₂) (n : ℕ) :
    0 ≤ klStream T J hJ β₁ β₂ n := by
  have hβ₂ : 0 < (β₂ : ℝ) := lt_of_lt_of_le hβ₁ (by exact_mod_cast hβ)
  rw [klStream_eq_chain_of_nonneg T hF J hJ hβ₁ hβ₂ n]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun y _ =>
    mul_nonneg ENNReal.toReal_nonneg (stepKL_nonneg T J hJ hβ₁ hβ i y)

/-- **The depth-KL is monotone in the depth**: more transcript means more relative entropy, because
the chain rule exhibits the increment as an expectation of nonnegative per-node divergences. -/
theorem klStream_mono_depth (T : LRP.Tree.DecisionTree (Sym2 V)) (hF : FreshAlong T)
    (J : Sym2 V → ℝ) (hJ : ∀ e, 0 ≤ J e) {β₁ β₂ : ℝ≥0}
    (hβ₁ : 0 < (β₁ : ℝ)) (hβ : β₁ ≤ β₂) :
    Monotone fun n : ℕ => klStream T J hJ β₁ β₂ n := by
  have hβ₂ : 0 < (β₂ : ℝ) := lt_of_lt_of_le hβ₁ (by exact_mod_cast hβ)
  intro m n hmn
  dsimp only
  rw [klStream_eq_chain_of_nonneg T hF J hJ hβ₁ hβ₂ m,
    klStream_eq_chain_of_nonneg T hF J hJ hβ₁ hβ₂ n]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn) fun i _ _ =>
    Finset.sum_nonneg fun y _ =>
      mul_nonneg ENNReal.toReal_nonneg (stepKL_nonneg T J hJ hβ₁ hβ i y)

/-- **The depth-`m` KL bound in the real form used by the summability argument.**  The cap on the
cluster depth has already been removed from the right-hand side by
`ofReal_replay_klStream_le_unboundedClusterTail`; here it is converted to a real inequality under
the two finiteness hypotheses `hAne`, `hrev`. -/
theorem sum_range_stepKL_le_unboundedClusterTail
    [Encodable V] [DecidableEq V] [Encodable (Sym2 V)] [Infinite V]
    (J : Sym2 V → ℝ) (hJ : ∀ e, 0 ≤ J e)
    {β₁ β₂ : ℝ≥0} {A : ℝ≥0∞}
    (hA : ∀ v : V, Budget.weightAtE lftSym rgtSym J v = A) (hAne : A ≠ ⊤) (root : V)
    (hrev : (∑' j : ℕ, PercLib.CriticalLRP.longRangeMeasure J hJ β₁
      {ω : PercLib.CriticalLRP.Config V | ((j + 1 : ℕ) : ℝ≥0∞) ≤
        PercLib.CriticalLRP.clusterVol ω root}) ≠ ⊤)
    (hβ₁ : 0 < (β₁ : ℝ)) (hβ : β₁ ≤ β₂) {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    ∑ i ∈ Finset.range m, ∑ y : Fin i → Option Bool,
        pMass (LRP.ClusterReplay.replayTree lftSym rgtSym n root) J hJ β₁ i y *
          stepKL (LRP.ClusterReplay.replayTree lftSym rgtSym n root) J β₁ β₂ i y
      ≤ (((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 / (2 * (β₁ : ℝ))) * A.toReal *
        (∑' j : ℕ, PercLib.CriticalLRP.longRangeMeasure J hJ β₁
          {ω : PercLib.CriticalLRP.Config V | ((j + 1 : ℕ) : ℝ≥0∞) ≤
            PercLib.CriticalLRP.clusterVol ω root}).toReal := by
  have hβ₂ : 0 < (β₂ : ℝ) := lt_of_lt_of_le hβ₁ (by exact_mod_cast hβ)
  have hF : FreshAlong (LRP.ClusterReplay.replayTree lftSym rgtSym n root) :=
    freshAlong_of_nonRepeating (nonRepeating_replayTree lftSym rgtSym n root)
  have hne : ENNReal.ofReal (((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 / (2 * (β₁ : ℝ))) * A *
      (∑' j : ℕ, PercLib.CriticalLRP.longRangeMeasure J hJ β₁
        {ω : PercLib.CriticalLRP.Config V | ((j + 1 : ℕ) : ℝ≥0∞) ≤
          PercLib.CriticalLRP.clusterVol ω root}) ≠ ⊤ :=
    mul_tail_ne_top J hJ root hAne hrev
  rw [← klStream_eq_chain_of_nonneg (LRP.ClusterReplay.replayTree lftSym rgtSym n root) hF J hJ
    hβ₁ hβ₂ m]
  have hle := ofReal_replay_klStream_le_unboundedClusterTail
    J hJ hA hβ₁ hβ hn root m
  have h2 := ENNReal.toReal_mono hne hle
  rwa [ENNReal.toReal_ofReal (klStream_nonneg _ hF J hJ hβ₁ hβ m),
    ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)] at h2

/-- **All-depth KL bound with summability of the real KL series deduced, not assumed.**  If the
incident constant `A` and the untruncated revenue are finite, then for every cap depth `n ≥ 1` the
*whole* real series of per-depth divergences of the cap-`n` canonical replay is bounded by
`(β₂-β₁)²/(2β₁) · A · ∑' j P_β₁ {j+1 ≤ |K_root|}`.  The cap on the *cluster* depth is gone from the
right-hand side and the depth truncation of the KL is gone from the left; only the cap `n` of the
queried model remains. -/
theorem tsum_stepKL_le_unboundedClusterTail
    [Encodable V] [DecidableEq V] [Encodable (Sym2 V)] [Infinite V]
    (J : Sym2 V → ℝ) (hJ : ∀ e, 0 ≤ J e)
    {β₁ β₂ : ℝ≥0} {A : ℝ≥0∞}
    (hA : ∀ v : V, Budget.weightAtE lftSym rgtSym J v = A) (hAne : A ≠ ⊤) (root : V)
    (hrev : (∑' j : ℕ, PercLib.CriticalLRP.longRangeMeasure J hJ β₁
      {ω : PercLib.CriticalLRP.Config V | ((j + 1 : ℕ) : ℝ≥0∞) ≤
        PercLib.CriticalLRP.clusterVol ω root}) ≠ ⊤)
    (hβ₁ : 0 < (β₁ : ℝ)) (hβ : β₁ ≤ β₂) {n : ℕ} (hn : 1 ≤ n) :
    (∑' i : ℕ, ∑ y : Fin i → Option Bool,
        pMass (LRP.ClusterReplay.replayTree lftSym rgtSym n root) J hJ β₁ i y *
          stepKL (LRP.ClusterReplay.replayTree lftSym rgtSym n root) J β₁ β₂ i y)
      ≤ (((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 / (2 * (β₁ : ℝ))) * A.toReal *
        (∑' j : ℕ, PercLib.CriticalLRP.longRangeMeasure J hJ β₁
          {ω : PercLib.CriticalLRP.Config V | ((j + 1 : ℕ) : ℝ≥0∞) ≤
            PercLib.CriticalLRP.clusterVol ω root}).toReal :=
  Real.tsum_le_of_sum_range_le
    (fun i => Finset.sum_nonneg fun y _ =>
      mul_nonneg ENNReal.toReal_nonneg (stepKL_nonneg _ J hJ hβ₁ hβ i y))
    (fun m => sum_range_stepKL_le_unboundedClusterTail
      J hJ hA hAne root hrev hβ₁ hβ hn m)

/-- **Summability of the real per-depth KL series**, as a consequence of the same majorant — the
item that `Revealment/AllTimeObstruction.lean` shows cannot be dropped, here *derived*. -/
theorem summable_stepKL
    [Encodable V] [DecidableEq V] [Encodable (Sym2 V)] [Infinite V]
    (J : Sym2 V → ℝ) (hJ : ∀ e, 0 ≤ J e)
    {β₁ β₂ : ℝ≥0} {A : ℝ≥0∞}
    (hA : ∀ v : V, Budget.weightAtE lftSym rgtSym J v = A) (hAne : A ≠ ⊤) (root : V)
    (hrev : (∑' j : ℕ, PercLib.CriticalLRP.longRangeMeasure J hJ β₁
      {ω : PercLib.CriticalLRP.Config V | ((j + 1 : ℕ) : ℝ≥0∞) ≤
        PercLib.CriticalLRP.clusterVol ω root}) ≠ ⊤)
    (hβ₁ : 0 < (β₁ : ℝ)) (hβ : β₁ ≤ β₂) {n : ℕ} (hn : 1 ≤ n) :
    Summable fun i : ℕ => ∑ y : Fin i → Option Bool,
      pMass (LRP.ClusterReplay.replayTree lftSym rgtSym n root) J hJ β₁ i y *
        stepKL (LRP.ClusterReplay.replayTree lftSym rgtSym n root) J β₁ β₂ i y :=
  summable_of_sum_range_le
    (fun i => Finset.sum_nonneg fun y _ =>
      mul_nonneg ENNReal.toReal_nonneg (stepKL_nonneg _ J hJ hβ₁ hβ i y))
    (fun m => sum_range_stepKL_le_unboundedClusterTail
      J hJ hA hAne root hrev hβ₁ hβ hn m)

#print axioms
  LRP.ClusterReplay.AdaptiveSequence.StreamKL.sum_range_stepKL_le_unboundedClusterTail
#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamKL.stepKL_nonneg
#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamKL.klStream_nonneg
#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamKL.klStream_mono_depth
#print axioms
  LRP.ClusterReplay.AdaptiveSequence.StreamKL.tsum_stepKL_le_unboundedClusterTail
#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamKL.summable_stepKL

end LRP.ClusterReplay.AdaptiveSequence.StreamKL
