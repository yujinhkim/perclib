/-
Copyright (c) 2026 PercLib contributors. Released under Apache 2.0.
-/
module

public import PercLib.CriticalLRP.Analysis.SecondMomentCase3.CriticalVolumeTail.ClusterTailNorm.Defs
public import PercLib.CriticalLRP.Analysis.RelativeEntropy.EventComparison
public import PercLib.CriticalLRP.Analysis.DecisionTree.BorelComputes
public import PercLib.CriticalLRP.Analysis.DecisionTree.AdaptivePlan.StreamKLLimit
public import PercLib.CriticalLRP.Analysis.DecisionTree.AdaptivePlan.AllTimeRevealment
public import PercLib.CriticalLRP.Analysis.SecondMomentCase3.CriticalVolumeTail.ClusterDecides.RevealmentBound
public import PercLib.CriticalLRP.Analysis.DecisionTree.AdaptivePlan.KLRev

/-!
Direction (C) of swarm `smx3cyraz`, member `m2`.

# The normalized cluster-tail application of the two-intensity comparison

Source: T. Hutchcroft, arXiv:2106.06400v3, Theorem 3.1 (p. 16) and the proof of Theorem 1.3
(pp. 18--19).  The proof of Theorem 1.3 applies Theorem 3.1 to the event `A = {|K_0| ≥ n}` and to
the decision tree that *explores the cluster of the origin one edge at a time, stopping if and when
it first finds `n` vertices in K*, and then uses

  `∑_e J_e · Rev_{β₁}(T,e) ≤ E_{β₁}[|K| ∧ n] = ∑_{k=1}^n P_{β₁}(|K| ≥ k)`   (source, p. 19)

together with the case split on `P_{β₂}(A) ≤ 2 P_{β₁}(A)` to reach display (3.8)/(1.10)

  `P_{β₂}(|K| ≥ n) ≤ 2 P_{β₁}(|K| ≥ n) + (4/β₁)|β₂-β₁|² ∑_{k=1}^n P_{β₁}(|K| ≥ k)`

in the normalized model `∑_{e∈E^→_o} J_e = 1`, and `4A/β₁` in the unnormalised model with one-arm
total `A = ∑_{e∈E^→_o} J_e`.

This file supplies the assembly that this application actually needs, in four separate pieces:

* §1 the **infinite-horizon revealed weight** `RevealedWeight` of `Defs.lean` is the supremum of
  its depth-`k` truncations (`revealedWeight_eq_iSup_finite`), so nothing is silently replaced by a
  finite horizon and no bounded stopping time is assumed;
* §2 the cap-`n` exploration's revealed weight is at most the *actual* common incident total `A`
  times the **finite** cluster-tail partial sum `∑_{k=1}^n P_{β₁}(|K_0| ≥ k)`
  (`revealedWeight_replayTree_le_clusterTailSum`) and is therefore finite whenever `A ≠ ⊤`
  (`revealedWeight_replayTree_ne_top`);
* §3 the two-tail absolute-difference bound of Theorem 3.1, obtained by feeding the *actual model
  tail probabilities* through the Borel identity `model_lawTailAt_eq_streamLaw` and the
  generalised Pinsker inequality of `LRP.KLBern.abs_sub_le_of_klDiv_le`;
* §4 the source's real arithmetic case split, which turns that squared bound into display (3.8)
  with the exact constant `4A/β₁`, followed by the assembled theorem
  `theorem13_tail_comparison`.

The remaining hypothesis of the assembled theorem is stated exactly: a Kullback--Leibler bound at
the source's coefficient `(β₂-β₁)²/(2·min{β₁,β₂})` times the revealed weight, which is precisely
the source's (3.6)->(3.7) step (`theorem13_tail_comparison_of_klStream` discharges it from
production's finite-depth chain under production's strict positivity hypothesis `∀ e, 0 < J e`,
which the source model's zero loop weights do *not* satisfy — see the end of the file).
-/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.style.haveILetI false
set_option warn.classDefReducibility false

local instance : MeasurableSpace (Option Bool) := ⊤
local instance : MeasurableSingletonClass (Option Bool) :=
  ⟨fun _ => trivial⟩

open MeasureTheory Set
open scoped ENNReal NNReal

@[expose] public section

namespace LRP
namespace ClusterTailNorm

variable {V : Type*} [Countable V]

/-! ## §1  The revealed weight at the honest infinite horizon -/

/-- **A finite sum of suprema is at most the supremum of the finite sums** (`ℝ≥0∞`). -/
theorem Finset.sum_iSup_le_iSup_sum {ι : Type*} (s : Finset ι) (b : ι → ℕ → ℝ≥0∞)
    (hb : ∀ e, Monotone (b e)) :
    ∑ e ∈ s, (⨆ k, b e k) ≤ ⨆ k, ∑ e ∈ s, b e k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert (f := fun e => ⨆ k, b e k) ha]
      have hmono : Monotone (fun k => ∑ e ∈ s, b e k) := by
        intro k k' hkk
        exact Finset.sum_le_sum fun e _ => hb e hkk
      calc (⨆ k, b a k) + ∑ e ∈ s, ⨆ k, b e k
          ≤ (⨆ k, b a k) + ⨆ k, ∑ e ∈ s, b e k := by gcongr
        _ = ⨆ k, (b a k + ∑ e ∈ s, b e k) :=
            ENNReal.iSup_add_iSup_of_monotone (hb a) hmono
        _ = ⨆ k, ∑ e ∈ insert a s, b e k :=
            iSup_congr fun k => (Finset.sum_insert (f := fun e => b e k) ha).symm

/-- **Supremum and countable sum interchange** for a `ℕ`-indexed monotone family in `ℝ≥0∞`. -/
theorem tsum_iSup_eq_iSup_tsum {ι : Type*} (b : ι → ℕ → ℝ≥0∞) (hb : ∀ e, Monotone (b e)) :
    ∑' e, (⨆ k, b e k) = ⨆ k, ∑' e, b e k := by
  refine le_antisymm ?_ ?_
  · rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun s => ?_
    refine (Finset.sum_iSup_le_iSup_sum s b hb).trans ?_
    exact iSup_le fun k =>
      (ENNReal.sum_le_tsum (s := s) (f := fun e => b e k)).trans
        (le_iSup (fun k => ∑' e, b e k) k)
  · refine iSup_le fun k => ?_
    exact ENNReal.tsum_le_tsum fun e => le_iSup (fun k => b e k) k

/-- The infinite-horizon revealment probability is the supremum of its depth-`k` truncations:
continuity of the measure from below on the monotone family `RevSet T · e`. -/
theorem measure_iUnion_revSet_eq_iSup (μ : Measure (PercLib.CriticalLRP.Config V))
    (T : LRP.Tree.DecisionTree (Sym2 V)) (e : Sym2 V) :
    μ (⋃ k : ℕ, LRP.Window.RevSet T k e) = ⨆ k, μ (LRP.Window.RevSet T k e) :=
  Monotone.measure_iUnion (fun _ _ h => LRP.Window.revSet_mono T h e)

/-- **The revealed weight is the supremum of its finite-depth truncations.**  This is the step
that lets the source's infinite revealed weight `∑_e J_e Rev_β(T,e)` be controlled by the
finite-depth charging identities without replacing it by a finite horizon. -/
theorem revealedWeight_eq_iSup_finite (μ : Measure (PercLib.CriticalLRP.Config V))
    (T : LRP.Tree.DecisionTree (Sym2 V)) (J : Sym2 V → ℝ) :
    RevealedWeight μ T J = ⨆ k, ∑' e : Sym2 V,
      ENNReal.ofReal (J e) * μ (LRP.Window.RevSet T k e) := by
  rw [RevealedWeight]
  have hmono : ∀ e : Sym2 V,
      Monotone (fun k => ENNReal.ofReal (J e) * μ (LRP.Window.RevSet T k e)) :=
    fun e => fun _ _ h =>
      mul_le_mul_right (measure_mono (LRP.Window.revSet_mono T h e)) _
  calc ∑' e : Sym2 V, ENNReal.ofReal (J e) * μ (⋃ k : ℕ, LRP.Window.RevSet T k e)
      = ∑' e : Sym2 V, ENNReal.ofReal (J e) * (⨆ k, μ (LRP.Window.RevSet T k e)) := by
        refine tsum_congr fun e => ?_
        rw [measure_iUnion_revSet_eq_iSup μ T e]
    _ = ∑' e : Sym2 V, ⨆ k, ENNReal.ofReal (J e) * μ (LRP.Window.RevSet T k e) := by
        refine tsum_congr fun e => ENNReal.mul_iSup _ _
    _ = ⨆ k, ∑' e : Sym2 V, ENNReal.ofReal (J e) * μ (LRP.Window.RevSet T k e) :=
        tsum_iSup_eq_iSup_tsum _ hmono

/-- A uniform bound on the finite-depth charging sums bounds the revealed weight. -/
theorem revealedWeight_le_of_forall_le (μ : Measure (PercLib.CriticalLRP.Config V))
    (T : LRP.Tree.DecisionTree (Sym2 V)) (J : Sym2 V → ℝ) {C : ℝ≥0∞}
    (h : ∀ k, ∑' e : Sym2 V, ENNReal.ofReal (J e) * μ (LRP.Window.RevSet T k e) ≤ C) :
    RevealedWeight μ T J ≤ C := by
  rw [revealedWeight_eq_iSup_finite]
  exact iSup_le h


/-! ## §2  The cap-`n` exploration: revealed weight at most `A` times the finite cluster tail

The source's display on p. 19 bounds the revealed weight of the cluster-exploring tree by
`E_{β₁}[|K| ∧ n] = ∑_{k=1}^n P_{β₁}(|K| ≥ k)`.  Production's
`RevealmentCharge.Budget.revealment_budget_clusterTail` supplies this at each *finite* depth `k`;
§1's identity upgrades it to the infinite horizon.  The truncation `min n |K|` is then removed
honestly: for `1 ≤ j ≤ n` the events `{j ≤ min n |K|}` and `{j ≤ |K|}` are equal. -/

section CapN

variable {V : Type*} [Countable V] [Encodable V] [DecidableEq V] [Encodable (Sym2 V)]
  [Infinite V]

open LRP.ClusterReveal LRP.ClusterReplay LRP.ClusterReplay.RevealmentCharge
  LRP.ClusterReplay.RevealmentCharge.Budget

/-- **The cap-`n` revealed weight is at most `A` times the finite cluster-tail partial sum.**  No
halting hypothesis, no bounded stopping time and no finiteness of `A` is used: the statement is an
`ℝ≥0∞` inequality whose right side is the model's common incident total `A` times
`∑_{k=1}^n μ{|K_root| ≥ k}`. -/
theorem revealedWeight_replayTree_le_tailSum (π : Sym2 V → unitInterval) (n : ℕ) (root : V)
    (J : Sym2 V → ℝ) {A : ℝ≥0∞}
    (hA : ∀ v : V, weightAtE lftSym rgtSym J v = A) (hn : 1 ≤ n) :
    RevealedWeight (PercLib.CriticalLRP.edgeMeasure π) (replayTree lftSym rgtSym n root) J ≤
      A * ∑ j ∈ Finset.Icc 1 n, PercLib.CriticalLRP.edgeMeasure π
        {ω : PercLib.CriticalLRP.Config V | (j : ℝ≥0∞) ≤
          PercLib.CriticalLRP.clusterVol ω root} := by
  refine revealedWeight_le_of_forall_le _ _ _ fun k => ?_
  refine (revealment_budget_clusterTail π n root k J hA hn).trans ?_
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj =>
    measure_mono (μ := PercLib.CriticalLRP.edgeMeasure π)
      (fun ω hω => by
        rw [Set.mem_ofPred_eq] at hω ⊢
        exact le_trans hω (min_le_right _ _))) (by simp)

/-- The right side of `revealedWeight_replayTree_le_tailSum` is finite whenever `A ≠ ⊤`. -/
theorem tailSum_ne_top (π : Sym2 V → unitInterval) (n : ℕ) (root : V) :
    (∑ j ∈ Finset.Icc 1 n, PercLib.CriticalLRP.edgeMeasure π
        {ω : PercLib.CriticalLRP.Config V | (j : ℝ≥0∞) ≤
          PercLib.CriticalLRP.clusterVol ω root}) ≠ ⊤ := by
  have hone : ∀ j ∈ Finset.Icc 1 n, PercLib.CriticalLRP.edgeMeasure π
      {ω : PercLib.CriticalLRP.Config V | (j : ℝ≥0∞) ≤
        PercLib.CriticalLRP.clusterVol ω root} ≤ 1 := by
    intro j hj
    calc PercLib.CriticalLRP.edgeMeasure π
          {ω : PercLib.CriticalLRP.Config V | (j : ℝ≥0∞) ≤
            PercLib.CriticalLRP.clusterVol ω root}
        ≤ PercLib.CriticalLRP.edgeMeasure π univ := measure_mono (subset_univ _)
      _ = 1 := measure_univ
  have h2 : (∑ j ∈ Finset.Icc 1 n, PercLib.CriticalLRP.edgeMeasure π
      {ω : PercLib.CriticalLRP.Config V | (j : ℝ≥0∞) ≤
        PercLib.CriticalLRP.clusterVol ω root}) ≤ ∑ _j ∈ Finset.Icc 1 n, (1 : ℝ≥0∞) :=
    Finset.sum_le_sum hone
  have hb : (∑ _j ∈ Finset.Icc 1 n, (1 : ℝ≥0∞)) ≠ ⊤ := by simp
  exact ne_top_of_le_ne_top hb (h2.trans (le_of_eq (by simp)))

/-- **Finiteness of the cap-`n` revealed weight.**  When the model's common incident total is
finite (`A ≠ ⊤`), the source's revealed weight at the honest infinite horizon is a finite number —
this is the "finite revealed weight" half of the source's case distinction. -/
theorem revealedWeight_replayTree_ne_top (π : Sym2 V → unitInterval) (n : ℕ) (root : V)
    (J : Sym2 V → ℝ) {A : ℝ≥0∞}
    (hA : ∀ v : V, weightAtE lftSym rgtSym J v = A) (hn : 1 ≤ n) (hAtop : A ≠ ⊤) :
    RevealedWeight (PercLib.CriticalLRP.edgeMeasure π) (replayTree lftSym rgtSym n root) J ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top hAtop (tailSum_ne_top π n root))
    (revealedWeight_replayTree_le_tailSum π n root J hA hn)

/-- **The cap-`n` revealed weight as a finite real number**, with the exact coefficient
`A · ∑_{k=1}^n P(|K_0| ≥ k)` of the source's display (in unnormalised form). -/
theorem revealedWeight_replayTree_le_ofReal_tailSum (π : Sym2 V → unitInterval) (n : ℕ)
    (root : V) (J : Sym2 V → ℝ) {A : ℝ≥0∞}
    (hA : ∀ v : V, weightAtE lftSym rgtSym J v = A) (hn : 1 ≤ n) (hAtop : A ≠ ⊤) :
    RevealedWeight (PercLib.CriticalLRP.edgeMeasure π) (replayTree lftSym rgtSym n root) J ≤
      ENNReal.ofReal (A.toReal *
        ∑ j ∈ Finset.Icc 1 n, (PercLib.CriticalLRP.edgeMeasure π
          {ω : PercLib.CriticalLRP.Config V | (j : ℝ≥0∞) ≤
            PercLib.CriticalLRP.clusterVol ω root}).toReal) := by
  refine (revealedWeight_replayTree_le_tailSum π n root J hA hn).trans ?_
  have hX : (∑ j ∈ Finset.Icc 1 n, PercLib.CriticalLRP.edgeMeasure π
      {ω : PercLib.CriticalLRP.Config V | (j : ℝ≥0∞) ≤
        PercLib.CriticalLRP.clusterVol ω root}).toReal
      = ∑ j ∈ Finset.Icc 1 n, (PercLib.CriticalLRP.edgeMeasure π
        {ω : PercLib.CriticalLRP.Config V | (j : ℝ≥0∞) ≤
          PercLib.CriticalLRP.clusterVol ω root}).toReal :=
    ENNReal.toReal_sum fun j _ => measure_ne_top _ _
  rw [← hX, ← ENNReal.ofReal_toReal (ENNReal.mul_ne_top hAtop (tailSum_ne_top π n root)),
    ENNReal.toReal_mul]

end CapN

/-! ## §3  The model: the revealed weight against the finite cluster-tail partial sum -/

section Model

attribute [local instance] LRP.ClusterReveal.sym2Encodable

open LRP.ClusterReveal LRP.ClusterReplay LRP.ClusterReplay.RevealmentCharge.Budget
  LRP.ClusterReplay.AdaptiveSequence

variable (M : PercLib.CriticalLRP.Orchestration.SourceModelData)

/-- **The cap-`n` revealed weight of the actual model**, bounded by the model's common one-arm
incident total `A` times `∑_{k=1}^n P_β(|K_0| ≥ k)`, at the honest infinite horizon. -/
theorem revealedWeight_law_le_clusterTailSum {A : ℝ≥0∞}
    (hA : ∀ v : M.V, weightAtE lftSym rgtSym M.kernel v = A) {β : ℝ≥0} {n : ℕ} (hn : 1 ≤ n) :
    RevealedWeight (M.law β) (replayTree lftSym rgtSym n (0 : M.V)) M.kernel ≤
      A * ∑ j ∈ Finset.Icc 1 n, M.lawTailAt β j := by
  have hInf : Infinite M.V := LRP.ClusterReveal.infinite_modelV M.d M.hd
  haveI := hInf
  have h := revealedWeight_replayTree_le_tailSum (V := M.V)
    (PercLib.CriticalLRP.bernoulliEdgeProb M.kernel M.kernel_nonneg β) n (0 : M.V) M.kernel hA hn
  simpa only [PercLib.CriticalLRP.Orchestration.SourceModelData.law,
    PercLib.CriticalLRP.longRangeMeasure,
    PercLib.CriticalLRP.Orchestration.SourceModelData.lawTailAt_def] using h

/-- The same bound with the finite real coefficient `A · ∑_{k=1}^n P_β(|K_0| ≥ k)` and `A ≠ ⊤`. -/
theorem revealedWeight_law_le_ofReal_clusterTailSum {A : ℝ≥0∞}
    (hA : ∀ v : M.V, weightAtE lftSym rgtSym M.kernel v = A) {β : ℝ≥0} {n : ℕ} (hn : 1 ≤ n)
    (hAtop : A ≠ ⊤) :
    RevealedWeight (M.law β) (replayTree lftSym rgtSym n (0 : M.V)) M.kernel ≤
      ENNReal.ofReal (A.toReal * PercLib.CriticalLRP.Orchestration.clusterTailSum M β n) := by
  have hInf : Infinite M.V := LRP.ClusterReveal.infinite_modelV M.d M.hd
  haveI := hInf
  have h := revealedWeight_replayTree_le_ofReal_tailSum (V := M.V)
    (PercLib.CriticalLRP.bernoulliEdgeProb M.kernel M.kernel_nonneg β) n (0 : M.V) M.kernel hA hn
    hAtop
  simpa only [PercLib.CriticalLRP.Orchestration.SourceModelData.law,
    PercLib.CriticalLRP.longRangeMeasure,
    PercLib.CriticalLRP.Orchestration.SourceModelData.lawTailAt_def,
    PercLib.CriticalLRP.Orchestration.clusterTailSum] using h

/-- **Finiteness of the model's revealed weight** for the cap-`n` exploration. -/
theorem revealedWeight_law_ne_top {A : ℝ≥0∞}
    (hA : ∀ v : M.V, weightAtE lftSym rgtSym M.kernel v = A) {β : ℝ≥0} {n : ℕ} (hn : 1 ≤ n)
    (hAtop : A ≠ ⊤) :
    RevealedWeight (M.law β) (replayTree lftSym rgtSym n (0 : M.V)) M.kernel ≠ ⊤ := by
  have hInf : Infinite M.V := LRP.ClusterReveal.infinite_modelV M.d M.hd
  haveI := hInf
  exact ne_top_of_le_ne_top (ENNReal.ofReal_ne_top)
    (revealedWeight_law_le_ofReal_clusterTailSum M hA hn hAtop)

end Model

/-! ## §4  Pinsker at the two intensity laws of the model

The model tail `P_β(|K_0| ≥ n)` *is* the mass of the Borel halting event of the ternary answer
stream (`model_lawTailAt_eq_streamLaw`), which is exactly the object on which the source applies
the generalised Pinsker inequality (3.2).  This section performs that application at the honest
infinite answer stream, with no truncation of the event. -/

section Pinsker

attribute [local instance] LRP.ClusterReveal.sym2Encodable

open LRP.ClusterReveal LRP.ClusterReplay LRP.ClusterReplay.AdaptiveSequence

variable (M : PercLib.CriticalLRP.Orchestration.SourceModelData)

theorem measurableSet_haltingAnswers : MeasurableSet (haltingAnswers) :=
  LRP.ClusterReveal.BorelCompute.measurableSet_haltingStream

/-- **The model tail is the stream law of the halting answers.** -/
theorem lawTailAt_eq_streamLaw (β : ℝ≥0) (n : ℕ) :
    M.lawTailAt β n =
      StreamLaw.streamLaw (PercLib.CriticalLRP.bernoulliEdgeProb M.kernel M.kernel_nonneg β)
        (replayTree lftSym rgtSym n (0 : M.V)) haltingAnswers :=
  LRP.ClusterReveal.BorelCompute.model_lawTailAt_eq_streamLaw M β n

/-- **The generalised Pinsker inequality at the two intensity laws**, with the source's `max`
probability and no truncation of the answer stream: a Kullback--Leibler bound at coefficient `c`
bounds the squared difference of the two tail probabilities by `2 · max{P₁,P₂} · c`. -/
theorem absSq_lawTailAt_le_of_klDiv_le {β₁ β₂ : ℝ≥0} {n : ℕ} {c : ℝ}
    (hc : 0 ≤ c)
    (hkl : InformationTheory.klDiv
      (StreamLaw.streamLaw (PercLib.CriticalLRP.bernoulliEdgeProb M.kernel M.kernel_nonneg β₁)
      (replayTree lftSym rgtSym n (0 : M.V)))
      (StreamLaw.streamLaw (PercLib.CriticalLRP.bernoulliEdgeProb M.kernel M.kernel_nonneg β₂)
      (replayTree lftSym rgtSym n (0 : M.V))) ≤ ENNReal.ofReal c) :
    ((M.lawTailAt β₁ n).toReal - (M.lawTailAt β₂ n).toReal) ^ 2 ≤
      2 * max ((M.lawTailAt β₁ n).toReal) ((M.lawTailAt β₂ n).toReal) * c := by
  let P₁ := StreamLaw.streamLaw
    (PercLib.CriticalLRP.bernoulliEdgeProb M.kernel M.kernel_nonneg β₁)
    (replayTree lftSym rgtSym n (0 : M.V))
  let P₂ := StreamLaw.streamLaw
    (PercLib.CriticalLRP.bernoulliEdgeProb M.kernel M.kernel_nonneg β₂)
    (replayTree lftSym rgtSym n (0 : M.V))
  haveI h1 : IsProbabilityMeasure P₁ :=
    ⟨by simp only [P₁, StreamLaw.streamLaw_univ]⟩
  haveI h2 : IsProbabilityMeasure P₂ :=
    ⟨by simp only [P₂, StreamLaw.streamLaw_univ]⟩
  have h := LRP.KLBern.abs_sub_le_of_klDiv_le P₁ P₂ (s := haltingAnswers)
    measurableSet_haltingAnswers hc hkl
  have e1 : M.lawTailAt β₁ n = P₁ haltingAnswers := by
    simpa only [P₁, haltingAnswers] using lawTailAt_eq_streamLaw M β₁ n
  have e2 : M.lawTailAt β₂ n = P₂ haltingAnswers := by
    simpa only [P₂, haltingAnswers] using lawTailAt_eq_streamLaw M β₂ n
  rw [e1, e2]
  exact h

end Pinsker

/-! ## §5  The source's real case split

Display (3.9) of arXiv:2106.06400v3 says
`|P_{β₂}(A) - P_{β₁}(A)|² ≤ ((β₂-β₁)²/min{β₁,β₂}) · max{P_{β₂}(A),P_{β₁}(A)} · W`.
The source's next three lines split on whether `P_{β₂}(A) ≤ 2 P_{β₁}(A)` and produce display
(3.8)/(1.10).  This is that computation, in reals, with the exact constant `4/β₁`. -/

namespace Arith

/-- **The source's case split from (3.9) to (3.8).**  For `0 < β₁ ≤ β₂`, probabilities
`P₁, P₂ ∈ [0,1]`, nonnegative `W`, the squared comparison bound implies
`P₂ ≤ 2 P₁ + (4/β₁)(β₂-β₁)² W`. -/
theorem tail_le_two_mul_add {b₁ b₂ P₁ P₂ W : ℝ} (hb₁ : 0 < b₁) (hb₁₂ : b₁ ≤ b₂)
    (hP₁ : 0 ≤ P₁) (hW : 0 ≤ W)
    (h : (P₂ - P₁) ^ 2 ≤ (b₂ - b₁) ^ 2 / min b₁ b₂ * max P₁ P₂ * W) :
    P₂ ≤ 2 * P₁ + 4 / b₁ * (b₂ - b₁) ^ 2 * W := by
  have hmin : min b₁ b₂ = b₁ := min_eq_left hb₁₂
  rw [hmin] at h
  have hb1ne : b₁ ≠ 0 := hb₁.ne'
  by_cases hcase : P₂ ≤ 2 * P₁
  · have hnonneg : 0 ≤ 4 / b₁ * (b₂ - b₁) ^ 2 * W := by positivity
    linarith
  · push Not at hcase
    -- `2 P₁ < P₂`, so `P₂ > 0`, `max P₁ P₂ = P₂` and `P₂ - P₁ ≥ P₂/2`
    have hP₂pos : 0 < P₂ := by linarith
    have hmax : max P₁ P₂ = P₂ := max_eq_right (by linarith)
    rw [hmax] at h
    have hhalf : P₂ / 2 ≤ P₂ - P₁ := by linarith
    have hsq : (P₂ / 2) ^ 2 ≤ (P₂ - P₁) ^ 2 := by
      have h2 : 0 ≤ P₂ / 2 := by linarith
      nlinarith [hhalf, h2]
    have hkey : (P₂ / 2) ^ 2 ≤ (b₂ - b₁) ^ 2 / b₁ * P₂ * W := hsq.trans h
    -- divide the squared bound by `P₂ > 0`
    have hdiv : P₂ / 4 ≤ (b₂ - b₁) ^ 2 / b₁ * W := by
      have h4 : (P₂ / 2) ^ 2 = P₂ * (P₂ / 4) := by ring
      rw [h4] at hkey
      have hcomm : (b₂ - b₁) ^ 2 / b₁ * P₂ * W =
          P₂ * ((b₂ - b₁) ^ 2 / b₁ * W) := by ring
      rw [hcomm] at hkey
      exact le_of_mul_le_mul_left hkey hP₂pos
    have hnonneg : 0 ≤ 4 / b₁ * (b₂ - b₁) ^ 2 * W := by positivity
    have hfin : P₂ ≤ 4 * ((b₂ - b₁) ^ 2 / b₁ * W) := by linarith
    calc P₂ ≤ 4 * ((b₂ - b₁) ^ 2 / b₁ * W) := hfin
      _ = 4 / b₁ * (b₂ - b₁) ^ 2 * W := by field_simp
      _ ≤ 2 * P₁ + 4 / b₁ * (b₂ - b₁) ^ 2 * W := by linarith

end Arith


/-! ## §6  The assembled Theorem 1.3 comparison

This is the source's display (1.10)/(3.8) at the actual model, with the unnormalised constant
`4A/β₁` and the *finite* cluster-tail partial sum.  The two inputs are exactly the source's:
the Kullback--Leibler bound of (3.6)->(3.7) at coefficient
`(β₂-β₁)²/(2 min{β₁,β₂})` times the revealed weight, and the revealed-weight bound of p. 19.
Nothing about criticality, decay or equality is asserted. -/

section Assembly

attribute [local instance] LRP.ClusterReveal.sym2Encodable

open LRP.ClusterReveal LRP.ClusterReplay LRP.ClusterReplay.RevealmentCharge.Budget
  LRP.ClusterReplay.AdaptiveSequence

variable (M : PercLib.CriticalLRP.Orchestration.SourceModelData)

/-- The source's real step (3.9) -> (3.8), from a Kullback--Leibler bound at coefficient
`c` times the finite tail coefficient `A ∑_{k=1}^n P_{β₁}(|K_0| ≥ k)`. -/
theorem tail_comparison_of_klDiv_le {A : ℝ≥0∞} {β₁ β₂ : ℝ≥0} {n : ℕ}
    (hβ₁ : 0 < (β₁ : ℝ)) (hβ₁₂ : (β₁ : ℝ) ≤ (β₂ : ℝ))
    (hkl : InformationTheory.klDiv
      (StreamLaw.streamLaw (PercLib.CriticalLRP.bernoulliEdgeProb M.kernel M.kernel_nonneg β₁)
      (replayTree lftSym rgtSym n (0 : M.V)))
      (StreamLaw.streamLaw (PercLib.CriticalLRP.bernoulliEdgeProb M.kernel M.kernel_nonneg β₂)
      (replayTree lftSym rgtSym n (0 : M.V))) ≤
      ENNReal.ofReal (((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 / (2 * min (β₁ : ℝ) (β₂ : ℝ)) * (A.toReal * PercLib.CriticalLRP.Orchestration.clusterTailSum M β₁ n))) :
    (M.lawTailAt β₂ n).toReal ≤ 2 * (M.lawTailAt β₁ n).toReal +
      4 * A.toReal / (β₁ : ℝ) * ((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 * PercLib.CriticalLRP.Orchestration.clusterTailSum M β₁ n := by
  set S := PercLib.CriticalLRP.Orchestration.clusterTailSum M β₁ n with hS
  set W := A.toReal * S with hW
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ => ENNReal.toReal_nonneg
  have hW0 : 0 ≤ W := by positivity
  have hmin : min (β₁ : ℝ) (β₂ : ℝ) = (β₁ : ℝ) := min_eq_left hβ₁₂
  have hc : 0 ≤ ((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 / (2 * min (β₁ : ℝ) (β₂ : ℝ)) * W := by
    have hden : 0 < 2 * min (β₁ : ℝ) (β₂ : ℝ) := by
      rw [hmin]; positivity
    exact mul_nonneg (div_nonneg (sq_nonneg _) hden.le) hW0
  have hsq := absSq_lawTailAt_le_of_klDiv_le M hc hkl
  have hsq' : ((M.lawTailAt β₂ n).toReal - (M.lawTailAt β₁ n).toReal) ^ 2 ≤
      ((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 / min (β₁ : ℝ) (β₂ : ℝ) *
        max ((M.lawTailAt β₁ n).toReal) ((M.lawTailAt β₂ n).toReal) * W := by
    have e1 : ((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 / min (β₁ : ℝ) (β₂ : ℝ) *
          max ((M.lawTailAt β₁ n).toReal) ((M.lawTailAt β₂ n).toReal) * W =
        2 * max ((M.lawTailAt β₁ n).toReal) ((M.lawTailAt β₂ n).toReal) *
          (((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 / (2 * min (β₁ : ℝ) (β₂ : ℝ)) * W) := by
      field_simp
    rw [e1]
    have e2 : ((M.lawTailAt β₂ n).toReal - (M.lawTailAt β₁ n).toReal) ^ 2 =
        ((M.lawTailAt β₁ n).toReal - (M.lawTailAt β₂ n).toReal) ^ 2 := by ring
    rw [e2]
    exact hsq
  have hmain := Arith.tail_le_two_mul_add (b₁ := (β₁ : ℝ)) (b₂ := (β₂ : ℝ))
    (P₁ := (M.lawTailAt β₁ n).toReal) (P₂ := (M.lawTailAt β₂ n).toReal) (W := W)
    hβ₁ hβ₁₂ ENNReal.toReal_nonneg hW0 hsq'
  calc (M.lawTailAt β₂ n).toReal
      ≤ 2 * (M.lawTailAt β₁ n).toReal + 4 / (β₁ : ℝ) * ((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 * W :=
        hmain
    _ = 2 * (M.lawTailAt β₁ n).toReal + 4 * A.toReal / (β₁ : ℝ) *
          ((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 * S := by
        rw [hW]; ring

/-- **The two-intensity cluster-tail comparison of Theorem 1.3 (display (3.8)/(1.10))**, in
unnormalised form: for `0 < β₁ ≤ β₂`, `1 ≤ n`, and any finite common one-arm total `A` of the
model's edge weights,

`P_{β₂}(|K_0| ≥ n) ≤ 2 P_{β₁}(|K_0| ≥ n) + (4A/β₁)(β₂-β₁)² ∑_{k=1}^n P_{β₁}(|K_0| ≥ k)`.

The remaining input is stated exactly as the source's (3.6)->(3.7) step: the Kullback--Leibler
bound at the source's coefficient `(β₂-β₁)²/(2 min{β₁,β₂})` times the **revealed weight**
`∑_e J_e Rev_{β₁}(T,e)` at the honest infinite horizon.  The other source input — that this
revealed weight is at most `A ∑_{k=1}^n P_{β₁}(|K_0| ≥ k)` — is *proved* here (§3), so it does not
appear as a hypothesis. -/
theorem theorem13_tail_comparison {A : ℝ≥0∞}
    (hA : ∀ v : M.V, weightAtE lftSym rgtSym M.kernel v = A) (hAtop : A ≠ ⊤)
    {β₁ β₂ : ℝ≥0} (hβ₁ : 0 < (β₁ : ℝ)) (hβ₁₂ : (β₁ : ℝ) ≤ (β₂ : ℝ)) {n : ℕ} (hn : 1 ≤ n)
    (hkl : InformationTheory.klDiv
      (StreamLaw.streamLaw (PercLib.CriticalLRP.bernoulliEdgeProb M.kernel M.kernel_nonneg β₁)
      (replayTree lftSym rgtSym n (0 : M.V)))
      (StreamLaw.streamLaw (PercLib.CriticalLRP.bernoulliEdgeProb M.kernel M.kernel_nonneg β₂)
      (replayTree lftSym rgtSym n (0 : M.V))) ≤
      ENNReal.ofReal (((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 / (2 * min (β₁ : ℝ) (β₂ : ℝ)) *
        (RevealedWeight (M.law β₁) (replayTree lftSym rgtSym n (0 : M.V)) M.kernel).toReal)) :
    (M.lawTailAt β₂ n).toReal ≤ 2 * (M.lawTailAt β₁ n).toReal +
      4 * A.toReal / (β₁ : ℝ) * ((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 * PercLib.CriticalLRP.Orchestration.clusterTailSum M β₁ n := by
  refine tail_comparison_of_klDiv_le M hβ₁ hβ₁₂ ?_
  have hS0 : 0 ≤ PercLib.CriticalLRP.Orchestration.clusterTailSum M β₁ n := Finset.sum_nonneg fun k _ => ENNReal.toReal_nonneg
  have hW0 : 0 ≤ A.toReal * PercLib.CriticalLRP.Orchestration.clusterTailSum M β₁ n := by positivity
  have hrev := revealedWeight_law_le_ofReal_clusterTailSum M (β := β₁) hA hn hAtop
  have htoReal : (RevealedWeight (M.law β₁) (replayTree lftSym rgtSym n (0 : M.V))
      M.kernel).toReal ≤ A.toReal * PercLib.CriticalLRP.Orchestration.clusterTailSum M β₁ n := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hrev
    rwa [ENNReal.toReal_ofReal hW0] at h
  refine hkl.trans (ENNReal.ofReal_le_ofReal ?_)
  have hden : 0 < 2 * min (β₁ : ℝ) (β₂ : ℝ) := by
    rw [min_eq_left hβ₁₂]; positivity
  have hnn : 0 ≤ ((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 / (2 * min (β₁ : ℝ) (β₂ : ℝ)) := div_nonneg (sq_nonneg _) hden.le
  exact mul_le_mul_of_nonneg_left htoReal hnn

/-! ## §7  Discharging the divergence bound from production's finite-depth chain

The source's (3.6) is a bound on the finite-depth relative entropies `D(X^k ‖ Y^k)` by
`|β₁-β₂|²/(2 min{β₁,β₂}) · E_{β₁}[∑_{i ≤ k∧τ} J_i]`.  Production's
`StreamKL.ofReal_replay_klStream_le_clusterTail` supplies that finite-depth bound at the actual
model, and the accepted integration file `StreamKLLimit` passes it to the infinite answer stream.
This section composes the two, at the cost of production's hypothesis `∀ e, 0 < J_e` — which
`not_forall_pos_kernel` below shows **fails** at the source model's loop edges. -/

/-- **Theorem 1.3 from the finite-depth KL chain**, with production's strict positivity on the
kernel made explicit. -/
theorem theorem13_tail_comparison_of_klStream {A : ℝ≥0∞}
    (hA : ∀ v : M.V, weightAtE lftSym rgtSym M.kernel v = A) (hAtop : A ≠ ⊤)
    {β₁ β₂ : ℝ≥0} (hβ₁ : 0 < (β₁ : ℝ)) (hβ₂ : 0 < (β₂ : ℝ))
    (hβ₁₂ : (β₁ : ℝ) ≤ (β₂ : ℝ)) {n : ℕ} (hn : 1 ≤ n)
    (hpos : ∀ e : Sym2 M.V, 0 < M.kernel e) :
    (M.lawTailAt β₂ n).toReal ≤ 2 * (M.lawTailAt β₁ n).toReal +
      4 * A.toReal / (β₁ : ℝ) * ((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 * PercLib.CriticalLRP.Orchestration.clusterTailSum M β₁ n := by
  have hInf : Infinite M.V := LRP.ClusterReveal.infinite_modelV M.d M.hd
  haveI := hInf
  refine tail_comparison_of_klDiv_le M hβ₁ hβ₁₂ ?_
  have hone : ∀ j ∈ Finset.Icc 1 n, M.lawTailAt β₁ j ≤ 1 := by
    intro j hj
    rw [PercLib.CriticalLRP.Orchestration.SourceModelData.lawTailAt_def]
    calc (M.law β₁) {ω : PercLib.CriticalLRP.Config M.V | (j : ℝ≥0∞) ≤
          PercLib.CriticalLRP.clusterVol ω (0 : M.V)}
        ≤ (M.law β₁) univ := measure_mono (subset_univ _)
      _ = 1 := measure_univ
  have hXne : (∑ j ∈ Finset.Icc 1 n, M.lawTailAt β₁ j) ≠ ⊤ := by
    have h2 : (∑ j ∈ Finset.Icc 1 n, M.lawTailAt β₁ j) ≤
        ∑ _j ∈ Finset.Icc 1 n, (1 : ℝ≥0∞) := Finset.sum_le_sum hone
    exact ne_top_of_le_ne_top (by simp) h2
  have hXtoReal : (∑ j ∈ Finset.Icc 1 n, M.lawTailAt β₁ j).toReal = PercLib.CriticalLRP.Orchestration.clusterTailSum M β₁ n :=
    ENNReal.toReal_sum fun j _ => measure_ne_top _ _
  have hAX : ENNReal.ofReal (A.toReal * PercLib.CriticalLRP.Orchestration.clusterTailSum M β₁ n) =
      A * ∑ j ∈ Finset.Icc 1 n, M.lawTailAt β₁ j := by
    rw [← hXtoReal, ← ENNReal.toReal_mul,
      ENNReal.ofReal_toReal (ENNReal.mul_ne_top hAtop hXne)]
  have hchain : ∀ k : ℕ, StreamKL.klStream (replayTree lftSym rgtSym n (0 : M.V))
      M.kernel M.kernel_nonneg β₁ β₂ k ≤ ((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 / (2 * min (β₁ : ℝ) (β₂ : ℝ)) * (A.toReal * PercLib.CriticalLRP.Orchestration.clusterTailSum M β₁ n) := by
    intro k
    have hprod := StreamKL.ofReal_replay_klStream_le_clusterTail (V := M.V)
      M.kernel M.kernel_nonneg hpos hA hβ₁ (by exact_mod_cast hβ₁₂) hn (0 : M.V) k
    have hXsum : (∑ j ∈ Finset.Icc 1 n,
        PercLib.CriticalLRP.longRangeMeasure M.kernel M.kernel_nonneg β₁
          {ω : PercLib.CriticalLRP.Config M.V | (j : ℝ≥0∞) ≤
            min (n : ℝ≥0∞) (PercLib.CriticalLRP.clusterVol ω (0 : M.V))})
        = ∑ j ∈ Finset.Icc 1 n, M.lawTailAt β₁ j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [PercLib.CriticalLRP.Orchestration.SourceModelData.lawTailAt_def]
      have hlaw : PercLib.CriticalLRP.longRangeMeasure M.kernel M.kernel_nonneg β₁ =
          M.law β₁ := rfl
      rw [hlaw]
      congr 1
      ext ω
      simp only [Set.mem_ofPred_eq, le_min_iff]
      exact and_iff_right (by exact_mod_cast (Finset.mem_Icc.1 hj).2)
    rw [hXsum] at hprod
    have hden : 0 < 2 * min (β₁ : ℝ) (β₂ : ℝ) := by
      rw [min_eq_left hβ₁₂]; positivity
    have hstep : ENNReal.ofReal (((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 / (2 * (β₁ : ℝ))) * A *
          ∑ j ∈ Finset.Icc 1 n, M.lawTailAt β₁ j =
        ENNReal.ofReal (((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 / (2 * (β₁ : ℝ)) *
          (A.toReal * PercLib.CriticalLRP.Orchestration.clusterTailSum M β₁ n)) := by
      rw [mul_assoc, ← hAX,
        ← ENNReal.ofReal_mul (div_nonneg (sq_nonneg _) (by positivity : (0 : ℝ) ≤ 2 * (β₁ : ℝ)))]
    rw [hstep] at hprod
    have hcoef : ((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 / (2 * (β₁ : ℝ)) =
        ((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 / (2 * min (β₁ : ℝ) (β₂ : ℝ)) := by
      rw [min_eq_left hβ₁₂]
    rw [hcoef] at hprod
    refine (ENNReal.ofReal_le_ofReal_iff ?_).1 hprod
    exact mul_nonneg (div_nonneg (sq_nonneg _) hden.le)
      (mul_nonneg ENNReal.toReal_nonneg
        (Finset.sum_nonneg fun k _ => ENNReal.toReal_nonneg))
  have hF : StreamKL.FreshAlong (replayTree lftSym rgtSym n (0 : M.V)) :=
    StreamKL.freshAlong_of_nonRepeating
      (LRP.ClusterReplay.RevealmentCharge.nonRepeating_replayTree lftSym rgtSym n (0 : M.V))
  exact StreamKLLimit.klDiv_streamLaw_le (replayTree lftSym rgtSym n (0 : M.V)) hF hβ₁ hβ₂ hchain

/-! ## §8  The remaining hypothesis is not vacuous — but it fails at the source model -/

/-- The source model's kernel vanishes on the diagonal (loop) edges: `Sym2` includes `s(x,x)`, and
`radialSym` assigns it weight `0`.  Consequently production's strict positivity hypothesis
`∀ e, 0 < J e` — used by the finite-depth KL chain that discharges the divergence bound — is
*false* at the source model, and `theorem13_tail_comparison_of_klStream` is conditional on it. -/
theorem kernel_loop_eq_zero (x : M.V) : M.kernel s(x, x) = 0 := by
  rw [PercLib.CriticalLRP.Orchestration.SourceModelData.kernel,
    PercLib.CriticalLRP.Orchestration.radialSym_mk]
  simp

/-- **The strict positivity hypothesis of the finite-depth KL chain fails at the source model.** -/
theorem not_forall_pos_kernel : ¬ (∀ e : Sym2 M.V, 0 < M.kernel e) := by
  intro h
  have h0 := h s((0 : M.V), (0 : M.V))
  rw [kernel_loop_eq_zero M 0] at h0
  exact lt_irrefl (0 : ℝ) h0

/-! ## §9  The display (3.8) in the model's real tail, and the normalized constant `4/β₁` -/

/-- **Display (3.8)/(1.10) of the source in the model's own real tail `M.lawTail`**, i.e.
`P_{β₂}(|K_0| ≥ n) ≤ 2 P_{β₁}(|K_0| ≥ n) + (4A/β₁)(β₂-β₁)² ∑_{k=1}^n P_{β₁}(|K_0| ≥ k)`,
obtained from `theorem13_tail_comparison` through `lawTail = (lawTailAt).toReal`. -/
theorem theorem13_tail_comparison_lawTail {A : ℝ≥0∞}
    (hA : ∀ v : M.V, weightAtE lftSym rgtSym M.kernel v = A) (hAtop : A ≠ ⊤)
    {β₁ β₂ : ℝ≥0} (hβ₁ : 0 < (β₁ : ℝ)) (hβ₁₂ : (β₁ : ℝ) ≤ (β₂ : ℝ)) {n : ℕ} (hn : 1 ≤ n)
    (hkl : InformationTheory.klDiv
      (StreamLaw.streamLaw (PercLib.CriticalLRP.bernoulliEdgeProb M.kernel M.kernel_nonneg β₁)
      (replayTree lftSym rgtSym n (0 : M.V)))
      (StreamLaw.streamLaw (PercLib.CriticalLRP.bernoulliEdgeProb M.kernel M.kernel_nonneg β₂)
      (replayTree lftSym rgtSym n (0 : M.V))) ≤
      ENNReal.ofReal (((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 / (2 * min (β₁ : ℝ) (β₂ : ℝ)) *
        (RevealedWeight (M.law β₁) (replayTree lftSym rgtSym n (0 : M.V)) M.kernel).toReal)) :
    M.lawTail β₂ n ≤ 2 * M.lawTail β₁ n +
      4 * A.toReal / (β₁ : ℝ) * ((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 * PercLib.CriticalLRP.Orchestration.clusterTailSum M β₁ n :=
  theorem13_tail_comparison M hA hAtop hβ₁ hβ₁₂ hn hkl

/-- **The source's normalized case `∑_{e ∈ E^→_o} J_e = 1`.**  If the model's common one-arm
incident total is `1`, the constant of display (3.8) is exactly `4/β₁` and the revealed weight in
the divergence coefficient is `∑_{k=1}^n P_{β₁}(|K_0| ≥ k)`. -/
theorem theorem13_tail_comparison_normalized
    (hA : ∀ v : M.V, weightAtE lftSym rgtSym M.kernel v = 1)
    {β₁ β₂ : ℝ≥0} (hβ₁ : 0 < (β₁ : ℝ)) (hβ₁₂ : (β₁ : ℝ) ≤ (β₂ : ℝ)) {n : ℕ} (hn : 1 ≤ n)
    (hkl : InformationTheory.klDiv
      (StreamLaw.streamLaw (PercLib.CriticalLRP.bernoulliEdgeProb M.kernel M.kernel_nonneg β₁)
      (replayTree lftSym rgtSym n (0 : M.V)))
      (StreamLaw.streamLaw (PercLib.CriticalLRP.bernoulliEdgeProb M.kernel M.kernel_nonneg β₂)
      (replayTree lftSym rgtSym n (0 : M.V))) ≤
      ENNReal.ofReal (((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 / (2 * min (β₁ : ℝ) (β₂ : ℝ)) *
        (RevealedWeight (M.law β₁) (replayTree lftSym rgtSym n (0 : M.V)) M.kernel).toReal)) :
    M.lawTail β₂ n ≤ 2 * M.lawTail β₁ n +
      4 / (β₁ : ℝ) * ((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 * PercLib.CriticalLRP.Orchestration.clusterTailSum M β₁ n := by
  have h := theorem13_tail_comparison_lawTail M hA (by norm_num) hβ₁ hβ₁₂ hn hkl
  simpa using h


/-! ## §10  Removing the strict-positivity hypothesis: the all-time revealed-weight route

Member `m1`'s `AllTimeRevealment.klDiv_streamLaw_le_revealedWeight` (copied into `lib/`) bounds the
infinite-stream divergence by the *extended* revealed weight with only `0 ≤ J e`.  Composing it
with the finiteness of §3 gives the source's (3.6)->(3.7) coefficient at the honest revealed weight
`(RevealedWeight ...).toReal`, i.e. exactly the hypothesis of `theorem13_tail_comparison`.  This
removes production's strict positivity `∀ e, 0 < J e`, which `not_forall_pos_kernel` shows fails at
the source model's loop edges. -/

/-- The two definitions of the all-time revealed weight agree: member `m1`'s
`StreamKL.revealedWeight` at the long-range law `P_{β₁}` is this direction's `RevealedWeight`. -/
theorem revealedWeight_eq_RevealedWeight (T : LRP.Tree.DecisionTree (Sym2 M.V)) (β : ℝ≥0) :
    StreamKL.revealedWeight T M.kernel M.kernel_nonneg β = RevealedWeight (M.law β) T M.kernel := by
  simp only [StreamKL.revealedWeight, RevealedWeight,
    PercLib.CriticalLRP.Orchestration.SourceModelData.law, PercLib.CriticalLRP.longRangeMeasure,
    StreamKL.allTimeRevSet]

/-- **Theorem 1.3 at the source model, with the revealed-weight divergence bound derived — no
strict positivity of the kernel.**  For `0 < β₁ ≤ β₂` and `1 ≤ n`, with any finite common one-arm
total `A`,

`P_{β₂}(|K_0| ≥ n) ≤ 2 P_{β₁}(|K_0| ≥ n) + (4A/β₁)(β₂-β₁)² ∑_{k=1}^n P_{β₁}(|K_0| ≥ k)`.

Every hypothesis is either a hypothesis of the source's argument (`0 < β₁`, `β₁ ≤ β₂`, `1 ≤ n`,
`A ≠ ⊤` for the source's finite intensity) or proved in this file: the revealed-weight bound §3,
its finiteness, the Pinsker event comparison §4 at the Borel halting event, the coefficient
arithmetic §5 and the all-time revealed-weight divergence bound of member `m1`. -/
theorem theorem13_tail_comparison_of_revealedWeight {A : ℝ≥0∞}
    (hA : ∀ v : M.V, weightAtE lftSym rgtSym M.kernel v = A) (hAtop : A ≠ ⊤)
    {β₁ β₂ : ℝ≥0} (hβ₁ : 0 < (β₁ : ℝ)) (hβ₁₂ : (β₁ : ℝ) ≤ (β₂ : ℝ)) {n : ℕ} (hn : 1 ≤ n) :
    M.lawTail β₂ n ≤ 2 * M.lawTail β₁ n +
      4 * A.toReal / (β₁ : ℝ) * ((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 * PercLib.CriticalLRP.Orchestration.clusterTailSum M β₁ n := by
  have hInf : Infinite M.V := LRP.ClusterReveal.infinite_modelV M.d M.hd
  haveI := hInf
  have hβ : β₁ ≤ β₂ := by exact_mod_cast hβ₁₂
  have hNR : LRP.Tree.NonRepeating (replayTree lftSym rgtSym n (0 : M.V)) :=
    LRP.ClusterReplay.RevealmentCharge.nonRepeating_replayTree lftSym rgtSym n (0 : M.V)
  have hne : RevealedWeight (M.law β₁) (replayTree lftSym rgtSym n (0 : M.V)) M.kernel ≠ ⊤ :=
    revealedWeight_law_ne_top M hA hn hAtop
  have hext := StreamKL.klDiv_streamLaw_le_revealedWeight hNR M.kernel M.kernel_nonneg hβ₁ hβ
  rw [revealedWeight_eq_RevealedWeight M] at hext
  refine theorem13_tail_comparison_lawTail M hA hAtop hβ₁ hβ₁₂ hn ?_
  rw [min_eq_left hβ₁₂]
  refine hext.trans (le_of_eq ?_)
  have hcoef0 : (0 : ℝ) ≤ ((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 / (2 * (β₁ : ℝ)) :=
    div_nonneg (sq_nonneg _) (by positivity)
  conv_lhs => rw [← ENNReal.ofReal_toReal hne]
  rw [← ENNReal.ofReal_mul hcoef0]

/-- **The cluster-tail comparison at the actual source model.**  The source model's incident
summability and translation invariance supply the common total explicitly: it is the kernel row
sum at the origin.  Thus no arbitrary one-arm total `A`, separate `hA`, or finiteness premise is
needed.  The coefficient is the unnormalised `4A/β₁`, with `A` this model-dependent real total. -/
theorem theorem13_tail_comparison_at_source
    (M : PercLib.CriticalLRP.Orchestration.SourceModelData)
    {β₁ β₂ : ℝ≥0} (hβ₁ : 0 < (β₁ : ℝ)) (hβ₁₂ : (β₁ : ℝ) ≤ (β₂ : ℝ))
    {n : ℕ} (hn : 1 ≤ n) :
    M.lawTail β₂ n ≤ 2 * M.lawTail β₁ n +
      4 * (∑' x : M.V, M.kernel s(0, x)) / (β₁ : ℝ) *
        ((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 *
          PercLib.CriticalLRP.Orchestration.clusterTailSum M β₁ n := by
  let A : ℝ := ∑' x : M.V, M.kernel s(0, x)
  have hsum : ∀ v : M.V, Summable (fun x => M.kernel s(v, x)) := M.kernel_row_summable
  have hrow : ∀ v : M.V, (∑' x : M.V, M.kernel s(v, x)) = A := fun v =>
    (M.kernel_row_tsum_eq_profile v).trans (M.kernel_row_tsum_eq_profile 0).symm
  have hA : ∀ v : M.V, weightAtE lftSym rgtSym M.kernel v = ENNReal.ofReal A :=
    fun v => LRP.ClusterReplay.RevealmentCharge.IncidentSum.Model.weightAtE_kernel_eq_ofReal M
      hsum hrow v
  have hA0 : 0 ≤ A := tsum_nonneg (fun x => M.kernel_nonneg _)
  simpa only [A, ENNReal.toReal_ofReal hA0] using
    theorem13_tail_comparison_of_revealedWeight M hA ENNReal.ofReal_ne_top hβ₁ hβ₁₂ hn


/-! ## §11  The susceptibility form: what a finite first moment supplies

Display (3.8) plus the two standard consequences of a finite first moment — the finite layer-cake
bound `∑_{k=1}^n P_{β₁}(|K_0| ≥ k) ≤ χ_{β₁}` and Markov's inequality
`P_{β₁}(|K_0| ≥ n) ≤ χ_{β₁}/n` — produce the shape of production's `TwoIntensityTailComparison`
(arXiv:2508.18807v1, `thm:DM_Chi`) at fixed parameters.  Those two facts are *not* proved in this
file (they are facts about `∫⁻ clusterVol`); they are the exact hypotheses below, so nothing about
the model's first moment is inferred from the revealed weight. -/

/-- **The susceptibility form of the comparison.**  Given a finite `χ ≥ 0` bounding both the
cluster-tail partial sum (layer cake) and `n` times the tail at `n` (Markov), display (3.8) gives

`P_{β₂}(|K_0| ≥ n) ≤ (2/n + (4A/β₁)(β₂-β₁)²) · χ`. -/
theorem theorem13_tail_comparison_susceptibility {A : ℝ≥0∞} {χ : ℝ}
    (hA : ∀ v : M.V, weightAtE lftSym rgtSym M.kernel v = A) (hAtop : A ≠ ⊤)
    {β₁ β₂ : ℝ≥0} (hβ₁ : 0 < (β₁ : ℝ)) (hβ₁₂ : (β₁ : ℝ) ≤ (β₂ : ℝ)) {n : ℕ} (hn : 1 ≤ n)
    (_hχ0 : 0 ≤ χ)
    (hlayer : PercLib.CriticalLRP.Orchestration.clusterTailSum M β₁ n ≤ χ)
    (hmarkov : M.lawTail β₁ n ≤ χ / n) :
    M.lawTail β₂ n ≤
      (2 / (n : ℝ) + 4 * A.toReal / (β₁ : ℝ) * ((β₂ : ℝ) - (β₁ : ℝ)) ^ 2) * χ := by
  have hmain := theorem13_tail_comparison_of_revealedWeight M hA hAtop hβ₁ hβ₁₂ hn
  have hc0 : 0 ≤ 4 * A.toReal / (β₁ : ℝ) * ((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 := by positivity
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hstep : 4 * A.toReal / (β₁ : ℝ) * ((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 * PercLib.CriticalLRP.Orchestration.clusterTailSum M β₁ n ≤
      4 * A.toReal / (β₁ : ℝ) * ((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 * χ :=
    mul_le_mul_of_nonneg_left hlayer hc0
  have hmarkov' : 2 * M.lawTail β₁ n ≤ 2 / (n : ℝ) * χ := by
    calc 2 * M.lawTail β₁ n ≤ 2 * (χ / (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hmarkov (by norm_num)
    _ = 2 / (n : ℝ) * χ := by ring
  have hfinal : 2 / (n : ℝ) * χ =
      (2 / (n : ℝ) + 4 * A.toReal / (β₁ : ℝ) * ((β₂ : ℝ) - (β₁ : ℝ)) ^ 2) * χ -
        4 * A.toReal / (β₁ : ℝ) * ((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 * χ := by ring
  linarith

end Assembly


/-! ## Axiom audit -/

#print axioms LRP.ClusterTailNorm.tsum_iSup_eq_iSup_tsum
#print axioms LRP.ClusterTailNorm.Finset.sum_iSup_le_iSup_sum
#print axioms LRP.ClusterTailNorm.measure_iUnion_revSet_eq_iSup
#print axioms LRP.ClusterTailNorm.revealedWeight_eq_iSup_finite
#print axioms LRP.ClusterTailNorm.revealedWeight_le_of_forall_le
#print axioms LRP.ClusterTailNorm.revealedWeight_replayTree_le_tailSum
#print axioms LRP.ClusterTailNorm.tailSum_ne_top
#print axioms LRP.ClusterTailNorm.revealedWeight_replayTree_ne_top
#print axioms LRP.ClusterTailNorm.revealedWeight_replayTree_le_ofReal_tailSum
#print axioms LRP.ClusterTailNorm.revealedWeight_law_le_clusterTailSum
#print axioms LRP.ClusterTailNorm.revealedWeight_law_le_ofReal_clusterTailSum
#print axioms LRP.ClusterTailNorm.revealedWeight_law_ne_top
#print axioms LRP.ClusterTailNorm.measurableSet_haltingAnswers
#print axioms LRP.ClusterTailNorm.lawTailAt_eq_streamLaw
#print axioms LRP.ClusterTailNorm.absSq_lawTailAt_le_of_klDiv_le
#print axioms LRP.ClusterTailNorm.Arith.tail_le_two_mul_add
#print axioms LRP.ClusterTailNorm.tail_comparison_of_klDiv_le
#print axioms LRP.ClusterTailNorm.theorem13_tail_comparison
#print axioms LRP.ClusterTailNorm.theorem13_tail_comparison_of_klStream
#print axioms LRP.ClusterTailNorm.kernel_loop_eq_zero
#print axioms LRP.ClusterTailNorm.not_forall_pos_kernel
#print axioms LRP.ClusterTailNorm.theorem13_tail_comparison_lawTail
#print axioms LRP.ClusterTailNorm.theorem13_tail_comparison_normalized
#print axioms LRP.ClusterTailNorm.revealedWeight_eq_RevealedWeight
#print axioms LRP.ClusterTailNorm.theorem13_tail_comparison_of_revealedWeight
#print axioms LRP.ClusterTailNorm.theorem13_tail_comparison_at_source
#print axioms LRP.ClusterTailNorm.theorem13_tail_comparison_susceptibility

end ClusterTailNorm
end LRP
