/-
Coordinator development on production revision fb2a075f08764b93605e145ad140733a2750a850.
-/
module
public import PercLib.CriticalLRP.Analysis.DecisionTree.Revealment.Charge
public import PercLib.CriticalLRP.Analysis.SecondMomentCase3.CriticalVolumeTail.ClusterDecides.HaltingLaw

/-! # Canonical revealment via the truncated cluster tail
-/

set_option autoImplicit false
set_option linter.hashCommand false

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace LRP.ClusterReplay.RevealmentCharge.Budget

open LRP.Tree LRP.Window LRP.Reveal LRP.Reveal.Inf
open LRP.ClusterReveal

variable {V : Type*} [Countable V] [Encodable V] [DecidableEq V] [Encodable (Sym2 V)]
  [Infinite V]

omit [Countable V] [Infinite V] in
/-- Each discovered set has cardinality at most the canonical cluster cardinality. -/
theorem idisc_card_le_clusterVol (n : ℕ) (hn : 1 ≤ n) (root : V) (u : Sym2 V → Bool)
    (k : ℕ) :
    ((Inf.istate lftSym rgtSym n u root k).disc.card : ℝ≥0∞) ≤
      PercLib.CriticalLRP.clusterVol (configOf u) root := by
  rw [clusterVol_configOf]
  have hsub : (↑(Inf.istate lftSym rgtSym n u root k).disc : Set V) ⊆
      {v : V | Reveal.Reach lftSym rgtSym u root v} :=
    fun v hv => Inf.idisc_reach hn k v hv
  have hmono := Set.encard_mono hsub
  rw [Set.encard_coe_eq_coe_finsetCard] at hmono
  have hcast : ((Inf.istate lftSym rgtSym n u root k).disc.card : ℕ∞) ≤
      Inf.clusterCard lftSym rgtSym u root := by
    rw [Inf.clusterCard]
    exact hmono
  simpa only [ENat.toENNReal_coe] using ENat.toENNReal_strictMono.monotone hcast

omit [Countable V] in
/-- Consequently each discovered-set level event is a canonical cluster-tail subevent. -/
theorem disc_tail_subset (n : ℕ) (hn : 1 ≤ n) (root : V) (j : ℕ) (k : ℕ) :
    {ω : PercLib.CriticalLRP.Config V |
        j ≤ (Inf.istate lftSym rgtSym n (bitOf ω) root k).disc.card} ⊆
      {ω : PercLib.CriticalLRP.Config V |
        (j : ℝ≥0∞) ≤ PercLib.CriticalLRP.clusterVol ω root} := by
  intro ω hj
  have hbound := idisc_card_le_clusterVol (V := V) n hn root (bitOf ω) k
  rw [configOf_bitOf] at hbound
  have hj' : (j : ℝ≥0∞) ≤
      ((Inf.istate lftSym rgtSym n (bitOf ω) root k).disc.card : ℝ≥0∞) := by
    exact_mod_cast hj
  exact hj'.trans hbound

/-- **The canonical revealment bound by the truncated cluster tail.**  Only the model's
incident-weight normalization remains an input; finite-state measurability and the discovered
versus cluster comparison are proved. -/
theorem revealment_budget_clusterTail (π : Sym2 V → unitInterval) (n : ℕ) (root : V)
    (k : ℕ) (J : Sym2 V → ℝ) {A : ℝ≥0∞}
    (hA : ∀ v : V, weightAtE lftSym rgtSym J v = A) (hn : 1 ≤ n) :
    (∑' e : Sym2 V, ENNReal.ofReal (J e) *
        PercLib.CriticalLRP.edgeMeasure π (RevSet (replayTree lftSym rgtSym n root) k e))
      ≤ A * ∑ j ∈ Finset.Icc 1 n, PercLib.CriticalLRP.edgeMeasure π
        {ω : PercLib.CriticalLRP.Config V |
          (j : ℝ≥0∞) ≤ min (n : ℝ≥0∞) (PercLib.CriticalLRP.clusterVol ω root)} := by
  calc
    _ ≤ A * ∑ j ∈ Finset.Icc 1 n, PercLib.CriticalLRP.edgeMeasure π
        {ω : PercLib.CriticalLRP.Config V |
          j ≤ (Inf.istate lftSym rgtSym n (bitOf ω) root k).disc.card} :=
      revealment_budget_replayTree_unconditional π lftSym rgtSym n root k J hA hn
    _ ≤ _ :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj => measure_mono
        (disc_tail_subset n hn root j k)) (by simp)
    _ = _ := by
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      congr 1
      ext ω
      simp only [Set.mem_ofPred_eq, le_min_iff]
      have hjK : (j : ℝ≥0∞) ≤ (n : ℝ≥0∞) := by
        exact_mod_cast (Finset.mem_Icc.1 hj).2
      exact (and_iff_right hjK).symm

#print axioms LRP.ClusterReplay.RevealmentCharge.Budget.idisc_card_le_clusterVol
#print axioms LRP.ClusterReplay.RevealmentCharge.Budget.revealment_budget_clusterTail

end LRP.ClusterReplay.RevealmentCharge.Budget
