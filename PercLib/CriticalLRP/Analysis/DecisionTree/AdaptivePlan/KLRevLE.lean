/-
Migrated from the accepted `smx36qlwx` member `m1` module
`.ultramath/smx36qlwx/m1/BudgetLE.lean`, independently rebuilt and subsequently integrated
into `.scratch/critical-lrp-orchestration` at the adaptive KL packet boundary.

# The upper-bound form of the adaptive KL / revealment-budget interface.

The produced cluster-tail KL bound
`LRP.ClusterReplay.AdaptiveSequence.StreamKL.ofReal_replay_klStream_le_clusterTail` carries the
per-vertex incident-weight hypothesis

  `hA : ∀ v, weightAtE lftSym rgtSym J v = A`

("the model's one-arm normalisation", `docs/CRITICAL_LRP_REVEALMENT_CHARGING.md` records it as an
input, not as something proved).  Reading the proof of `revealment_budget_template`, that
hypothesis is consumed exactly once, in the single rewrite

  `rw [Finset.sum_congr rfl fun v _ => hA v, Finset.sum_const, nsmul_eq_mul, mul_comm]`

which evaluates `∑ v ∈ D ω, weightAtE … v` as `A * |D ω|`.  Only the direction `≤` is used, and the
rest of the chain (`tsum_indicator_le_sum_weightAt`, `lintegral_const_mul_card`,
`mul_le_mul_of_nonneg_left`) is monotone.  So the exact-equality hypothesis is stronger than the
argument needs, and the honest interface is the incident *upper bound*

  `∀ v, weightAtE lftSym rgtSym J v ≤ A`.

This file proves the `≤ A` versions of the three production layers — the abstract template, the
canonical cap-`n` replay, the truncated cluster tail — and finally the KL/revealment bound itself,
so that a model which only proves an incident upper bound (rather than an exact normalisation) can
be plugged in without restating the KL argument.  The equality-stated originals remain the paper's
per-vertex normalisation form.

Nothing in the production tree is touched: this module only imports it.
-/
module
public import PercLib.CriticalLRP.Analysis.DecisionTree.AdaptivePlan.KLRev

/-! # Incident upper bounds for adaptive KL and revealment -/

set_option autoImplicit false
set_option linter.hashCommand false

@[expose] public section

open MeasureTheory Set
open LRP.ClusterReveal
open LRP.Tree LRP.Window LRP.ClusterReplay.RevealmentCharge
open LRP.Reveal LRP.Reveal.Inf
open scoped ENNReal NNReal

namespace LRP.ClusterReplay.RevealmentCharge.Budget

variable {V : Type*} [Countable V]

/-- **The revealment budget from a pointwise upper bound on the discovered set.**
This is the pointwise strengthening supplied by the accepted
`.ultramath/smx36qlwx/m2/UniformCharge.lean`. It requires the incident-weight bound only on
vertices that belong to the discovered set. -/
theorem revealment_budget_template_pointwise
    (μ : Measure (PercLib.CriticalLRP.Config V)) (lft rgt : Sym2 V → V) (J : Sym2 V → ℝ)
    (D : PercLib.CriticalLRP.Config V → Finset V)
    (Q : PercLib.CriticalLRP.Config V → Finset (Sym2 V)) {A : ℝ≥0∞}
    (hA : ∀ ω : PercLib.CriticalLRP.Config V, ∀ v ∈ D ω, weightAtE lft rgt J v ≤ A)
    (hinc : ∀ ω, ∀ e ∈ Q ω, lft e ∈ D ω ∨ rgt e ∈ D ω)
    (hmeas : ∀ j : ℕ, MeasurableSet {ω | j ≤ (D ω).card}) {n : ℕ}
    (hn : ∀ ω, (D ω).card ≤ n) :
    ∫⁻ ω, (∑' e : Sym2 V, ENNReal.ofReal (J e) *
        Set.indicator (Q ω : Set (Sym2 V)) (fun _ => (1 : ℝ≥0∞)) e) ∂μ
      ≤ A * ∑ j ∈ Finset.Icc 1 n, μ {ω | j ≤ (D ω).card} := by
  refine (lintegral_mono fun ω =>
    tsum_indicator_le_sum_weightAt lft rgt J (D ω) (Q ω) (hinc ω)).trans ?_
  have hstep : ∀ ω : PercLib.CriticalLRP.Config V,
      ∑ v ∈ D ω, weightAtE lft rgt J v ≤ A * ((D ω).card : ℝ≥0∞) := by
    intro ω
    calc ∑ v ∈ D ω, weightAtE lft rgt J v
        ≤ ∑ v ∈ D ω, A := Finset.sum_le_sum fun v hv => hA ω v hv
      _ = ((D ω).card : ℝ≥0∞) * A := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = A * ((D ω).card : ℝ≥0∞) := mul_comm _ _
  exact (lintegral_mono hstep).trans (lintegral_const_mul_card μ D hmeas hn A).le

omit [Countable V] in
/-- A uniform incident upper bound controls the weight of a finite set of vertices.  This is the
`≤` replacement for the single use of the equality `hA` in `revealment_budget_template`. -/
theorem sum_weightAt_le_card_mul (lft rgt : Sym2 V → V) (J : Sym2 V → ℝ) (S : Finset V)
    {A : ℝ≥0∞} (hA : ∀ v : V, weightAtE lft rgt J v ≤ A) :
    ∑ v ∈ S, weightAtE lft rgt J v ≤ A * (S.card : ℝ≥0∞) := by
  calc ∑ v ∈ S, weightAtE lft rgt J v ≤ ∑ _v ∈ S, A := Finset.sum_le_sum fun v _ => hA v
    _ = A * (S.card : ℝ≥0∞) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- **The revealment budget, upper-bound form.**  Same statement as
`revealment_budget_template`, with the per-vertex incident weight only bounded above by `A`.
Every other hypothesis is unchanged. -/
theorem revealment_budget_template_le
    (μ : Measure (PercLib.CriticalLRP.Config V)) (lft rgt : Sym2 V → V) (J : Sym2 V → ℝ)
    {A : ℝ≥0∞} (hA : ∀ v : V, weightAtE lft rgt J v ≤ A)
    (D : PercLib.CriticalLRP.Config V → Finset V)
    (Q : PercLib.CriticalLRP.Config V → Finset (Sym2 V))
    (hinc : ∀ ω, ∀ e ∈ Q ω, lft e ∈ D ω ∨ rgt e ∈ D ω)
    (hmeas : ∀ j : ℕ, MeasurableSet {ω | j ≤ (D ω).card}) {n : ℕ}
    (hn : ∀ ω, (D ω).card ≤ n) :
    ∫⁻ ω, (∑' e : Sym2 V, ENNReal.ofReal (J e) *
        Set.indicator (Q ω : Set (Sym2 V)) (fun _ => (1 : ℝ≥0∞)) e) ∂μ
      ≤ A * ∑ j ∈ Finset.Icc 1 n, μ {ω | j ≤ (D ω).card} :=
  revealment_budget_template_pointwise μ lft rgt J D Q
    (fun _ v _ => hA v) hinc hmeas hn

omit [Countable V] in
/-- The exact constant, with no hypothesis: a finite vertex set's incident weight is bounded by its
cardinality times the supremum of the per-vertex incident weights. -/
theorem sum_weightAt_le_card_mul_iSup (lft rgt : Sym2 V → V) (J : Sym2 V → ℝ) (S : Finset V) :
    ∑ v ∈ S, weightAtE lft rgt J v ≤ (⨆ v : V, weightAtE lft rgt J v) * (S.card : ℝ≥0∞) := by
  calc ∑ v ∈ S, weightAtE lft rgt J v ≤ ∑ _v ∈ S, (⨆ v : V, weightAtE lft rgt J v) :=
        Finset.sum_le_sum fun v _ => le_iSup (fun v : V => weightAtE lft rgt J v) v
    _ = (⨆ v : V, weightAtE lft rgt J v) * (S.card : ℝ≥0∞) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- **The revealment budget with the exact incident constant.**  This is
`revealment_budget_template` with the normalisation hypothesis removed entirely: the constant is the
supremum `⨆ v, weightAtE … v` of the incident weights, so no uniformity is assumed.  The bound is
informative exactly when that supremum is finite, which is a property of the model rather than an
input to the argument. -/
theorem revealment_budget_template_iSup
    (μ : Measure (PercLib.CriticalLRP.Config V)) (lft rgt : Sym2 V → V) (J : Sym2 V → ℝ)
    (D : PercLib.CriticalLRP.Config V → Finset V)
    (Q : PercLib.CriticalLRP.Config V → Finset (Sym2 V))
    (hinc : ∀ ω, ∀ e ∈ Q ω, lft e ∈ D ω ∨ rgt e ∈ D ω)
    (hmeas : ∀ j : ℕ, MeasurableSet {ω | j ≤ (D ω).card}) {n : ℕ}
    (hn : ∀ ω, (D ω).card ≤ n) :
    ∫⁻ ω, (∑' e : Sym2 V, ENNReal.ofReal (J e) *
        Set.indicator (Q ω : Set (Sym2 V)) (fun _ => (1 : ℝ≥0∞)) e) ∂μ
      ≤ (⨆ v : V, weightAtE lft rgt J v) * ∑ j ∈ Finset.Icc 1 n, μ {ω | j ≤ (D ω).card} := by
  calc ∫⁻ ω, (∑' e : Sym2 V, ENNReal.ofReal (J e) *
          Set.indicator (Q ω : Set (Sym2 V)) (fun _ => (1 : ℝ≥0∞)) e) ∂μ
      ≤ ∫⁻ ω, ∑ v ∈ D ω, weightAtE lft rgt J v ∂μ :=
        lintegral_mono fun ω => tsum_indicator_le_sum_weightAt lft rgt J (D ω) (Q ω) (hinc ω)
    _ ≤ ∫⁻ ω, (⨆ v : V, weightAtE lft rgt J v) * ((D ω).card : ℝ≥0∞) ∂μ :=
        lintegral_mono fun ω => sum_weightAt_le_card_mul_iSup lft rgt J (D ω)
    _ = (⨆ v : V, weightAtE lft rgt J v) * ∑ j ∈ Finset.Icc 1 n,
          μ {ω | j ≤ (D ω).card} :=
        lintegral_const_mul_card μ D hmeas hn (⨆ v : V, weightAtE lft rgt J v)

/-- **The revealment budget for the canonical cap-`n` exploration, upper-bound form.**  This is
`revealment_budget_replayTree_unconditional` with the incident normalisation weakened to `≤ A`;
the charging identity and the pointwise queried-edge identity are used unchanged. -/
theorem revealment_budget_replayTree_le [DecidableEq V] [Encodable (Sym2 V)]
    (π : Sym2 V → unitInterval) (lft rgt : Sym2 V → V) (n : ℕ) (root : V) (k : ℕ)
    (J : Sym2 V → ℝ) {A : ℝ≥0∞} (hA : ∀ v : V, weightAtE lft rgt J v ≤ A) (hn1 : 1 ≤ n) :
    (∑' e : Sym2 V, ENNReal.ofReal (J e) *
        PercLib.CriticalLRP.edgeMeasure π (RevSet (replayTree lft rgt n root) k e))
      ≤ A * ∑ j ∈ Finset.Icc 1 n, PercLib.CriticalLRP.edgeMeasure π
          {ω : PercLib.CriticalLRP.Config V |
            j ≤ ((Inf.istate lft rgt n (bitOf ω) root k).disc).card} := by
  classical
  have hNR : NonRepeating (replayTree lft rgt n root) := nonRepeating_replayTree lft rgt n root
  rw [← charging_identity_edgeMeasure π hNR k J]
  have hpt : ∀ ω : PercLib.CriticalLRP.Config V,
      (∑ i ∈ Finset.range k, optWeight J (stepAt (replayTree lft rgt n root) i ω))
        = ∑' e : Sym2 V, ENNReal.ofReal (J e) *
            Set.indicator ((Inf.istate lft rgt n (bitOf ω) root k).quer : Set (Sym2 V))
              (fun _ => (1 : ℝ≥0∞)) e := by
    intro ω
    rw [sum_optWeight_eq_revSet_indicator (replayTree lft rgt n root) k J hNR ω]
    refine tsum_congr fun e => ?_
    rw [revSet_replayTree]
    by_cases h : e ∈ (Inf.istate lft rgt n (bitOf ω) root k).quer
    · rw [Set.indicator_of_mem (show ω ∈ {ω' : PercLib.CriticalLRP.Config V |
          e ∈ (Inf.istate lft rgt n (bitOf ω') root k).quer} from h) (fun _ => (1 : ℝ≥0∞)),
        Set.indicator_of_mem (by simpa using h) (fun _ => (1 : ℝ≥0∞)), mul_one]
    · rw [Set.indicator_of_notMem (show ω ∉ {ω' : PercLib.CriticalLRP.Config V |
          e ∈ (Inf.istate lft rgt n (bitOf ω') root k).quer} from h) (fun _ => (1 : ℝ≥0∞)),
        Set.indicator_of_notMem (by simpa using h) (fun _ => (1 : ℝ≥0∞)), mul_zero]
  rw [lintegral_congr hpt]
  exact revealment_budget_template_le (PercLib.CriticalLRP.edgeMeasure π) lft rgt J hA
    (fun ω => (Inf.istate lft rgt n (bitOf ω) root k).disc)
    (fun ω => (Inf.istate lft rgt n (bitOf ω) root k).quer)
    (fun ω e he => iquer_incident (lft := lft) (rgt := rgt) (n := n) (ω := bitOf ω)
      (root := root) hn1 k e he)
    (fun j => Measurability.measurableSet_idisc_card_le lft rgt n root k j)
    (fun ω => idisc_card_le (lft := lft) (rgt := rgt) (n := n) (ω := bitOf ω)
      (root := root) hn1 k)

/-- **The canonical revealment bound by the truncated cluster tail, upper-bound form.**  This is
`revealment_budget_clusterTail` with the incident normalisation weakened to `≤ A`; the discovered
set versus cluster comparison is copied from the production proof. -/
theorem revealment_budget_clusterTail_le [Encodable V] [DecidableEq V] [Encodable (Sym2 V)]
    [Infinite V] (π : Sym2 V → unitInterval) (n : ℕ) (root : V) (k : ℕ) (J : Sym2 V → ℝ)
    {A : ℝ≥0∞} (hA : ∀ v : V, weightAtE lftSym rgtSym J v ≤ A) (hn : 1 ≤ n) :
    (∑' e : Sym2 V, ENNReal.ofReal (J e) *
        PercLib.CriticalLRP.edgeMeasure π (RevSet (replayTree lftSym rgtSym n root) k e))
      ≤ A * ∑ j ∈ Finset.Icc 1 n, PercLib.CriticalLRP.edgeMeasure π
        {ω : PercLib.CriticalLRP.Config V | (j : ℝ≥0∞) ≤
          min (n : ℝ≥0∞) (PercLib.CriticalLRP.clusterVol ω root)} := by
  calc
    _ ≤ A * ∑ j ∈ Finset.Icc 1 n, PercLib.CriticalLRP.edgeMeasure π
        {ω : PercLib.CriticalLRP.Config V |
          j ≤ ((Inf.istate lftSym rgtSym n (bitOf ω) root k).disc).card} :=
      revealment_budget_replayTree_le π lftSym rgtSym n root k J hA hn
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

/-- **The canonical revealment bound by the truncated cluster tail with the exact constant**: the
`≤ A` form with `A` discharged by `⨆ v, weightAtE lftSym rgtSym J v`, hence hypothesis-free. -/
theorem revealment_budget_clusterTail_iSup [Encodable V] [DecidableEq V] [Encodable (Sym2 V)]
    [Infinite V] (π : Sym2 V → unitInterval) (n : ℕ) (root : V) (k : ℕ) (J : Sym2 V → ℝ)
    (hn : 1 ≤ n) :
    (∑' e : Sym2 V, ENNReal.ofReal (J e) *
        PercLib.CriticalLRP.edgeMeasure π (RevSet (replayTree lftSym rgtSym n root) k e))
      ≤ (⨆ v : V, weightAtE lftSym rgtSym J v) *
        ∑ j ∈ Finset.Icc 1 n, PercLib.CriticalLRP.edgeMeasure π
        {ω : PercLib.CriticalLRP.Config V | (j : ℝ≥0∞) ≤
          min (n : ℝ≥0∞) (PercLib.CriticalLRP.clusterVol ω root)} :=
  revealment_budget_clusterTail_le π n root k J
    (fun v => le_iSup (fun v : V => weightAtE lftSym rgtSym J v) v) hn

#print axioms LRP.ClusterReplay.RevealmentCharge.Budget.revealment_budget_template_pointwise
#print axioms LRP.ClusterReplay.RevealmentCharge.Budget.sum_weightAt_le_card_mul
#print axioms LRP.ClusterReplay.RevealmentCharge.Budget.revealment_budget_template_le
#print axioms LRP.ClusterReplay.RevealmentCharge.Budget.revealment_budget_replayTree_le
#print axioms LRP.ClusterReplay.RevealmentCharge.Budget.revealment_budget_clusterTail_le
#print axioms LRP.ClusterReplay.RevealmentCharge.Budget.sum_weightAt_le_card_mul_iSup
#print axioms LRP.ClusterReplay.RevealmentCharge.Budget.revealment_budget_template_iSup
#print axioms LRP.ClusterReplay.RevealmentCharge.Budget.revealment_budget_clusterTail_iSup

end LRP.ClusterReplay.RevealmentCharge.Budget

namespace LRP.ClusterReplay.AdaptiveSequence.StreamKL

/-- **The finite canonical KL/revealment bound with an incident upper bound instead of an exact
normalisation.**  `ofReal_replay_klStream_le_clusterTail` with `hA` weakened from `= A` to `≤ A`.
The KL step and the constant bookkeeping are untouched. -/
theorem ofReal_replay_klStream_le_clusterTail_le {V : Type*} [Countable V] [Encodable V]
    [DecidableEq V] [Encodable (Sym2 V)] [Infinite V]
    (J : Sym2 V → ℝ) (hJ : ∀ e, 0 ≤ J e) (hJpos : ∀ e, 0 < J e)
    {β₁ β₂ : ℝ≥0} {A : ℝ≥0∞} (hA : ∀ v : V,
      LRP.ClusterReplay.RevealmentCharge.Budget.weightAtE LRP.ClusterReveal.lftSym
        LRP.ClusterReveal.rgtSym J v ≤ A)
    (hβ₁ : 0 < (β₁ : ℝ)) (hβ : β₁ ≤ β₂) {n : ℕ} (hn : 1 ≤ n) (root : V) (k : ℕ) :
    ENNReal.ofReal (klStream (LRP.ClusterReplay.replayTree
      LRP.ClusterReveal.lftSym LRP.ClusterReveal.rgtSym n root) J hJ β₁ β₂ k) ≤
      ENNReal.ofReal (((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 / (2 * (β₁ : ℝ))) * A *
        ∑ j ∈ Finset.Icc 1 n, PercLib.CriticalLRP.longRangeMeasure J hJ β₁
          {ω : PercLib.CriticalLRP.Config V |
            (j : ℝ≥0∞) ≤ min (n : ℝ≥0∞) (PercLib.CriticalLRP.clusterVol ω root)} := by
  have hNR := LRP.ClusterReplay.RevealmentCharge.nonRepeating_replayTree lftSym rgtSym n root
  calc
    _ ≤ ENNReal.ofReal (((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 / (2 * (β₁ : ℝ))) *
          ∑' e : Sym2 V, ENNReal.ofReal (J e) *
            PercLib.CriticalLRP.longRangeMeasure J hJ β₁
              (RevSet (LRP.ClusterReplay.replayTree lftSym rgtSym n root) k e) :=
      ofReal_klStream_le_revealment _ hNR J hJ hJpos hβ₁ hβ k
    _ ≤ ENNReal.ofReal (((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 / (2 * (β₁ : ℝ))) * (A *
          ∑ j ∈ Finset.Icc 1 n, PercLib.CriticalLRP.longRangeMeasure J hJ β₁
            {ω : PercLib.CriticalLRP.Config V |
              (j : ℝ≥0∞) ≤ min (n : ℝ≥0∞) (PercLib.CriticalLRP.clusterVol ω root)}) := by
      exact mul_le_mul_of_nonneg_left
        (LRP.ClusterReplay.RevealmentCharge.Budget.revealment_budget_clusterTail_le
          (PercLib.CriticalLRP.bernoulliEdgeProb J hJ β₁) n root k J hA hn) (by positivity)
    _ = _ := by rw [mul_assoc]

/-- Sanity check that `_le` is a strict generalisation: under the exact normalisation `= A` the
upper-bound form gives the production conclusion verbatim (same factors, same summand). -/
theorem ofReal_replay_klStream_le_clusterTail_of_eq {V : Type*} [Countable V] [Encodable V]
    [DecidableEq V] [Encodable (Sym2 V)] [Infinite V]
    (J : Sym2 V → ℝ) (hJ : ∀ e, 0 ≤ J e) (hJpos : ∀ e, 0 < J e)
    {β₁ β₂ : ℝ≥0} {A : ℝ≥0∞} (hA : ∀ v : V,
      LRP.ClusterReplay.RevealmentCharge.Budget.weightAtE LRP.ClusterReveal.lftSym
        LRP.ClusterReveal.rgtSym J v = A)
    (hβ₁ : 0 < (β₁ : ℝ)) (hβ : β₁ ≤ β₂) {n : ℕ} (hn : 1 ≤ n) (root : V) (k : ℕ) :
    ENNReal.ofReal (klStream (LRP.ClusterReplay.replayTree
      LRP.ClusterReveal.lftSym LRP.ClusterReveal.rgtSym n root) J hJ β₁ β₂ k) ≤
      ENNReal.ofReal (((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 / (2 * (β₁ : ℝ))) * A *
        ∑ j ∈ Finset.Icc 1 n, PercLib.CriticalLRP.longRangeMeasure J hJ β₁
          {ω : PercLib.CriticalLRP.Config V |
            (j : ℝ≥0∞) ≤ min (n : ℝ≥0∞) (PercLib.CriticalLRP.clusterVol ω root)} :=
  ofReal_replay_klStream_le_clusterTail_le J hJ hJpos (fun v => le_of_eq (hA v)) hβ₁ hβ hn root k

/-- **The finite canonical KL/revealment bound with the exact incident constant.**  Hypothesis-free
form of `ofReal_replay_klStream_le_clusterTail_le`: no normalisation input at all, the
constant being the supremum of the per-vertex incident weights. -/
theorem ofReal_replay_klStream_le_clusterTail_iSup {V : Type*} [Countable V] [Encodable V]
    [DecidableEq V] [Encodable (Sym2 V)] [Infinite V]
    (J : Sym2 V → ℝ) (hJ : ∀ e, 0 ≤ J e) (hJpos : ∀ e, 0 < J e)
    {β₁ β₂ : ℝ≥0} (hβ₁ : 0 < (β₁ : ℝ)) (hβ : β₁ ≤ β₂) {n : ℕ} (hn : 1 ≤ n) (root : V)
    (k : ℕ) :
    ENNReal.ofReal (klStream (LRP.ClusterReplay.replayTree
      LRP.ClusterReveal.lftSym LRP.ClusterReveal.rgtSym n root) J hJ β₁ β₂ k) ≤
      ENNReal.ofReal (((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 / (2 * (β₁ : ℝ))) *
        (⨆ v : V, LRP.ClusterReplay.RevealmentCharge.Budget.weightAtE
          LRP.ClusterReveal.lftSym LRP.ClusterReveal.rgtSym J v) *
        ∑ j ∈ Finset.Icc 1 n, PercLib.CriticalLRP.longRangeMeasure J hJ β₁
          {ω : PercLib.CriticalLRP.Config V |
            (j : ℝ≥0∞) ≤ min (n : ℝ≥0∞) (PercLib.CriticalLRP.clusterVol ω root)} :=
  ofReal_replay_klStream_le_clusterTail_le J hJ hJpos
    (fun v => le_iSup (fun v : V => LRP.ClusterReplay.RevealmentCharge.Budget.weightAtE
      LRP.ClusterReveal.lftSym LRP.ClusterReveal.rgtSym J v) v) hβ₁ hβ hn root k

#print axioms
  LRP.ClusterReplay.AdaptiveSequence.StreamKL.ofReal_replay_klStream_le_clusterTail_le
#print axioms
  LRP.ClusterReplay.AdaptiveSequence.StreamKL.ofReal_replay_klStream_le_clusterTail_of_eq
#print axioms
  LRP.ClusterReplay.AdaptiveSequence.StreamKL.ofReal_replay_klStream_le_clusterTail_iSup

end LRP.ClusterReplay.AdaptiveSequence.StreamKL
