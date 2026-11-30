/-
Ultramath swarm `smx2xm106`, member `m1`, direction (B).

# The adaptive revealment / charging identity on the canonical edge set

Production already has, at the canonical product measure `edgeMeasure π` on the *infinite* edge
set `Sym2 V` of the long-range model:

* `LRP.Window.RevSet T k e` — the configurations on which the decision tree `T` has queried the
  edge `e` by time `k`, i.e. the event inside the source's `Rev_β(T,e)`;
* `LRP.Window.measurableSet_revSet`, `LRP.Window.revSet_mono`;
* `LRP.Window.tsum_revSet_eq_lintegral` — the Tonelli exchange
  `∑_e J_e · μ(RevSet T k e) = ∫⁻ ∑_e J_e · 1_{RevSet T k e}`, identifying the `J`-weighted
  revealment sum with the expected `J`-weight of the queried edge set;
* `LRP.Window.bkl_openProb_le_min` — the per-edge divergence bound `(β₂-β₁)² J_e/(2β₁)` in the
  orientation display (3.5) produces.

What that layer does **not** provide — it is listed as open in
`docs/CRITICAL_LRP_ADAPTIVE_PREFIX.md`: "the identification of total query weight with
`∑_{i<k} J(T_i)`" — is the step that turns a sum over *steps* into a sum over *edges*:

`∑_{i<k} μ{T queries e at step i}` summed over `e`, versus `μ(RevSet T k e)`.

That step is exactly where the decision tree's **non-repetition** enters: on a fixed
configuration, the tree reaches step `i` and step `j` with the same edge only if it queries an
edge twice, so for a `NonRepeating` tree the events `{step i selects e}` are pairwise disjoint in
`i`.  This file proves that (`disjoint_stepEvent`), the resulting sum-over-steps identity
(`measure_revSet_eq_sum`), the pointwise identity

`∑_{i<k} J(T_i(ω)) = ∑_e J_e · 1{ω ∈ RevSet T k e}(ω)`

(`sum_stepEvent_weight_eq`), and hence — through the production Tonelli theorem, not through a
second integration argument —

`∫⁻ ω, ∑_{i<k} J(T_i(ω)) ∂μ = ∑_e J_e · μ(RevSet T k e)`  (`charging_identity_edgeMeasure`),

i.e. `E_μ[total weight of the queried edges] = ∑_e J_e · μ(RevSet T k e)`, together with its
infinite-time form (`tsum_stepEvent_eq_measure_iUnion_revSet`) and its composition with
`bkl_openProb_le_min` (`revealment_sum_of_bkl`).

Everything is stated for the whole infinite edge set `Sym2 V` at an arbitrary measure on the
canonical configuration space (specialized to the canonical product law `edgeMeasure π`) and at
the canonical `replayTree` of `LRP.ClusterReplay`, with no `Fintype E`, no vertex window, no
finite support, and no halting hypothesis anywhere: `step` is `Option`-valued and a halt (`none`)
contributes the weight `0`, so a halted trajectory simply stops contributing.

No KL chain is proved here, no halting hypothesis is assumed, and no divergence estimate is
claimed beyond invoking the production `bkl_openProb_le_min`.
-/
module
public import PercLib.CriticalLRP.Analysis.DecisionTree.Replay
public import PercLib.CriticalLRP.Analysis.DecisionTree.StreamLaw
public import PercLib.CriticalLRP.Analysis.SecondMomentCase3.CriticalVolumeTail.Window.Adaptive

/-! # Adaptive revealment charging and the infinite-edge discovered-set budget
-/

set_option autoImplicit false
set_option linter.hashCommand false

@[expose] public section

open MeasureTheory Set
open LRP.Tree LRP.Window LRP.Reveal LRP.Reveal.Inf
open scoped ENNReal NNReal

namespace LRP
namespace ClusterReplay
namespace RevealmentCharge

/-! ## A finite-sum / `tsum` interchange for `ℝ≥0∞`

Kept independent of the configuration space; it turns the sum over steps of a sum over edges into
a sum over edges of a sum over steps. -/

/-- A finite sum of countable sums is the countable sum of the finite sums, in `ℝ≥0∞`. -/
theorem ENNReal.sum_tsum {ι κ : Type*} (s : Finset ι) (f : ι → κ → ℝ≥0∞) :
    ∑ i ∈ s, ∑' j, f i j = ∑' j, ∑ i ∈ s, f i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      calc ∑ i ∈ insert a s, ∑' j, f i j
          = (∑' j, f a j) + ∑ i ∈ s, ∑' j, f i j := Finset.sum_insert ha
        _ = (∑' j, f a j) + ∑' j, ∑ i ∈ s, f i j := by rw [ih]
        _ = ∑' j, (f a j + ∑ i ∈ s, f i j) := (ENNReal.tsum_add).symm
        _ = ∑' j, ∑ i ∈ insert a s, f i j :=
            tsum_congr fun j => (Finset.sum_insert (f := fun i => f i j) ha).symm

variable {V : Type*}

/-! ## The edge selected at step `k`

`stepAt T k ω` is the tree's next query after the transcript of length `k` of the configuration
`ω`; it is `none` exactly when the tree has halted by then, and no claim is made that `none`
occurs. -/

/-- The edge the decision tree `T` queries at step `k` on the configuration `ω`. -/
noncomputable def stepAt (T : DecisionTree (Sym2 V)) (k : ℕ)
    (ω : PercLib.CriticalLRP.Config V) : Option (Sym2 V) :=
  T.step (transcript T (bitOf ω) k)

/-- The configurations on which the tree selects the edge `e` at step `k`.  These are the events
whose probabilities the revealment sum accumulates; unlike `RevSet` they are *not* monotone in
`k`. -/
def stepEvent (T : DecisionTree (Sym2 V)) (k : ℕ) (e : Sym2 V) :
    Set (PercLib.CriticalLRP.Config V) :=
  {ω | stepAt T k ω = some e}

@[simp] theorem mem_stepEvent {T : DecisionTree (Sym2 V)} {k : ℕ} {e : Sym2 V}
    {ω : PercLib.CriticalLRP.Config V} : ω ∈ stepEvent T k e ↔ stepAt T k ω = some e := by
  simp only [stepEvent, Set.mem_ofPred_eq]

@[simp] theorem mem_revSet {T : DecisionTree (Sym2 V)} {k : ℕ} {e : Sym2 V}
    {ω : PercLib.CriticalLRP.Config V} :
    ω ∈ RevSet T k e ↔ e ∈ (transcript T (bitOf ω) k).map Prod.fst := by
  simp only [RevSet, Set.mem_ofPred_eq]

/-! ## Edges of the transcript versus selections at a step -/

/-- The edges of the transcript after `k+1` steps are the edges after `k` steps together with the
edge selected at step `k`.  (A halt adds nothing.) -/
theorem mem_edges_succ (T : DecisionTree (Sym2 V)) (u : Sym2 V → Bool) (k : ℕ)
    (e : Sym2 V) :
    e ∈ (transcript T u (k + 1)).map Prod.fst ↔
      e ∈ (transcript T u k).map Prod.fst ∨ T.step (transcript T u k) = some e := by
  cases hs : T.step (transcript T u k) with
  | none =>
      rw [transcript_succ_none T u k hs]
      simp
  | some q =>
      rw [transcript_succ_some T u k q hs, List.map_append]
      have hq : ([(q, u q)] : List (Sym2 V × Bool)).map Prod.fst = [q] := rfl
      rw [hq]
      simp only [List.mem_append, List.mem_singleton, Option.some.injEq]
      exact ⟨fun h => h.imp_right Eq.symm, fun h => h.imp_right Eq.symm⟩

/-- **The queried set after `k` steps is exactly the set of edges selected at some step `< k`.**
This is the identification of the recorded history's edge set with the adaptive queries: an edge
appears among the recorded labels exactly when the tree's own step selected it at an earlier
index. -/
theorem mem_edges_iff (T : DecisionTree (Sym2 V)) (u : Sym2 V → Bool) (k : ℕ)
    (e : Sym2 V) :
    e ∈ (transcript T u k).map Prod.fst ↔
      ∃ i, i < k ∧ T.step (transcript T u i) = some e := by
  induction k with
  | zero => simp [transcript, transcriptFrom]
  | succ k ih =>
      rw [mem_edges_succ T u k e, ih]
      constructor
      · rintro (⟨i, hi, h⟩ | h)
        · exact ⟨i, Nat.lt_succ_of_lt hi, h⟩
        · exact ⟨k, Nat.lt_succ_self k, h⟩
      · rintro ⟨i, hi, h⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · exact Or.inl ⟨i, hi, h⟩
        · exact Or.inr h

/-- **The revealment set is the union of the step events.** -/
theorem revSet_eq_iUnion (T : DecisionTree (Sym2 V)) (k : ℕ) (e : Sym2 V) :
    RevSet T k e = ⋃ i ∈ Finset.range k, stepEvent T i e := by
  ext ω
  simp only [mem_revSet, mem_stepEvent, Set.mem_iUnion, Finset.mem_range, stepAt]
  exact ⟨fun h => let ⟨i, hi, hs⟩ := (mem_edges_iff T (bitOf ω) k e).1 h; ⟨i, hi, hs⟩,
    fun ⟨i, hi, hs⟩ => (mem_edges_iff T (bitOf ω) k e).2 ⟨i, hi, hs⟩⟩

/-- The infinite-time version: the revealment set is the union over all steps, which is the
source's event `{∃ n, T_n = e}` inside `Rev_β(T,e)`. -/
theorem iUnion_revSet_eq_iUnion_stepEvent (T : DecisionTree (Sym2 V)) (e : Sym2 V) :
    (⋃ k : ℕ, RevSet T k e) = ⋃ i : ℕ, stepEvent T i e := by
  ext ω
  simp only [mem_revSet, Set.mem_iUnion, mem_stepEvent, stepAt]
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨i, -, hs⟩ := (mem_edges_iff T (bitOf ω) k e).1 hk
    exact ⟨i, hs⟩
  · rintro ⟨i, hs⟩
    exact ⟨i + 1, (mem_edges_iff T (bitOf ω) (i + 1) e).2 ⟨i, Nat.lt_succ_self i, hs⟩⟩

/-! ## Non-repetition makes the step events disjoint in time -/

/-- **A `NonRepeating` tree never selects the same edge at two different steps.**  On a fixed
configuration, if the tree selects `e` at step `i` then `e` lies among the edges of every later
transcript, so it cannot be selected again. -/
theorem disjoint_stepEvent {T : DecisionTree (Sym2 V)} (hT : NonRepeating T) {i j : ℕ}
    (hij : i < j) (e : Sym2 V) : Disjoint (stepEvent T i e) (stepEvent T j e) := by
  refine Set.disjoint_left.2 fun ω h1 h2 => ?_
  rw [mem_stepEvent] at h1 h2
  have hmem : (e, bitOf ω e) ∈ transcript T (bitOf ω) (i + 1) := by
    rw [transcript_succ_some T (bitOf ω) i e h1]
    exact List.mem_append_right _ (by simp)
  have hmono : e ∈ (transcript T (bitOf ω) j).map Prod.fst :=
    mem_transcript_mono T (bitOf ω) (Nat.succ_le_of_lt hij) e
      (List.mem_map.2 ⟨(e, bitOf ω e), hmem, rfl⟩)
  obtain ⟨p, hp, hpe⟩ := List.mem_map.1 hmono
  exact (hT (transcript T (bitOf ω) j) e h2 p hp) hpe

/-- A halted trajectory contributes weight `0`: once the tree's step is `none`, no edge is
selected, so the step events vanish.  No claim is made that `none` ever occurs. -/
theorem not_mem_stepEvent_none {T : DecisionTree (Sym2 V)} {k : ℕ}
    {ω : PercLib.CriticalLRP.Config V} (h : stepAt T k ω = none) (e : Sym2 V) :
    ω ∉ stepEvent T k e := by
  intro hh
  simp only [mem_stepEvent, h] at hh
  cases hh

/-! ## Measurability

Derived from the production `measurableSet_revSet` rather than reproved, so no new
measurability argument is needed. -/

/-- The step events are measurable.

Note: they are *not* `RevSet T (k+1) e \ RevSet T k e` for an arbitrary tree — that difference is
empty exactly when the tree has not repeated `e`, so identifying them would smuggle in
non-repetition.  The proof below uses only that `step k = some e` means the transcript of length
`k` is some list `x` with `T.step x = some e`, which is true for every tree. -/
theorem measurableSet_stepEvent {V : Type*} [Countable V] (T : DecisionTree (Sym2 V))
    (k : ℕ) (e : Sym2 V) : MeasurableSet (stepEvent T k e) := by
  classical
  have hset : stepEvent T k e = ⋃ (x : List (Sym2 V × Bool)),
      ⋃ (_ : T.step x = some e), {ω | transcript T (bitOf ω) k = x} := by
    ext ω
    simp only [stepEvent, stepAt, Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro h
      exact ⟨transcript T (bitOf ω) k, h, rfl⟩
    · rintro ⟨x, hstep, htr⟩
      rw [htr]
      exact hstep
  rw [hset]
  refine MeasurableSet.iUnion fun x => ?_
  exact MeasurableSet.iUnion fun _ => measurableSet_transcript T k x

/-! ## The revealment probability as a sum over steps

This is the identity that lets a sum over *steps* (produced by a per-step conditional divergence
chain) be replaced by a sum over *edges* — the source's `∑_e J_e Rev_β(T,e)`.  It is a pure
consequence of `disjoint_stepEvent`: no probability, no product structure, and no halting
hypothesis enters. -/

/-- **Summing a per-edge measure over steps.**  For a `NonRepeating` tree the rows
`i ↦ μ{step i selects e}` have total mass `μ(RevSet T k e)`, because at most one `i` can occur
and their union is `RevSet T k e`. -/
theorem measure_revSet_eq_sum {V : Type*} [Countable V] {T : DecisionTree (Sym2 V)}
    (hT : NonRepeating T) (μ : Measure (PercLib.CriticalLRP.Config V)) (k : ℕ)
    (e : Sym2 V) :
    μ (RevSet T k e) = ∑ i ∈ Finset.range k, μ (stepEvent T i e) := by
  rw [revSet_eq_iUnion]
  refine measure_biUnion_finset ?_ fun i _ => measurableSet_stepEvent T i e
  intro i _ j _ hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact disjoint_stepEvent hT h e
  · exact (disjoint_stepEvent hT h e).symm

/-- **Summing a per-edge measure over all steps.**  The infinite-time form: the revealment
probability over all `n` is the sum over steps, so `μ{∃n, T_n = e} = ∑_n μ{T_n = e}`. -/
theorem measure_iUnion_revSet_eq_tsum {V : Type*} [Countable V]
    {T : DecisionTree (Sym2 V)} (hT : NonRepeating T)
    (μ : Measure (PercLib.CriticalLRP.Config V)) (e : Sym2 V) :
    μ (⋃ k : ℕ, RevSet T k e) = ∑' i : ℕ, μ (stepEvent T i e) := by
  rw [iUnion_revSet_eq_iUnion_stepEvent]
  refine measure_iUnion ?_ fun i => measurableSet_stepEvent T i e
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact disjoint_stepEvent hT h e
  · exact (disjoint_stepEvent hT h e).symm

/-! ## The per-step weight

`optWeight J o` is `J e` when the step selected the edge `e`, and `0` when the tree halted.  It is
the `i`-th summand `J(T_i)` of the source's total query weight. -/

/-- The `J`-weight of a selected edge, with a halt contributing `0`. -/
def optWeight (J : Sym2 V → ℝ) : Option (Sym2 V) → ℝ≥0∞
  | none => 0
  | some e => ENNReal.ofReal (J e)

@[simp] theorem optWeight_none (J : Sym2 V → ℝ) : optWeight J none = 0 := rfl

@[simp] theorem optWeight_some (J : Sym2 V → ℝ) (e : Sym2 V) :
    optWeight J (some e) = ENNReal.ofReal (J e) := rfl

/-- **The single-step weight is a sum over the edges the step can select.**  At a fixed `ω` the
inner sum has exactly one nonzero term (or none, if the tree halted at step `i`), so this is a
pointwise identity and not an interchange. -/
theorem optWeight_stepAt_eq_tsum (T : DecisionTree (Sym2 V)) (i : ℕ) (J : Sym2 V → ℝ)
    (ω : PercLib.CriticalLRP.Config V) :
    optWeight J (stepAt T i ω)
      = ∑' e : Sym2 V,
          ENNReal.ofReal (J e) * (stepEvent T i e).indicator (fun _ => (1 : ℝ≥0∞)) ω := by
  by_cases hex : ∃ e0, stepAt T i ω = some e0
  · obtain ⟨e0, hv⟩ := hex
    have hsingle : (∑' e : Sym2 V,
        ENNReal.ofReal (J e) * (stepEvent T i e).indicator (fun _ => (1 : ℝ≥0∞)) ω)
        = ENNReal.ofReal (J e0) *
            (stepEvent T i e0).indicator (fun _ => (1 : ℝ≥0∞)) ω := by
      refine tsum_eq_single e0 fun e he => ?_
      rw [Set.indicator_of_notMem, mul_zero]
      intro h
      exact he (Option.some.inj ((mem_stepEvent.1 h).symm.trans hv))
    rw [hsingle, Set.indicator_of_mem, mul_one, hv, optWeight_some]
    exact mem_stepEvent.2 hv
  · have hnone : stepAt T i ω = none := by
      rcases hv : stepAt T i ω with _ | e0
      · rfl
      · exact absurd ⟨e0, hv⟩ hex
    have hzero : (∑' e : Sym2 V,
        ENNReal.ofReal (J e) * (stepEvent T i e).indicator (fun _ => (1 : ℝ≥0∞)) ω) = 0 := by
      have h1 : (∑' e : Sym2 V,
          ENNReal.ofReal (J e) * (stepEvent T i e).indicator (fun _ => (1 : ℝ≥0∞)) ω)
          = ∑' _ : Sym2 V, (0 : ℝ≥0∞) :=
        tsum_congr fun e => by
          rw [Set.indicator_of_notMem (not_mem_stepEvent_none hnone e), mul_zero]
      rw [h1, tsum_zero]
    rw [hzero, hnone, optWeight_none]

/-- **The per-edge sum over steps collapses to `c` times a `0`/`1` indicator.**

At a fixed `ω` and a fixed edge `e`, the sum over steps of `J_e · 1{step i selects e}` is either
`0` (if `e` was never selected by time `k`) or `J_e` (if it was selected at exactly one step).
This is where non-repetition does its work: without it an edge could be counted several times. -/
theorem sum_stepEvent_weight_eq {T : DecisionTree (Sym2 V)} (hT : NonRepeating T) (k : ℕ)
    (J : Sym2 V → ℝ) (ω : PercLib.CriticalLRP.Config V) (e : Sym2 V) :
    ∑ i ∈ Finset.range k,
        ENNReal.ofReal (J e) * (stepEvent T i e).indicator (fun _ => (1 : ℝ≥0∞)) ω
      = ENNReal.ofReal (J e) * (RevSet T k e).indicator (fun _ => (1 : ℝ≥0∞)) ω := by
  by_cases hmem : ω ∈ RevSet T k e
  · have hex : ∃ i, i < k ∧ ω ∈ stepEvent T i e := by
      have h := hmem
      rw [revSet_eq_iUnion] at h
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 h
      obtain ⟨hir, hie⟩ := Set.mem_iUnion.1 hi
      exact ⟨i, Finset.mem_range.1 hir, hie⟩
    obtain ⟨i0, hi0, hv0⟩ := hex
    have hsingle : ∑ i ∈ Finset.range k,
        ENNReal.ofReal (J e) * (stepEvent T i e).indicator (fun _ => (1 : ℝ≥0∞)) ω
        = ENNReal.ofReal (J e) *
            (stepEvent T i0 e).indicator (fun _ => (1 : ℝ≥0∞)) ω := by
      refine Finset.sum_eq_single i0 ?_ ?_
      · intro i _ hne
        rw [Set.indicator_of_notMem, mul_zero]
        intro hmem'
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · exact Set.disjoint_left.1 (disjoint_stepEvent hT hlt e) hmem' hv0
        · exact Set.disjoint_left.1 (disjoint_stepEvent hT hlt e) hv0 hmem'
      · intro hnotin
        exact absurd (Finset.mem_range.2 hi0) hnotin
    rw [hsingle, Set.indicator_of_mem hv0, mul_one, Set.indicator_of_mem hmem, mul_one]
  · have hzero : ∑ i ∈ Finset.range k,
        ENNReal.ofReal (J e) * (stepEvent T i e).indicator (fun _ => (1 : ℝ≥0∞)) ω = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [Set.indicator_of_notMem, mul_zero]
      intro hmem'
      refine hmem ?_
      rw [revSet_eq_iUnion]
      exact Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨hi, hmem'⟩⟩
    rw [hzero, Set.indicator_of_notMem hmem, mul_zero]

/-! ## The two full identities -/

/-- **The total query weight as an indicator sum, pointwise.**

`∑_{i<k} J(T_i(ω)) = ∑_e J_e · 1{ω ∈ RevSet T k e}` for every `ω`.

The left side counts the `J`-weight of the edges the tree selected, step by step; the right side
counts each such edge once.  They agree because a `NonRepeating` tree cannot select an edge
twice.  This is the precise content of "the identification of total query weight with
`∑_{i<k} J(T_i)`" listed as open in `docs/CRITICAL_LRP_ADAPTIVE_PREFIX.md`. -/
theorem sum_optWeight_eq_revSet_indicator (T : DecisionTree (Sym2 V)) (k : ℕ)
    (J : Sym2 V → ℝ) (hT : NonRepeating T) (ω : PercLib.CriticalLRP.Config V) :
    ∑ i ∈ Finset.range k, optWeight J (stepAt T i ω)
      = ∑' e : Sym2 V,
          ENNReal.ofReal (J e) * (RevSet T k e).indicator (fun _ => (1 : ℝ≥0∞)) ω := by
  calc ∑ i ∈ Finset.range k, optWeight J (stepAt T i ω)
      = ∑ i ∈ Finset.range k, ∑' e : Sym2 V,
          ENNReal.ofReal (J e) * (stepEvent T i e).indicator (fun _ => (1 : ℝ≥0∞)) ω :=
        Finset.sum_congr rfl fun i _ => optWeight_stepAt_eq_tsum T i J ω
    _ = ∑' e : Sym2 V, ∑ i ∈ Finset.range k,
          ENNReal.ofReal (J e) * (stepEvent T i e).indicator (fun _ => (1 : ℝ≥0∞)) ω :=
        ENNReal.sum_tsum _ _
    _ = ∑' e : Sym2 V,
          ENNReal.ofReal (J e) * (RevSet T k e).indicator (fun _ => (1 : ℝ≥0∞)) ω :=
        tsum_congr fun e => sum_stepEvent_weight_eq hT k J ω e

/-- **The revealment identity, summed form.**  The sum over steps and edges of the per-step
weights is the `J`-weighted revealment sum. -/
theorem sum_stepEvent_eq_tsum_revSet {V : Type*} [Countable V]
    (μ : Measure (PercLib.CriticalLRP.Config V)) {T : DecisionTree (Sym2 V)}
    (hT : NonRepeating T) (k : ℕ) (J : Sym2 V → ℝ) :
    ∑ i ∈ Finset.range k, ∑' e : Sym2 V, ENNReal.ofReal (J e) * μ (stepEvent T i e)
      = ∑' e : Sym2 V, ENNReal.ofReal (J e) * μ (RevSet T k e) := by
  rw [ENNReal.sum_tsum]
  refine tsum_congr fun e => ?_
  rw [← Finset.mul_sum, measure_revSet_eq_sum hT]

/-- **The infinite-time revealment identity, summed form.** -/
theorem tsum_stepEvent_eq_measure_iUnion_revSet {V : Type*} [Countable V]
    (μ : Measure (PercLib.CriticalLRP.Config V)) {T : DecisionTree (Sym2 V)}
    (hT : NonRepeating T) (J : Sym2 V → ℝ) :
    ∑' i : ℕ, ∑' e : Sym2 V, ENNReal.ofReal (J e) * μ (stepEvent T i e)
      = ∑' e : Sym2 V, ENNReal.ofReal (J e) * μ (⋃ k : ℕ, RevSet T k e) := by
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun e => ?_
  have hmeas : μ (⋃ i : ℕ, stepEvent T i e) = ∑' i : ℕ, μ (stepEvent T i e) := by
    refine measure_iUnion ?_ fun i => measurableSet_stepEvent T i e
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact disjoint_stepEvent hT h e
    · exact (disjoint_stepEvent hT h e).symm
  rw [ENNReal.tsum_mul_left]
  refine congrArg (fun x => ENNReal.ofReal (J e) * x) ?_
  rw [← hmeas, iUnion_revSet_eq_iUnion_stepEvent]

/-- **The adaptive revealment identity on the canonical edge set.**

`E_μ[ ∑_{i<k} J(T_i) ] = ∑_e J_e · μ{the tree has queried e by time k}`.

The left side is the expected total weight of the edges the adaptive tree has queried, counted at
the steps at which it queried them; the right side is the source's revealment sum
`∑_e J_e Rev_β(T,e)` at the canonical product law `edgeMeasure π`.  The route is the pointwise
identity `sum_optWeight_eq_revSet_indicator` composed with the production Tonelli theorem
`LRP.Window.tsum_revSet_eq_lintegral`; no second integration argument is introduced. -/
theorem charging_identity_edgeMeasure {V : Type*} [Countable V] (π : Sym2 V → unitInterval)
    {T : DecisionTree (Sym2 V)} (hT : NonRepeating T) (k : ℕ) (J : Sym2 V → ℝ) :
    ∫⁻ ω, ∑ i ∈ Finset.range k, optWeight J (stepAt T i ω)
        ∂(PercLib.CriticalLRP.edgeMeasure π)
      = ∑' e : Sym2 V,
          ENNReal.ofReal (J e) * PercLib.CriticalLRP.edgeMeasure π (RevSet T k e) := by
  refine (lintegral_congr
    fun ω => sum_optWeight_eq_revSet_indicator T k J hT ω).trans ?_
  exact (tsum_revSet_eq_lintegral π T k J).symm

/-! ## Composition with the production per-edge divergence bound

`LRP.Window.bkl_openProb_le_min` gives, edge by edge, the source's `(β₂-β₁)² J_e/(2β₁)` for the
one-step divergence at intensity `β₁` against intensity `β₂`, in the orientation (3.5) produces.
Feeding that into the revealment identity turns a double sum over `(step, edge)` into the
revealment sum multiplied by the coefficient. This is the shape consumed by a depth-`k`
conditional-divergence chain. -/

/-- **From a per-edge bound to the revealment sum.**  If every edge contributes at most `c · J_e`
at every step, then the total over all steps up to `k` and all edges is at most
`c · ∑_e J_e · μ(RevSet T k e)`. -/
theorem tsum_stepEvent_le_of_pointwise {V : Type*} [Countable V]
    (μ : Measure (PercLib.CriticalLRP.Config V)) {T : DecisionTree (Sym2 V)}
    (hT : NonRepeating T) (k : ℕ) (J : Sym2 V → ℝ) (φ : Sym2 V → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hφ : ∀ e, φ e ≤ c * J e) :
    ∑ i ∈ Finset.range k, ∑' e : Sym2 V, ENNReal.ofReal (φ e) * μ (stepEvent T i e)
      ≤ ENNReal.ofReal c * ∑' e : Sym2 V, ENNReal.ofReal (J e) * μ (RevSet T k e) := by
  have hle : ∀ e : Sym2 V,
      ENNReal.ofReal (φ e) ≤ ENNReal.ofReal c * ENNReal.ofReal (J e) := by
    intro e
    rw [← ENNReal.ofReal_mul hc]
    exact ENNReal.ofReal_le_ofReal (hφ e)
  calc ∑ i ∈ Finset.range k, ∑' e : Sym2 V, ENNReal.ofReal (φ e) * μ (stepEvent T i e)
      ≤ ∑ i ∈ Finset.range k, ∑' e : Sym2 V,
          (ENNReal.ofReal c * ENNReal.ofReal (J e)) * μ (stepEvent T i e) := by
        refine Finset.sum_le_sum fun i _ => ENNReal.tsum_le_tsum fun e => ?_
        exact mul_le_mul_left (hle e) _
    _ = ENNReal.ofReal c *
          ∑ i ∈ Finset.range k, ∑' e : Sym2 V,
            ENNReal.ofReal (J e) * μ (stepEvent T i e) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun e => by rw [mul_assoc]
    _ = ENNReal.ofReal c * ∑' e : Sym2 V, ENNReal.ofReal (J e) * μ (RevSet T k e) := by
        rw [sum_stepEvent_eq_tsum_revSet μ hT]

/-- **The source's per-edge estimate, summed over steps and edges.**

For `0 < β₁ ≤ β₂` and positive edge weights, the total one-step divergence accumulated over all
edges and all steps up to `k`, at the *revealment* intensity `β₁`, is at most
`(β₂-β₁)²/(2β₁) · ∑_e J_e · μ(RevSet T k e)` under the canonical product law.

This is the charging side of the source's (3.7); it is not the depth-`k` KL chain itself, which
must supply the left-hand side. -/
theorem revealment_sum_of_bkl {V : Type*} [Countable V] (π : Sym2 V → unitInterval)
    {T : DecisionTree (Sym2 V)} (hT : NonRepeating T) (k : ℕ) {J : Sym2 V → ℝ}
    (hJ : ∀ e, 0 < J e) {β₁ β₂ : ℝ} (hβ1 : 0 < β₁) (hβ12 : β₁ ≤ β₂) :
    ∑ i ∈ Finset.range k, ∑' e : Sym2 V,
        ENNReal.ofReal (LRP.bkl (LRP.openProb J β₁ e) (LRP.openProb J β₂ e))
          * PercLib.CriticalLRP.edgeMeasure π (stepEvent T i e)
      ≤ ENNReal.ofReal ((β₂ - β₁) ^ 2 / (2 * β₁)) *
          ∑' e : Sym2 V,
            ENNReal.ofReal (J e) * PercLib.CriticalLRP.edgeMeasure π (RevSet T k e) := by
  refine tsum_stepEvent_le_of_pointwise (μ := PercLib.CriticalLRP.edgeMeasure π) hT k J
    (fun e => LRP.bkl (LRP.openProb J β₁ e) (LRP.openProb J β₂ e)) ?_ ?_
  · exact div_nonneg (sq_nonneg _) (by linarith)
  · intro e
    calc LRP.bkl (LRP.openProb J β₁ e) (LRP.openProb J β₂ e)
        ≤ (β₂ - β₁) ^ 2 * J e / (2 * β₁) := bkl_openProb_le_min (hJ e) hβ1 hβ12
      _ = ((β₂ - β₁) ^ 2 / (2 * β₁)) * J e := by ring

/-! ## The canonical replayed cluster exploration

`replayTree` (`Analysis/DecisionTree/Replay.lean`) is the cap-aware canonical next-edge
exploration: it replays the recorded history, reads the discovered and queried sets off it, and
selects `Inf.nextEdge`.  The following three theorems say that the abstract revealment identity
above is exactly the statement about that exploration, with the queried edge set identified with
the replayed `quer`. -/

/-- The canonical replay tree does not repeat an edge. -/
theorem nonRepeating_replayTree {V : Type*} [DecidableEq V] [DecidableEq (Sym2 V)]
    [Encodable (Sym2 V)] (lft rgt : Sym2 V → V) (n : ℕ) (root : V) :
    NonRepeating (replayTree lft rgt n root) :=
  replayTree_nonRepeating lft rgt n root

/-- **The revealment set of the canonical exploration is the replayed queried set.**

`ω ∈ RevSet (replayTree …) k e` exactly when `e` lies in the queried set of the canonical
`Inf.istate` at time `k`.  This identifies the abstract `RevSet` with the recorded replay history
of `Analysis/DecisionTree/History.lean`, so the revealment identity below is a statement about the
canonical cluster exploration and not about an arbitrary tree. -/
theorem revSet_replayTree {V : Type*} [DecidableEq V] [DecidableEq (Sym2 V)]
    [Encodable (Sym2 V)] (lft rgt : Sym2 V → V) (n : ℕ) (root : V) (k : ℕ) (e : Sym2 V) :
    RevSet (replayTree lft rgt n root) k e =
      {ω : PercLib.CriticalLRP.Config V |
        e ∈ (LRP.Reveal.Inf.istate lft rgt n (bitOf ω) root k).quer} := by
  ext ω
  simp only [mem_revSet, Set.mem_ofPred_eq]
  rw [← historyState_transcript (lft := lft) (rgt := rgt) (n := n) (ω := bitOf ω)
    (root := root) (k := k)]
  rw [historyState_quer]
  simp only [Finset.mem_image, List.mem_toFinset, List.mem_map]

/-- **The revealment identity for the canonical cluster exploration.**

The expected total `J`-weight of the edges the cap-`n` canonical exploration has queried by time
`k` equals the `J`-weighted sum, over all edges, of the probability that the exploration has
queried that edge — with the queried set identified with the replayed `Inf.istate.quer`. -/
theorem charging_identity_replayTree {V : Type*} [DecidableEq V] [DecidableEq (Sym2 V)]
    [Encodable (Sym2 V)] [Countable V] (π : Sym2 V → unitInterval) (lft rgt : Sym2 V → V)
    (n : ℕ) (root : V) (k : ℕ) (J : Sym2 V → ℝ) :
    ∫⁻ ω, ∑ i ∈ Finset.range k,
        optWeight J (stepAt (replayTree lft rgt n root) i ω)
        ∂(PercLib.CriticalLRP.edgeMeasure π)
      = ∑' e : Sym2 V, ENNReal.ofReal (J e) *
          PercLib.CriticalLRP.edgeMeasure π {ω : PercLib.CriticalLRP.Config V |
            e ∈ (LRP.Reveal.Inf.istate lft rgt n (bitOf ω) root k).quer} := by
  rw [charging_identity_edgeMeasure π (nonRepeating_replayTree lft rgt n root) k J]
  exact tsum_congr fun e => by rw [revSet_replayTree]


/-! ## Part II: the revealment budget

The identity proved above says `E[total weight of the queried edges] = ∑_e J_e Rev(e)`.  The
second half of the source's revealment step bounds that total by the expected size of the
*discovered* set, truncated at the cap `n`:

`∑_e J_e · μ(RevSet T k e) ≤ A · ∑_{j=1}^{n} μ{|disc| ≥ j}`,

where `A` is the per-vertex incident edge weight (the one-arm normalisation `∑_{e ∋ v} J_e = A`).
This is the infinite-edge-set analogue of the finite-box `LRP.Revealment.revealment_budget`, which
requires `[Fintype V] [Fintype E]`; no `Fintype`, no vertex window and no halting hypothesis is
used here.

Two hypotheses are kept explicit and are *not* silently assumed:

* `hA : ∀ v, weightAtE … v = A` — the model's one-arm normalisation;
* `hmeas : ∀ j, MeasurableSet {ω | j ≤ (D ω).card}` — measurability of the discovered-set
  cardinal.  For the canonical exploration this is a genuine obligation, not derivable from
  anything currently in production; it is recorded as a gap in the report.
-/

namespace Budget

/-- The `J`-weight of the edges incident to `v`, as an `ℝ≥0∞`-valued sum over the whole infinite
edge set `Sym2 V`.  This is the infinite analogue of `LRP.Revealment.weightAt`, which is a
`Finset`-sum and hence needs `[Fintype E]`. -/
noncomputable def weightAtE (lft rgt : Sym2 V → V) (J : Sym2 V → ℝ) (v : V) : ℝ≥0∞ :=
  ∑' e : Sym2 V, ENNReal.ofReal (J e) *
    Set.indicator {e' : Sym2 V | lft e' = v ∨ rgt e' = v} (fun _ => (1 : ℝ≥0∞)) e

/-- **The incident-edge double counting at an infinite edge set.**  If every edge of the finite set
`Q` has an endpoint in the finite set `S`, then the `J`-weight of `Q` is at most the sum over
`v ∈ S` of the total incident weight at `v`.

Charging each queried edge to one discovered endpoint never loses mass, because a vertex's
incident weight counts *all* of its edges.  The edge set is the whole infinite `Sym2 V`; only the
sum over `S` is finite.  This is the infinite analogue of `LRP.Revealment.sum_inc_le`. -/
theorem tsum_indicator_le_sum_weightAt (lft rgt : Sym2 V → V) (J : Sym2 V → ℝ) (S : Finset V)
    (Q : Finset (Sym2 V)) (hinc : ∀ e ∈ Q, lft e ∈ S ∨ rgt e ∈ S) :
    (∑' e : Sym2 V, ENNReal.ofReal (J e) *
        Set.indicator (Q : Set (Sym2 V)) (fun _ => (1 : ℝ≥0∞)) e)
      ≤ ∑ v ∈ S, weightAtE lft rgt J v := by
  classical
  have hpt : ∀ e : Sym2 V,
      Set.indicator (Q : Set (Sym2 V)) (fun _ => (1 : ℝ≥0∞)) e
        ≤ ∑ v ∈ S, Set.indicator {e' : Sym2 V | lft e' = v ∨ rgt e' = v}
            (fun _ => (1 : ℝ≥0∞)) e := by
    intro e
    by_cases he : e ∈ Q
    · rw [Set.indicator_of_mem (by simpa using he) (fun _ => (1 : ℝ≥0∞))]
      rcases hinc e he with h | h
      · have h1 : Set.indicator {e' : Sym2 V | lft e' = lft e ∨ rgt e' = lft e}
              (fun _ => (1 : ℝ≥0∞)) e
            ≤ ∑ v ∈ S, Set.indicator {e' : Sym2 V | lft e' = v ∨ rgt e' = v}
                (fun _ => (1 : ℝ≥0∞)) e :=
          Finset.single_le_sum
            (f := fun v => Set.indicator {e' : Sym2 V | lft e' = v ∨ rgt e' = v}
              (fun _ => (1 : ℝ≥0∞)) e) (fun j _ => by positivity) h
        simpa using h1
      · have h1 : Set.indicator {e' : Sym2 V | lft e' = rgt e ∨ rgt e' = rgt e}
              (fun _ => (1 : ℝ≥0∞)) e
            ≤ ∑ v ∈ S, Set.indicator {e' : Sym2 V | lft e' = v ∨ rgt e' = v}
                (fun _ => (1 : ℝ≥0∞)) e :=
          Finset.single_le_sum
            (f := fun v => Set.indicator {e' : Sym2 V | lft e' = v ∨ rgt e' = v}
              (fun _ => (1 : ℝ≥0∞)) e) (fun j _ => by positivity) h
        simpa using h1
    · rw [Set.indicator_of_notMem (by simpa using he) (fun _ => (1 : ℝ≥0∞))]
      exact zero_le
  calc (∑' e : Sym2 V, ENNReal.ofReal (J e) *
        Set.indicator (Q : Set (Sym2 V)) (fun _ => (1 : ℝ≥0∞)) e)
      ≤ ∑' e : Sym2 V, ENNReal.ofReal (J e) *
          ∑ v ∈ S, Set.indicator {e' : Sym2 V | lft e' = v ∨ rgt e' = v}
            (fun _ => (1 : ℝ≥0∞)) e := by
        refine ENNReal.tsum_le_tsum fun e => ?_
        exact mul_le_mul_right (hpt e) _
    _ = ∑' e : Sym2 V, ∑ v ∈ S, ENNReal.ofReal (J e) *
          Set.indicator {e' : Sym2 V | lft e' = v ∨ rgt e' = v} (fun _ => (1 : ℝ≥0∞)) e := by
        refine tsum_congr fun e => ?_
        rw [Finset.mul_sum]
    _ = ∑ v ∈ S, ∑' e : Sym2 V, ENNReal.ofReal (J e) *
          Set.indicator {e' : Sym2 V | lft e' = v ∨ rgt e' = v} (fun _ => (1 : ℝ≥0∞)) e :=
        (ENNReal.sum_tsum S
          (fun v e => ENNReal.ofReal (J e) *
            Set.indicator {e' : Sym2 V | lft e' = v ∨ rgt e' = v}
              (fun _ => (1 : ℝ≥0∞)) e)).symm

/-- **`∫⁻ A · |D ω| = A · ∑_{j=1}^{n} μ{j ≤ |D ω|}`** for a `Finset`-valued `D` bounded by `n`.

This is the integral form of the finite `LRP.Revealment.sum_min_eq_sum_tail`: the deterministic
identity `|D ω| = #{j ∈ {1,…,n} : j ≤ |D ω|}` integrated against `μ`.  The only hypothesis is that
each level set is measurable; measurability of the `Finset`-valued `D` itself is not required. -/
theorem lintegral_const_mul_card [Countable V]
    (μ : Measure (PercLib.CriticalLRP.Config V)) (D : PercLib.CriticalLRP.Config V → Finset V)
    (hmeas : ∀ j : ℕ, MeasurableSet {ω | j ≤ (D ω).card}) {n : ℕ}
    (hn : ∀ ω, (D ω).card ≤ n) (A : ℝ≥0∞) :
    ∫⁻ ω, A * ((D ω).card : ℝ≥0∞) ∂μ
      = A * ∑ j ∈ Finset.Icc 1 n, μ {ω | j ≤ (D ω).card} := by
  classical
  have hcard : ∀ ω, ((D ω).card : ℝ≥0∞)
      = ∑ j ∈ Finset.Icc 1 n,
          Set.indicator {ω' : PercLib.CriticalLRP.Config V | j ≤ (D ω').card}
            (fun _ => (1 : ℝ≥0∞)) ω := by
    intro ω
    have hfil : (Finset.Icc 1 n).filter (fun j => j ≤ (D ω).card)
        = Finset.Icc 1 (min (D ω).card n) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.le_min]
      omega
    have hmin : min (D ω).card n = (D ω).card := by
      have := hn ω
      omega
    calc ((D ω).card : ℝ≥0∞)
        = ((Finset.Icc 1 (min (D ω).card n)).card : ℝ≥0∞) := by
          rw [Nat.card_Icc, hmin]
          simp
      _ = (((Finset.Icc 1 n).filter (fun j => j ≤ (D ω).card)).card : ℝ≥0∞) := by rw [hfil]
      _ = ∑ j ∈ Finset.Icc 1 n, (if j ≤ (D ω).card then (1 : ℝ≥0∞) else 0) :=
          (Finset.sum_boole _ _).symm
      _ = ∑ j ∈ Finset.Icc 1 n,
            Set.indicator {ω' : PercLib.CriticalLRP.Config V | j ≤ (D ω').card}
              (fun _ => (1 : ℝ≥0∞)) ω := by
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases h : j ≤ (D ω).card
          · rw [ite_eq_left h]
            exact (Set.indicator_of_mem (show ω ∈ {ω' | j ≤ (D ω').card} from h)
              (fun _ => (1 : ℝ≥0∞))).symm
          · rw [ite_eq_right h]
            exact (Set.indicator_of_notMem (show ω ∉ {ω' | j ≤ (D ω').card} from h)
              (fun _ => (1 : ℝ≥0∞))).symm
  calc ∫⁻ ω, A * ((D ω).card : ℝ≥0∞) ∂μ
      = ∫⁻ ω, A * ∑ j ∈ Finset.Icc 1 n,
          Set.indicator {ω' : PercLib.CriticalLRP.Config V | j ≤ (D ω').card}
            (fun _ => (1 : ℝ≥0∞)) ω ∂μ :=
        lintegral_congr fun ω => by rw [hcard ω]
    _ = ∫⁻ ω, ∑ j ∈ Finset.Icc 1 n, A *
          Set.indicator {ω' : PercLib.CriticalLRP.Config V | j ≤ (D ω').card}
            (fun _ => (1 : ℝ≥0∞)) ω ∂μ :=
        lintegral_congr fun ω => by rw [Finset.mul_sum]
    _ = ∑ j ∈ Finset.Icc 1 n, ∫⁻ ω, A *
          Set.indicator {ω' : PercLib.CriticalLRP.Config V | j ≤ (D ω').card}
            (fun _ => (1 : ℝ≥0∞)) ω ∂μ :=
        lintegral_finsetSum _ fun j _ =>
          Measurable.mul measurable_const (Measurable.indicator measurable_const (hmeas j))
    _ = ∑ j ∈ Finset.Icc 1 n, A * μ {ω | j ≤ (D ω).card} := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [lintegral_const_mul'' A (Measurable.aemeasurable
          (Measurable.indicator measurable_const (hmeas j)))]
        exact congrArg (fun x => A * x) (lintegral_indicator_one (hmeas j))
    _ = A * ∑ j ∈ Finset.Icc 1 n, μ {ω | j ≤ (D ω).card} := (Finset.mul_sum _ _ _).symm

/-- **The revealment budget.**  If `D` is a discovered set, `Q` a queried set every edge of which
is incident to `D`, and every vertex has total incident weight `A`, then the expected `J`-weight of
the queried edges is at most `A · ∑_{j=1}^{n} μ{|D| ≥ j}` once `|D| ≤ n`. -/
theorem revealment_budget_template [Countable V]
    (μ : Measure (PercLib.CriticalLRP.Config V)) (lft rgt : Sym2 V → V) (J : Sym2 V → ℝ)
    {A : ℝ≥0∞} (hA : ∀ v : V, weightAtE lft rgt J v = A)
    (D : PercLib.CriticalLRP.Config V → Finset V)
    (Q : PercLib.CriticalLRP.Config V → Finset (Sym2 V))
    (hinc : ∀ ω, ∀ e ∈ Q ω, lft e ∈ D ω ∨ rgt e ∈ D ω)
    (hmeas : ∀ j : ℕ, MeasurableSet {ω | j ≤ (D ω).card}) {n : ℕ}
    (hn : ∀ ω, (D ω).card ≤ n) :
    ∫⁻ ω, (∑' e : Sym2 V, ENNReal.ofReal (J e) *
        Set.indicator (Q ω : Set (Sym2 V)) (fun _ => (1 : ℝ≥0∞)) e) ∂μ
      ≤ A * ∑ j ∈ Finset.Icc 1 n, μ {ω | j ≤ (D ω).card} := by
  calc ∫⁻ ω, (∑' e : Sym2 V, ENNReal.ofReal (J e) *
          Set.indicator (Q ω : Set (Sym2 V)) (fun _ => (1 : ℝ≥0∞)) e) ∂μ
      ≤ ∫⁻ ω, ∑ v ∈ D ω, weightAtE lft rgt J v ∂μ :=
        lintegral_mono fun ω => tsum_indicator_le_sum_weightAt lft rgt J (D ω) (Q ω) (hinc ω)
    _ = ∫⁻ ω, A * ((D ω).card : ℝ≥0∞) ∂μ := by
        refine lintegral_congr fun ω => ?_
        rw [Finset.sum_congr rfl fun v _ => hA v, Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ = A * ∑ j ∈ Finset.Icc 1 n, μ {ω | j ≤ (D ω).card} :=
        lintegral_const_mul_card μ D hmeas hn A

/-- **The source's revealment budget for the canonical cap-`n` exploration.**

For `1 ≤ n`, edge weights `J` with per-vertex incident total `A`, and the cap-`n` canonical
exploration that replays the recorded history,

```
∑_e J_e · μ(RevSet (replayTree lft rgt n root) k e)
  ≤ A · ∑_{j=1}^{n} μ{ω | j ≤ |disc of the replayed state at time k|}.
```

The right-hand side is `A · E[|disc|]` truncated at `n`: the source's stopping rule stops once `n`
vertices are found, and the production `idisc_card_le` is exactly that cap, while
`iquer_incident` says every queried edge has an endpoint discovered at the same time.  The
remaining comparison of `|disc|` with `|K| ∧ n` is the one step not taken here (it needs
`idisc_reach` against a formal cluster size); see the report. -/
theorem revealment_budget_replayTree [Countable V] [DecidableEq V]
    [DecidableEq (Sym2 V)] [Encodable (Sym2 V)] (π : Sym2 V → unitInterval) (lft rgt : Sym2 V → V)
    (n : ℕ) (root : V) (k : ℕ) (J : Sym2 V → ℝ) {A : ℝ≥0∞}
    (hA : ∀ v : V, weightAtE lft rgt J v = A)
    (hmeas : ∀ j : ℕ,
      MeasurableSet {ω : PercLib.CriticalLRP.Config V |
        j ≤ ((Inf.istate lft rgt n (bitOf ω) root k).disc).card})
    (hn1 : 1 ≤ n) :
    (∑' e : Sym2 V,
        ENNReal.ofReal (J e) *
          PercLib.CriticalLRP.edgeMeasure π (RevSet (replayTree lft rgt n root) k e))
      ≤ A * ∑ j ∈ Finset.Icc 1 n,
          PercLib.CriticalLRP.edgeMeasure π {ω : PercLib.CriticalLRP.Config V |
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
  exact revealment_budget_template (PercLib.CriticalLRP.edgeMeasure π) lft rgt J hA
    (fun ω => (Inf.istate lft rgt n (bitOf ω) root k).disc)
    (fun ω => (Inf.istate lft rgt n (bitOf ω) root k).quer)
    (fun ω e he => iquer_incident (lft := lft) (rgt := rgt) (n := n) (ω := bitOf ω)
      (root := root) hn1 k e he)
    hmeas
    (fun ω => idisc_card_le (lft := lft) (rgt := rgt) (n := n) (ω := bitOf ω)
      (root := root) hn1 k)

end Budget


/-! ## Part III: measurability of the exploration state

`revealment_budget_replayTree` above carries the hypothesis
`hmeas : ∀ j, MeasurableSet {ω | j ≤ |disc at time k|}`.  It is discharged here.

The point is that the exploration has *finite dependence*: the next query `Inf.nextEdge` is a
function of the state `(disc, quer)` alone, and the state update reads the configuration at that
single edge.  So at every fixed time the state is a measurable function of the configuration for
the discrete σ-algebra on `Finset V × Finset (Sym2 V)`, proved by induction on the time.

Nothing here assumes halting: a frozen exploration (`istep` returning `st`) is simply constant on
the relevant piece, and `none` is handled as a genuine third outcome.
-/

namespace Measurability

variable [DecidableEq V] [Encodable (Sym2 V)]

/-- **The single-step event is measurable.**  At a fixed state `st` the rule's next edge is a fixed
edge of `Sym2 V` (or a halt), so the updated state is determined by the configuration at that one
edge; each of the finitely many outcomes is a measurable event. -/
theorem measurableSet_istep_eq (lft rgt : Sym2 V → V) (n : ℕ) (st : State V (Sym2 V))
    (S0 : Finset V) (Q0 : Finset (Sym2 V)) :
    MeasurableSet {ω : PercLib.CriticalLRP.Config V |
      istep lft rgt n (bitOf ω) st = ⟨S0, Q0⟩} := by
  classical
  by_cases hcap : n ≤ st.disc.card
  · by_cases h : st = (⟨S0, Q0⟩ : State V (Sym2 V))
    · have hset : {ω : PercLib.CriticalLRP.Config V |
          istep lft rgt n (bitOf ω) st = ⟨S0, Q0⟩} = univ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        rw [istep_of_ge (ω := bitOf ω) hcap]
        exact h
      rw [hset]
      exact MeasurableSet.univ
    · have hset : {ω : PercLib.CriticalLRP.Config V |
          istep lft rgt n (bitOf ω) st = ⟨S0, Q0⟩} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rw [istep_of_ge (ω := bitOf ω) hcap]
        exact h
      rw [hset]
      exact MeasurableSet.empty
  · have hstep : {ω : PercLib.CriticalLRP.Config V |
        istep lft rgt n (bitOf ω) st = ⟨S0, Q0⟩}
        = {ω | istepAux lft rgt (bitOf ω) st (nextEdge lft rgt st.disc st.quer) = ⟨S0, Q0⟩} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      rw [istep_of_lt (ω := bitOf ω) hcap]
    rw [hstep]
    cases ho : nextEdge lft rgt st.disc st.quer with
    | none =>
        by_cases h : st = (⟨S0, Q0⟩ : State V (Sym2 V))
        · have hset : {ω : PercLib.CriticalLRP.Config V |
              istepAux lft rgt (bitOf ω) st none = ⟨S0, Q0⟩} = univ := by
            ext ω
            simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
            rw [istepAux_none]
            exact h
          rw [hset]
          exact MeasurableSet.univ
        · have hset : {ω : PercLib.CriticalLRP.Config V |
              istepAux lft rgt (bitOf ω) st none = ⟨S0, Q0⟩} = ∅ := by
            ext ω
            simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
            rw [istepAux_none]
            exact h
          rw [hset]
          exact MeasurableSet.empty
    | some e =>
        by_cases hA : (⟨insert (farS lft rgt st.disc e) st.disc, insert e st.quer⟩ :
          State V (Sym2 V)) = ⟨S0, Q0⟩
        · by_cases hB : (⟨st.disc, insert e st.quer⟩ : State V (Sym2 V)) = ⟨S0, Q0⟩
          · have hset : {ω : PercLib.CriticalLRP.Config V |
                istepAux lft rgt (bitOf ω) st (some e) = ⟨S0, Q0⟩} = univ := by
              ext ω
              simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
              rw [istepAux_some]
              by_cases hb : bitOf ω e = true
              · rw [ite_eq_left hb, hA]
              · rw [ite_eq_right hb, hB]
            rw [hset]
            exact MeasurableSet.univ
          · have hset : {ω : PercLib.CriticalLRP.Config V |
                istepAux lft rgt (bitOf ω) st (some e) = ⟨S0, Q0⟩}
                = {ω | bitOf ω e = true} := by
              ext ω
              simp only [Set.mem_ofPred_eq]
              rw [istepAux_some]
              by_cases hb : bitOf ω e = true
              · rw [ite_eq_left hb, hA]
                exact ⟨fun _ => hb, fun _ => rfl⟩
              · rw [ite_eq_right hb]
                exact ⟨fun hQ => absurd hQ hB, fun hc => absurd hc hb⟩
            rw [hset]
            exact measurableSet_bitOf (e, true)
        · by_cases hB : (⟨st.disc, insert e st.quer⟩ : State V (Sym2 V)) = ⟨S0, Q0⟩
          · have hset : {ω : PercLib.CriticalLRP.Config V |
                istepAux lft rgt (bitOf ω) st (some e) = ⟨S0, Q0⟩}
                = {ω | bitOf ω e = true}ᶜ := by
              ext ω
              simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
              rw [istepAux_some]
              by_cases hb : bitOf ω e = true
              · rw [ite_eq_left hb]
                exact ⟨fun hP => absurd hP hA, fun hc => absurd hb hc⟩
              · rw [ite_eq_right hb, hB]
                exact ⟨fun _ => hb, fun _ => rfl⟩
            rw [hset]
            exact (measurableSet_bitOf (e, true)).compl
          · have hset : {ω : PercLib.CriticalLRP.Config V |
                istepAux lft rgt (bitOf ω) st (some e) = ⟨S0, Q0⟩} = ∅ := by
              ext ω
              simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
              rw [istepAux_some]
              by_cases hb : bitOf ω e = true
              · rw [ite_eq_left hb]
                exact hA
              · rw [ite_eq_right hb]
                exact hB
            rw [hset]
            exact MeasurableSet.empty

/-- **The exploration state at a fixed time is measurable** for the discrete σ-algebra on
`Finset V × Finset (Sym2 V)`, by finite dependence. -/
theorem measurableSet_istate_eq [Countable V] (lft rgt : Sym2 V → V) (n : ℕ) (root : V) (k : ℕ)
    (S0 : Finset V) (Q0 : Finset (Sym2 V)) :
    MeasurableSet {ω : PercLib.CriticalLRP.Config V |
      istate lft rgt n (bitOf ω) root k = ⟨S0, Q0⟩} := by
  classical
  induction k generalizing S0 Q0 with
  | zero =>
      by_cases h : (⟨{root}, ∅⟩ : State V (Sym2 V)) = ⟨S0, Q0⟩
      · have hset : {ω : PercLib.CriticalLRP.Config V |
            istate lft rgt n (bitOf ω) root 0 = ⟨S0, Q0⟩} = univ := by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
          rw [istate_zero]
          exact h
        rw [hset]
        exact MeasurableSet.univ
      · have hset : {ω : PercLib.CriticalLRP.Config V |
            istate lft rgt n (bitOf ω) root 0 = ⟨S0, Q0⟩} = ∅ := by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rw [istate_zero]
          exact h
        rw [hset]
        exact MeasurableSet.empty
  | succ k ih =>
      have hset : {ω : PercLib.CriticalLRP.Config V |
          istate lft rgt n (bitOf ω) root (k + 1) = ⟨S0, Q0⟩}
          = ⋃ p : Finset V × Finset (Sym2 V),
              ({ω | istate lft rgt n (bitOf ω) root k = ⟨p.1, p.2⟩} ∩
                {ω | istep lft rgt n (bitOf ω) ⟨p.1, p.2⟩ = ⟨S0, Q0⟩}) := by
        ext ω
        simp only [istate_succ, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
        constructor
        · intro h
          exact ⟨((istate lft rgt n (bitOf ω) root k).disc,
            (istate lft rgt n (bitOf ω) root k).quer), rfl, h⟩
        · rintro ⟨p, h1, h2⟩
          rw [h1]
          exact h2
      rw [hset]
      exact MeasurableSet.iUnion fun p =>
        (ih p.1 p.2).inter (measurableSet_istep_eq lft rgt n ⟨p.1, p.2⟩ S0 Q0)

/-- **The discovered-set cardinal has measurable level sets.**  This is the hypothesis `hmeas` of
`revealment_budget_replayTree`, discharged. -/
theorem measurableSet_idisc_card_le [Countable V] (lft rgt : Sym2 V → V) (n : ℕ) (root : V)
    (k j : ℕ) :
    MeasurableSet {ω : PercLib.CriticalLRP.Config V |
      j ≤ ((istate lft rgt n (bitOf ω) root k).disc).card} := by
  classical
  have hset : {ω : PercLib.CriticalLRP.Config V |
      j ≤ ((istate lft rgt n (bitOf ω) root k).disc).card}
      = ⋃ (S0 : Finset V), ⋃ (_ : j ≤ S0.card), ⋃ (Q0 : Finset (Sym2 V)),
          {ω | istate lft rgt n (bitOf ω) root k = ⟨S0, Q0⟩} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro h
      exact ⟨(istate lft rgt n (bitOf ω) root k).disc, h,
        (istate lft rgt n (bitOf ω) root k).quer, rfl⟩
    · rintro ⟨S0, hS, Q0, hQ⟩
      rw [hQ]
      exact hS
  rw [hset]
  exact MeasurableSet.iUnion fun S0 => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iUnion fun Q0 => measurableSet_istate_eq lft rgt n root k S0 Q0

end Measurability

namespace Budget

/-- **The source's revealment budget for the canonical cap-`n` exploration, unconditionally.**

`revealment_budget_replayTree` with its measurability hypothesis discharged by
`Measurability.measurableSet_idisc_card_le`.  The stated bound uses the model's exact normalization
`∀ v, weightAtE lft rgt J v = A`; the subsequent `AdaptivePlan/KLRevLE` module gives the more
general version with incident upper bounds. -/
theorem revealment_budget_replayTree_unconditional [Countable V] [DecidableEq V]
    [Encodable (Sym2 V)] (π : Sym2 V → unitInterval) (lft rgt : Sym2 V → V) (n : ℕ) (root : V)
    (k : ℕ) (J : Sym2 V → ℝ) {A : ℝ≥0∞} (hA : ∀ v : V, weightAtE lft rgt J v = A)
    (hn1 : 1 ≤ n) :
    (∑' e : Sym2 V,
        ENNReal.ofReal (J e) *
          PercLib.CriticalLRP.edgeMeasure π (RevSet (replayTree lft rgt n root) k e))
      ≤ A * ∑ j ∈ Finset.Icc 1 n,
          PercLib.CriticalLRP.edgeMeasure π {ω : PercLib.CriticalLRP.Config V |
            j ≤ ((Inf.istate lft rgt n (bitOf ω) root k).disc).card} :=
  revealment_budget_replayTree π lft rgt n root k J hA
    (fun j => Measurability.measurableSet_idisc_card_le lft rgt n root k j) hn1

end Budget


/-! ## Axiom audit -/

#print axioms LRP.ClusterReplay.RevealmentCharge.ENNReal.sum_tsum
#print axioms LRP.ClusterReplay.RevealmentCharge.mem_edges_iff
#print axioms LRP.ClusterReplay.RevealmentCharge.revSet_eq_iUnion
#print axioms LRP.ClusterReplay.RevealmentCharge.iUnion_revSet_eq_iUnion_stepEvent
#print axioms LRP.ClusterReplay.RevealmentCharge.disjoint_stepEvent
#print axioms LRP.ClusterReplay.RevealmentCharge.measurableSet_stepEvent
#print axioms LRP.ClusterReplay.RevealmentCharge.measure_revSet_eq_sum
#print axioms LRP.ClusterReplay.RevealmentCharge.measure_iUnion_revSet_eq_tsum
#print axioms LRP.ClusterReplay.RevealmentCharge.optWeight_stepAt_eq_tsum
#print axioms LRP.ClusterReplay.RevealmentCharge.sum_stepEvent_weight_eq
#print axioms LRP.ClusterReplay.RevealmentCharge.sum_optWeight_eq_revSet_indicator
#print axioms LRP.ClusterReplay.RevealmentCharge.sum_stepEvent_eq_tsum_revSet
#print axioms LRP.ClusterReplay.RevealmentCharge.tsum_stepEvent_eq_measure_iUnion_revSet
#print axioms LRP.ClusterReplay.RevealmentCharge.charging_identity_edgeMeasure
#print axioms LRP.ClusterReplay.RevealmentCharge.tsum_stepEvent_le_of_pointwise
#print axioms LRP.ClusterReplay.RevealmentCharge.revealment_sum_of_bkl
#print axioms LRP.ClusterReplay.RevealmentCharge.nonRepeating_replayTree
#print axioms LRP.ClusterReplay.RevealmentCharge.revSet_replayTree
#print axioms LRP.ClusterReplay.RevealmentCharge.charging_identity_replayTree
#print axioms LRP.ClusterReplay.RevealmentCharge.Budget.tsum_indicator_le_sum_weightAt
#print axioms LRP.ClusterReplay.RevealmentCharge.Budget.lintegral_const_mul_card
#print axioms LRP.ClusterReplay.RevealmentCharge.Budget.revealment_budget_template
#print axioms LRP.ClusterReplay.RevealmentCharge.Budget.revealment_budget_replayTree
#print axioms LRP.ClusterReplay.RevealmentCharge.Measurability.measurableSet_istep_eq
#print axioms LRP.ClusterReplay.RevealmentCharge.Measurability.measurableSet_istate_eq
#print axioms LRP.ClusterReplay.RevealmentCharge.Measurability.measurableSet_idisc_card_le
#print axioms LRP.ClusterReplay.RevealmentCharge.Budget.revealment_budget_replayTree_unconditional

end RevealmentCharge
end ClusterReplay
end LRP
