/-
Swarm `smx356ff8`, member `m2`, direction (C'): the integral (change-of-variables / Tonelli)
route to the finite-word to per-edge revealment bridge.

Production revision fb2a075f08764b93605e145ad140733a2750a850 plus the verified
`AdaptivePlan/StreamKL`, `Revealment/Charge` and `ClusterDecides/RevealmentBound` sources.

Main content: `ofReal_sum_nextWeight` (finite answer-word weight sum = per-edge measure sum) is
proved by identifying *both* sides with the single integral `∫⁻ ω, optWeight g (stepAt T n ω)`:
the word side through the partition of the configuration space into the answer-prefix fibres
(constant integrands), the edge side through the verified pointwise identity
`optWeight_stepAt_eq_tsum`.  Consequently this proof needs neither `stepEvent_eq_iUnion` nor
`fibre_disjoint'` nor `measure_stepEvent` nor any fixed-edge emptiness argument.
-/
module
public import PercLib.CriticalLRP.Analysis.DecisionTree.AdaptivePlan.StreamKL
public import PercLib.CriticalLRP.Analysis.DecisionTree.Revealment.Charge

/-! # The finite-word / per-edge bridge for the adaptive revealment budget -/

set_option autoImplicit false
set_option linter.hashCommand false

@[expose] public section

namespace LRP.ClusterReplay.AdaptiveSequence.StreamKL

open MeasureTheory Set
open LRP.Tree LRP.Window
open scoped ENNReal NNReal
open LRP.ClusterReplay.RevealmentCharge

variable {V : Type*}

/-- A live answer pattern's recorded history is exactly the actual tree transcript. -/
theorem xOf_actual {V : Type*} (T : DecisionTree (Sym2 V))
    (ω : PercLib.CriticalLRP.Config V) :
    ∀ (n : ℕ), xOf T (fun i : Fin n => seq T (bitOf ω) i) =
      some (transcript T (bitOf ω) n)
  | 0 => by simp [xOf, runSt]; rfl
  | n + 1 => by
      have hy : (fun i : Fin (n + 1) => seq T (bitOf ω) i) =
          patSnoc (fun i : Fin n => seq T (bitOf ω) i) (seq T (bitOf ω) n) := by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp
        · simp
      rw [hy, xOf_snoc, xOf_actual T ω n]
      cases hs : T.step (transcript T (bitOf ω) n) with
      | none => rw [stepState_some_halt T hs, transcript_succ_of_step_none T (bitOf ω) hs]
      | some e =>
          rw [seq_of_step_some T (bitOf ω) hs, stepState_some_some T hs,
            transcript_succ_of_step_some T (bitOf ω) hs]

variable [Countable V]

/-- Answer-prefix fibres are measurable at every finite depth. -/
theorem measurable_fibre (T : DecisionTree (Sym2 V)) (n : ℕ) (y : Fin n → Option Bool) :
    MeasurableSet (fibre T n y) := by
  rw [show fibre T n y = ⋂ i : Fin n,
      {ω : PercLib.CriticalLRP.Config V | seq T (bitOf ω) i = y i} from by
    ext ω
    simp only [fibre, Set.mem_ofPred_eq, Set.mem_iInter]]
  exact MeasurableSet.iInter fun i => StreamLaw.measurableSet_seq_eq T i (y i)

/-! ## The next query of a pattern -/

/-- The query the canonical tree makes next after the answer pattern `y`; `none` when the pattern
is dead (inconsistent with every configuration) or the tree has halted there. -/
noncomputable def stepOf (T : DecisionTree (Sym2 V)) {n : ℕ} (y : Fin n → Option Bool) :
    Option (Sym2 V) :=
  match xOf T y with
  | none => none
  | some L => T.step L

/-- The actual next-query weight seen by an answer pattern; dead and halted states have weight
zero. -/
noncomputable def nextWeight (T : DecisionTree (Sym2 V)) (J : Sym2 V → ℝ) {n : ℕ}
    (y : Fin n → Option Bool) : ℝ :=
  match xOf T y with
  | none => 0
  | some L => match T.step L with | none => 0 | some e => J e

omit [Countable V] in
/-- The pattern weight is nonnegative for a nonnegative edge weight. -/
theorem nextWeight_nonneg (T : DecisionTree (Sym2 V)) (J : Sym2 V → ℝ)
    (hJ : ∀ e, 0 ≤ J e) {n : ℕ} (y : Fin n → Option Bool) : 0 ≤ nextWeight T J y := by
  cases hx : xOf T y with
  | none => simp [nextWeight, hx]
  | some L =>
      cases hs : T.step L with
      | none => simp [nextWeight, hx, hs]
      | some e => simpa [nextWeight, hx, hs] using hJ e

omit [Countable V] in
/-- `ofReal` of the pattern weight is the `ℝ≥0∞`-weight of the next query. -/
theorem ofReal_nextWeight_eq_optWeight (T : DecisionTree (Sym2 V)) (J : Sym2 V → ℝ)
    {n : ℕ} (y : Fin n → Option Bool) :
    ENNReal.ofReal (nextWeight T J y) = optWeight J (stepOf T y) := by
  cases hx : xOf T y with
  | none => simp [nextWeight, stepOf, hx]
  | some L =>
      cases hs : T.step L with
      | none => simp [nextWeight, stepOf, hx, hs]
      | some e => simp [nextWeight, stepOf, hx, hs]

omit [Countable V] in
/-- Canonical finite prefix masses are finite. -/
theorem mass_ne_top (T : DecisionTree (Sym2 V)) (J : Sym2 V → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (β : ℝ≥0) {n : ℕ} (y : Fin n → Option Bool) : mass T J hJ β y ≠ ⊤ := by
  rw [mass]
  exact measure_ne_top _ _

/-! ## The two elementary integrands

The word side integrates, over the fibre of `y`, the constant next-query weight of `y`; the edge
side integrates, over the configuration space, the single-step weight of the edge the tree picks.
Both are indicator functions of measurable sets, times a constant. -/

/-- The depth-`n` fibre of `y`, carrying the constant next-query weight of `y`. -/
noncomputable def fibreWeight (T : DecisionTree (Sym2 V)) (J : Sym2 V → ℝ) (n : ℕ)
    (y : Fin n → Option Bool) : PercLib.CriticalLRP.Config V → ℝ≥0∞ :=
  (fibre T n y).indicator (fun _ => optWeight J (stepOf T y))

/-- The `e`-summand of the single-step weight of the tree at depth `n`. -/
noncomputable def stepWeight (T : DecisionTree (Sym2 V)) (J : Sym2 V → ℝ) (n : ℕ)
    (e : Sym2 V) : PercLib.CriticalLRP.Config V → ℝ≥0∞ :=
  fun ω => ENNReal.ofReal (J e) * (stepEvent T n e).indicator (fun _ => (1 : ℝ≥0∞)) ω

theorem measurable_fibreWeight (T : DecisionTree (Sym2 V)) (J : Sym2 V → ℝ) (n : ℕ)
    (y : Fin n → Option Bool) : Measurable (fibreWeight T J n y) :=
  Measurable.indicator measurable_const (measurable_fibre T n y)

theorem measurable_stepWeight (T : DecisionTree (Sym2 V)) (J : Sym2 V → ℝ) (n : ℕ)
    (e : Sym2 V) : Measurable (stepWeight T J n e) := by
  have h : stepWeight T J n e
      = (stepEvent T n e).indicator (fun _ => ENNReal.ofReal (J e)) := by
    funext ω
    by_cases hω : ω ∈ stepEvent T n e <;> simp [stepWeight, hω]
  rw [h]
  exact Measurable.indicator measurable_const (measurableSet_stepEvent T n e)

/-- **The word side of the initial integral.**  On the fibre of `y` the integrand is the constant
`optWeight g (stepOf T y)`, so the integral is that constant times the fibre mass. -/
theorem lintegral_fibreWeight (T : DecisionTree (Sym2 V)) (J : Sym2 V → ℝ)
    (g : Sym2 V → ℝ) (hJ : ∀ e, 0 ≤ J e) (β : ℝ≥0) {n : ℕ} (y : Fin n → Option Bool) :
    ∫⁻ ω, fibreWeight T g n y ω ∂PercLib.CriticalLRP.longRangeMeasure J hJ β
      = mass T J hJ β y * optWeight g (stepOf T y) := by
  rw [fibreWeight, lintegral_indicator_const (measurable_fibre T n y)]
  exact mul_comm _ _

/-- **The edge side of the integral.**  The `e`-th single-step summand integrates to the weight of
the edge `e` times the measure of the event that the tree picks `e` at depth `n`. -/
theorem lintegral_stepWeight (T : DecisionTree (Sym2 V)) (g : Sym2 V → ℝ) (J : Sym2 V → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (β : ℝ≥0) {n : ℕ} (e : Sym2 V) :
    ∫⁻ ω, stepWeight T g n e ω ∂PercLib.CriticalLRP.longRangeMeasure J hJ β
      = ENNReal.ofReal (g e) *
          PercLib.CriticalLRP.longRangeMeasure J hJ β (stepEvent T n e) := by
  have h : stepWeight T g n e
      = (stepEvent T n e).indicator (fun _ => ENNReal.ofReal (g e)) := by
    funext ω
    by_cases hω : ω ∈ stepEvent T n e <;> simp [stepWeight, hω]
  rw [h, lintegral_indicator_const (measurableSet_stepEvent T n e)]

omit [Countable V] in
/-- **The fibres sum to the space.**  At every configuration exactly one answer pattern matches the
actual transcript, so the sum of the fibre integrands is the single-step weight of the tree. -/
theorem sum_fibreWeight (T : DecisionTree (Sym2 V)) (J : Sym2 V → ℝ) {n : ℕ}
    (ω : PercLib.CriticalLRP.Config V) :
    ∑ y : Fin n → Option Bool, fibreWeight T J n y ω = optWeight J (stepAt T n ω) := by
  classical
  refine (Finset.sum_eq_single (fun i : Fin n => seq T (bitOf ω) i) ?_ ?_).trans ?_
  · intro b _ hb
    have hnot : ω ∉ fibre T n b := fun hmem => hb (funext fun i => (hmem i).symm)
    simp [fibreWeight, hnot]
  · intro h
    exact absurd (Finset.mem_univ _) h
  · rw [fibreWeight, Set.indicator_of_mem
      (show ω ∈ fibre T n (fun i : Fin n => seq T (bitOf ω) i) from fun i => rfl),
      stepOf, xOf_actual T ω n]
    rfl

omit [Countable V] in
/-- **The per-edge decompositions sum to the single-step weight.** -/
theorem tsum_stepWeight (T : DecisionTree (Sym2 V)) (J : Sym2 V → ℝ) {n : ℕ}
    (ω : PercLib.CriticalLRP.Config V) :
    ∑' e : Sym2 V, stepWeight T J n e ω = optWeight J (stepAt T n ω) :=
  (optWeight_stepAt_eq_tsum T n J ω).symm

/-! ## The bridge -/

/-- **The finite word-weight sum at one depth is exactly a per-edge measure of that step.**

Both sides are `∫⁻ ω, optWeight g (stepAt T n ω)`: the left through the partition of the
configuration space by answer patterns, the right through `optWeight_stepAt_eq_tsum`.  The pattern
weight is the honest `Option`-semantics weight — a dead or halted pattern contributes `0`, and no
freshness or halting hypothesis is used. -/
theorem ofReal_sum_nextWeight (T : DecisionTree (Sym2 V)) (J : Sym2 V → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (β : ℝ≥0) (g : Sym2 V → ℝ) (hg : ∀ e, 0 ≤ g e) (n : ℕ) :
    ENNReal.ofReal (∑ y : Fin n → Option Bool, pMass T J hJ β n y * nextWeight T g y) =
      ∑' e : Sym2 V, ENNReal.ofReal (g e) *
        PercLib.CriticalLRP.longRangeMeasure J hJ β (stepEvent T n e) := by
  classical
  rw [ENNReal.ofReal_sum_of_nonneg (f := fun y : Fin n → Option Bool =>
    pMass T J hJ β n y * nextWeight T g y)]
  · calc ∑ y : Fin n → Option Bool,
          ENNReal.ofReal (pMass T J hJ β n y * nextWeight T g y)
        = ∑ y : Fin n → Option Bool,
            ∫⁻ ω, fibreWeight T g n y ω ∂PercLib.CriticalLRP.longRangeMeasure J hJ β := by
          refine Finset.sum_congr rfl fun y _ => ?_
          have hof : ENNReal.ofReal (pMass T J hJ β n y * nextWeight T g y)
              = mass T J hJ β y * optWeight g (stepOf T y) := by
            rw [ENNReal.ofReal_mul (p := pMass T J hJ β n y) (q := nextWeight T g y)
              ENNReal.toReal_nonneg]
            rw [show ENNReal.ofReal (pMass T J hJ β n y) = mass T J hJ β y from by
              simp only [pMass]
              exact ENNReal.ofReal_toReal (mass_ne_top T J hJ β (n := n) y)]
            rw [ofReal_nextWeight_eq_optWeight]
          rw [hof, lintegral_fibreWeight T J g hJ β y]
      _ = ∫⁻ ω, ∑ y : Fin n → Option Bool, fibreWeight T g n y ω
            ∂PercLib.CriticalLRP.longRangeMeasure J hJ β :=
          (lintegral_finsetSum Finset.univ
            (fun y _ => measurable_fibreWeight T g n y)).symm
      _ = ∫⁻ ω, optWeight g (stepAt T n ω)
            ∂PercLib.CriticalLRP.longRangeMeasure J hJ β :=
          lintegral_congr fun ω => sum_fibreWeight T g ω
      _ = ∫⁻ ω, ∑' e : Sym2 V, stepWeight T g n e ω
            ∂PercLib.CriticalLRP.longRangeMeasure J hJ β :=
          lintegral_congr fun ω => (tsum_stepWeight T g ω).symm
      _ = ∑' e : Sym2 V, ∫⁻ ω, stepWeight T g n e ω
            ∂PercLib.CriticalLRP.longRangeMeasure J hJ β :=
          lintegral_tsum (fun e => (measurable_stepWeight T g n e).aemeasurable)
      _ = ∑' e : Sym2 V, ENNReal.ofReal (g e) *
            PercLib.CriticalLRP.longRangeMeasure J hJ β (stepEvent T n e) :=
          tsum_congr fun e => lintegral_stepWeight T g J hJ β e
  · intro y _
    exact mul_nonneg ENNReal.toReal_nonneg (nextWeight_nonneg T g hg y)

/-! ## Event-level lemmas reused from the coordinator's verified module

These three declarations are copied verbatim from the coordinator's verified
`.scratch/coord-adaptive-kl/BudgetFibre.lean` (they compile there and their axiom sets are the
allowed ones).  They are **not** part of this member's contribution and are **not** used by the
integral proof above: it is included only so that this file is a drop-in replacement module for
downstream budget work that refers to the event biunion bridge. -/

omit [Countable V] in
/-- Different answer prefixes in the same depth have disjoint fibres. -/
theorem fibre_disjoint' {T : DecisionTree (Sym2 V)} {n : ℕ}
    {y y' : Fin n → Option Bool} (h : y ≠ y') : Disjoint (fibre T n y) (fibre T n y') := by
  refine Set.disjoint_left.2 fun ω hy hy' => ?_
  exact h (funext fun i => (hy i).symm.trans (hy' i))

/-- Querying a particular edge at step `i` is exactly the finite union of those answer-word
fibres whose recorded history chooses that edge next. -/
theorem stepEvent_eq_iUnion (T : DecisionTree (Sym2 V)) (i : ℕ) (e : Sym2 V) :
    stepEvent T i e = ⋃ (y : Fin i → Option Bool),
      ⋃ (_ : ∃ L, xOf T y = some L ∧ T.step L = some e), fibre T i y := by
  ext ω
  simp only [stepEvent, stepAt, Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · intro hs
    refine ⟨fun j : Fin i => seq T (bitOf ω) j, ⟨transcript T (bitOf ω) i,
      xOf_actual T ω i, ?_⟩, fun j => ?_⟩
    · exact hs
    · exact rfl
  · rintro ⟨y, ⟨L, hrec, hstep⟩, hy⟩
    rw [fibre_transcript T y hrec ω hy]
    exact hstep

/-- The measure of a fixed-step edge event is the corresponding finite fibre sum. -/
theorem measure_stepEvent (T : DecisionTree (Sym2 V)) (i : ℕ) (e : Sym2 V)
    (μ : Measure (PercLib.CriticalLRP.Config V)) :
    μ (stepEvent T i e) =
      ∑' y : Fin i → Option Bool,
        μ (⋃ (_ : ∃ L, xOf T y = some L ∧ T.step L = some e), fibre T i y) := by
  rw [stepEvent_eq_iUnion]
  refine measure_iUnion ?_ (fun y => MeasurableSet.iUnion fun _ => measurable_fibre T i y)
  intro y y' hne
  refine Set.disjoint_left.2 fun ω hω hω' => ?_
  obtain ⟨hy, hω⟩ := Set.mem_iUnion.1 hω
  obtain ⟨hy', hω'⟩ := Set.mem_iUnion.1 hω'
  exact Set.disjoint_left.1 (fibre_disjoint' hne) hω hω'

#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamKL.fibre_disjoint'
#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamKL.stepEvent_eq_iUnion
#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamKL.measure_stepEvent

/-! ## A bounded consequence: the finite-depth word budget as a measured step budget

The `klStream` chain produces the *word* budget `budget` (a finite sum over depths and answer
patterns).  The revealment side is indexed by edges and uses `RevSet`.  The following two
identities convert the former into the latter at fixed depth; the second is the form the
revealment bound consumes, and it is where the tree's non-repetition is needed (without it an edge
queried twice would be counted twice by the step sum).

This is a *finite-depth, fixed-measure* conversion only.  It does not identify
`longRangeMeasure J hJ β` with the canonical `edgeMeasure π` at the long-range profile, and it
says nothing about the infinite-time budget, Theorem 3.1 or the cluster tail. -/

omit [Countable V] in
/-- **The word budget is its per-depth next-query weight sum.**  Definitional unfolding: the inner
`match` of `budget` is `nextWeight`. -/
theorem budget_eq_sum_nextWeight (T : DecisionTree (Sym2 V)) (J : Sym2 V → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (β : ℝ≥0) (n : ℕ) :
    budget T J hJ β n
      = ∑ i ∈ Finset.range n, ∑ y : Fin i → Option Bool,
          pMass T J hJ β i y * nextWeight T J y := rfl

/-- **The word budget as a sum over steps and edges.** -/
theorem ofReal_budget_eq_tsum_stepEvent (T : DecisionTree (Sym2 V)) (J : Sym2 V → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (β : ℝ≥0) (n : ℕ) :
    ENNReal.ofReal (budget T J hJ β n)
      = ∑' e : Sym2 V, ENNReal.ofReal (J e) *
          ∑ i ∈ Finset.range n,
            PercLib.CriticalLRP.longRangeMeasure J hJ β (stepEvent T i e) := by
  rw [budget_eq_sum_nextWeight]
  rw [ENNReal.ofReal_sum_of_nonneg (f := fun i : ℕ => ∑ y : Fin i → Option Bool,
    pMass T J hJ β i y * nextWeight T J y)]
  · calc ∑ i ∈ Finset.range n, ENNReal.ofReal (∑ y : Fin i → Option Bool,
          pMass T J hJ β i y * nextWeight T J y)
        = ∑ i ∈ Finset.range n, ∑' e : Sym2 V, ENNReal.ofReal (J e) *
            PercLib.CriticalLRP.longRangeMeasure J hJ β (stepEvent T i e) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          exact ofReal_sum_nextWeight T J hJ β J hJ i
      _ = ∑' e : Sym2 V, ∑ i ∈ Finset.range n, ENNReal.ofReal (J e) *
            PercLib.CriticalLRP.longRangeMeasure J hJ β (stepEvent T i e) :=
          ENNReal.sum_tsum (Finset.range n) _
      _ = ∑' e : Sym2 V, ENNReal.ofReal (J e) *
            ∑ i ∈ Finset.range n,
              PercLib.CriticalLRP.longRangeMeasure J hJ β (stepEvent T i e) :=
          tsum_congr fun e => by rw [Finset.mul_sum]
  · intro i _
    exact Finset.sum_nonneg fun y _ =>
      mul_nonneg ENNReal.toReal_nonneg (nextWeight_nonneg T J hJ y)

/-- **The finite-depth measured step budget.**  For a non-repeating tree the step events of one
edge are disjoint in time, so the step sum is the measure of the revealment set. -/
theorem ofReal_budget_eq_tsum_revSet {T : DecisionTree (Sym2 V)} (hT : NonRepeating T)
    (J : Sym2 V → ℝ) (hJ : ∀ e, 0 ≤ J e) (β : ℝ≥0) (n : ℕ) :
    ENNReal.ofReal (budget T J hJ β n)
      = ∑' e : Sym2 V, ENNReal.ofReal (J e) *
          PercLib.CriticalLRP.longRangeMeasure J hJ β (RevSet T n e) := by
  rw [ofReal_budget_eq_tsum_stepEvent T J hJ β n]
  exact tsum_congr fun e => by
    rw [measure_revSet_eq_sum hT (PercLib.CriticalLRP.longRangeMeasure J hJ β) n e]

/-! ## The per-pattern decomposition, by the same integral

The coordinator's module also states `ofReal_pattern_weight`, the single-pattern version of the
bridge.  It is proved here by the same integral, so this module is a strict superset of that one.
Only `Option`-injectivity is needed for the uniqueness of the next edge — no emptiness of a union
of conditionals and no `fibre_transcript`. -/

/-- The part of the fibre of `y` whose recorded history queries `e` next. -/
noncomputable def stepPart (T : DecisionTree (Sym2 V)) (n : ℕ) (y : Fin n → Option Bool)
    (e : Sym2 V) : Set (PercLib.CriticalLRP.Config V) :=
  ⋃ (_ : ∃ L, xOf T y = some L ∧ T.step L = some e), fibre T n y

theorem measurableSet_stepPart (T : DecisionTree (Sym2 V)) (n : ℕ) (y : Fin n → Option Bool)
    (e : Sym2 V) : MeasurableSet (stepPart T n y e) :=
  MeasurableSet.iUnion fun _ => measurable_fibre T n y

omit [Countable V] in
/-- A configuration lies in the part of a fibre labelled `e` exactly when it lies in the fibre and
the pattern's recorded history queries `e` next. -/
theorem mem_stepPart {T : DecisionTree (Sym2 V)} {n : ℕ} {y : Fin n → Option Bool} {e : Sym2 V}
    {ω : PercLib.CriticalLRP.Config V} (hω : ω ∈ fibre T n y) :
    ω ∈ stepPart T n y e ↔ ∃ L, xOf T y = some L ∧ T.step L = some e := by
  refine ⟨fun h => ?_, fun h => Set.mem_iUnion.2 ⟨h, hω⟩⟩
  obtain ⟨h, -⟩ := Set.mem_iUnion.1 h
  exact h

omit [Countable V] in
/-- The recorded history of a pattern queries `e` next exactly when the pattern's next query is
`e`.  This is where the `Option`-semantics of a dead or halted pattern is used: both sides are
then `none`, so no hypothesis is needed. -/
theorem exists_step_eq_stepOf (T : DecisionTree (Sym2 V)) {n : ℕ} (y : Fin n → Option Bool)
    (e : Sym2 V) : (∃ L, xOf T y = some L ∧ T.step L = some e) ↔ stepOf T y = some e := by
  cases hx : xOf T y with
  | none => simp [stepOf, hx]
  | some L => simp [stepOf, hx]

omit [Countable V] in
/-- The set of edges that can be the next query of a fixed state is a singleton (or empty). -/
theorem sum_option_indicator (h : Sym2 V → ℝ) (s : Option (Sym2 V)) :
    (∑' e : Sym2 V, ENNReal.ofReal (h e) *
        ({e' : Sym2 V | s = some e'}).indicator (fun _ => (1 : ℝ≥0∞)) e)
      = optWeight h s := by
  classical
  cases s with
  | none =>
      have h0 : ∀ e : Sym2 V, ENNReal.ofReal (h e) *
          ({e' : Sym2 V | (none : Option (Sym2 V)) = some e'}).indicator
            (fun _ => (1 : ℝ≥0∞)) e = 0 := by
        intro e
        have hmem : e ∉ ({e' : Sym2 V | (none : Option (Sym2 V)) = some e'}) := by simp
        rw [Set.indicator_of_notMem hmem, mul_zero]
      rw [show (∑' e : Sym2 V, ENNReal.ofReal (h e) *
            ({e' : Sym2 V | (none : Option (Sym2 V)) = some e'}).indicator
              (fun _ => (1 : ℝ≥0∞)) e) = ∑' _ : Sym2 V, (0 : ℝ≥0∞) from tsum_congr h0,
        tsum_zero]
      rfl
  | some e₀ =>
      refine (tsum_eq_single e₀ ?_).trans ?_
      · intro e he
        have hne : e ∉ ({e' : Sym2 V | (some e₀ : Option (Sym2 V)) = some e'}) := by
          simp only [Set.mem_ofPred_eq, Option.some.injEq]
          exact fun h => he h.symm
        rw [Set.indicator_of_notMem hne, mul_zero]
      · rw [Set.indicator_of_mem
          (show e₀ ∈ ({e' : Sym2 V | (some e₀ : Option (Sym2 V)) = some e'}) from rfl), mul_one]
        rfl

omit [Countable V] in
/-- The indicator of a set times a constant is that set's indicator at the constant. -/
theorem const_mul_indicator_one (c : ℝ≥0∞) (s : Set (PercLib.CriticalLRP.Config V)) :
    (fun ω => c * s.indicator (fun _ => (1 : ℝ≥0∞)) ω) = s.indicator (fun _ => c) := by
  funext ω
  by_cases hω : ω ∈ s <;> simp [hω]

/-- **The per-pattern decomposition.**  At a pattern's own fibre at most one edge is queried next,
namely the tree's step at its recorded history. -/
theorem ofReal_pattern_weight (T : DecisionTree (Sym2 V)) (J : Sym2 V → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (β : ℝ≥0) {n : ℕ} (y : Fin n → Option Bool) (g : Sym2 V → ℝ)
    (_hg : ∀ e, 0 ≤ g e) :
    ENNReal.ofReal (pMass T J hJ β n y * nextWeight T g y) =
      ∑' e : Sym2 V, ENNReal.ofReal (g e) *
        PercLib.CriticalLRP.longRangeMeasure J hJ β
          (⋃ (_ : ∃ L, xOf T y = some L ∧ T.step L = some e), fibre T n y) := by
  classical
  have hof : ENNReal.ofReal (pMass T J hJ β n y * nextWeight T g y)
      = ∫⁻ ω, fibreWeight T g n y ω ∂PercLib.CriticalLRP.longRangeMeasure J hJ β := by
    rw [lintegral_fibreWeight T J g hJ β y,
      ENNReal.ofReal_mul (p := pMass T J hJ β n y) (q := nextWeight T g y)
        ENNReal.toReal_nonneg]
    rw [show ENNReal.ofReal (pMass T J hJ β n y) = mass T J hJ β y from by
      simp only [pMass]
      exact ENNReal.ofReal_toReal (mass_ne_top T J hJ β (n := n) y)]
    rw [ofReal_nextWeight_eq_optWeight]
  have hmeas : ∀ e : Sym2 V, Measurable (fun ω => ENNReal.ofReal (g e) *
      (stepPart T n y e).indicator (fun _ => (1 : ℝ≥0∞)) ω) := by
    intro e
    rw [const_mul_indicator_one]
    exact Measurable.indicator measurable_const (measurableSet_stepPart T n y e)
  have hterm : ∀ e : Sym2 V,
      ∫⁻ ω, ENNReal.ofReal (g e) *
          (stepPart T n y e).indicator (fun _ => (1 : ℝ≥0∞)) ω
            ∂PercLib.CriticalLRP.longRangeMeasure J hJ β
        = ENNReal.ofReal (g e) *
          PercLib.CriticalLRP.longRangeMeasure J hJ β (stepPart T n y e) := by
    intro e
    rw [const_mul_indicator_one, lintegral_indicator_const (measurableSet_stepPart T n y e)]
  have hpoint : ∀ ω : PercLib.CriticalLRP.Config V,
      fibreWeight T g n y ω
        = ∑' e : Sym2 V, ENNReal.ofReal (g e) *
            (stepPart T n y e).indicator (fun _ => (1 : ℝ≥0∞)) ω := by
    intro ω
    by_cases hω : ω ∈ fibre T n y
    · rw [fibreWeight, Set.indicator_of_mem hω, ← sum_option_indicator g (stepOf T y)]
      refine tsum_congr fun e => ?_
      have hiff : ω ∈ stepPart T n y e ↔ stepOf T y = some e := by
        rw [mem_stepPart hω, exists_step_eq_stepOf T y e]
      have hedge : e ∈ ({e' : Sym2 V | stepOf T y = some e'}) ↔ stepOf T y = some e := Iff.rfl
      by_cases hq : stepOf T y = some e
      · rw [Set.indicator_of_mem (hiff.2 hq), Set.indicator_of_mem (hedge.2 hq)]
      · rw [Set.indicator_of_notMem (fun hmem => hq (hiff.1 hmem)),
          Set.indicator_of_notMem (fun hmem => hq (hedge.1 hmem))]
    · rw [fibreWeight, Set.indicator_of_notMem hω]
      refine (show (∑' e : Sym2 V, ENNReal.ofReal (g e) *
        (stepPart T n y e).indicator (fun _ => (1 : ℝ≥0∞)) ω) = 0 from ?_).symm
      calc ∑' e : Sym2 V, ENNReal.ofReal (g e) *
            (stepPart T n y e).indicator (fun _ => (1 : ℝ≥0∞)) ω
          = ∑' _ : Sym2 V, (0 : ℝ≥0∞) := by
            refine tsum_congr fun e => ?_
            have hnot : ω ∉ stepPart T n y e := by
              intro hmem
              obtain ⟨-, hfib⟩ := Set.mem_iUnion.1 hmem
              exact hω hfib
            rw [Set.indicator_of_notMem hnot, mul_zero]
        _ = 0 := tsum_zero
  rw [hof]
  rw [show (∑' e : Sym2 V, ENNReal.ofReal (g e) *
        PercLib.CriticalLRP.longRangeMeasure J hJ β
          (⋃ (_ : ∃ L, xOf T y = some L ∧ T.step L = some e), fibre T n y))
      = ∑' e : Sym2 V, ∫⁻ ω, ENNReal.ofReal (g e) *
          (stepPart T n y e).indicator (fun _ => (1 : ℝ≥0∞)) ω
            ∂PercLib.CriticalLRP.longRangeMeasure J hJ β from
    tsum_congr fun e => (hterm e).symm]
  rw [← lintegral_tsum (fun e => (hmeas e).aemeasurable)]
  exact lintegral_congr hpoint

#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamKL.ofReal_sum_nextWeight
#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamKL.sum_fibreWeight
#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamKL.ofReal_budget_eq_tsum_revSet
#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamKL.ofReal_pattern_weight

end LRP.ClusterReplay.AdaptiveSequence.StreamKL
