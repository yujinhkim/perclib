/-
Ultramath swarm `smx3a0vub`, member `m4`, direction (1).

# The adaptive-prefix conditional-KL chain with zero-weight edges

The validated production packet `.scratch/critical-lrp-orchestration` (commit
`d26461e7`) proves the finite adaptive KL chain and its cluster-tail revealment form under the
hypothesis

  `hJpos : ∀ e : Sym2 V, 0 < J e`

(`LRP.ClusterReplay.AdaptiveSequence.StreamKL.ofReal_replay_klStream_le_clusterTail` in
`Analysis/DecisionTree/AdaptivePlan/KLRev.lean`).  The model this packet is about — the
normalized radial long-range model of Hutchcroft, *Critical long-range percolation I*,
arXiv:2508.18807v1, formalized as `PercLib.CriticalLRP.Orchestration.SourceModelData` — *cannot*
satisfy that hypothesis:

* `M.kernel = radialSym M.S M.K` is defined to be `0` on the loop `s(v, v)`
  (`Orchestration/Defs.lean`, `radialSym_mk`), and `Model.kernel_self_eq_zero`
  (`Revealment/IncidentWeight.lean`) records it;
* hence for every vertex `v` the edge `s(v,v)` has weight `0`, and `hJpos` is false
  (`SourceModelData.kernel_pos_fails` below).

So the production cluster-tail KL bound is not instantiable at the source model at all, although
the source model satisfies every other hypothesis of it (`M.kernel_nonneg`, and the paper's
per-vertex normalization, which stays a hypothesis here as it does there).

This file removes the obstruction.  **The positivity hypothesis is never needed**: what the chain
actually uses about `J` at a queried edge `e` is only

* the zero pattern of the one-step conditional law `(1 - e^{-β J e}, e^{-β J e})` must not depend
  on the intensity `β`, and
* the per-edge divergence bound `bkl (1-e^{-β₁ J e}) (1-e^{-β₂ J e}) ≤ (β₂-β₁)² J e / (2β₁)`.

For `0 ≤ J e` both hold at `J e = 0`: the conditional law is then the degenerate `(0, 1)` at every
positive intensity (a zero-weight edge is almost surely closed, so querying it reveals nothing),
and `bkl 0 0 = 0` while the right-hand side is `0`.  That is exactly the loop case of the source
model.  Nothing else in the chain inspects `J`.

Results (all with `hJ : ∀ e, 0 ≤ J e` only):

* `bem_true_eq_zero_iff`, `bem_false_pos`, `bem_true_le_zero_iff` — the exact zero set of the
  one-edge Bernoulli weights;
* `bem_eq_of_weight_zero`, `condW_eq_of_weight_zero` — at a zero-weight edge the two intensities
  give the *same* conditional law (the edge is invisible);
* `condW_eq_zero_iff_of_nonneg` — intensity-independent zero pattern of the conditional weight;
* `pMass_eq_zero_iff_of_nonneg` — the same for the depth-`n` answer law (absolute continuity of
  the lower-intensity law w.r.t. the higher one);
* `klStream_eq_chain_of_nonneg` — the exact adaptive conditional-KL chain;
* `bkl_openProb_le_min_of_nonneg`, `klStream_le_budget_of_nonneg` — the source's per-edge
  divergence estimate `(β₂-β₁)² J_e/(2β₁)` summed over the depths;
* `ofReal_klStream_le_revealment_of_nonneg` — the same in canonical revealment form;
* `ofReal_replay_klStream_le_clusterTail_of_nonneg` — the cluster-tail bound, with `hJpos` gone;
* `SourceModelData.kernel_pos_fails`, `...kernel_clusterTail` — the source-model instance: the
  bound at `J := M.kernel`, `hJ := M.kernel_nonneg`, with `hA` discharged from the paper's real
  per-vertex incident sums (still an explicit hypothesis, as in production);
* `SourceModelData.kernel_add_right`, `...summable_kernel_of_base`, `...tsum_kernel_const`,
  `...kernel_clusterTail_of_base` — radiality in any dimension, collapsing the per-vertex family to
  a single summability input at the origin with total `A = ∑'_x M.kernel {0,x}`;
* `SourceWitness.summable_base`, `...kernel_base_coord`, `...W_kernel_clusterTail` — the
  one-dimensional witness model, where that last input is proved (not assumed).

Not claimed: the real per-vertex sums `∑' x, M.kernel s(v,x)` are *not* proved summable or
constant here; that remains the paper's normalization input.  No untruncated/all-time statement
and no infinite-box lift is claimed.
-/
module

public import PercLib.CriticalLRP.Analysis.DecisionTree.Revealment.IncidentWeight
public import PercLib.CriticalLRP.Orchestration.Defs
public import PercLib.CriticalLRP.Analysis.DecisionTree.AdaptivePlan.KLRevLE
public import PercLib.CriticalLRP.Analysis.DecisionTree.AdaptivePlan.NonnegKL.Defs

/-! # Nonnegative adaptive KL, radial-model application and a concrete witness -/

set_option autoImplicit false
set_option linter.hashCommand false
set_option warn.classDefReducibility false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

/-! ## Encoding and infinity plumbing for the source lattice `Fin d → ℤ`

These are instance-level facts about the ambient types, not model definitions: unordered pairs of
an encodable type are encodable (through `Sym2.equivMultiset`), and the lattice `Fin d → ℤ` is
infinite in positive dimension. -/

namespace LRP.ClusterReplay.AdaptiveSequence.StreamKL

open LRP.Tree LRP.Window LRP.ClusterReveal LRP.ClusterReplay.RevealmentCharge

variable {V : Type*} [Countable V]

/-! ## The exact zero set of the one-edge weights -/

omit [Countable V] in
/-- The `true` weight of the Bernoulli model vanishes exactly on the zero-weight edges. -/
theorem bem_true_eq_zero_iff {J : Sym2 V → ℝ} {β : ℝ} (hβ : 0 < β) (e : Sym2 V) :
    LRP.bem J β e true = 0 ↔ J e = 0 := by
  rw [LRP.bem, ite_eq_left rfl, LRP.openProb]
  constructor
  · intro h
    have hexp : Real.exp (-(β * J e)) = 1 := by linarith
    have h1 : -(β * J e) = 0 := (Real.exp_eq_one_iff (-(β * J e))).1 hexp
    nlinarith
  · intro h
    rw [h, mul_zero, neg_zero, Real.exp_zero, sub_self]

omit [Countable V] in
/-- The `false` weight is always strictly positive. -/
theorem bem_false_pos {J : Sym2 V → ℝ} (β : ℝ) (e : Sym2 V) : 0 < LRP.bem J β e false := by
  simp only [LRP.bem, Bool.false_eq_true, ite_false, LRP.openProb]
  linarith [Real.exp_pos (-(β * J e))]

omit [Countable V] in
/-- `bem` at `true` is `≤ 0` exactly on the zero-weight edges. -/
theorem bem_true_le_zero_iff {J : Sym2 V → ℝ} (hJ : ∀ e, 0 ≤ J e) {β : ℝ} (hβ : 0 < β)
    (e : Sym2 V) : LRP.bem J β e true ≤ 0 ↔ J e = 0 := by
  constructor
  · intro h
    have h0 : LRP.bem J β e true = 0 :=
      le_antisymm h (LRP.Window.bem_nonneg J β hJ hβ.le e true)
    exact (bem_true_eq_zero_iff hβ e).1 h0
  · intro h
    rw [(bem_true_eq_zero_iff hβ e).2 h]

/-- **The zero pattern of a conditional weight does not depend on the intensity, for any
nonnegative edge weights.**  Positivity is not needed: what is required is only that the
`true`-weight vanishes simultaneously, and that is exactly `J e = 0`. -/
theorem condW_eq_zero_iff_of_nonneg (T : DecisionTree (Sym2 V)) (J : Sym2 V → ℝ)
    (hJ : ∀ e, 0 ≤ J e) {β₁ β₂ : ℝ≥0} (hβ₁ : 0 < (β₁ : ℝ)) (hβ₂ : 0 < (β₂ : ℝ))
    (X : Option (List (Sym2 V × Bool))) (c : Option Bool) :
    condW T J β₁ X c = 0 ↔ condW T J β₂ X c = 0 := by
  rcases X with _ | L
  · rw [condW_of_none, condW_of_none]
  · cases hs : T.step L with
    | none => rw [condW_of_halt T J β₁ hs, condW_of_halt T J β₂ hs]
    | some e =>
      cases c with
      | none => rw [condW_of_some_none T J β₁ hs, condW_of_some_none T J β₂ hs]
      | some b =>
        rw [condW_of_some_some T J β₁ hs b, condW_of_some_some T J β₂ hs b,
          ENNReal.ofReal_eq_zero, ENNReal.ofReal_eq_zero]
        cases b with
        | false =>
          exact iff_of_false (not_le_of_gt (bem_false_pos (J := J) (β₁ : ℝ) e))
            (not_le_of_gt (bem_false_pos (J := J) (β₂ : ℝ) e))
        | true =>
          rw [bem_true_le_zero_iff hJ hβ₁ e, bem_true_le_zero_iff hJ hβ₂ e]


omit [Countable V] in
/-- **A zero-weight edge is invisible: the one-edge Bernoulli weights at two intensities agree.** -/
theorem bem_eq_of_weight_zero {J : Sym2 V → ℝ} {β₁ β₂ : ℝ} {e : Sym2 V} (hJ : J e = 0) (b : Bool) :
    LRP.bem J β₁ e b = LRP.bem J β₂ e b := by
  cases b with
  | false =>
    simp only [LRP.bem, Bool.false_eq_true, ite_false, LRP.openProb, hJ, mul_zero, neg_zero]
  | true =>
    simp only [LRP.bem, ite_true, LRP.openProb, hJ, mul_zero, neg_zero]

/-- **Querying a zero-weight edge reveals nothing.**  When the tree's next edge at the recorded
history has weight `0`, the conditional weight of every observed symbol is the same at the two
intensities; only the intensity of the *other* queried edges can separate the laws.  This is the
source's diagonal `1(x ≠ y)` in the formalized edge type `Sym2 V`. -/
theorem condW_eq_of_weight_zero (T : DecisionTree (Sym2 V)) (J : Sym2 V → ℝ) {β₁ β₂ : ℝ≥0}
    {L : List (Sym2 V × Bool)} {e : Sym2 V} (hs : T.step L = some e) (hJ : J e = 0)
    (c : Option Bool) :
    condW T J β₁ (some L) c = condW T J β₂ (some L) c := by
  cases c with
  | none => rw [condW_of_some_none T J β₁ hs, condW_of_some_none T J β₂ hs]
  | some b =>
    rw [condW_of_some_some T J β₁ hs b, condW_of_some_some T J β₂ hs b,
      bem_eq_of_weight_zero hJ b]

#print axioms bem_eq_of_weight_zero
#print axioms condW_eq_of_weight_zero

/-! ## Absolute continuity of the answer laws -/

/-- **A pattern has mass zero at one intensity exactly when it has mass zero at another**, for
any nonnegative edge weights.  This is the support/absolute-continuity input of the KL chain, and
it survives zero-weight edges (in particular loops): the only asymmetry the earlier positive-weight
version needed was `bem ≠ 0`, which is now replaced by the exact zero set `J e = 0`. -/
theorem pMass_eq_zero_iff_of_nonneg (T : DecisionTree (Sym2 V)) (hF : FreshAlong T)
    (J : Sym2 V → ℝ) (hJ : ∀ e, 0 ≤ J e) {β₁ β₂ : ℝ≥0}
    (hβ₁ : 0 < (β₁ : ℝ)) (hβ₂ : 0 < (β₂ : ℝ)) {n : ℕ} (y : Fin n → Option Bool) :
    pMass T J hJ β₁ n y = 0 ↔ pMass T J hJ β₂ n y = 0 := by
  induction n with
  | zero =>
    rw [pMass_base, pMass_base]
  | succ n ih =>
    have hy : y = patSnoc (fun i => y i.castSucc) (y (Fin.last n)) := (patSnoc_init y).symm
    rw [hy, pMass_rec T hF J hJ β₁, pMass_rec T hF J hJ β₂, mul_eq_zero, mul_eq_zero,
      ih (fun i => y i.castSucc)]
    simp only [aCond, ENNReal.toReal_eq_zero_iff, condW_ne_top T J β₁, condW_ne_top T J β₂,
      or_false, condW_eq_zero_iff_of_nonneg T J hJ hβ₁ hβ₂ (xOf T (n := n) _) (y (Fin.last n))]

/-! ## The finite adaptive KL chain -/

/-- **The exact finite-depth adaptive conditional-KL chain, with no positivity hypothesis.**  The
right-hand side is the expectation over `β₁`-histories of the per-node divergence; only the support
inclusion (absolute continuity) of the two answer laws is used, and that holds for every
nonnegative edge weight. -/
theorem klStream_eq_chain_of_nonneg (T : DecisionTree (Sym2 V)) (hF : FreshAlong T)
    (J : Sym2 V → ℝ) (hJ : ∀ e, 0 ≤ J e) {β₁ β₂ : ℝ≥0} (hβ₁ : 0 < (β₁ : ℝ))
    (hβ₂ : 0 < (β₂ : ℝ)) (n : ℕ) :
    klStream T J hJ β₁ β₂ n
      = ∑ i ∈ Finset.range n,
          ∑ y : Fin i → Option Bool, pMass T J hJ β₁ i y * stepKL T J β₁ β₂ i y := by
  have h₀ : (∑ y : Fin 0 → Option Bool,
      pMass T J hJ β₁ 0 y * Real.log (pMass T J hJ β₁ 0 y / pMass T J hJ β₂ 0 y)) = 0 := by
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [pMass_base T J hJ β₁ y, pMass_base T J hJ β₂ y]
    norm_num
  have hrec₁ : ∀ (m : ℕ) (y : Fin m → Option Bool) (c : Option Bool),
      pMass T J hJ β₁ (m + 1) (patSnoc y c) = pMass T J hJ β₁ m y * aCond T J β₁ m y c :=
    fun m y c => pMass_rec T hF J hJ β₁ y c
  have hrec₂ : ∀ (m : ℕ) (y : Fin m → Option Bool) (c : Option Bool),
      pMass T J hJ β₂ (m + 1) (patSnoc y c) = pMass T J hJ β₂ m y * aCond T J β₂ m y c :=
    fun m y c => pMass_rec T hF J hJ β₂ y c
  have hSupp : ∀ (m : ℕ) (y : Fin m → Option Bool), pMass T J hJ β₂ m y = 0 →
      pMass T J hJ β₁ m y = 0 := by
    intro m y h
    exact (pMass_eq_zero_iff_of_nonneg T hF J hJ hβ₁ hβ₂ y).2 h
  have haSupp : ∀ (m : ℕ) (y : Fin m → Option Bool) (c : Option Bool),
      aCond T J β₂ m y c = 0 → aCond T J β₁ m y c = 0 := by
    intro m y c h
    simp only [aCond, ENNReal.toReal_eq_zero_iff, condW_ne_top T J β₁, condW_ne_top T J β₂,
      or_false] at h ⊢
    exact (condW_eq_zero_iff_of_nonneg T J hJ hβ₁ hβ₂ (xOf T (n := m) y) c).2 h
  have hsum₁ : ∀ (m : ℕ) (y : Fin m → Option Bool), pMass T J hJ β₁ m y ≠ 0 →
      ∑ c : Option Bool, aCond T J β₁ m y c = 1 :=
    fun m y hp => aCond_sum T J hJ β₁ y hp
  have hmain := kl_chain (fun m y c => aCond T J β₁ m y c) (fun m y c => aCond T J β₂ m y c)
    (fun m y => pMass T J hJ β₁ m y) (fun m y => pMass T J hJ β₂ m y)
    h₀ hrec₁ hrec₂ hSupp haSupp hsum₁ n
  rw [klStream, hmain]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun y _ => ?_
  simp only [aCond]
  rw [stepDiv_aCond T J hJ β₁ β₂ (xOf T (n := i) y)]
  simp only [stepKL]

omit [Countable V] in
/-- The source's per-edge divergence estimate at a single edge, for **nonnegative** weight.  At a
zero-weight edge both open probabilities vanish, so the divergence is `bkl 0 0 = 0` and the bound
holds with right-hand side `0`; this is the only place where the positive-weight version of the
per-edge estimate entered. -/
theorem bkl_openProb_le_min_of_nonneg {J : Sym2 V → ℝ} {β₁ β₂ : ℝ} {e : Sym2 V}
    (hJe : 0 ≤ J e) (hβ1 : 0 < β₁) (hβ12 : β₁ ≤ β₂) :
    LRP.bkl (LRP.openProb J β₁ e) (LRP.openProb J β₂ e) ≤ (β₂ - β₁) ^ 2 * J e / (2 * β₁) := by
  rcases lt_or_eq_of_le hJe with h | h
  · exact LRP.Window.bkl_openProb_le_min h hβ1 hβ12
  · have h0 : J e = 0 := h.symm
    simp [h0, LRP.bkl, LRP.openProb]

/-- **The source's per-edge estimate, summed over the depths, with no positivity hypothesis.** -/
theorem klStream_le_budget_of_nonneg (T : DecisionTree (Sym2 V)) (hF : FreshAlong T)
    (J : Sym2 V → ℝ) (hJ : ∀ e, 0 ≤ J e) {β₁ β₂ : ℝ≥0} (hβ₁ : 0 < (β₁ : ℝ))
    (hβ : β₁ ≤ β₂) (n : ℕ) :
    klStream T J hJ β₁ β₂ n
      ≤ ((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 / (2 * (β₁ : ℝ)) * budget T J hJ β₁ n := by
  have hβ₂ : 0 < (β₂ : ℝ) := lt_of_lt_of_le hβ₁ (by exact_mod_cast hβ)
  have hβ12 : (β₁ : ℝ) ≤ (β₂ : ℝ) := by exact_mod_cast hβ
  rw [klStream_eq_chain_of_nonneg T hF J hJ hβ₁ hβ₂ n, budget, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  have hp : 0 ≤ pMass T J hJ β₁ i y := ENNReal.toReal_nonneg
  rcases hx : xOf T (n := i) y with _ | L
  · simp [stepKL, hx]
  · cases hs : T.step L with
    | none => simp [stepKL, hx, hs]
    | some e =>
      simp only [stepKL, hx, hs]
      have h1 := bkl_openProb_le_min_of_nonneg (J := J) (β₁ := (β₁ : ℝ)) (β₂ := (β₂ : ℝ))
        (e := e) (hJ e) hβ₁ hβ12
      have h2 : ((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 * J e / (2 * (β₁ : ℝ))
          = ((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 / (2 * (β₁ : ℝ)) * J e := by
        field_simp
      rw [h2] at h1
      nlinarith [h1, hp]

/-! ## Canonical revealment form -/

/-- The quadratic conditional-KL bound in measured edge-step and revealment form, with no
positivity hypothesis on the edge weights. -/
theorem ofReal_klStream_le_revealment_of_nonneg (T : DecisionTree (Sym2 V))
    (hNR : NonRepeating T) (J : Sym2 V → ℝ) (hJ : ∀ e, 0 ≤ J e)
    {β₁ β₂ : ℝ≥0} (hβ₁ : 0 < (β₁ : ℝ)) (hβ : β₁ ≤ β₂) (n : ℕ) :
    ENNReal.ofReal (klStream T J hJ β₁ β₂ n) ≤
      ENNReal.ofReal (((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 / (2 * (β₁ : ℝ))) *
        ∑' e : Sym2 V, ENNReal.ofReal (J e) *
          PercLib.CriticalLRP.longRangeMeasure J hJ β₁ (RevSet T n e) := by
  calc
    ENNReal.ofReal (klStream T J hJ β₁ β₂ n)
        ≤ ENNReal.ofReal ((((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 / (2 * (β₁ : ℝ))) *
            budget T J hJ β₁ n) := by
      apply ENNReal.ofReal_le_ofReal
      exact klStream_le_budget_of_nonneg T (freshAlong_of_nonRepeating hNR) J hJ hβ₁ hβ n
    _ = ENNReal.ofReal (((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 / (2 * (β₁ : ℝ))) *
        ENNReal.ofReal (budget T J hJ β₁ n) := by
      rw [ENNReal.ofReal_mul (by positivity)]
    _ = _ := by rw [ofReal_budget_eq_tsum_revSet (T := T) (hT := hNR)]

/-- **The finite canonical KL/revealment bound specialized to the cluster exploration, for any
nonnegative edge weights.**  The revealment side is the production
`Budget.revealment_budget_clusterTail`, which never used positivity. -/
theorem ofReal_replay_klStream_le_clusterTail_of_nonneg {V : Type*} [Countable V] [Encodable V]
    [DecidableEq V] [Encodable (Sym2 V)] [Infinite V]
    (J : Sym2 V → ℝ) (hJ : ∀ e, 0 ≤ J e)
    {β₁ β₂ : ℝ≥0} {A : ℝ≥0∞} (hA : ∀ v : V,
      LRP.ClusterReplay.RevealmentCharge.Budget.weightAtE LRP.ClusterReveal.lftSym
        LRP.ClusterReveal.rgtSym J v = A)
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
      ofReal_klStream_le_revealment_of_nonneg _ hNR J hJ hβ₁ hβ k
    _ ≤ ENNReal.ofReal (((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 / (2 * (β₁ : ℝ))) * (A *
          ∑ j ∈ Finset.Icc 1 n, PercLib.CriticalLRP.longRangeMeasure J hJ β₁
            {ω : PercLib.CriticalLRP.Config V |
              (j : ℝ≥0∞) ≤ min (n : ℝ≥0∞) (PercLib.CriticalLRP.clusterVol ω root)}) := by
      exact mul_le_mul_of_nonneg_left
        (LRP.ClusterReplay.RevealmentCharge.Budget.revealment_budget_clusterTail
          (PercLib.CriticalLRP.bernoulliEdgeProb J hJ β₁) n root k J hA hn) (by positivity)
    _ = _ := by rw [← mul_assoc]

/-- **The nonnegative cluster-replay KL bound from an incident upper bound.** Zero-weight
edges contribute no divergence, while the charging side needs only the vertex incident bound. -/
theorem ofReal_replay_klStream_le_clusterTail_le_of_nonneg {V : Type*} [Countable V] [Encodable V]
    [DecidableEq V] [Encodable (Sym2 V)] [Infinite V]
    (J : Sym2 V → ℝ) (hJ : ∀ e, 0 ≤ J e)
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
      ofReal_klStream_le_revealment_of_nonneg _ hNR J hJ hβ₁ hβ k
    _ ≤ ENNReal.ofReal (((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 / (2 * (β₁ : ℝ))) * (A *
          ∑ j ∈ Finset.Icc 1 n, PercLib.CriticalLRP.longRangeMeasure J hJ β₁
            {ω : PercLib.CriticalLRP.Config V |
              (j : ℝ≥0∞) ≤ min (n : ℝ≥0∞) (PercLib.CriticalLRP.clusterVol ω root)}) := by
      exact mul_le_mul_of_nonneg_left
        (LRP.ClusterReplay.RevealmentCharge.Budget.revealment_budget_clusterTail_le
          (PercLib.CriticalLRP.bernoulliEdgeProb J hJ β₁) n root k J hA hn) (by positivity)
    _ = _ := by rw [mul_assoc]

/-! ## The source model: the positivity hypothesis is impossible, the nonnegative chain applies

`SourceModelData.kernel` is `radialSym M.S M.K`, whose value on a loop is `0` by construction, so
the production cluster-tail bound cannot be applied at the source kernel.  The versions above can.
-/

open PercLib.CriticalLRP.Orchestration

/-- The dimension side condition `[NeZero M.d]` is the model's own `1 ≤ M.d`. -/
theorem SourceModelData.neZero_d (M : SourceModelData) : NeZero M.d :=
  ⟨by have h := M.hd; omega⟩

/-- **The production positivity hypothesis fails at the source model.**  Since the kernel vanishes
on the loop `s(v, v)`, no `SourceModelData` satisfies `∀ e, 0 < M.kernel e`; therefore
`ofReal_replay_klStream_le_clusterTail` cannot be instantiated at `J := M.kernel`, and the
nonnegative-weight chain above is what the source actually needs. -/
theorem SourceModelData.kernel_pos_fails (M : SourceModelData) (v : M.V) :
    ¬ ∀ e : Sym2 M.V, 0 < M.kernel e := by
  intro h
  have h0 : 0 < M.kernel s(v, v) := h s(v, v)
  rw [LRP.ClusterReplay.RevealmentCharge.IncidentSum.Model.kernel_self_eq_zero M v] at h0
  exact lt_irrefl 0 h0

/-- **The adaptive cluster-tail KL bound at the source model's own kernel.**  `J := M.kernel` is
the normalized radial kernel including the zero loop, `hJ := M.kernel_nonneg` is the model's own
nonnegativity field, and `hA` is discharged from the paper's real per-vertex incident sums
`∑' x, M.kernel s(v,x) = A` together with their summability — the two inputs the source packet
still leaves explicit.  No positivity assumption on the kernel appears. -/
theorem SourceModelData.kernel_clusterTail (M : SourceModelData) [NeZero M.d]
    {β₁ β₂ : ℝ≥0} {A : ℝ}
    (hsum : ∀ v : M.V, Summable fun x : M.V => M.kernel s(v, x))
    (hA : ∀ v : M.V, ∑' x : M.V, M.kernel s(v, x) = A)
    (hβ₁ : 0 < (β₁ : ℝ)) (hβ : β₁ ≤ β₂) {n : ℕ} (hn : 1 ≤ n) (root : M.V) (k : ℕ) :
    ENNReal.ofReal (klStream (LRP.ClusterReplay.replayTree
      LRP.ClusterReveal.lftSym LRP.ClusterReveal.rgtSym n root) M.kernel M.kernel_nonneg
        β₁ β₂ k) ≤
      ENNReal.ofReal (((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 / (2 * (β₁ : ℝ))) * ENNReal.ofReal A *
        ∑ j ∈ Finset.Icc 1 n,
          PercLib.CriticalLRP.longRangeMeasure M.kernel M.kernel_nonneg β₁
            {ω : PercLib.CriticalLRP.Config M.V |
              (j : ℝ≥0∞) ≤ min (n : ℝ≥0∞) (PercLib.CriticalLRP.clusterVol ω root)} :=
  ofReal_replay_klStream_le_clusterTail_of_nonneg M.kernel M.kernel_nonneg
    (LRP.ClusterReplay.RevealmentCharge.IncidentSum.Model.weightAtE_kernel_eq_ofReal M hsum hA)
    hβ₁ hβ hn root k

/-! ## Radiality in general dimension: one summability input instead of a family

For an arbitrary `SourceModelData` the incident series `∑'_x M.kernel {v,x}` is *translation
invariant* in `v`: this is radiality of `M.kernel = radialSym M.S M.K` together with the
reindexing `x ↦ x + v` of the lattice.  Consequently both hypotheses of
`SourceModelData.kernel_clusterTail` — summability at every vertex, and a common total — follow from
a single summability statement at the origin, with total `A = ∑'_x M.kernel {0,x}`.  No decay
estimate on `M.K` and no ball-count asymptotics is used (and none is claimed): the reduction is
purely the reindexing, so it holds in every dimension and for every kernel in the source class. -/


/-- The kernel of a `SourceModelData` in the radial form of its definition. -/
theorem SourceModelData.kernel_mk (M : SourceModelData) (a b : M.V) :
    M.kernel s(a, b) = if a = b then 0 else M.K (M.S.dist a b) := by
  change radialSym M.S M.K s(a, b) = (if a = b then 0 else M.K (M.S.dist a b))
  rw [radialSym_mk]

/-- **Radiality: the incident weight of the source model is translation invariant.** -/
theorem SourceModelData.kernel_add_right (M : SourceModelData) (v y : M.V) :
    M.kernel s(v, y + v) = M.kernel s(0, y) := by
  by_cases hy : y = 0
  · subst hy
    rw [SourceModelData.kernel_mk, SourceModelData.kernel_mk,
      ite_eq_left (show v = 0 + v by simp), ite_eq_left (show (0 : M.V) = 0 from rfl)]
  · have h1 : v ≠ y + v := by
      intro h
      apply hy
      have h2 := congrArg (fun w : M.V => w - v) h
      simpa using h2.symm
    have h2 : ¬ ((0 : M.V) = y) := fun h => hy h.symm
    rw [SourceModelData.kernel_mk, SourceModelData.kernel_mk, ite_eq_right h1, ite_eq_right h2]
    congr 1
    rw [SourceNormData.dist, SourceNormData.dist]
    congr 1
    have hvec : v - (y + v) = 0 - y := by
      funext i
      simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply]
      ring
    rw [hvec]

/-- Summability of the incident series at every vertex, from summability at the origin. -/
theorem SourceModelData.summable_kernel_of_base (M : SourceModelData)
    (h0 : Summable fun x : M.V => M.kernel s((0 : M.V), x)) (v : M.V) :
    Summable fun x : M.V => M.kernel s(v, x) := by
  have hbase : Summable fun y : M.V => M.kernel s(v, (latticeAddRight M v) y) :=
    h0.congr fun y => (SourceModelData.kernel_add_right M v y).symm
  exact (latticeAddRight M v).summable_iff.1 hbase

/-- **The incident series has the same total at every vertex.** -/
theorem SourceModelData.tsum_kernel_const (M : SourceModelData) (v : M.V) :
    ∑' x : M.V, M.kernel s(v, x) = ∑' y : M.V, M.kernel s(0, y) := by
  rw [← (latticeAddRight M v).tsum_eq (fun x : M.V => M.kernel s(v, x))]
  exact tsum_congr fun y => SourceModelData.kernel_add_right M v y

/-- **The cluster-tail adaptive KL bound at any `SourceModelData`, from summability at the origin
alone.**  `hJpos` is absent (the loop `{v,v}` has weight `0` and `SourceModelData.kernel_pos_fails`
shows the production hypothesis is unsatisfiable here), and the normalization `hA` is the proved
`tsum_kernel_const` at the explicit total `A = ∑'_x M.kernel {0,x}`. -/
theorem SourceModelData.kernel_clusterTail_of_base (M : SourceModelData) [NeZero M.d]
    (h0 : Summable fun x : M.V => M.kernel s((0 : M.V), x))
    {β₁ β₂ : ℝ≥0} (hβ₁ : 0 < (β₁ : ℝ)) (hβ : β₁ ≤ β₂) {n : ℕ} (hn : 1 ≤ n)
    (root : M.V) (k : ℕ) :
    ENNReal.ofReal (klStream (LRP.ClusterReplay.replayTree
      LRP.ClusterReveal.lftSym LRP.ClusterReveal.rgtSym n root) M.kernel M.kernel_nonneg
        β₁ β₂ k) ≤
      ENNReal.ofReal (((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 / (2 * (β₁ : ℝ))) *
        ENNReal.ofReal (∑' y : M.V, M.kernel s((0 : M.V), y)) *
        ∑ j ∈ Finset.Icc 1 n,
          PercLib.CriticalLRP.longRangeMeasure M.kernel M.kernel_nonneg β₁
            {ω : PercLib.CriticalLRP.Config M.V |
              (j : ℝ≥0∞) ≤ min (n : ℝ≥0∞) (PercLib.CriticalLRP.clusterVol ω root)} :=
  SourceModelData.kernel_clusterTail M (fun v => SourceModelData.summable_kernel_of_base M h0 v)
    (fun v => SourceModelData.tsum_kernel_const M v) hβ₁ hβ hn root k

#print axioms SourceModelData.kernel_add_right
#print axioms SourceModelData.summable_kernel_of_base
#print axioms SourceModelData.tsum_kernel_const
#print axioms SourceModelData.kernel_clusterTail_of_base

/-! ## Non-vacuity: the production witness model in dimension one

The hypotheses `hsum` and `hA` of `SourceModelData.kernel_clusterTail` are not new assumptions about
the model: for a radial kernel in one dimension they are discharged outright.  For the production
witness `sourceModelWitness 1` (`d = 1`, `α = 1`, `ρ v = 2‖v‖∞`, `K r = r^{-2}/2`) the incident
weight at the origin is

  `M.kernel s(0, y) = (2 |y|)^{-2} / 2`   (`y : Fin 1 → ℤ`, and `0` at `y = 0`),

which is summable by comparison with `∑_{n : ℤ} |n|^{-2}`, and translation invariance of the
lattice gives the common total `A = ∑' x, M.kernel s(0, x)` at every vertex.  This is the
`α > 0`-summability of the source's one-arm weight in the concrete one-dimensional model, and it
makes the cluster-tail KL bound at the source kernel a closed statement. -/

namespace SourceWitness

open PercLib.CriticalLRP.Orchestration

attribute [local instance] finSub


theorem norm_toVec_eq (f : Fin W.d → ℝ) : ‖f‖ = |f base| := by
  refine le_antisymm ?_ (norm_le_pi_norm f base)
  refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 (fun i => ?_)
  rw [eq_base i]
  exact le_rfl

theorem symm_apply (n : ℤ) (i : Fin W.d) : oneEquiv.symm n i = n := rfl

/-- The kernel of the witness model, evaluated on its explicit profile. -/
theorem K_apply (r : ℝ) : W.K r = r ^ (-(1:ℝ) - 1) / ((1:ℝ) + 1) := by
  unfold W Witness.sourceModelWitness
  norm_num

theorem kernel_eq_zero_of_eq {a b : Fin W.d → ℤ} (h : a = b) : W.kernel s(a, b) = 0 := by
  rw [SourceModelData.kernel, radialSym_mk, ite_eq_left h]

theorem kernel_eq_K {a b : Fin W.d → ℤ} (h : a ≠ b) :
    W.kernel s(a, b) = W.K (W.S.dist a b) := by
  rw [SourceModelData.kernel, radialSym_mk, ite_eq_right h]

/-- The incident weight at the origin, at the `n`-th lattice point. -/
theorem kernel_base_coord (n : ℤ) :
    W.kernel s(0, oneEquiv.symm n)
      = (2 * |((n : ℤ) : ℝ)|) ^ (-(1:ℝ) - 1) / ((1:ℝ) + 1) := by
  by_cases hn : n = 0
  · subst hn
    rw [kernel_eq_zero_of_eq (show (0 : Fin W.d → ℤ) = oneEquiv.symm 0 from rfl)]
    simp only [Int.cast_zero, abs_zero, mul_zero]
    rw [Real.zero_rpow (by norm_num : (-(1:ℝ) - 1) ≠ 0)]
    norm_num
  · have hne : (0 : Fin W.d → ℤ) ≠ oneEquiv.symm n := by
      intro h
      apply hn
      have h2 := congrFun h base
      rw [symm_apply] at h2
      exact h2.symm
    rw [kernel_eq_K hne, K_apply]
    have hdist : W.S.dist 0 (oneEquiv.symm n) = 2 * |((n : ℤ) : ℝ)| := by
      rw [SourceNormData.dist]
      have hvec : toVec (0 - oneEquiv.symm n) = fun _ : Fin W.d => -(((n : ℤ)) : ℝ) := by
        funext i
        simp [toVec, symm_apply]
      rw [hvec]
      change 2 * ‖(fun _ : Fin W.d => -(((n : ℤ)) : ℝ))‖ = 2 * |((n : ℤ) : ℝ)|
      rw [norm_toVec_eq]
      simp
    rw [hdist]

/-- The coordinate series is summable (comparison with the `p`-series at `p = 2`). -/
theorem coord_summable :
    Summable fun n : ℤ => (2 * |((n : ℤ) : ℝ)|) ^ (-(1:ℝ) - 1) / ((1:ℝ) + 1) := by
  have h := (Real.summable_abs_int_rpow (b := (2:ℝ)) (by norm_num)).mul_left ((1:ℝ) / 8)
  refine h.congr (fun n => ?_)
  have h2 : (2 : ℝ) ^ (-(2:ℝ)) = 1 / 4 := by
    rw [show (-(2:ℝ)) = -((2:ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
      Real.rpow_natCast]
    norm_num
  have h3 : (-(1:ℝ) - 1) = -(2:ℝ) := by norm_num
  rw [h3, Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (abs_nonneg _), h2]
  ring

/-- **The one-arm weight of the witness model is summable over the lattice.** -/
theorem summable_base : Summable fun y : Fin W.d → ℤ => W.kernel s(0, y) := by
  refine (oneEquiv.symm.summable_iff (f := fun y : Fin W.d → ℤ => W.kernel s(0, y))).1 ?_
  exact coord_summable.congr (fun n => (kernel_base_coord n).symm)


/-- **Radiality: the incident weight is translation invariant.** -/
theorem kernel_add_right (v y : Fin W.d → ℤ) :
    W.kernel s(v, y + v) = W.kernel s(0, y) := by
  by_cases hy : y = 0
  · subst hy
    rw [kernel_eq_zero_of_eq (show v = 0 + v by simp)]
    rw [kernel_eq_zero_of_eq (show (0 : Fin W.d → ℤ) = 0 from rfl)]
  · have h1 : v ≠ y + v := by
      intro h
      apply hy
      have h2 := congrArg (fun w : Fin W.d → ℤ => w - v) h
      simpa using h2.symm
    rw [kernel_eq_K h1, kernel_eq_K (Ne.symm hy), K_apply, K_apply]
    have hdist : W.S.dist v (y + v) = W.S.dist 0 y := by
      rw [SourceNormData.dist, SourceNormData.dist]
      congr 1
      have hvec : v - (y + v) = 0 - y := by
        funext i
        simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply]
        ring
      rw [hvec]
    rw [hdist]

/-- Summability of every incident series, from summability at the origin. -/
theorem summable_kernel (v : Fin W.d → ℤ) : Summable fun x : Fin W.d → ℤ => W.kernel s(v, x) := by
  have hbase : Summable fun y : Fin W.d → ℤ => W.kernel s(v, (latticeAddRight W v) y) :=
    summable_base.congr fun y => (kernel_add_right v y).symm
  exact (latticeAddRight W v).summable_iff.1 hbase

/-- **The common total: the incident series has the same value at every vertex.** -/
theorem tsum_kernel_const (v : Fin W.d → ℤ) :
    ∑' x : Fin W.d → ℤ, W.kernel s(v, x)
      = ∑' y : Fin W.d → ℤ, W.kernel s(0, y) := by
  rw [← (latticeAddRight W v).tsum_eq (fun x : Fin W.d → ℤ => W.kernel s(v, x))]
  exact tsum_congr fun y => kernel_add_right v y

/-- **The one-arm total of the witness model is strictly positive.**  The nearest-neighbour point
contributes `1/8`, so the cluster-tail bound below is a genuine estimate and not `0 ≤ 0`. -/
theorem tsum_kernel_pos : 0 < ∑' y : Fin W.d → ℤ, W.kernel s((0 : Fin W.d → ℤ), y) := by
  have hpt : 0 < W.kernel s((0 : Fin W.d → ℤ), oneEquiv.symm 1) := by
    rw [kernel_base_coord 1]
    have h2 : (2 * |(((1 : ℤ)) : ℝ)|) ^ (-(1:ℝ) - 1) = 1 / 4 := by
      rw [show (-(1:ℝ) - 1) = -((2:ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
        Real.rpow_natCast]
      norm_num
    rw [h2]
    norm_num
  exact summable_base.tsum_pos (fun y => W.kernel_nonneg s((0 : Fin W.d → ℤ), y)) _ hpt

/-- **The cluster-tail adaptive KL bound at the concrete normalized source model.**  Every
hypothesis of `SourceModelData.kernel_clusterTail` is discharged: `hJpos` fails at the loop and is
not used, `hsum` is `summable_kernel`, and `hA` is `tsum_kernel_const` with the explicit total
`A = ∑' x, W.kernel s(0, x)`. -/
theorem W_kernel_clusterTail {β₁ β₂ : ℝ≥0} (hβ₁ : 0 < (β₁ : ℝ)) (hβ : β₁ ≤ β₂)
    {n : ℕ} (hn : 1 ≤ n) (root : Fin W.d → ℤ) (k : ℕ) :
    ENNReal.ofReal (klStream (LRP.ClusterReplay.replayTree
      LRP.ClusterReveal.lftSym LRP.ClusterReveal.rgtSym n root) W.kernel W.kernel_nonneg
        β₁ β₂ k) ≤
      ENNReal.ofReal (((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 / (2 * (β₁ : ℝ))) *
        ENNReal.ofReal (∑' y : Fin W.d → ℤ, W.kernel s(0, y)) *
        ∑ j ∈ Finset.Icc 1 n,
          PercLib.CriticalLRP.longRangeMeasure W.kernel W.kernel_nonneg β₁
            {ω : PercLib.CriticalLRP.Config (Fin W.d → ℤ) |
              (j : ℝ≥0∞) ≤ min (n : ℝ≥0∞) (PercLib.CriticalLRP.clusterVol ω root)} := by
  haveI : NeZero W.d := ⟨by rw [W_d]; exact Nat.one_ne_zero⟩
  exact SourceModelData.kernel_clusterTail W (fun v => summable_kernel v)
    (fun v => tsum_kernel_const v) hβ₁ hβ hn root k

end SourceWitness

/-! ## Axiom audit -/

#print axioms bem_true_eq_zero_iff
#print axioms bem_false_pos
#print axioms bem_true_le_zero_iff
#print axioms condW_eq_zero_iff_of_nonneg
#print axioms pMass_eq_zero_iff_of_nonneg
#print axioms klStream_eq_chain_of_nonneg
#print axioms bkl_openProb_le_min_of_nonneg
#print axioms klStream_le_budget_of_nonneg
#print axioms ofReal_klStream_le_revealment_of_nonneg
#print axioms ofReal_replay_klStream_le_clusterTail_of_nonneg
#print axioms SourceModelData.neZero_d
#print axioms SourceModelData.kernel_pos_fails
#print axioms SourceModelData.kernel_clusterTail
#print axioms SourceWitness.summable_base
#print axioms SourceWitness.summable_kernel
#print axioms SourceWitness.tsum_kernel_const
#print axioms SourceWitness.tsum_kernel_pos
#print axioms SourceWitness.W_kernel_clusterTail

end LRP.ClusterReplay.AdaptiveSequence.StreamKL
