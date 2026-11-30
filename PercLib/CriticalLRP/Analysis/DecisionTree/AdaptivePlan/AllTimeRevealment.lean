module

public import PercLib.CriticalLRP.Analysis.DecisionTree.AdaptivePlan.AllTimeRevealment.Defs

/-!
swarm `smx3cyraz`, member `m1`, direction (B).

# The all-time revealed weight: finite-horizon charges, the horizon supremum, and the real KL bound

## What this file does

The source (arXiv:2106.06400v3, pp16-19) states its comparison (3.1) with the *all-time*
revealed weight `∑_e J_e · Rev_β(T,e)`, `Rev_β(T,e) = P_β{T queries e at some time}`, while every
proved charging identity in the production tree is stated at a *finite horizon* `k`:

* `LRP.ClusterReplay.RevealmentCharge.charging_identity_edgeMeasure` and
  `tsum_stepEvent_eq_measure_iUnion_revSet` (step charges, `ℝ≥0∞`, all-time `k → ∞` on the left),
* `LRP.ClusterReplay.AdaptiveSequence.StreamKL.ofReal_budget_eq_tsum_revSet` (the word budget at
  depth `n` equals the `J`-weighted measure of the depth-`n` revealment sets `RevSet T n e`),
* `LRP.ClusterReplay.AdaptiveSequence.StreamKL.ofReal_klStream_le_revealment_of_nonneg` (the
  finite-depth KL bound by that same finite-horizon sum, with **no** positivity hypothesis on `J`).

This module supplies the missing conversion from the horizon-indexed family to the source's
single all-time quantity `revealedWeight` (`Defs.lean`):

* `revSet_subset_allTimeRevSet`, `monotone_revSet`, `measure_allTimeRevSet` — the all-time
  revealment set is the monotone union, and its `P_β`-measure is the supremum of the horizon
  measures (`Monotone.measure_iUnion`; no measurability or finiteness side condition);
* `ENNReal.iSup_tsum_of_monotone` — the lattice fact that `⨆` over the horizon passes through a
  `tsum` *when the family is monotone in the horizon* (finitely many suprema are represented by a
  single horizon via `max`; this is exactly why the interchange needs monotonicity and why the
  analogous interchange for a general family would be false);
* `iSup_revWeight_eq_revealedWeight` and `iSup_ofReal_budget_eq_revealedWeight` — **the finite
  budgets have supremum exactly the all-time revealed weight**: nothing is lost or silently
  truncated when the horizon goes to infinity;
* `revealedWeight_eq_iSup_finset` — doubly truncating (a finite horizon *and* a finite edge set)
  still yields the all-time weight as a supremum: the extended case is the limit of finite windows,
  so no term is silently lost;
* `revWeight_le_revealedWeight`, `ofReal_budget_le_revealedWeight`,
  `budget_le_of_revealedWeight_le`, `budget_le_revealedWeight_toReal`,
  `revealedWeight_toReal` — the real/`ℝ≥0∞` conversions, with the `toReal` forms guarded by
  `revealedWeight ≠ ⊤` (unguarded, `ENNReal.toReal ⊤ = 0` would make the statement false; this is
  the same obstruction as `Revealment/AllTimeObstruction.lean`);
* `revTerm_ne_top`, `revealedWeight_ne_top_of_tsum_J_ne_top` — the extended case cannot be reached
  by a single edge (every summand is finite for the probability law `longRangeMeasure`), so `⊤` is
  a genuinely infinite-edge phenomenon; a finite total `∑_e J_e` bounds the revealed weight of
  every tree, and that is the only tree-free finiteness criterion claimed here;
* `transcript_eq_of_step_eq_none`, `allTimeRevSet_eq_revSet_of_haltsBy`,
  `revealedWeight_eq_revWeight_of_haltsBy` — if the tree halts by a *uniform* time `K`, the
  all-time set *is* the depth-`K` set, so the finite-horizon identity is exact (this is the only
  place where a halting hypothesis is used, and it is used to *identify* the limit, not to assume
  it exists);
* `iSup_ofReal_klStream_le_revealedWeight`, `klDiv_streamLaw_le_revealedWeight` — the
  depth-infinite KL bound in the source's shape with the **extended** RHS
  `|β₂-β₁|²/(2β₁) · revealedWeight`; unconditional, the `⊤` case being trivial;
* `klStream_le_of_revealedWeight_le`, `klDiv_streamLaw_le_of_revealedWeight_le` — the *finite*
  form: one scalar hypothesis `revealedWeight T J hJ β₁ ≤ ofReal R` (`R : ℝ`, `0 ≤ R`) gives the
  uniform real bound `klStream n ≤ c·R` at every depth and hence
  `klDiv ≤ ofReal (c·R)`;
* `two_mul_klCoeff_eq_sourceCoeff` — exact coefficient arithmetic: twice the KL-side coefficient
  `(β₂-β₁)²/(2β₁)` is the source's event-side coefficient `(β₂-β₁)²/min{β₁,β₂}` for `β₁ ≤ β₂`
  (the factor `2` is the two-point Pinsker factor supplied by
  `LRP.KLBern.abs_sub_le_of_klDiv_le`).

## Hypotheses actually used

* `NonRepeating T` — consumed through `freshAlong_of_nonRepeating` and
  `ofReal_budget_eq_tsum_revSet`; without it a repeated query would be charged twice.
* `hJ : ∀ e, 0 ≤ J e` — only nonnegativity. **No** strict positivity `∀ e, 0 < J e`: the source
  model has loop weight `0` (`NonnegKL.SourceModelData.kernel_pos_fails`), and zero-weight edges
  contribute no divergence and no charge.
* `0 < β₁`, `β₁ ≤ β₂` — the KL side is stated for ordered intensities. The source's
  `min{β₁,β₂}` appears only in the coefficient arithmetic: `two_mul_klCoeff_eq_sourceCoeff` for
  `β₁ ≤ β₂`, and `sourceCoeff_nonneg` for both orders.
* `revealedWeight T J hJ β₁ ≤ ofReal R` — the single finiteness input of the real form. It is a
  statement about the *all-time* revealed weight, not about the model's first moment: no
  inference from row-weight summability to a finite revealed weight is made or used here.

## What is *not* claimed here

* No event comparison `|P_{β₁}(A) - P_{β₂}(A)|² ≤ …` is asserted: that assembly is direction (A)
  and consumes `two_mul_klCoeff_eq_sourceCoeff` plus `LRP.KLBern.abs_sub_le_of_klDiv_le`.
* No critical-tail decay is claimed. `revealedWeight ≤ ofReal R` is *not* derived from anything
  about the model's incident totals; the cluster-tail identification
  `revealedWeight (replayTree …) ≤ A · ∑_{j≤n} P_β{j ≤ |K_root|}` is direction (C)'s statement,
  and it is an input here, never a consequence.
* The `ℝ≥0∞` form needs no summability hypothesis, so this module adds nothing to, and does not
  repair, `AllTimeObstruction.lean`: the obstruction is about moving `ofReal` through a `tsum` of
  *reals*, which the real form here avoids entirely by taking the real bound at each depth.
-/

set_option autoImplicit false
set_option linter.hashCommand false

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

/-! ## Two lattice facts for `ℝ≥0∞`: `⨆` against finite sums and against `tsum` -/

namespace ENNReal

/-- A finite sum of suprema of monotone `ℕ`-families is bounded by the supremum of the finite
sums.  Monotonicity is what lets one horizon (`max`) serve all indices of the finite set. -/
theorem sum_iSup_le_iSup_sum_of_monotone {ι : Type*} (s : Finset ι) (f : ℕ → ι → ℝ≥0∞)
    (hf : ∀ i, Monotone fun n => f n i) :
    ∑ i ∈ s, ⨆ n, f n i ≤ ⨆ n, ∑ i ∈ s, f n i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      rw [show (⨆ n, ∑ i ∈ insert a s, f n i) = ⨆ n, (f n a + ∑ i ∈ s, f n i)
        from iSup_congr fun n => Finset.sum_insert ha]
      calc (⨆ n, f n a) + ∑ i ∈ s, ⨆ n, f n i
          ≤ (⨆ n, f n a) + ⨆ n, ∑ i ∈ s, f n i := add_le_add_right ih _
        _ = ⨆ n, (f n a + ⨆ m, ∑ i ∈ s, f m i) := iSup_add (fun n => f n a)
        _ = ⨆ n, ⨆ m, (f n a + ∑ i ∈ s, f m i) := by simp_rw [add_iSup]
        _ ≤ ⨆ k, (f k a + ∑ i ∈ s, f k i) := by
            refine iSup_le fun n => iSup_le fun m => ?_
            refine le_trans (add_le_add (hf a (le_max_left n m))
              (Finset.sum_le_sum fun i _ => hf i (le_max_right n m))) ?_
            exact le_iSup (fun k => f k a + ∑ i ∈ s, f k i) (max n m)

/-- For a family monotone in the horizon, the supremum over horizons of the countable sums is the
countable sum of the suprema.  Without monotonicity the finite-sum step is false in general;
here it is exactly the `max` argument of `sum_iSup_le_iSup_sum_of_monotone`. -/
theorem iSup_tsum_of_monotone {κ : Type*} (f : ℕ → κ → ℝ≥0∞)
    (hf : ∀ i, Monotone fun n => f n i) :
    (⨆ n, ∑' i, f n i) = ∑' i, ⨆ n, f n i := by
  refine le_antisymm (iSup_le fun n => ENNReal.tsum_le_tsum fun i => le_iSup (fun n => f n i) n) ?_
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => le_trans (sum_iSup_le_iSup_sum_of_monotone s f hf) ?_
  exact iSup_mono fun n => ENNReal.sum_le_tsum s

/-- **Monotonicity cannot be dropped.**  For a general family the interchange of
`iSup_tsum_of_monotone` fails: the horizon-supremum of the single-atom masses is `1` while the
edge sum of the horizon-suprema is `⊤`.  (Any use of the interchange on the horizon family of
Revealed Weights therefore has to come from `revSet_mono`, not from general nonsense.) -/
theorem iSup_tsum_ne_tsum_iSup_general :
    (⨆ n : ℕ, ∑' i : ℕ, (if i = n then (1 : ℝ≥0∞) else 0)) ≠
      (∑' i : ℕ, ⨆ n : ℕ, (if i = n then (1 : ℝ≥0∞) else 0)) := by
  have h1 : ∀ n : ℕ, (∑' i : ℕ, (if i = n then (1 : ℝ≥0∞) else 0)) = 1 := fun _ => by simp
  have h2 : ∀ i : ℕ, (⨆ n : ℕ, (if i = n then (1 : ℝ≥0∞) else 0)) = 1 := fun i => by
    refine le_antisymm (iSup_le fun n => ?_) ?_
    · split_ifs <;> simp
    · exact le_trans (le_of_eq (by simp))
        (le_iSup (fun n : ℕ => (if i = n then (1 : ℝ≥0∞) else 0)) i)
  simp only [h1, h2]
  simp

end ENNReal

namespace LRP
namespace ClusterReplay
namespace AdaptiveSequence
namespace StreamKL

open LRP.Tree LRP.Window

variable {V : Type*} [Countable V]

/-! ## The all-time revealment set -/

omit [Countable V] in
/-- The depth-`k` revealment set sits inside the all-time one. -/
theorem revSet_subset_allTimeRevSet (T : DecisionTree (Sym2 V)) (k : ℕ) (e : Sym2 V) :
    RevSet T k e ⊆ allTimeRevSet T e :=
  fun _ hω => Set.mem_iUnion.2 ⟨k, hω⟩

omit [Countable V] in
/-- The revealment sets grow with the horizon. -/
theorem monotone_revSet (T : DecisionTree (Sym2 V)) (e : Sym2 V) :
    Monotone fun k => RevSet T k e :=
  fun _ _ h => revSet_mono T h e

omit [Countable V] in
/-- **Continuity from below for the revealment probability**: the `P_β`-measure of the all-time
revealment set is the supremum of the finite-horizon ones.  No measurability or finiteness of the
measure is needed: this is `Monotone.measure_iUnion` for an arbitrary measure. -/
theorem measure_allTimeRevSet (T : DecisionTree (Sym2 V)) (J : Sym2 V → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (β : ℝ≥0) (e : Sym2 V) :
    PercLib.CriticalLRP.longRangeMeasure J hJ β (allTimeRevSet T e)
      = ⨆ k : ℕ, PercLib.CriticalLRP.longRangeMeasure J hJ β (RevSet T k e) :=
  Monotone.measure_iUnion (monotone_revSet T e)

omit [Countable V] in
/-- Each finite-horizon Revealed Weight is at most the all-time revealed weight. -/
theorem revWeight_le_revealedWeight (T : DecisionTree (Sym2 V)) (J : Sym2 V → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (β : ℝ≥0) (k : ℕ) :
    (∑' e : Sym2 V, ENNReal.ofReal (J e) *
        PercLib.CriticalLRP.longRangeMeasure J hJ β (RevSet T k e)) ≤
      revealedWeight T J hJ β :=
  ENNReal.tsum_le_tsum fun e =>
    mul_le_mul_of_nonneg_left (measure_mono (revSet_subset_allTimeRevSet T k e)) zero_le

omit [Countable V] in
/-- **The finite-horizon Revealed Weights have supremum exactly the all-time revealed weight.**

This is the exact "no truncation" identity: passing the horizon to infinity and summing over the
(possibly infinite) edge set `Sym2 V` commute here *because* the revealment sets are nested, so the
supremum over the horizon can be taken over a single edge at a time. -/
theorem iSup_revWeight_eq_revealedWeight (T : DecisionTree (Sym2 V)) (J : Sym2 V → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (β : ℝ≥0) :
    (⨆ k : ℕ, ∑' e : Sym2 V, ENNReal.ofReal (J e) *
        PercLib.CriticalLRP.longRangeMeasure J hJ β (RevSet T k e))
      = revealedWeight T J hJ β := by
  rw [revealedWeight, ENNReal.iSup_tsum_of_monotone
    (f := fun k e => ENNReal.ofReal (J e) *
      PercLib.CriticalLRP.longRangeMeasure J hJ β (RevSet T k e))
    (fun e => fun _ _ h => mul_le_mul_of_nonneg_left (measure_mono (revSet_mono T h e)) zero_le)]
  exact tsum_congr fun e => by
    rw [measure_allTimeRevSet, ENNReal.mul_iSup]

omit [Countable V] in
/-- **The revealed weight is the supremum of its finite windows.**  Truncating both the horizon
*and* the edge set still recovers the all-time weight as a supremum: the extended case is the limit
of computable finite sums, so no truncation is silently applied and no term is lost.  (This is a
lattice statement about `revealedWeight`; it is *not* a substitute for a model estimate of a finite
window, which is what a cluster-tail bound has to supply.) -/
theorem revealedWeight_eq_iSup_finset (T : DecisionTree (Sym2 V)) (J : Sym2 V → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (β : ℝ≥0) :
    revealedWeight T J hJ β
      = ⨆ p : ℕ × Finset (Sym2 V),
          ∑ e ∈ p.2, ENNReal.ofReal (J e) *
            PercLib.CriticalLRP.longRangeMeasure J hJ β (RevSet T p.1 e) := by
  refine le_antisymm ?_ ?_
  · rw [← iSup_revWeight_eq_revealedWeight (T := T) (J := J) (hJ := hJ) (β := β)]
    refine iSup_le fun n => ?_
    rw [ENNReal.tsum_eq_iSup_sum]
    exact iSup_le fun s => le_iSup (fun p : ℕ × Finset (Sym2 V) =>
      ∑ e ∈ p.2, ENNReal.ofReal (J e) *
        PercLib.CriticalLRP.longRangeMeasure J hJ β (RevSet T p.1 e)) (n, s)
  · refine iSup_le fun p => ?_
    obtain ⟨n, s⟩ := p
    exact le_trans (ENNReal.sum_le_tsum s) (revWeight_le_revealedWeight T J hJ β n)

/-! ## The depth budgets against the all-time revealed weight -/

/-- The real word budget at depth `n` is at most the all-time revealed weight. -/
theorem ofReal_budget_le_revealedWeight {T : DecisionTree (Sym2 V)} (hNR : NonRepeating T)
    (J : Sym2 V → ℝ) (hJ : ∀ e, 0 ≤ J e) (β : ℝ≥0) (n : ℕ) :
    ENNReal.ofReal (budget T J hJ β n) ≤ revealedWeight T J hJ β := by
  rw [revealedWeight, ofReal_budget_eq_tsum_revSet hNR J hJ β n]
  exact ENNReal.tsum_le_tsum fun e =>
    mul_le_mul_of_nonneg_left (measure_mono (revSet_subset_allTimeRevSet T n e)) zero_le

/-- **The supremum of the depth budgets is the all-time revealed weight.** -/
theorem iSup_ofReal_budget_eq_revealedWeight {T : DecisionTree (Sym2 V)} (hNR : NonRepeating T)
    (J : Sym2 V → ℝ) (hJ : ∀ e, 0 ≤ J e) (β : ℝ≥0) :
    (⨆ n : ℕ, ENNReal.ofReal (budget T J hJ β n)) = revealedWeight T J hJ β := by
  rw [← iSup_revWeight_eq_revealedWeight (T := T) (J := J) (hJ := hJ) (β := β)]
  exact iSup_congr fun n => ofReal_budget_eq_tsum_revSet hNR J hJ β n

/-- **The uniform real budget bound.**  A finite all-time revealed weight `R` bounds every depth
budget by the same real number; the hypothesis is on the all-time weight, so nothing here assumes
that the budgets stabilise. -/
theorem budget_le_of_revealedWeight_le {T : DecisionTree (Sym2 V)} (hNR : NonRepeating T)
    (J : Sym2 V → ℝ) (hJ : ∀ e, 0 ≤ J e) {β : ℝ≥0} {R : ℝ} (hR : 0 ≤ R)
    (h : revealedWeight T J hJ β ≤ ENNReal.ofReal R) (n : ℕ) :
    budget T J hJ β n ≤ R :=
  (ENNReal.ofReal_le_ofReal_iff hR).mp
    (le_trans (ofReal_budget_le_revealedWeight hNR J hJ β n) h)

/-- The depth budget against the real value of a *finite* all-time revealed weight.  The guard
`revealedWeight ≠ ⊤` is necessary: `ENNReal.toReal ⊤ = 0`. -/
theorem budget_le_revealedWeight_toReal {T : DecisionTree (Sym2 V)} (hNR : NonRepeating T)
    (J : Sym2 V → ℝ) (hJ : ∀ e, 0 ≤ J e) (β : ℝ≥0) (htop : revealedWeight T J hJ β ≠ ⊤)
    (n : ℕ) : budget T J hJ β n ≤ (revealedWeight T J hJ β).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal htop).mp (ofReal_budget_le_revealedWeight hNR J hJ β n)

omit [Countable V] in
/-- The `toReal` of the revealed weight is the real `J`-weighted sum of the all-time revealment
probabilities: exactly `∑_e J_e · P_β(⋃ k, RevSet T k e)` with the two `toReal`s moved inside the
`tsum` — legal because every term is finite (`rigid` probability measure, finite `J e`). -/
theorem revealedWeight_toReal (T : DecisionTree (Sym2 V)) (J : Sym2 V → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (β : ℝ≥0) :
    (revealedWeight T J hJ β).toReal
      = ∑' e : Sym2 V, J e *
          (PercLib.CriticalLRP.longRangeMeasure J hJ β (allTimeRevSet T e)).toReal := by
  rw [revealedWeight, ENNReal.tsum_toReal_eq (fun e => ?_)]
  · refine tsum_congr fun e => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hJ e)]
  · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)

/-- **The uniform real budget bound *is* the finite revealed weight.**  Conversely to
`budget_le_of_revealedWeight_le`: if one and the same real `R` bounds every depth budget, then the
all-time revealed weight is at most `ofReal R`.  So the scalar hypothesis of the real KL form is
neither stronger nor weaker than the uniform budget bound of
`StreamKLLimit.klDiv_streamLaw_le`: no summability of the real budget series and no monotone
convergence in `ℝ` is involved anywhere. -/
theorem revealedWeight_le_of_forall_budget_le {T : DecisionTree (Sym2 V)} (hNR : NonRepeating T)
    (J : Sym2 V → ℝ) (hJ : ∀ e, 0 ≤ J e) {β : ℝ≥0} {R : ℝ}
    (h : ∀ n : ℕ, budget T J hJ β n ≤ R) : revealedWeight T J hJ β ≤ ENNReal.ofReal R := by
  rw [← iSup_ofReal_budget_eq_revealedWeight hNR J hJ β]
  exact iSup_le fun n => ENNReal.ofReal_le_ofReal (h n)

omit [Countable V] in
/-- The revealed weight is at most the *total* edge weight: this is the only sufficient finiteness
criterion available without a tree-specific analysis.  It is a *sufficient* condition, not a
reduction of the source's comparison to row-weight summability: at criticality the long-range
kernel has `∑_e J_e = ⊤`, so the criterion is vacuous there and the tree-specific revealed weight is
the only usable quantity. -/
theorem revealedWeight_le_tsum_J (T : DecisionTree (Sym2 V)) (J : Sym2 V → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (β : ℝ≥0) :
    revealedWeight T J hJ β ≤ ∑' e : Sym2 V, ENNReal.ofReal (J e) := by
  refine ENNReal.tsum_le_tsum fun e => ?_
  calc ENNReal.ofReal (J e) *
        PercLib.CriticalLRP.longRangeMeasure J hJ β (allTimeRevSet T e)
      ≤ ENNReal.ofReal (J e) * 1 :=
        mul_le_mul_of_nonneg_left prob_le_one zero_le
    _ = ENNReal.ofReal (J e) := mul_one _

omit [Countable V] in
/-- **No single revealed edge can make the weight `⊤`**: `longRangeMeasure` is a probability law
and `J e` is a real, so every summand is finite.  The extended case is therefore reached only by
the divergence of the `J`-masses of the revealed edges, never by one edge. -/
theorem revTerm_ne_top (T : DecisionTree (Sym2 V)) (J : Sym2 V → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (β : ℝ≥0) (e : Sym2 V) :
    ENNReal.ofReal (J e) *
      PercLib.CriticalLRP.longRangeMeasure J hJ β (allTimeRevSet T e) ≠ ⊤ :=
  ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ne_top_of_le_ne_top (by simp : (1 : ℝ≥0∞) ≠ ⊤) prob_le_one)

omit [Countable V] in
/-- **A sufficient finiteness criterion for the real form.**  A finite total edge weight bounds the
revealed weight of *every* decision tree, hence discharges the scalar hypothesis
`revealedWeight ≤ ofReal R` of `klDiv_streamLaw_le_of_revealedWeight_le` uniformly in the tree.
The criterion is deliberately not claimed to hold at the critical long-range point, where the
total edge weight of the infinite lattice is `⊤`; there the tree-specific revealed weight is the
only usable quantity, and `revealedWeight_le_of_forall_budget_le` is the exact substitute. -/
theorem revealedWeight_ne_top_of_tsum_J_ne_top (T : DecisionTree (Sym2 V)) (J : Sym2 V → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (β : ℝ≥0)
    (hJfin : (∑' e : Sym2 V, ENNReal.ofReal (J e)) ≠ ⊤) :
    revealedWeight T J hJ β ≠ ⊤ :=
  ne_top_of_le_ne_top hJfin (revealedWeight_le_tsum_J T J hJ β)

/-! ## Sanity: an always-halting tree has zero revealed weight

A definition of the form `∑'_e J_e · P(⋃_k RevSet T k e)` is worthless if the revealment sets had
been defined vacuously; the lemmas below pin down the one class of trees where the answer is known
by computation, and show that the `tsum` is a sum of zeros rather than an unprovable limit. -/

omit [Countable V] in
/-- A tree that halts at every node queries nothing at any time. -/
theorem transcript_eq_nil_of_step_eq_none {T : DecisionTree (Sym2 V)} (hT : ∀ L, T.step L = none)
    (u : Sym2 V → Bool) (k : ℕ) : transcript T u k = [] := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have hs : T.step (transcript T u k) = none := by rw [ih]; exact hT _
      rw [transcript_succ_none T u k hs, ih]

omit [Countable V] in
/-- Its all-time revealment set is empty. -/
theorem allTimeRevSet_eq_empty_of_step_eq_none {T : DecisionTree (Sym2 V)}
    (hT : ∀ L, T.step L = none) (e : Sym2 V) : allTimeRevSet T e = ∅ := by
  ext ω
  simp only [allTimeRevSet, Set.mem_iUnion, LRP.ClusterReplay.RevealmentCharge.mem_revSet,
    transcript_eq_nil_of_step_eq_none hT, List.map_nil]
  simp

omit [Countable V] in
/-- Hence its revealed weight vanishes. -/
theorem revealedWeight_eq_zero_of_step_eq_none {T : DecisionTree (Sym2 V)}
    (hT : ∀ L, T.step L = none) (J : Sym2 V → ℝ) (hJ : ∀ e, 0 ≤ J e) (β : ℝ≥0) :
    revealedWeight T J hJ β = 0 := by
  simp [revealedWeight, allTimeRevSet_eq_empty_of_step_eq_none hT]

omit [Countable V] in
/-- The immediately halting tree: the concrete instance of the computation above. -/
theorem revealedWeight_halt (J : Sym2 V → ℝ) (hJ : ∀ e, 0 ≤ J e) (β : ℝ≥0) :
    revealedWeight (⟨fun _ => none⟩ : DecisionTree (Sym2 V)) J hJ β = 0 :=
  revealedWeight_eq_zero_of_step_eq_none (fun _ => rfl) J hJ β

omit [Countable V] in
/-- Once the tree has halted at time `K`, the transcript no longer changes. -/
theorem transcript_eq_of_step_eq_none {T : DecisionTree (Sym2 V)} {u : Sym2 V → Bool} {K : ℕ}
    (hK : T.step (transcript T u K) = none) {k : ℕ} (hk : K ≤ k) :
    transcript T u k = transcript T u K := by
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k _ ih =>
      have hs : T.step (transcript T u k) = none := by rw [ih]; exact hK
      rw [transcript_succ_none T u k hs, ih]

omit [Countable V] in
/-- **Uniform halting by `K` identifies the all-time revealment set with the depth-`K` one.** -/
theorem allTimeRevSet_eq_revSet_of_haltsBy (T : DecisionTree (Sym2 V)) {K : ℕ}
    (hK : ∀ ω : PercLib.CriticalLRP.Config V, T.step (transcript T (bitOf ω) K) = none)
    (e : Sym2 V) : allTimeRevSet T e = RevSet T K e := by
  refine Set.Subset.antisymm ?_ (revSet_subset_allTimeRevSet T K e)
  intro ω hω
  simp only [allTimeRevSet, Set.mem_iUnion] at hω
  obtain ⟨k, hk⟩ := hω
  rcases Nat.lt_or_ge k K with h | h
  · exact revSet_mono T h.le e hk
  · have hstab := transcript_eq_of_step_eq_none (u := bitOf ω) (hK ω) h
    simp only [LRP.ClusterReplay.RevealmentCharge.mem_revSet] at hk ⊢
    rwa [hstab] at hk

omit [Countable V] in
/-- If the tree halts by the uniform time `K`, the all-time revealed weight *is* the depth-`K`
Revealed Weight, so the finite-horizon identity is not an approximation. -/
theorem revealedWeight_eq_revWeight_of_haltsBy (T : DecisionTree (Sym2 V)) {K : ℕ}
    (hK : ∀ ω : PercLib.CriticalLRP.Config V, T.step (transcript T (bitOf ω) K) = none)
    (J : Sym2 V → ℝ) (hJ : ∀ e, 0 ≤ J e) (β : ℝ≥0) :
    revealedWeight T J hJ β
      = ∑' e : Sym2 V, ENNReal.ofReal (J e) *
          PercLib.CriticalLRP.longRangeMeasure J hJ β (RevSet T K e) := by
  rw [revealedWeight]
  exact tsum_congr fun e => by rw [allTimeRevSet_eq_revSet_of_haltsBy T hK e]

/-! ## The KL bound with the extended and with the finite RHS -/

/-- **The depth-`n` KL against the all-time revealed weight.**  The finite-horizon bound
`ofReal (klStream n) ≤ c · RevealedWeight(n)` of
`ofReal_klStream_le_revealment_of_nonneg` — which is the one built from the genuine step charges
`klStream_le_budget_of_nonneg` and the step-to-revealment conversion
`ofReal_budget_eq_tsum_revSet` — composed with the monotone-union bound. -/
theorem ofReal_klStream_le_revealedWeight {T : DecisionTree (Sym2 V)} (hNR : NonRepeating T)
    (J : Sym2 V → ℝ) (hJ : ∀ e, 0 ≤ J e) {β₁ β₂ : ℝ≥0} (hβ₁ : 0 < (β₁ : ℝ)) (hβ : β₁ ≤ β₂)
    (n : ℕ) :
    ENNReal.ofReal (klStream T J hJ β₁ β₂ n) ≤
      ENNReal.ofReal (((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 / (2 * (β₁ : ℝ))) *
        revealedWeight T J hJ β₁ :=
  le_trans (ofReal_klStream_le_revealment_of_nonneg T hNR J hJ hβ₁ hβ n)
    (mul_le_mul_of_nonneg_left (revWeight_le_revealedWeight T J hJ β₁ n) zero_le)

/-- The depth-infinite KL is bounded by the coefficient times the all-time revealed weight, with
the RHS in `ℝ≥0∞`: unconditional, the `⊤` case being trivial. -/
theorem iSup_ofReal_klStream_le_revealedWeight {T : DecisionTree (Sym2 V)} (hNR : NonRepeating T)
    (J : Sym2 V → ℝ) (hJ : ∀ e, 0 ≤ J e) {β₁ β₂ : ℝ≥0} (hβ₁ : 0 < (β₁ : ℝ))
    (hβ : β₁ ≤ β₂) :
    (⨆ n : ℕ, ENNReal.ofReal (klStream T J hJ β₁ β₂ n)) ≤
      ENNReal.ofReal (((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 / (2 * (β₁ : ℝ))) *
        revealedWeight T J hJ β₁ := by
  calc (⨆ n, ENNReal.ofReal (klStream T J hJ β₁ β₂ n))
      ≤ ⨆ n, ENNReal.ofReal (((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 / (2 * (β₁ : ℝ))) *
          (∑' e : Sym2 V, ENNReal.ofReal (J e) *
            PercLib.CriticalLRP.longRangeMeasure J hJ β₁ (RevSet T n e)) :=
        iSup_mono fun n => ofReal_klStream_le_revealment_of_nonneg T hNR J hJ hβ₁ hβ n
    _ = ENNReal.ofReal (((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 / (2 * (β₁ : ℝ))) *
          (⨆ n, ∑' e : Sym2 V, ENNReal.ofReal (J e) *
            PercLib.CriticalLRP.longRangeMeasure J hJ β₁ (RevSet T n e)) :=
        (ENNReal.mul_iSup _ _).symm
    _ = ENNReal.ofReal (((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 / (2 * (β₁ : ℝ))) *
          revealedWeight T J hJ β₁ := by
        rw [iSup_revWeight_eq_revealedWeight]

/-- **The depth-infinite KL bound in source shape with the extended RHS.**  The exact hypotheses
are `NonRepeating T`, `0 ≤ J`, `0 < β₁ ≤ β₂`; nothing about halting or about the finiteness of the
revealed weight is assumed. -/
theorem klDiv_streamLaw_le_revealedWeight {T : DecisionTree (Sym2 V)} (hNR : NonRepeating T)
    (J : Sym2 V → ℝ) (hJ : ∀ e, 0 ≤ J e) {β₁ β₂ : ℝ≥0} (hβ₁ : 0 < (β₁ : ℝ)) (hβ : β₁ ≤ β₂) :
    InformationTheory.klDiv
        (LRP.ClusterReplay.AdaptiveSequence.StreamLaw.streamLaw
          (PercLib.CriticalLRP.bernoulliEdgeProb J hJ β₁) T)
        (LRP.ClusterReplay.AdaptiveSequence.StreamLaw.streamLaw
          (PercLib.CriticalLRP.bernoulliEdgeProb J hJ β₂) T) ≤
      ENNReal.ofReal (((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 / (2 * (β₁ : ℝ))) *
        revealedWeight T J hJ β₁ := by
  have hβ₂ : 0 < (β₂ : ℝ) := lt_of_lt_of_le hβ₁ (by exact_mod_cast hβ)
  exact le_trans (LRP.ClusterReplay.AdaptiveSequence.StreamKLLimit.klDiv_streamLaw_le_iSup
      T (freshAlong_of_nonRepeating hNR) hβ₁ hβ₂)
    (iSup_ofReal_klStream_le_revealedWeight hNR J hJ hβ₁ hβ)

/-- **The uniform real bound at every depth** from a finite all-time revealed weight. -/
theorem klStream_le_of_revealedWeight_le {T : DecisionTree (Sym2 V)} (hNR : NonRepeating T)
    (J : Sym2 V → ℝ) (hJ : ∀ e, 0 ≤ J e) {β₁ β₂ : ℝ≥0} (hβ₁ : 0 < (β₁ : ℝ)) (hβ : β₁ ≤ β₂)
    {R : ℝ} (hR : 0 ≤ R) (h : revealedWeight T J hJ β₁ ≤ ENNReal.ofReal R) (n : ℕ) :
    klStream T J hJ β₁ β₂ n ≤ ((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 / (2 * (β₁ : ℝ)) * R := by
  have hc : (0 : ℝ) ≤ ((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 / (2 * (β₁ : ℝ)) := by positivity
  have h1 : ENNReal.ofReal (klStream T J hJ β₁ β₂ n) ≤
      ENNReal.ofReal (((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 / (2 * (β₁ : ℝ)) * R) := by
    calc ENNReal.ofReal (klStream T J hJ β₁ β₂ n)
        ≤ ENNReal.ofReal (((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 / (2 * (β₁ : ℝ))) *
            revealedWeight T J hJ β₁ := ofReal_klStream_le_revealedWeight hNR J hJ hβ₁ hβ n
      _ ≤ ENNReal.ofReal (((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 / (2 * (β₁ : ℝ))) *
            ENNReal.ofReal R := mul_le_mul_of_nonneg_left h zero_le
      _ = ENNReal.ofReal (((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 / (2 * (β₁ : ℝ)) * R) :=
            (ENNReal.ofReal_mul hc).symm
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc hR)).mp h1

/-- **The depth-infinite KL bound from a finite all-time revealed weight.**  The real number `R`
is the single finiteness input; the conclusion has the exact source coefficient
`(β₂-β₁)²/(2β₁)`, half the event-side constant of display (3.1). -/
theorem klDiv_streamLaw_le_of_revealedWeight_le {T : DecisionTree (Sym2 V)}
    (hNR : NonRepeating T) (J : Sym2 V → ℝ) (hJ : ∀ e, 0 ≤ J e) {β₁ β₂ : ℝ≥0}
    (hβ₁ : 0 < (β₁ : ℝ)) (hβ : β₁ ≤ β₂) {R : ℝ} (hR : 0 ≤ R)
    (h : revealedWeight T J hJ β₁ ≤ ENNReal.ofReal R) :
    InformationTheory.klDiv
        (LRP.ClusterReplay.AdaptiveSequence.StreamLaw.streamLaw
          (PercLib.CriticalLRP.bernoulliEdgeProb J hJ β₁) T)
        (LRP.ClusterReplay.AdaptiveSequence.StreamLaw.streamLaw
          (PercLib.CriticalLRP.bernoulliEdgeProb J hJ β₂) T) ≤
      ENNReal.ofReal (((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 / (2 * (β₁ : ℝ)) * R) := by
  have hβ₂ : 0 < (β₂ : ℝ) := lt_of_lt_of_le hβ₁ (by exact_mod_cast hβ)
  exact LRP.ClusterReplay.AdaptiveSequence.StreamKLLimit.klDiv_streamLaw_le
    T (freshAlong_of_nonRepeating hNR) hβ₁ hβ₂
    fun n => klStream_le_of_revealedWeight_le hNR J hJ hβ₁ hβ hR h n

/-! ## Exact coefficient arithmetic: the source's `min{β₁,β₂}` -/

/-- Twice the KL-side coefficient `(β₂-β₁)²/(2β₁)` is the source's event-side coefficient
`(β₂-β₁)²/min{β₁,β₂}` for ordered intensities.  The factor `2` is precisely the two-point Pinsker
factor of `LRP.KLBern.abs_sub_le_of_klDiv_le`, so direction (A) needs no further arithmetic. -/
theorem two_mul_klCoeff_eq_sourceCoeff {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ : β₁ ≤ β₂) :
    2 * ((β₂ - β₁) ^ 2 / (2 * β₁)) = (β₂ - β₁) ^ 2 / min β₁ β₂ := by
  have hβ₁' : β₁ ≠ 0 := ne_of_gt hβ₁
  rw [min_eq_left hβ]
  field_simp

/-- The KL-side coefficient is nonnegative. -/
theorem klCoeff_nonneg {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) :
    0 ≤ (β₂ - β₁) ^ 2 / (2 * β₁) := by
  positivity

/-- The source's event-side coefficient is nonnegative even without ordering the intensities. -/
theorem sourceCoeff_nonneg {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) :
    0 ≤ (β₂ - β₁) ^ 2 / min β₁ β₂ := by
  have hmin : 0 < min β₁ β₂ := lt_min hβ₁ hβ₂
  positivity

#print axioms ENNReal.sum_iSup_le_iSup_sum_of_monotone
#print axioms ENNReal.iSup_tsum_of_monotone
#print axioms ENNReal.iSup_tsum_ne_tsum_iSup_general
#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamKL.revSet_subset_allTimeRevSet
#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamKL.monotone_revSet
#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamKL.measure_allTimeRevSet
#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamKL.revWeight_le_revealedWeight
#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamKL.iSup_revWeight_eq_revealedWeight
#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamKL.revealedWeight_eq_iSup_finset
#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamKL.ofReal_budget_le_revealedWeight
#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamKL.iSup_ofReal_budget_eq_revealedWeight
#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamKL.budget_le_of_revealedWeight_le
#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamKL.budget_le_revealedWeight_toReal
#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamKL.revealedWeight_le_of_forall_budget_le
#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamKL.revealedWeight_le_tsum_J
#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamKL.revealedWeight_toReal
#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamKL.transcript_eq_nil_of_step_eq_none
#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamKL.allTimeRevSet_eq_empty_of_step_eq_none
#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamKL.revealedWeight_eq_zero_of_step_eq_none
#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamKL.revealedWeight_halt
#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamKL.revTerm_ne_top
#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamKL.revealedWeight_ne_top_of_tsum_J_ne_top
#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamKL.transcript_eq_of_step_eq_none
#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamKL.allTimeRevSet_eq_revSet_of_haltsBy
#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamKL.revealedWeight_eq_revWeight_of_haltsBy
#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamKL.ofReal_klStream_le_revealedWeight
#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamKL.iSup_ofReal_klStream_le_revealedWeight
#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamKL.klDiv_streamLaw_le_revealedWeight
#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamKL.klStream_le_of_revealedWeight_le
#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamKL.klDiv_streamLaw_le_of_revealedWeight_le
#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamKL.two_mul_klCoeff_eq_sourceCoeff
#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamKL.klCoeff_nonneg
#print axioms LRP.ClusterReplay.AdaptiveSequence.StreamKL.sourceCoeff_nonneg

end StreamKL
end AdaptiveSequence
end ClusterReplay
end LRP
