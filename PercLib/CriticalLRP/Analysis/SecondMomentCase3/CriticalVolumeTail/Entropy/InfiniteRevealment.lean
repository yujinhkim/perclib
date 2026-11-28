/-
Copyright (c) 2026 PercLib contributors. Released under Apache 2.0.

Integrated from the accepted Ultramath candidate `smx0r4i5b/m4`, based on production revision
`2c2a699aff2fc9af00cb912b0b58fb6d3e98bfb1`; all candidate proofs are preserved unchanged.

# The infinite-edge revealment budget in Tonelli form

Source: T. Hutchcroft, *On the derivation of mean-field percolation critical exponents from the
triangle condition* (arXiv:2106.06400), proof of Theorem 1.3, display (3.9):

> This decision tree can only query edges with at least one endpoint in `K`, and the edges
> queried by `T` all have endpoints in some set of size at most `n`.  Using the assumption
> that `∑_{e ∈ E^→_o} J_e = 1`, it follows that
> `∑_e J_e Rev_{β₁}(T,e) ≤ E_{β₁}[|K| ∧ n]`.

`CriticalVolumeTail/Entropy/Revealment.lean` proves this display for a *finite* edge type
(`[Fintype E]`), where the sum over edges is a `Finset` sum.  At the canonical model the edge
set `Sym2 V` is countably infinite and the display's sum is a genuine `tsum`.  This file
performs that lift independently of the finite proof.

Nothing here assumes finiteness of `E`, a global per-edge bound on `J`, a finite border-edge
set, almost-sure halting of an exploration, or finite support of a configuration.  The only
global weight input is the source's normalisation, stated as the per-vertex bound
`incWeight v ≤ A` (`A = ∑_{e ∈ E^→_o} J_e = 1` in the source).  The interchange between the
`tsum` over edges and the integral over configurations is *proved* by Tonelli
(`lintegral_tsum`), not assumed; the finite-box lift is the directed-supremum identity
`ENNReal.tsum_eq_iSup_sum`, again with no interchange hypothesis.
-/
module

public import PercLib.CriticalLRP.Analysis.SecondMomentCase3.CriticalVolumeTail.Entropy.Revealment
public import Mathlib.Data.Sym.Sym2
public import PercLib.Probability.Cylinder

/-!
# Infinite-edge revealment budgets: Tonelli form, examples and the divergence boundary

## What is proved here

* `incWeight`, `querWeight`, `incSet`: the incident weight of a vertex, the revealed weight of a
  possibly infinite queried edge set, and the intersection of an edge's endpoints with a finite
  vertex set, all as genuine `tsum`s / `Finset`s.
* `sum_incWeight`: the exact double count
  `∑_{v ∈ S} incWeight v = ∑'_e J_e * #(e ∩ S)`.
* `querWeight_le_sum_incWeight`: the exact *inhomogeneous* charging bound
  `∑_{e ∈ Q} J_e ≤ ∑_{v ∈ S} incWeight v` for any queried set `Q` all of whose edges are
  incident to the finite set `S`.  No finiteness of `Q` and no hypothesis on the weights is
  used.
* `querWeight_le_card_mul`: the homogeneous form `∑_{e ∈ Q} J_e ≤ A · #S`.
* `querWeight_eq_iSup_sum`, `querWeight_le_of_forall_finset_sum`: the infinite revealment sum is
  the directed supremum of its finite-box partial sums, so a bound proved for every finite edge
  set holds for the infinite sum.  This is the precise sense in which the finite-graph estimate
  lifts; there is no `tsum`/limit interchange.
* `tsum_revealment_eq_lintegral`: the identity
  `∑_e J_e · μ{e queried} = ∫⁻ ω, (queried weight) ∂μ`, by Tonelli for `ℝ≥0∞`
  (`lintegral_tsum`), for an arbitrary measure `μ` and an arbitrary (countable) edge type.
* `revealment_budget_lintegral`: the source's display in the form
  `∑_e J_e · Rev(e) ≤ A · E_μ[#S]`, from a measured finite discovered set `S ω`, the
  incidence hypothesis `hinc`, and the per-vertex bound `incWeight v ≤ A`.
* `revealment_budget_lintegral_inhom`: the same with the right-hand side
  `∫⁻ ω, ∑_{v ∈ S ω} incWeight v ∂μ`, i.e. with no homogeneity at all.
* `revealment_budget_lintegral_of_pointwise`: the extension under a measurable pointwise
  majorant `g` of `#S ω`; no measurability of `S ω` itself is needed.
* `revealment_budget_lintegral_le`: the fixed-`n` form `≤ A · n · μ univ`, and
  `revealment_budget_lintegral_prob` its probability-law form `≤ A · n`.
* `le_querWeight_of_exhaustive`, `querWeight_eq_top_of_forall_le`,
  `querWeight_eq_top_of_infinite`: the reverse double count and the divergence boundary.  If the
  incident weight is bounded below by `A ≠ 0` at every vertex (in particular if it is homogeneous)
  and the revealment is exhaustive on an *infinite* discovered set, the untruncated global
  revealment sum is `⊤`.  This is why the source's display is a statement at fixed `n` only.
* `incWeight_ofReal_eq_weightAt`: on a finite edge type the new `incWeight` is
  `ENNReal.ofReal` of the accepted finite `Revealment.weightAt`.
* `Sym2Model.IncidentBound`, `Sym2Model.incidentBound_iff`,
  `Sym2Model.canonical_revealment_budget`: the canonical `Sym2 V` instance of the budget from
  the source's per-vertex normalisation `∑_{e ∋ v} J_e ≤ A`.
* `StarExample`: an infinite edge set `ℕ` with finite incident weight `1` at its single vertex,
  where the charging bound is attained with equality, and a product Bernoulli(1/2)
  instantiation of the Tonelli budget in which the revealment sum equals `2⁻¹`.
* `MatchingExample`: a perfect matching of `ℕ` with unit weights; every vertex has incident
  weight `1`, yet the untruncated global revealment sum is `⊤`, and the incidence hypothesis of
  the charging bound is essential (`matching_incidence_needed`).

## What is *not* proved here

* No decision tree and no measurable pair `(Q, S)` for it at infinite `E` is constructed: the
  hypotheses `hQ`, `hS`, `hinc` are inputs.  Identifying them for the canonical greedy
  exploration is a separate task; this file must not be read as doing it.
* No full transcript law on `ℕ → Option Bool`, no projective limit and no almost-sure halting
  is claimed.  In particular `querWeight_eq_top_of_infinite` shows that the untruncated
  revealment sum has no reason to be finite; only the fixed-`n` budget is asserted.
* No critical exponent, susceptibility bound or `n^{-1/2}` tail is inferred.
-/

set_option autoImplicit false

@[expose] public section

open Finset MeasureTheory
open scoped ENNReal

namespace LRP
namespace Reveal
namespace Inf

variable {V E : Type*}

/-! ### Incident edge weight and queried edge weight as `tsum`s -/

/-- The total `J`-weight of the edges incident to `v`, as a sum over the whole edge type.
Under the source's normalisation `∑_{e ∈ E^→_o} J_e = 1` this is `1` at every vertex. -/
noncomputable def incWeight (lft rgt : E → V) (J : E → ℝ≥0∞) (v : V) : ℝ≥0∞ := by
  classical
  exact ∑' e, if Incident lft rgt e v then J e else 0

/-- The total `J`-weight of a set of edges.  For the queried set of a decision tree this is the
revealed weight of the tree at that configuration. -/
noncomputable def querWeight (J : E → ℝ≥0∞) (Q : Set E) : ℝ≥0∞ := by
  classical
  exact ∑' e, if e ∈ Q then J e else 0

/-- The vertices of the finite set `S` incident to the edge `e`. -/
noncomputable def incSet (lft rgt : E → V) (e : E) (S : Finset V) : Finset V := by
  classical
  exact S.filter (fun v => Incident lft rgt e v)

theorem mem_incSet {lft rgt : E → V} {e : E} {S : Finset V} {v : V} :
    v ∈ incSet lft rgt e S ↔ v ∈ S ∧ Incident lft rgt e v := by
  classical
  exact Finset.mem_filter

/-- A `Finset` sum of `tsum`s is a `tsum` of `Finset` sums.  Stated for `ℝ≥0∞`, where this is
unconditional: no summability and no interchange hypothesis. -/
theorem finset_tsum {β : Type*} (S : Finset β) (f : β → E → ℝ≥0∞) :
    ∑ v ∈ S, ∑' e, f v e = ∑' e, ∑ v ∈ S, f v e := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ih, ← ENNReal.tsum_add]
    exact tsum_congr fun e => (Finset.sum_insert (f := fun v => f v e) ha).symm

/-- The double count at the level of weights: the total incident weight of a finite vertex set
is the sum over edges of `J e` times the number of endpoints of `e` inside the set. -/
theorem sum_incWeight (lft rgt : E → V) (J : E → ℝ≥0∞) (S : Finset V) :
    ∑ v ∈ S, incWeight lft rgt J v
      = ∑' e, J e * ((incSet lft rgt e S).card : ℝ≥0∞) := by
  classical
  have hstep : ∀ e : E, (∑ v ∈ S, if Incident lft rgt e v then J e else 0)
      = J e * ((incSet lft rgt e S).card : ℝ≥0∞) := by
    intro e
    have hbit : (∑ v ∈ S, if Incident lft rgt e v then (1 : ℝ≥0∞) else 0)
        = ((incSet lft rgt e S).card : ℝ≥0∞) := by
      rw [show incSet lft rgt e S = S.filter (fun v => Incident lft rgt e v) from rfl,
        Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun v _ => by
        by_cases h : Incident lft rgt e v <;> simp [h]
    have hmul : (∑ v ∈ S, if Incident lft rgt e v then J e else 0)
        = ∑ v ∈ S, (if Incident lft rgt e v then (1 : ℝ≥0∞) else 0) * J e :=
      Finset.sum_congr rfl fun v _ => by
        by_cases h : Incident lft rgt e v <;> simp [h]
    rw [hmul, ← Finset.sum_mul, hbit, mul_comm]
  calc ∑ v ∈ S, incWeight lft rgt J v
      = ∑ v ∈ S, ∑' e, (if Incident lft rgt e v then J e else 0) := by
        simp only [incWeight]
    _ = ∑' e, ∑ v ∈ S, (if Incident lft rgt e v then J e else 0) :=
        finset_tsum S (fun v e => if Incident lft rgt e v then J e else 0)
    _ = ∑' e, J e * ((incSet lft rgt e S).card : ℝ≥0∞) := tsum_congr hstep

/-- An edge has at most two endpoints, so at most two vertices of a finite set are incident to
it. -/
theorem card_incSet_le_two (lft rgt : E → V) (e : E) (S : Finset V) :
    (incSet lft rgt e S).card ≤ 2 := by
  classical
  have hsub : incSet lft rgt e S ⊆ ({lft e, rgt e} : Finset V) := by
    intro v hv
    rw [mem_incSet] at hv
    rcases hv.2 with h | h <;> simp [h]
  calc (incSet lft rgt e S).card ≤ ({lft e, rgt e} : Finset V).card :=
        Finset.card_le_card hsub
    _ = (insert (lft e) {rgt e} : Finset V).card := rfl
    _ ≤ ({rgt e} : Finset V).card + 1 := Finset.card_insert_le _ _
    _ = 2 := by simp

/-! ### The charging bounds -/

/-- **The exact inhomogeneous charging bound.**  If every edge of a queried set `Q` has an
endpoint in the finite set `S`, then the revealed weight of `Q` is at most the total incident
weight of `S`.  No finiteness of `Q`, no bound on `J` and no homogeneity of the incident
weights is used. -/
theorem querWeight_le_sum_incWeight {lft rgt : E → V} {J : E → ℝ≥0∞} {S : Finset V}
    {Q : Set E} (hinc : ∀ e ∈ Q, ∃ v ∈ S, Incident lft rgt e v) :
    querWeight J Q ≤ ∑ v ∈ S, incWeight lft rgt J v := by
  classical
  have hle : querWeight J Q ≤ ∑' e, J e * ((incSet lft rgt e S).card : ℝ≥0∞) := by
    refine ENNReal.tsum_le_tsum fun e => ?_
    by_cases he : e ∈ Q
    · obtain ⟨v, hvS, hve⟩ := hinc e he
      have h1 : 0 < (incSet lft rgt e S).card :=
        Finset.card_pos.mpr ⟨v, mem_incSet.mpr ⟨hvS, hve⟩⟩
      have h2 : (1 : ℝ≥0∞) ≤ ((incSet lft rgt e S).card : ℝ≥0∞) := by
        exact_mod_cast h1
      rw [ite_eq_left he]
      calc J e = J e * 1 := (mul_one _).symm
        _ ≤ J e * ((incSet lft rgt e S).card : ℝ≥0∞) := by gcongr
    · rw [ite_eq_right he]
      exact bot_le
  rw [← sum_incWeight lft rgt J S] at hle
  exact hle

/-- **The infinite-volume charging bound.**  If every edge of a queried set `Q` — for instance
every edge queried by a decision tree — has an endpoint in the finite set `S`, and the total
incident weight of every vertex of `S` is at most `A`, then the total weight of the edges of `Q`
is at most `A · #S`.  No finiteness of `Q` is needed: the edges outside the incident sets of
`S` carry no weight of `Q`, and incidence is counted edge by edge. -/
theorem querWeight_le_card_mul {lft rgt : E → V} {J : E → ℝ≥0∞} {A : ℝ≥0∞}
    {S : Finset V} {Q : Set E} (hinc : ∀ e ∈ Q, ∃ v ∈ S, Incident lft rgt e v)
    (hA : ∀ v ∈ S, incWeight lft rgt J v ≤ A) :
    querWeight J Q ≤ A * (S.card : ℝ≥0∞) := by
  refine (querWeight_le_sum_incWeight (lft := lft) (rgt := rgt) hinc).trans ?_
  calc ∑ v ∈ S, incWeight lft rgt J v ≤ ∑ _v ∈ S, A := Finset.sum_le_sum hA
    _ = A * (S.card : ℝ≥0∞) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-! ### The lift from finite boxes to the infinite edge set -/

/-- The infinite revealment sum is the directed supremum of its finite-box partial sums.  This
is the precise sense in which the finite-graph budget lifts: no uniformity of the partial sums
and no `tsum`/limit interchange is assumed. -/
theorem querWeight_eq_iSup_sum (J : E → ℝ≥0∞) (Q : Set E) :
    querWeight J Q = ⨆ s : Finset E, ∑ e ∈ s, Q.indicator J e := by
  classical
  have hunf : querWeight J Q = ∑' e, Q.indicator J e := by
    rw [querWeight]
    exact tsum_congr fun e => by
      by_cases he : e ∈ Q
      · rw [Set.indicator_of_mem he, ite_eq_left he]
      · rw [Set.indicator_of_notMem he, ite_eq_right he]
  rw [hunf]
  exact ENNReal.tsum_eq_iSup_sum

/-- **A bound proved for every finite box holds for the infinite revealment sum.**  This is the
form in which a finite-graph revealment estimate transfers to the infinite volume: it is enough
that every finite partial sum of the revealed weight satisfies the bound. -/
theorem querWeight_le_of_forall_finset_sum {J : E → ℝ≥0∞} {Q : Set E} {C : ℝ≥0∞}
    (h : ∀ s : Finset E, ∑ e ∈ s, Q.indicator J e ≤ C) : querWeight J Q ≤ C := by
  rw [querWeight_eq_iSup_sum]
  exact iSup_le h

/-! ### The Tonelli form: revealment probabilities against a law -/

/-- The indicator of the event "the edge `e` is queried", as an `ℝ≥0∞`-valued function of the
configuration. -/
noncomputable def querInd {Ω : Type*} (Q : Ω → Set E) (e : E) : Ω → ℝ≥0∞ :=
  ({ω | e ∈ Q ω}).indicator fun _ => 1

theorem lintegral_querInd {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {Q : Ω → Set E}
    {e : E} (hQ : MeasurableSet {ω | e ∈ Q ω}) :
    ∫⁻ ω, querInd Q e ω ∂μ = μ {ω | e ∈ Q ω} := by
  rw [querInd, lintegral_indicator hQ (fun _ => (1 : ℝ≥0∞)), lintegral_const,
    Measure.restrict_apply_univ, one_mul]

/-- **Tonelli's identity for the revealment sum.**  The `J`-weighted sum of the revealment
probabilities is the integral of the revealed weight of the queried set.  The interchange is
proved by `lintegral_tsum`; no summability, finiteness of `E` or uniformity assumption enters. -/
theorem tsum_revealment_eq_lintegral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {J : E → ℝ≥0∞} [Countable E] (Q : Ω → Set E)
    (hQ : ∀ e : E, MeasurableSet {ω | e ∈ Q ω}) :
    ∑' e, J e * μ {ω | e ∈ Q ω} = ∫⁻ ω, querWeight J (Q ω) ∂μ := by
  classical
  have hmeas : ∀ e : E, Measurable (querInd Q e) :=
    fun e => Measurable.indicator measurable_const (hQ e)
  have hterm : ∀ e : E, J e * μ {ω | e ∈ Q ω} = ∫⁻ ω, J e * querInd Q e ω ∂μ := by
    intro e
    rw [lintegral_const_mul _ (hmeas e), lintegral_querInd μ (hQ e)]
  calc ∑' e, J e * μ {ω | e ∈ Q ω}
      = ∑' e, ∫⁻ ω, J e * querInd Q e ω ∂μ := tsum_congr hterm
    _ = ∫⁻ ω, ∑' e, J e * querInd Q e ω ∂μ :=
        (lintegral_tsum fun e => ((hmeas e).const_mul (J e)).aemeasurable).symm
    _ = ∫⁻ ω, querWeight J (Q ω) ∂μ := by
        refine lintegral_congr fun ω => ?_
        have h1 : ∀ e : E, J e * querInd Q e ω = (if e ∈ Q ω then J e else 0) := by
          intro e
          by_cases he : e ∈ Q ω
          · rw [querInd, Set.indicator_of_mem (show ω ∈ {ω | e ∈ Q ω} from he),
              ite_eq_left he, mul_one]
          · rw [querInd, Set.indicator_of_notMem (show ω ∉ {ω | e ∈ Q ω} from he),
              ite_eq_right he, mul_zero]
        rw [tsum_congr h1]
        simp only [querWeight]

/-- **The infinite-volume revealment budget in Tonelli form.**  For any measure `μ` on the
configuration space, any per-edge measurable "the tree queries `e`" event, and any measured
finite discovered set `S ω` all of whose vertices have incident weight at most `A`,

`∑_e J_e · μ{e queried} ≤ A · E_μ[#S]`.

The equality `∑_e J_e · μ{e queried} = E_μ[∑_{e queried} J_e]` is derived by `lintegral_tsum`
(Tonelli for `ℝ≥0∞`), not assumed; the pointwise bound is `querWeight_le_card_mul`. -/
theorem revealment_budget_lintegral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {lft rgt : E → V} {J : E → ℝ≥0∞} {A : ℝ≥0∞} [Countable E]
    (Q : Ω → Set E) (S : Ω → Finset V)
    (hQ : ∀ e : E, MeasurableSet {ω | e ∈ Q ω})
    (hS : Measurable fun ω => ((S ω).card : ℝ≥0∞))
    (hinc : ∀ ω, ∀ e ∈ Q ω, ∃ v ∈ S ω, Incident lft rgt e v)
    (hA : ∀ v : V, incWeight lft rgt J v ≤ A) :
    ∑' e, J e * μ {ω | e ∈ Q ω} ≤ A * ∫⁻ ω, ((S ω).card : ℝ≥0∞) ∂μ := by
  classical
  rw [tsum_revealment_eq_lintegral μ Q hQ]
  calc ∫⁻ ω, querWeight J (Q ω) ∂μ
      ≤ ∫⁻ ω, A * ((S ω).card : ℝ≥0∞) ∂μ :=
        lintegral_mono fun ω =>
          querWeight_le_card_mul (S := S ω) (Q := Q ω) (hinc ω) fun v _ => hA v
    _ = A * ∫⁻ ω, ((S ω).card : ℝ≥0∞) ∂μ := lintegral_const_mul A hS

/-- **The inhomogeneous Tonelli budget.**  With no hypothesis at all on the size of the
incident weights, the revealment sum is bounded by the integral of the total incident weight of
the discovered set.  This is the sharp exact form; a per-vertex bound `incWeight v ≤ A` is an
extra input used only to pass to `A · E[#S]`. -/
theorem revealment_budget_lintegral_inhom {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {lft rgt : E → V} {J : E → ℝ≥0∞} [Countable E]
    (Q : Ω → Set E) (S : Ω → Finset V)
    (hQ : ∀ e : E, MeasurableSet {ω | e ∈ Q ω})
    (hinc : ∀ ω, ∀ e ∈ Q ω, ∃ v ∈ S ω, Incident lft rgt e v) :
    ∑' e, J e * μ {ω | e ∈ Q ω}
      ≤ ∫⁻ ω, ∑ v ∈ S ω, incWeight lft rgt J v ∂μ := by
  classical
  rw [tsum_revealment_eq_lintegral μ Q hQ]
  exact lintegral_mono fun ω => querWeight_le_sum_incWeight (lft := lft) (rgt := rgt) (hinc ω)

/-- **The usable form of the infinite-volume budget.**  It is enough that the size of the
discovered set is pointwise dominated by a measurable `g`; then the revealment sum is at most
`E_μ[A · g]`.  No measurability of the discovered set `S ω` itself — and hence no measurability
of a dark cluster-volume statistic — is needed.  In the application `g ω = |K_0| ∧ n`, whose
`∫⁻` is the source's `∑_{k ≤ n} P(|K| ≥ k)` by the layer cake. -/
theorem revealment_budget_lintegral_of_pointwise {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {lft rgt : E → V} {J : E → ℝ≥0∞} {A : ℝ≥0∞} [Countable E]
    (Q : Ω → Set E) (S : Ω → Finset V) (g : Ω → ℝ≥0∞)
    (hQ : ∀ e : E, MeasurableSet {ω | e ∈ Q ω})
    (hinc : ∀ ω, ∀ e ∈ Q ω, ∃ v ∈ S ω, Incident lft rgt e v)
    (hA : ∀ v : V, incWeight lft rgt J v ≤ A)
    (hle : ∀ ω, ((S ω).card : ℝ≥0∞) ≤ g ω) :
    ∑' e, J e * μ {ω | e ∈ Q ω} ≤ ∫⁻ ω, A * g ω ∂μ := by
  classical
  rw [tsum_revealment_eq_lintegral μ Q hQ]
  calc ∫⁻ ω, querWeight J (Q ω) ∂μ
      ≤ ∫⁻ ω, A * ((S ω).card : ℝ≥0∞) ∂μ :=
        lintegral_mono fun ω =>
          querWeight_le_card_mul (S := S ω) (Q := Q ω) (hinc ω) fun v _ => hA v
    _ ≤ ∫⁻ ω, A * g ω ∂μ := lintegral_mono fun ω => mul_le_mul_right (hle ω) A

/-- The truncated form: if the discovered set never has more than `n` vertices then the
revealment sum is at most `A · n · μ univ`. -/
theorem revealment_budget_lintegral_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {lft rgt : E → V} {J : E → ℝ≥0∞} {A : ℝ≥0∞} [Countable E]
    (Q : Ω → Set E) (S : Ω → Finset V) {n : ℕ}
    (hQ : ∀ e : E, MeasurableSet {ω | e ∈ Q ω})
    (hS : Measurable fun ω => ((S ω).card : ℝ≥0∞))
    (hinc : ∀ ω, ∀ e ∈ Q ω, ∃ v ∈ S ω, Incident lft rgt e v)
    (hA : ∀ v : V, incWeight lft rgt J v ≤ A)
    (hn : ∀ ω, (S ω).card ≤ n) :
    ∑' e, J e * μ {ω | e ∈ Q ω} ≤ A * (n : ℝ≥0∞) * μ Set.univ := by
  classical
  refine (revealment_budget_lintegral μ Q S hQ hS hinc hA).trans ?_
  have hmono : ∫⁻ ω, ((S ω).card : ℝ≥0∞) ∂μ
      ≤ ∫⁻ _ω : Ω, (n : ℝ≥0∞) ∂μ :=
    lintegral_mono fun ω => Nat.cast_le.mpr (hn ω)
  rw [lintegral_const] at hmono
  calc A * ∫⁻ ω, ((S ω).card : ℝ≥0∞) ∂μ ≤ A * ((n : ℝ≥0∞) * μ Set.univ) :=
        mul_le_mul_right hmono A
    _ = A * (n : ℝ≥0∞) * μ Set.univ := by rw [mul_assoc]

/-- **The probability-law form of the fixed-`n` budget.**  For a probability law `μ` the
truncated budget reads `∑_e J_e · μ{e queried} ≤ A · n`, which is the crude form of the
source's display (with `A = 1` and `n` in place of `E[|K| ∧ n]`).  The sharper
`revealment_budget_lintegral` replaces `A · n` by `A · E_μ[#S]`. -/
theorem revealment_budget_lintegral_prob {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ]
    {lft rgt : E → V} {J : E → ℝ≥0∞} {A : ℝ≥0∞} [Countable E]
    (Q : Ω → Set E) (S : Ω → Finset V) {n : ℕ}
    (hQ : ∀ e : E, MeasurableSet {ω | e ∈ Q ω})
    (hS : Measurable fun ω => ((S ω).card : ℝ≥0∞))
    (hinc : ∀ ω, ∀ e ∈ Q ω, ∃ v ∈ S ω, Incident lft rgt e v)
    (hA : ∀ v : V, incWeight lft rgt J v ≤ A)
    (hn : ∀ ω, (S ω).card ≤ n) :
    ∑' e, J e * μ {ω | e ∈ Q ω} ≤ A * (n : ℝ≥0∞) := by
  refine (revealment_budget_lintegral_le μ Q S hQ hS hinc hA hn).trans ?_
  rw [measure_univ, mul_one]

/-! ### The reverse double count and the divergence boundary -/

/-- **The reverse double count.**  If the revealment is *exhaustive* on a finite vertex set `S`
— every edge incident to a vertex of `S` is queried — then the total incident weight of `S` is
at most twice the revealed weight, because each edge is counted by at most its two endpoints. -/
theorem le_querWeight_of_exhaustive {lft rgt : E → V} {J : E → ℝ≥0∞} {S : Finset V}
    {Q : Set E} (hexh : ∀ v ∈ S, ∀ e : E, Incident lft rgt e v → e ∈ Q) :
    ∑ v ∈ S, incWeight lft rgt J v ≤ 2 * querWeight J Q := by
  classical
  rw [sum_incWeight]
  have hb : ∀ e : E, J e * ((incSet lft rgt e S).card : ℝ≥0∞)
      ≤ 2 * (if e ∈ Q then J e else 0) := by
    intro e
    by_cases he : e ∈ Q
    · have hcard := card_incSet_le_two lft rgt e S
      have h2 : ((incSet lft rgt e S).card : ℝ≥0∞) ≤ 2 := by exact_mod_cast hcard
      rw [ite_eq_left he]
      calc J e * _ ≤ J e * 2 := by gcongr
        _ = 2 * J e := mul_comm _ _
    · have hempty : incSet lft rgt e S = ∅ := by
        refine Finset.eq_empty_iff_forall_notMem.mpr ?_
        intro v hv
        rw [mem_incSet] at hv
        exact he (hexh v hv.1 e hv.2)
      rw [ite_eq_right he, hempty]
      simp
  refine (ENNReal.tsum_le_tsum hb).trans ?_
  rw [ENNReal.tsum_mul_left]
  rfl

/-- **The divergence boundary, lower-bound form.**  If the incident weight is bounded below by a
nonzero constant `A` at every vertex and the revealment is exhaustive on an *infinite* discovered
set, then the revealed weight is `⊤`: the untruncated revealment sum diverges, even though the
one-vertex weight is finite.  The lower bound is uniform in the vertex but needs no upper bound
and no homogeneity. -/
theorem querWeight_eq_top_of_forall_le {lft rgt : E → V} {J : E → ℝ≥0∞} {A : ℝ≥0∞}
    (hA0 : A ≠ 0) (hAh : ∀ v : V, A ≤ incWeight lft rgt J v)
    {S : Set V} (hS : S.Infinite) {Q : Set E}
    (hexh : ∀ v ∈ S, ∀ e : E, Incident lft rgt e v → e ∈ Q) :
    querWeight J Q = ⊤ := by
  classical
  have hN : ∀ N : ℕ, A * (N : ℝ≥0∞) ≤ 2 * querWeight J Q := by
    intro N
    obtain ⟨t, htS, hcard⟩ := hS.exists_subset_card_eq N
    have hexh' : ∀ v ∈ t, ∀ e : E, Incident lft rgt e v → e ∈ Q :=
      fun v hv => hexh v (htS hv)
    have h := le_querWeight_of_exhaustive (lft := lft) (rgt := rgt) (J := J) hexh'
    have hsum : A * (N : ℝ≥0∞) ≤ ∑ v ∈ t, incWeight lft rgt J v := by
      have hconst : ∑ v ∈ t, A = A * (N : ℝ≥0∞) := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_comm]
      rw [← hconst]
      exact Finset.sum_le_sum fun v _ => hAh v
    exact hsum.trans h
  have hsup : (⊤ : ℝ≥0∞) ≤ 2 * querWeight J Q := by
    have h1 : (⨆ N : ℕ, A * (N : ℝ≥0∞)) = ⊤ := by
      rw [← ENNReal.mul_iSup, ENNReal.iSup_natCast, ENNReal.mul_top hA0]
    rw [← h1]
    exact iSup_le hN
  have h2top : 2 * querWeight J Q = ⊤ := top_le_iff.mp hsup
  rw [ENNReal.mul_eq_top] at h2top
  rcases h2top with ⟨-, hq⟩ | ⟨h2, -⟩
  · exact hq
  · exact absurd h2 (by simp)

/-- **The divergence boundary of the infinite-volume revealment sum.**  With a homogeneous
incident weight `A ≠ 0` and an exhaustive revealment of an *infinite* discovered set, the
revealed weight is `⊤`.  This is the form in which the source's normalisation
`∑_{e ∈ E^→_o} J_e = 1` enters: every vertex has the same incident weight `1`, yet the
untruncated revealment sum over an infinite discovered set is not finite.  This is why the
source's display is a statement at fixed `n`. -/
theorem querWeight_eq_top_of_infinite {lft rgt : E → V} {J : E → ℝ≥0∞} {A : ℝ≥0∞}
    (hA0 : A ≠ 0) (hAh : ∀ v : V, incWeight lft rgt J v = A)
    {S : Set V} (hS : S.Infinite) {Q : Set E}
    (hexh : ∀ v ∈ S, ∀ e : E, Incident lft rgt e v → e ∈ Q) :
    querWeight J Q = ⊤ :=
  querWeight_eq_top_of_forall_le hA0 (fun v => (hAh v).ge) hS hexh

/-! ### Compatibility with the accepted finite incident weight -/

/-- On a finite edge type the new infinite-volume `incWeight` is `ENNReal.ofReal` of the
accepted finite `Revealment.weightAt`.  So `incWeight` is a genuine extension of the finite
definition, not a redefinition of the budget's constant. -/
theorem incWeight_ofReal_eq_weightAt [Fintype E] [DecidableEq V] {lft rgt : E → V}
    {J : E → ℝ} (hJ : ∀ e, 0 ≤ J e) (v : V) :
    incWeight lft rgt (fun e => ENNReal.ofReal (J e)) v
      = ENNReal.ofReal (weightAt lft rgt J v) := by
  classical
  have hw : weightAt lft rgt J v = ∑ e : E, if Incident lft rgt e v then J e else 0 := by
    rw [weightAt, incFinset, Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases h : lft e = v ∨ rgt e = v
    · have h' : Incident lft rgt e v := h
      simp [h, h']
    · have h' : ¬ Incident lft rgt e v := h
      simp [h, h']
  have hnonneg : ∀ e ∈ (Finset.univ : Finset E),
      0 ≤ (if Incident lft rgt e v then J e else 0) := by
    intro e _
    by_cases h : Incident lft rgt e v <;> simp [h, hJ e]
  rw [hw, incWeight, tsum_fintype, ENNReal.ofReal_sum_of_nonneg hnonneg]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases h : Incident lft rgt e v <;> simp [h]

/-! ### The canonical `Sym2 V` model -/

namespace Sym2Model

/-- The source's incident-weight normalisation in the canonical model, where edges are
unordered pairs: the total kernel weight of the pairs containing `v` is at most `A`.  In the
long-range model this is the transitivity input `∑_{e ∈ E^→_o} J_e = A` (with `A = 1` in the
source).  It is an explicit hypothesis here, not constructed. -/
noncomputable def IncidentBound {W : Type*} (J : Sym2 W → ℝ≥0∞) (A : ℝ≥0∞) :
    Prop := by
  classical
  exact ∀ v : W, (∑' e : Sym2 W, if v ∈ e then J e else 0) ≤ A

/-- Any choice of endpoint maps representing `Sym2`-membership gives the same incident weight,
so `IncidentBound` is the same statement as the per-vertex bound on `incWeight`. -/
theorem incidentBound_iff {W : Type*} {J : Sym2 W → ℝ≥0∞} {A : ℝ≥0∞}
    (lft rgt : Sym2 W → W) (hend : ∀ (e : Sym2 W) (v : W), Incident lft rgt e v ↔ v ∈ e) :
    IncidentBound J A ↔ ∀ v : W, incWeight lft rgt J v ≤ A := by
  classical
  have h : ∀ v : W, incWeight lft rgt J v = ∑' e : Sym2 W, if v ∈ e then J e else 0 := by
    intro v
    simp only [incWeight]
    exact tsum_congr fun e => by simp only [hend e v]
  simp only [IncidentBound, h]

/-- **The canonical revealment budget.**  The Tonelli budget on the canonical edge type
`Sym2 V`, from the source's per-vertex normalisation.  The measurable queried set `Q` and the
measured finite discovered set `S` are inputs: this theorem does not construct the canonical
decision tree. -/
theorem canonical_revealment_budget {W Ω : Type*} [Countable W] [MeasurableSpace Ω]
    (J : Sym2 W → ℝ≥0∞) (lft rgt : Sym2 W → W)
    (hend : ∀ (e : Sym2 W) (v : W), Incident lft rgt e v ↔ v ∈ e)
    {A : ℝ≥0∞} (hA : IncidentBound J A)
    (μ : Measure Ω) (Q : Ω → Set (Sym2 W)) (S : Ω → Finset W)
    (hQ : ∀ e : Sym2 W, MeasurableSet {ω | e ∈ Q ω})
    (hS : Measurable fun ω => ((S ω).card : ℝ≥0∞))
    (hinc : ∀ ω, ∀ e ∈ Q ω, ∃ v ∈ S ω, Incident lft rgt e v) :
    ∑' e : Sym2 W, J e * μ {ω | e ∈ Q ω}
      ≤ A * ∫⁻ ω, ((S ω).card : ℝ≥0∞) ∂μ :=
  revealment_budget_lintegral (lft := lft) (rgt := rgt) (J := J) (A := A) μ Q S hQ hS hinc
    ((incidentBound_iff lft rgt hend).mp hA)

end Sym2Model

/-! ### Examples -/

/-! ### The star example: one vertex, infinitely many edges, finite incident weight -/

namespace StarExample

/-- Left endpoint of the `e`-th edge of the star. -/
def eLft : ℕ → Unit := fun _ => ()

/-- Right endpoint of the `e`-th edge of the star. -/
def eRgt : ℕ → Unit := fun _ => ()

/-- The `e`-th edge carries weight `(1/2)^{e+1}`. -/
noncomputable def eJ : ℕ → ℝ≥0∞ := fun e => (2⁻¹ : ℝ≥0∞) ^ (e + 1)

/-- The total weight of the star is `1`. -/
theorem tsum_eJ : (∑' e : ℕ, eJ e) = 1 := by
  have h : (∑' e : ℕ, eJ e) = ∑' e : ℕ, (2⁻¹ : ℝ≥0∞) ^ (e + 1) := rfl
  rw [h, ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- The single vertex of the star has incident weight `1`. -/
theorem star_incWeight (v : Unit) : incWeight eLft eRgt eJ v = 1 := by
  have h : ∀ e : ℕ, Incident eLft eRgt e v := fun _ => Or.inl rfl
  rw [incWeight]
  simp only [h, ite_true]
  exact tsum_eJ

/-- The cardinality of the discovered set `{()}` of the star example, as an `ℝ≥0∞`. -/
noncomputable def starCard : ℝ≥0∞ := (({()} : Finset Unit).card : ℝ≥0∞)

/-- That cardinality is `1`. -/
theorem starCard_eq : starCard = 1 := by simp [starCard]

/-- The revealed weight of the full infinite edge set is `1`. -/
theorem star_querWeight : querWeight eJ (Set.univ : Set ℕ) = 1 := by
  rw [querWeight]
  simp only [Set.mem_univ, ite_true]
  exact tsum_eJ

/-- The charging bound is attained with equality: an infinite queried set and one discovered
vertex give `1 ≤ 1 · 1`. -/
theorem star_charge_eq : querWeight eJ (Set.univ : Set ℕ) = (1 : ℝ≥0∞) * starCard := by
  rw [star_querWeight, starCard_eq, mul_one]

/-- The homogeneous Bernoulli(1/2) law on the edge set `ℕ` of the star. -/
noncomputable abbrev pStar : Measure (Set ℕ) :=
  PercLib.Probability.prodBernoulli fun _ : ℕ =>
    (⟨1/2, by norm_num, by norm_num⟩ : unitInterval)

/-- Each edge of the star is open with probability `1/2`. -/
theorem pStar_mem (e : ℕ) : pStar {ω : Set ℕ | e ∈ ω} = 2⁻¹ := by
  rw [pStar, PercLib.Probability.prodBernoulli_setOf_mem]
  have hq : unitInterval.toNNReal (⟨1/2, by norm_num, by norm_num⟩ : unitInterval) = 2⁻¹ :=
    NNReal.eq (by norm_num [unitInterval.toNNReal]; rfl)
  rw [hq]
  simp [ENNReal.coe_inv two_ne_zero]

/-- The Tonelli budget instantiated at the star with the product Bernoulli law. -/
theorem star_tonelli_budget :
    ∑' e : ℕ, eJ e * pStar {ω : Set ℕ | e ∈ ω}
      ≤ (1 : ℝ≥0∞) * ∫⁻ _ω : Set ℕ, starCard ∂pStar := by
  refine revealment_budget_lintegral (μ := pStar) (lft := eLft) (rgt := eRgt) (J := eJ)
    (A := 1) (Q := fun ω => ω) (S := fun _ => {()}) ?_ ?_ ?_ ?_
  · intro e
    exact measurableSet_mem e
  · exact measurable_const
  · intro ω e _
    exact ⟨(), Finset.mem_singleton_self (), Or.inl rfl⟩
  · intro v
    exact le_of_eq (star_incWeight v)

/-- The revealment sum of the example equals `1/2`. -/
theorem star_tonelli_lhs :
    ∑' e : ℕ, eJ e * pStar {ω : Set ℕ | e ∈ ω} = 2⁻¹ := by
  have h : ∀ e : ℕ, pStar {ω : Set ℕ | e ∈ ω} = 2⁻¹ := pStar_mem
  simp only [h]
  rw [ENNReal.tsum_mul_right, tsum_eJ, one_mul]

/-- The right-hand side of the example equals `1`. -/
theorem star_tonelli_rhs : (1 : ℝ≥0∞) * ∫⁻ _ω : Set ℕ, starCard ∂pStar = 1 := by
  rw [lintegral_const, measure_univ, starCard_eq]
  simp

/-- **The non-vacuous Tonelli example**: on the star, with the product Bernoulli(1/2) law on the
infinite edge set and the revealed set equal to the set of open edges, the budget reads
`1/2 ≤ 1`, and both sides are computed exactly. -/
theorem star_tonelli_example :
    (∑' e : ℕ, eJ e * pStar {ω : Set ℕ | e ∈ ω})
        ≤ (1 : ℝ≥0∞) * ∫⁻ _ω : Set ℕ, starCard ∂pStar
      ∧ (∑' e : ℕ, eJ e * pStar {ω : Set ℕ | e ∈ ω}) = 2⁻¹
      ∧ (1 : ℝ≥0∞) * ∫⁻ _ω : Set ℕ, starCard ∂pStar = 1 :=
  ⟨star_tonelli_budget, star_tonelli_lhs, star_tonelli_rhs⟩

end StarExample

/-! ### The perfect-matching example: unit incident weights and divergent global revealment -/

namespace MatchingExample

/-- Left endpoint of the `e`-th matching edge. -/
def mLft : ℕ → ℕ := fun e => 2 * e

/-- Right endpoint of the `e`-th matching edge. -/
def mRgt : ℕ → ℕ := fun e => 2 * e + 1

/-- Every edge of the matching has unit weight. -/
def mJ : ℕ → ℝ≥0∞ := fun _ => 1

/-- The edges of the matching are the only edges incident to a vertex, and `e` is incident to `v`
exactly when `e = v / 2`. -/
theorem matching_incident_iff (e v : ℕ) : Incident mLft mRgt e v ↔ e = v / 2 := by
  unfold Incident mLft mRgt
  omega

/-- Every vertex has incident weight exactly `1`. -/
theorem matching_incWeight (v : ℕ) : incWeight mLft mRgt mJ v = 1 := by
  simp [incWeight, matching_incident_iff, mJ]

/-- **The divergence boundary, concretely**: the untruncated revealment of the full matching is
`⊤` although every vertex has incident weight `1`. -/
theorem matching_querWeight_top : querWeight mJ (Set.univ : Set ℕ) = ⊤ := by
  refine querWeight_eq_top_of_infinite (lft := mLft) (rgt := mRgt) (J := mJ) (A := 1)
    (by norm_num) (fun v => matching_incWeight v) (S := Set.univ) Set.infinite_univ
    (Q := Set.univ) ?_
  intro v _ e _
  exact Set.mem_univ e

/-- The two halves of the matching example: unit incident weight at every vertex, and a
divergent untruncated global revealment sum. -/
theorem matching_boundary :
    (∀ v : ℕ, incWeight mLft mRgt mJ v = 1)
      ∧ querWeight mJ (Set.univ : Set ℕ) = ⊤ :=
  ⟨fun v => matching_incWeight v, matching_querWeight_top⟩

/-- **The incidence hypothesis cannot be dropped.**  In the matching, the per-vertex bound
`incWeight v ≤ 1` holds and the discovered set `{0}` has one vertex, but the queried set of all
edges is not incident to `{0}` and the conclusion of the charging bound fails (`⊤ ≤ 1`).  So
`hinc` in `querWeight_le_card_mul` is an essential hypothesis, not a convenience. -/
theorem matching_incidence_needed :
    ¬ querWeight mJ (Set.univ : Set ℕ)
        ≤ (1 : ℝ≥0∞) * (({0} : Finset ℕ).card : ℝ≥0∞) := by
  rw [matching_querWeight_top]
  simp

end MatchingExample

end Inf
end Reveal
end LRP

namespace LRP
namespace Reveal
namespace Inf

set_option linter.hashCommand false

#print axioms sum_incWeight
#print axioms querWeight_le_sum_incWeight
#print axioms querWeight_le_card_mul
#print axioms querWeight_eq_iSup_sum
#print axioms tsum_revealment_eq_lintegral
#print axioms revealment_budget_lintegral
#print axioms revealment_budget_lintegral_inhom
#print axioms revealment_budget_lintegral_of_pointwise
#print axioms revealment_budget_lintegral_le
#print axioms revealment_budget_lintegral_prob
#print axioms le_querWeight_of_exhaustive
#print axioms querWeight_eq_top_of_forall_le
#print axioms querWeight_eq_top_of_infinite
#print axioms incWeight_ofReal_eq_weightAt
#print axioms Sym2Model.canonical_revealment_budget
#print axioms StarExample.tsum_eJ
#print axioms StarExample.star_charge_eq
#print axioms StarExample.star_tonelli_example
#print axioms MatchingExample.matching_boundary
#print axioms MatchingExample.matching_incidence_needed

end Inf
end Reveal
end LRP
