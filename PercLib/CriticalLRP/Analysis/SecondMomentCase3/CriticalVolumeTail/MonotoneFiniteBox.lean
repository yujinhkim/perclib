/-
Copyright (c) 2026 PercLib contributors. Released under Apache 2.0.

Integrated from the accepted Ultramath candidate `smx0piwjd/m3`, based on production revision
`7d4baf170e2d1566a297b1e87ae811a67b685096`; all candidate proofs are preserved unchanged.

# The finite-box two-intensity comparison under a *monotone* incident-weight bound

Source: T. Hutchcroft, *On the derivation of mean-field percolation critical exponents from the
triangle condition* (arXiv:2106.06400), Theorem 3.1 and the proof of Theorem 1.3; consumed in
Hutchcroft, *Critical long-range percolation I* (arXiv:2508.18807v1), Proposition I.4.15 Case 3
as the volume-tail input `P_{β_c}(|K| ≥ n) ⪯ n^{-1/2}`.

Production's finite-box comparison (`LRP.Reveal.finiteBox_comparison`,
`LRP.Reveal.finiteBox_comparison_greedy`, `LRP.Reveal.finiteBox_comparison_sharp`) assumes
*transitivity* of the finite weighted box in the exact form

  `hA : ∀ v : V, weightAt lft rgt J v = A`     (`weightAt v = ∑_{e ∋ v} J e`).

That is the hypothesis under which the source states `thm:DM_Chi` ("a transitive weighted graph
normalised so that `∑_{e ∈ E^→_o} J_e = 1`").  The revealment estimate
`∑_e J_e Rev_{β₁}(T,e) ≤ A ∑_{k ≤ n} P_{β₁}(|K| ≥ k)` uses it in one place only: to turn
`∑_{v ∈ disc} weightAt v` into `A · #disc` (`LRP.Reveal.charge`).

**The equality is not available at the canonical windows.**  The canonical two-intensity route
(`TwoIntensityWindow.lawTailAt_le_of_window`) feeds the finite-box comparison the induced finite
graph on a vertex window `F m` of `ℤ^d`.  There `weightAt` is the incident weight *inside the
window*, and a boundary vertex of the window has strictly fewer incident edges than an interior
one, so no constant `A` satisfies `∀ v, weightAt v = A` as soon as the window has a boundary
vertex with a neighbour inside the window.  The usable hypothesis is the inequality

  `hA : ∀ v : V, weightAt lft rgt J v ≤ A`     (`A` a bound on the incident weight),

which is *true* for induced windows: the window's incident edges form a subset of all the edges
incident to `v` in the ambient graph, and on a transitive ambient graph the latter sum is the
same number at every vertex.

This file proves the whole chain under the monotone hypothesis, with the source's constants:

* `charge_le` — double counting with `≤ A` in place of `= A`;
* `quer_sum_le_min_le` — the exploration charges at most `A · (|K| ∧ n)`;
* `revealment_budget_le`, `revealment_budget_stopped_le` — the revealment estimate (3.7);
* `finiteBox_comparison_of_sourceKL_le`, `finiteBox_comparison_greedy_le` — the finite-box
  comparison with the source's `4A/β₁` (the residual input is exactly the source's (3.7));
* `finiteBox_comparison_of_sourceKL_le_sharp`, `finiteBox_comparison_greedy_le_sharp` — the
  sharpened `A/β₁` coefficient.  As in production, every statement whose conclusion is strictly
  stronger carries the suffix `_sharp`; no source-constant statement is replaced.

`0 ≤ A` is *derived* here rather than assumed, since `A ≥ weightAt root ≥ 0` follows from the
monotone bound.  The last section is a non-vacuity witness for the relaxation: a three-vertex box
with one edge and one isolated vertex, where `weightAt` takes two distinct values (so the equality
hypothesis is *unsatisfiable* for every `A`) while `weightAt ≤ 1` holds, and where both residual
inputs of the comparison are discharged, giving the comparison unconditionally.
-/
module

public import PercLib.CriticalLRP.Analysis.SecondMomentCase3.CriticalVolumeTail.FiniteBoxEvent
public import PercLib.CriticalLRP.Analysis.RelativeEntropy.SharpFiniteBox
public import PercLib.CriticalLRP.Analysis.SecondMomentCase3.CriticalVolumeTail.Entropy.HaltedTail

/-!
# Finite-box two-intensity comparisons under `weightAt ≤ A`
-/

set_option autoImplicit false

@[expose] public section

open Finset

namespace LRP
namespace Reveal

/-! ## The monotone charging bound -/

section MonotoneCharge

variable {V E : Type*} [Fintype E] [DecidableEq V]
  {lft rgt : E → V} {J : E → ℝ} {A : ℝ}

/-- **Double counting with a monotone incident-weight bound.**  If every vertex has incident
edge weight at most `A`, then the `J`-weight of a set of edges each incident to `S` is at most
`A · #S`.  This is `LRP.Reveal.charge` with `= A` replaced by `≤ A`; the only use of the exact
value in that proof was `∑_{v ∈ S} weightAt v = A · #S`, which becomes an inequality. -/
theorem charge_le {S : Finset V} {Q : Finset E} (hJ : ∀ e, 0 ≤ J e)
    (hA : ∀ v, weightAt lft rgt J v ≤ A) (hinc : ∀ e ∈ Q, lft e ∈ S ∨ rgt e ∈ S) :
    ∑ e ∈ Q, J e ≤ A * S.card := by
  calc ∑ e ∈ Q, J e ≤ ∑ v ∈ S, weightAt lft rgt J v := sum_inc_le hJ hinc
    _ ≤ ∑ _v ∈ S, A := sum_le_sum fun v _ => hA v
    _ = A * S.card := by rw [sum_const, nsmul_eq_mul, mul_comm]

end MonotoneCharge

/-! ## The exploration charges at most `A · (|K| ∧ n)` -/

section MonotoneBudget

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {lft rgt : E → V} {J : E → ℝ} {A β : ℝ}

/-- **The pointwise charging bound under the monotone hypothesis.**
`∑_{e ∈ quer} J e ≤ A · (|K_root| ∧ n)`.  This is `LRP.Reveal.quer_sum_le_min` with the
homogeneity hypothesis weakened, and with `0 ≤ A` derived from the hypothesis instead of
assumed. -/
theorem quer_sum_le_min_le (hJ : ∀ e, 0 < J e)
    (hA : ∀ v, weightAt lft rgt J v ≤ A) {n : ℕ} (hn : 1 ≤ n) (ω : E → Bool) (root : V)
    (k : ℕ) :
    ∑ e ∈ quer lft rgt n ω root k, J e
      ≤ A * ((min (clusterF lft rgt ω root).card n : ℕ) : ℝ) := by
  have hJ0 : ∀ e, 0 ≤ J e := fun e => (hJ e).le
  have hA0 : 0 ≤ A := (weightAt_nonneg hJ0 root).trans (hA root)
  have h1 : ∑ e ∈ quer lft rgt n ω root k, J e ≤ A * (disc lft rgt n ω root k).card :=
    charge_le hJ0 hA (quer_incident hn k)
  have h2 : (disc lft rgt n ω root k).card ≤ (clusterF lft rgt ω root).card :=
    card_le_card (disc_subset_cluster hn k)
  have h3 : (disc lft rgt n ω root k).card ≤ min (clusterF lft rgt ω root).card n :=
    Nat.le_min.mpr ⟨h2, disc_card_le hn k⟩
  have h4 : ((disc lft rgt n ω root k).card : ℝ)
      ≤ ((min (clusterF lft rgt ω root).card n : ℕ) : ℝ) := by
    exact_mod_cast h3
  exact h1.trans (mul_le_mul_of_nonneg_left h4 hA0)

/-- **The revealment budget of the source's cluster exploration under the monotone hypothesis.**
For positive edge weights `J`, positive intensity `β`, and `weightAt ≤ A` at every vertex,

`∑_e J_e · Rev_β(T,e) ≤ A · ∑_{k=1}^{n} P_β(|K| ≥ k) = A · E_β[|K| ∧ n]`.

This is `LRP.Reveal.revealment_budget` with `= A` weakened to `≤ A`; that theorem is the only
place in the finite-box comparison where transitivity of the box is used. -/
theorem revealment_budget_le (hJ : ∀ e, 0 < J e) (hβ : 0 < β)
    (hA : ∀ v, weightAt lft rgt J v ≤ A) {n : ℕ} (hn : 1 ≤ n) (root : V) (k : ℕ) :
    ∑ e, J e * Rev lft rgt J β n root k e
      ≤ A * ∑ j ∈ Finset.Icc 1 n,
          evProb J β {ω : E → Bool | j ≤ (clusterF lft rgt ω root).card} := by
  classical
  have hmin := quer_sum_le_min_le (lft := lft) (rgt := rgt) (J := J) (A := A) hJ hA hn
  have hRev : ∀ e : E, Rev lft rgt J β n root k e
      = ∑ ω : E → Bool,
          (if e ∈ quer lft rgt n ω root k then confWeight J β ω else 0) := by
    intro e
    rw [Rev, evProb, sum_filter]
    refine sum_congr rfl fun ω _ => ?_
    by_cases h : e ∈ quer lft rgt n ω root k <;> simp [h]
  have hfib := sum_weight_mul_setsum (confWeight J β) J
    (fun ω : E → Bool => quer lft rgt n ω root k)
  have h1 : ∑ e, J e * Rev lft rgt J β n root k e
      = ∑ ω : E → Bool, confWeight J β ω * (∑ e ∈ quer lft rgt n ω root k, J e) := by
    rw [hfib]
    exact sum_congr rfl fun e _ => by rw [hRev e]
  rw [h1]
  calc ∑ ω : E → Bool, confWeight J β ω * (∑ e ∈ quer lft rgt n ω root k, J e)
      ≤ ∑ ω : E → Bool, confWeight J β ω
          * (A * ((min (clusterF lft rgt ω root).card n : ℕ) : ℝ)) :=
        sum_le_sum fun ω _ =>
          mul_le_mul_of_nonneg_left (hmin ω root k) (confWeight_nonneg hJ hβ ω)
    _ = A * ∑ ω : E → Bool,
          confWeight J β ω * ((min (clusterF lft rgt ω root).card n : ℕ) : ℝ) := by
        rw [mul_sum]
        exact sum_congr rfl fun ω _ => by ring
    _ = A * ∑ j ∈ Finset.Icc 1 n, ∑ ω : E → Bool,
          (if j ≤ (clusterF lft rgt ω root).card then confWeight J β ω else 0) := by
        rw [sum_min_eq_sum_tail (fun ω => confWeight J β ω)
          (fun ω => (clusterF lft rgt ω root).card) n]
    _ = A * ∑ j ∈ Finset.Icc 1 n,
          evProb J β {ω : E → Bool | j ≤ (clusterF lft rgt ω root).card} := by
        refine congrArg (fun x => A * x) (sum_congr rfl fun j _ => ?_)
        rw [evProb, sum_filter]
        refine sum_congr rfl fun ω _ => ?_
        by_cases h : j ≤ (clusterF lft rgt ω root).card <;> simp [h]

/-- **The stopped revealment budget under the monotone hypothesis.**  Running the exploration for
`|E|` steps, which stops it, the budget holds with `A` a bound on the incident weights. -/
theorem revealment_budget_stopped_le {root : V} {n : ℕ} (hJ : ∀ e, 0 < J e) (hβ : 0 < β)
    (hA : ∀ v, weightAt lft rgt J v ≤ A) (hn : 1 ≤ n) :
    ∑ e, J e * Rev lft rgt J β n root (Fintype.card E) e
      ≤ A * ∑ j ∈ Finset.Icc 1 n,
          evProb J β {ω : E → Bool | j ≤ (clusterF lft rgt ω root).card} :=
  revealment_budget_le (lft := lft) (rgt := rgt) (J := J) (A := A) hJ hβ hA hn root
    (Fintype.card E)

end MonotoneBudget

/-! ## The finite-box comparison under the monotone hypothesis -/

section MonotoneFiniteBox

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {lft rgt : E → V} {n : ℕ} {root : V}

/-- **The finite-box comparison with the source's constant under `weightAt ≤ A`.**
Same as `LRP.Reveal.finiteBox_comparison_of_sourceKL` — event masses are transcript masses
(`hEv₁`, `hEv₂`) and `hKL` is the source's (3.7) in the source orientation — but the transitivity
hypothesis `∀ v, weightAt v = A` is replaced by `∀ v, weightAt v ≤ A`, and `0 ≤ A` is derived.
The conclusion keeps the source's coefficient `4A/β₁`. -/
theorem finiteBox_comparison_of_sourceKL_le (σ : QueryPlan E) {J : E → ℝ} {A β₁ β₂ : ℝ}
    (hJ : ∀ e : E, 0 < J e) (hβ₁ : 0 < β₁) (hβ : β₁ ≤ β₂)
    (hA : ∀ v : V, weightAt lft rgt J v ≤ A) (hn : 1 ≤ n)
    (s : Finset (Fin (Fintype.card E) → Bool))
    (hEv₁ : evProb J β₁ {ω : E → Bool | n ≤ (clusterF lft rgt ω root).card}
      = ∑ x ∈ s, prefMass J β₁ σ (Fintype.card E) x)
    (hEv₂ : evProb J β₂ {ω : E → Bool | n ≤ (clusterF lft rgt ω root).card}
      = ∑ x ∈ s, prefMass J β₂ σ (Fintype.card E) x)
    (hKL : (∑ x : Fin (Fintype.card E) → Bool,
        prefMass J β₁ σ (Fintype.card E) x
          * Real.log (prefMass J β₁ σ (Fintype.card E) x
              / prefMass J β₂ σ (Fintype.card E) x))
      ≤ (β₂ - β₁) ^ 2 / (2 * β₁)
        * ∑ e : E, J e * Rev lft rgt J β₁ n root (Fintype.card E) e) :
    evProb J β₂ {ω : E → Bool | n ≤ (clusterF lft rgt ω root).card}
      ≤ (2 / (n : ℝ) + 4 * A / β₁ * (β₂ - β₁) ^ 2)
        * ∑ ω : E → Bool, confWeight J β₁ ω * ((clusterF lft rgt ω root).card : ℝ) := by
  classical
  have hβ₂ : 0 < β₂ := lt_of_lt_of_le hβ₁ hβ
  set a₂ : ℝ := evProb J β₂ {ω : E → Bool | n ≤ (clusterF lft rgt ω root).card} with ha₂
  set a₁ : ℝ := evProb J β₁ {ω : E → Bool | n ≤ (clusterF lft rgt ω root).card} with ha₁
  set S : ℝ := ∑ j ∈ Finset.Icc 1 n,
    evProb J β₁ {ω : E → Bool | j ≤ (clusterF lft rgt ω root).card} with hS
  set R : ℝ := ∑ e : E, J e * Rev lft rgt J β₁ n root (Fintype.card E) e with hR
  have ha₁0 : 0 ≤ a₁ := evProb_nonneg hJ hβ₁ _
  have hA0 : 0 ≤ A := (weightAt_nonneg (fun e => (hJ e).le) root).trans (hA root)
  have hDM' : (∑ x ∈ s, prefMass J β₂ σ (Fintype.card E) x
        - ∑ x ∈ s, prefMass J β₁ σ (Fintype.card E) x) ^ 2
      ≤ 2 * ((β₂ - β₁) ^ 2 / (2 * β₁) * R)
        * max (∑ x ∈ s, prefMass J β₂ σ (Fintype.card E) x)
            (∑ x ∈ s, prefMass J β₁ σ (Fintype.card E) x) :=
    event_mass_diff_sq_le_of_kl_source (prefMass J β₁ σ (Fintype.card E))
      (prefMass J β₂ σ (Fintype.card E)) s
      (fun x => (prefMass_pos hJ hβ₁ _ x).le) (fun x => prefMass_pos hJ hβ₂ _ x)
      (prefMass_sum J β₁ σ _) (prefMass_sum J β₂ σ _) hKL
  rw [← hEv₂, ← hEv₁] at hDM'
  have hrev : R ≤ A * S := by
    rw [hR, hS]
    exact revealment_budget_stopped_le (lft := lft) (rgt := rgt) (n := n) (root := root)
      hJ hβ₁ hA hn
  have hR0 : 0 ≤ R := by
    rw [hR]
    exact sum_nonneg fun e _ => mul_nonneg (hJ e).le (Rev_nonneg hJ hβ₁ _ e)
  have hκ0 : 0 ≤ (β₂ - β₁) ^ 2 / (2 * β₁) * R := by
    have h1 : (0 : ℝ) ≤ (β₂ - β₁) ^ 2 / (2 * β₁) := by positivity
    exact mul_nonneg h1 hR0
  have hstep : a₂ ≤ 2 * a₁ + 8 * ((β₂ - β₁) ^ 2 / (2 * β₁) * R) :=
    two_le_add_eight_mul a₂ a₁ _ ha₁0 hκ0 hDM'
  have h8 : 8 * ((β₂ - β₁) ^ 2 / (2 * β₁) * R) ≤ 4 * A / β₁ * (β₂ - β₁) ^ 2 * S := by
    have heq : 8 * ((β₂ - β₁) ^ 2 / (2 * β₁) * R) = 4 / β₁ * (β₂ - β₁) ^ 2 * R := by
      field_simp
      ring
    rw [heq]
    have h4 : (0 : ℝ) ≤ 4 / β₁ * (β₂ - β₁) ^ 2 := by positivity
    calc 4 / β₁ * (β₂ - β₁) ^ 2 * R ≤ 4 / β₁ * (β₂ - β₁) ^ 2 * (A * S) :=
          mul_le_mul_of_nonneg_left hrev h4
      _ = 4 * A / β₁ * (β₂ - β₁) ^ 2 * S := by ring
  have hlayer : S ≤ ∑ ω : E → Bool,
      confWeight J β₁ ω * ((clusterF lft rgt ω root).card : ℝ) := by
    rw [hS]
    simp only [evProb, Set.mem_ofPred_eq]
    exact sum_tailMass_le_expect (confWeight J β₁)
      (fun ω => (confWeight_pos hJ hβ₁ ω).le) (fun ω => (clusterF lft rgt ω root).card) n
  have hmarkov : (n : ℝ) * a₁ ≤ ∑ ω : E → Bool,
      confWeight J β₁ ω * ((clusterF lft rgt ω root).card : ℝ) := by
    rw [ha₁]
    simp only [evProb, Set.mem_ofPred_eq]
    exact mul_tailMass_le_expect (confWeight J β₁)
      (fun ω => (confWeight_pos hJ hβ₁ ω).le) (fun ω => (clusterF lft rgt ω root).card) n
  set E₁ : ℝ := ∑ ω : E → Bool, confWeight J β₁ ω * ((clusterF lft rgt ω root).card : ℝ)
    with hE₁
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hb : a₁ ≤ E₁ / (n : ℝ) := by
    rw [le_div_iff₀ hnpos]
    linarith [hmarkov]
  have hC : 0 ≤ 4 * A / β₁ * (β₂ - β₁) ^ 2 := by positivity
  have hstep2 : 2 * (E₁ / (n : ℝ)) + 4 * A / β₁ * (β₂ - β₁) ^ 2 * S
      ≤ 2 * (E₁ / (n : ℝ)) + 4 * A / β₁ * (β₂ - β₁) ^ 2 * E₁ := by
    have hle := mul_le_mul_of_nonneg_left hlayer hC
    linarith
  calc a₂ ≤ 2 * a₁ + 8 * ((β₂ - β₁) ^ 2 / (2 * β₁) * R) := hstep
    _ ≤ 2 * (E₁ / (n : ℝ)) + 4 * A / β₁ * (β₂ - β₁) ^ 2 * S := by linarith
    _ ≤ 2 * (E₁ / (n : ℝ)) + 4 * A / β₁ * (β₂ - β₁) ^ 2 * E₁ := hstep2
    _ = (2 / (n : ℝ) + 4 * A / β₁ * (β₂ - β₁) ^ 2) * E₁ := by ring

/-- **The finite-box comparison at the greedy exploration under `weightAt ≤ A`**, i.e. the
previous theorem with the event identification discharged by the accepted exploration:
the event `{|K_root| ≥ n}` is the transcript mass of `eventPaths`.  The unique remaining input is
the source's (3.7) at the source orientation. -/
theorem finiteBox_comparison_greedy_le (dflt : E) {J : E → ℝ} {A β₁ β₂ : ℝ}
    (hJ : ∀ e : E, 0 < J e) (hβ₁ : 0 < β₁) (hβ : β₁ ≤ β₂)
    (hA : ∀ v : V, weightAt lft rgt J v ≤ A) (hn : 1 ≤ n)
    (hKL : (∑ x : Fin (Fintype.card E) → Bool,
        prefMass J β₁ (greedyPlan lft rgt n root dflt) (Fintype.card E) x
          * Real.log (prefMass J β₁ (greedyPlan lft rgt n root dflt) (Fintype.card E) x
              / prefMass J β₂ (greedyPlan lft rgt n root dflt) (Fintype.card E) x))
      ≤ (β₂ - β₁) ^ 2 / (2 * β₁)
        * ∑ e : E, J e * Rev lft rgt J β₁ n root (Fintype.card E) e) :
    evProb J β₂ {ω : E → Bool | n ≤ (clusterF lft rgt ω root).card}
      ≤ (2 / (n : ℝ) + 4 * A / β₁ * (β₂ - β₁) ^ 2)
        * ∑ ω : E → Bool, confWeight J β₁ ω * ((clusterF lft rgt ω root).card : ℝ) :=
  finiteBox_comparison_of_sourceKL_le (lft := lft) (rgt := rgt) (root := root) (n := n)
    (greedyPlan lft rgt n root dflt) hJ hβ₁ hβ hA hn
    (eventPaths lft rgt n root dflt)
    (evProb_event_eq_sum_eventPaths (lft := lft) (rgt := rgt) (root := root)
      (dflt := dflt) hn)
    (evProb_event_eq_sum_eventPaths (lft := lft) (rgt := rgt) (root := root)
      (dflt := dflt) hn)
    hKL

end MonotoneFiniteBox

/-! ## The sharpened constants under the monotone hypothesis

The two-case step `(a₂ - a₁)² ≤ 2κ max {a₂,a₁} ⇒ a₂ ≤ 2a₁ + 2κ` of
`LRP.Reveal.two_le_add_two_mul_sharp` turns the source's per-case constant `8` into `2`, hence the
coefficient `4A/β₁` into `A/β₁`.  As in `RelativeEntropy/SharpFiniteBox.lean`, the sharpened
statements carry the `_sharp` suffix and the source-constant statements above are untouched. -/

section MonotoneSharp

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {lft rgt : E → V} {n : ℕ} {root : V}

/-- **The sharpened finite-box comparison under `weightAt ≤ A`**, with the source's residual
inputs `hEv₁`, `hEv₂` and `hKL` unchanged and coefficient `A/β₁`. -/
theorem finiteBox_comparison_of_sourceKL_le_sharp (σ : QueryPlan E) {J : E → ℝ} {A β₁ β₂ : ℝ}
    (hJ : ∀ e : E, 0 < J e) (hβ₁ : 0 < β₁) (hβ : β₁ ≤ β₂)
    (hA : ∀ v : V, weightAt lft rgt J v ≤ A) (hn : 1 ≤ n)
    (s : Finset (Fin (Fintype.card E) → Bool))
    (hEv₁ : evProb J β₁ {ω : E → Bool | n ≤ (clusterF lft rgt ω root).card}
      = ∑ x ∈ s, prefMass J β₁ σ (Fintype.card E) x)
    (hEv₂ : evProb J β₂ {ω : E → Bool | n ≤ (clusterF lft rgt ω root).card}
      = ∑ x ∈ s, prefMass J β₂ σ (Fintype.card E) x)
    (hKL : (∑ x : Fin (Fintype.card E) → Bool,
        prefMass J β₁ σ (Fintype.card E) x
          * Real.log (prefMass J β₁ σ (Fintype.card E) x
              / prefMass J β₂ σ (Fintype.card E) x))
      ≤ (β₂ - β₁) ^ 2 / (2 * β₁)
        * ∑ e : E, J e * Rev lft rgt J β₁ n root (Fintype.card E) e) :
    evProb J β₂ {ω : E → Bool | n ≤ (clusterF lft rgt ω root).card}
      ≤ (2 / (n : ℝ) + A / β₁ * (β₂ - β₁) ^ 2)
        * ∑ ω : E → Bool, confWeight J β₁ ω * ((clusterF lft rgt ω root).card : ℝ) := by
  classical
  have hβ₂ : 0 < β₂ := lt_of_lt_of_le hβ₁ hβ
  set a₂ : ℝ := evProb J β₂ {ω : E → Bool | n ≤ (clusterF lft rgt ω root).card} with ha₂
  set a₁ : ℝ := evProb J β₁ {ω : E → Bool | n ≤ (clusterF lft rgt ω root).card} with ha₁
  set S : ℝ := ∑ j ∈ Finset.Icc 1 n,
    evProb J β₁ {ω : E → Bool | j ≤ (clusterF lft rgt ω root).card} with hS
  set R : ℝ := ∑ e : E, J e * Rev lft rgt J β₁ n root (Fintype.card E) e with hR
  have ha₁0 : 0 ≤ a₁ := evProb_nonneg hJ hβ₁ _
  have hA0 : 0 ≤ A := (weightAt_nonneg (fun e => (hJ e).le) root).trans (hA root)
  have hDM' : (∑ x ∈ s, prefMass J β₂ σ (Fintype.card E) x
        - ∑ x ∈ s, prefMass J β₁ σ (Fintype.card E) x) ^ 2
      ≤ 2 * ((β₂ - β₁) ^ 2 / (2 * β₁) * R)
        * max (∑ x ∈ s, prefMass J β₂ σ (Fintype.card E) x)
            (∑ x ∈ s, prefMass J β₁ σ (Fintype.card E) x) :=
    event_mass_diff_sq_le_of_kl_source (prefMass J β₁ σ (Fintype.card E))
      (prefMass J β₂ σ (Fintype.card E)) s
      (fun x => (prefMass_pos hJ hβ₁ _ x).le) (fun x => prefMass_pos hJ hβ₂ _ x)
      (prefMass_sum J β₁ σ _) (prefMass_sum J β₂ σ _) hKL
  rw [← hEv₂, ← hEv₁] at hDM'
  have hrev : R ≤ A * S := by
    rw [hR, hS]
    exact revealment_budget_stopped_le (lft := lft) (rgt := rgt) (n := n) (root := root)
      hJ hβ₁ hA hn
  have hR0 : 0 ≤ R := by
    rw [hR]
    exact sum_nonneg fun e _ => mul_nonneg (hJ e).le (Rev_nonneg hJ hβ₁ _ e)
  have hκ0 : 0 ≤ (β₂ - β₁) ^ 2 / (2 * β₁) * R := by
    have h1 : (0 : ℝ) ≤ (β₂ - β₁) ^ 2 / (2 * β₁) := by positivity
    exact mul_nonneg h1 hR0
  have hstep : a₂ ≤ 2 * a₁ + 2 * ((β₂ - β₁) ^ 2 / (2 * β₁) * R) :=
    two_le_add_two_mul_sharp a₂ a₁ _ ha₁0 hκ0 hDM'
  have h8 : 2 * ((β₂ - β₁) ^ 2 / (2 * β₁) * R) ≤ A / β₁ * (β₂ - β₁) ^ 2 * S := by
    have heq : 2 * ((β₂ - β₁) ^ 2 / (2 * β₁) * R) = 1 / β₁ * (β₂ - β₁) ^ 2 * R := by
      field_simp
    rw [heq]
    have h4 : (0 : ℝ) ≤ 1 / β₁ * (β₂ - β₁) ^ 2 := by positivity
    calc 1 / β₁ * (β₂ - β₁) ^ 2 * R ≤ 1 / β₁ * (β₂ - β₁) ^ 2 * (A * S) :=
          mul_le_mul_of_nonneg_left hrev h4
      _ = A / β₁ * (β₂ - β₁) ^ 2 * S := by ring
  have hlayer : S ≤ ∑ ω : E → Bool,
      confWeight J β₁ ω * ((clusterF lft rgt ω root).card : ℝ) := by
    rw [hS]
    simp only [evProb, Set.mem_ofPred_eq]
    exact sum_tailMass_le_expect (confWeight J β₁)
      (fun ω => (confWeight_pos hJ hβ₁ ω).le) (fun ω => (clusterF lft rgt ω root).card) n
  have hmarkov : (n : ℝ) * a₁ ≤ ∑ ω : E → Bool,
      confWeight J β₁ ω * ((clusterF lft rgt ω root).card : ℝ) := by
    rw [ha₁]
    simp only [evProb, Set.mem_ofPred_eq]
    exact mul_tailMass_le_expect (confWeight J β₁)
      (fun ω => (confWeight_pos hJ hβ₁ ω).le) (fun ω => (clusterF lft rgt ω root).card) n
  set E₁ : ℝ := ∑ ω : E → Bool, confWeight J β₁ ω * ((clusterF lft rgt ω root).card : ℝ)
    with hE₁
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hb : a₁ ≤ E₁ / (n : ℝ) := by
    rw [le_div_iff₀ hnpos]
    linarith [hmarkov]
  have hC : 0 ≤ A / β₁ * (β₂ - β₁) ^ 2 := by positivity
  have hstep2 : 2 * (E₁ / (n : ℝ)) + A / β₁ * (β₂ - β₁) ^ 2 * S
      ≤ 2 * (E₁ / (n : ℝ)) + A / β₁ * (β₂ - β₁) ^ 2 * E₁ := by
    have hle := mul_le_mul_of_nonneg_left hlayer hC
    linarith
  calc a₂ ≤ 2 * a₁ + 2 * ((β₂ - β₁) ^ 2 / (2 * β₁) * R) := hstep
    _ ≤ 2 * (E₁ / (n : ℝ)) + A / β₁ * (β₂ - β₁) ^ 2 * S := by linarith
    _ ≤ 2 * (E₁ / (n : ℝ)) + A / β₁ * (β₂ - β₁) ^ 2 * E₁ := hstep2
    _ = (2 / (n : ℝ) + A / β₁ * (β₂ - β₁) ^ 2) * E₁ := by ring

/-- **The sharpened finite-box comparison at the greedy exploration under `weightAt ≤ A`.**
The only residual input is the source's (3.7).  The coefficient `A/β₁` replaces the source's
`4A/β₁`; called out by the `_sharp` suffix. -/
theorem finiteBox_comparison_greedy_le_sharp (dflt : E) {J : E → ℝ} {A β₁ β₂ : ℝ}
    (hJ : ∀ e : E, 0 < J e) (hβ₁ : 0 < β₁) (hβ : β₁ ≤ β₂)
    (hA : ∀ v : V, weightAt lft rgt J v ≤ A) (hn : 1 ≤ n)
    (hKL : (∑ x : Fin (Fintype.card E) → Bool,
        prefMass J β₁ (greedyPlan lft rgt n root dflt) (Fintype.card E) x
          * Real.log (prefMass J β₁ (greedyPlan lft rgt n root dflt) (Fintype.card E) x
              / prefMass J β₂ (greedyPlan lft rgt n root dflt) (Fintype.card E) x))
      ≤ (β₂ - β₁) ^ 2 / (2 * β₁)
        * ∑ e : E, J e * Rev lft rgt J β₁ n root (Fintype.card E) e) :
    evProb J β₂ {ω : E → Bool | n ≤ (clusterF lft rgt ω root).card}
      ≤ (2 / (n : ℝ) + A / β₁ * (β₂ - β₁) ^ 2)
        * ∑ ω : E → Bool, confWeight J β₁ ω * ((clusterF lft rgt ω root).card : ℝ) :=
  finiteBox_comparison_of_sourceKL_le_sharp (lft := lft) (rgt := rgt) (root := root) (n := n)
    (greedyPlan lft rgt n root dflt) hJ hβ₁ hβ hA hn
    (eventPaths lft rgt n root dflt)
    (evProb_event_eq_sum_eventPaths (lft := lft) (rgt := rgt) (root := root)
      (dflt := dflt) hn)
    (evProb_event_eq_sum_eventPaths (lft := lft) (rgt := rgt) (root := root)
      (dflt := dflt) hn)
    hKL

end MonotoneSharp

end Reveal
end LRP
set_option autoImplicit false

@[expose] public section

open Finset

namespace LRP
namespace Reveal

section HaltedMonotone

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {lft rgt : E → V} {n : ℕ} {root : V} {dflt : E}

/-- **The halted revealment sum under the monotone bound.**  The halted revealment weight is at
most `A` times the layer-cake sum `∑_{k ≤ n} P_{β}(|K| ≥ k)`.  This is
`LRP.Reveal.sum_rev_halted_le` with `revealment_budget_stopped` replaced by its monotone form. -/
theorem sum_rev_halted_le_le {J : E → ℝ} {β A : ℝ} (hJ : ∀ e, 0 < J e) (hβ : 0 < β)
    (hA : ∀ v : V, weightAt lft rgt J v ≤ A) (hn : 1 ≤ n) :
    ∑ i ∈ Finset.range (Fintype.card E), ∑ y : Fin i → Bool,
        (if Active lft rgt n (gAux lft rgt n root dflt i y).1
          then prefMass J β (greedyPlan lft rgt n root dflt) i y *
            J (greedyPlan lft rgt n root dflt i y) else 0)
      ≤ A * ∑ j ∈ Finset.Icc 1 n,
          evProb J β {ω : E → Bool | j ≤ (clusterF lft rgt ω root).card} := by
  rw [← sum_rev_halted (lft := lft) (rgt := rgt) (n := n) (root := root) (dflt := dflt)
    (J := J) (β := β) (Fintype.card E) le_rfl]
  exact revealment_budget_stopped_le (lft := lft) (rgt := rgt) hJ hβ hA hn

/-- **The source's (3.7) with the monotone incident-weight bound.**  With `weightAt ≤ A` and
vertex budget `n ≥ 1`, the halted divergence is at most
`((β₂-β₁)²/(2β₁)) · A · ∑_{k=1}^{n} P_{β₁}(|K| ≥ k)`.  Unlike `klHalt_le_budget` this is not a
hypothesis anywhere: the divergence itself is the proved halted chain-rule value. -/
theorem klHalt_le_budget_le {J : E → ℝ} {β₁ β₂ A : ℝ} (hJ : ∀ e, 0 < J e)
    (hβ₁ : 0 < β₁) (hβ : β₁ ≤ β₂) (hA : ∀ v : V, weightAt lft rgt J v ≤ A)
    (hn : 1 ≤ n) :
    klHalt lft rgt n root dflt J β₁ β₂
      ≤ ((β₂ - β₁) ^ 2 / (2 * β₁)) * (A * ∑ j ∈ Finset.Icc 1 n,
          evProb J β₁ {ω : E → Bool | j ≤ (clusterF lft rgt ω root).card}) := by
  have hc : 0 ≤ (β₂ - β₁) ^ 2 / (2 * β₁) := by
    have h2 : (0 : ℝ) < 2 * β₁ := by linarith
    exact div_nonneg (sq_nonneg _) h2.le
  refine le_trans (klHalt_le_rev (lft := lft) (rgt := rgt) (n := n) (root := root)
    (dflt := dflt) (J := J) hJ hβ₁ hβ) (mul_le_mul_of_nonneg_left ?_ hc)
  rw [sum_rev_halted (lft := lft) (rgt := rgt) (n := n) (root := root) (dflt := dflt)
    (J := J) (β := β₁) (Fintype.card E) le_rfl]
  exact sum_rev_halted_le_le (lft := lft) (rgt := rgt) (root := root) (dflt := dflt)
    (J := J) (A := A) (β := β₁) hJ hβ₁ hA hn

end HaltedMonotone

/-! ## The halted law itself only needs `Finite V` in its type -/

section HaltedLaw

variable {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]
  {lft rgt : E → V} {n : ℕ} {root : V} {dflt : E}

variable [Finite V] in
open Classical in
/-- **The two-intensity comparison on the normalised halted-path law, monotone form.** -/
theorem twoIntensity_tail_le_susceptibility_halted_le (lft rgt : E → V) (n : ℕ)
    (root : V) (dflt : E) {J : E → ℝ} {A β₁ β₂ : ℝ}
    (hJ : ∀ e : E, 0 < J e) (hβ₁ : 0 < β₁) (hβ : β₁ ≤ β₂)
    (hA : ∀ v : V, weightAt lft rgt J v ≤ A) (hn : 1 ≤ n) :
    (∑ p ∈ (Finset.univ : Finset (HaltPath lft rgt n root dflt)).filter
      (fun p => n ≤ haltVolume lft rgt n root dflt p.1), haltMass lft rgt n root dflt J β₂ p.1)
      ≤ (2 / (n : ℝ) + 4 * A / β₁ * (β₂ - β₁) ^ 2) *
        ∑ p : HaltPath lft rgt n root dflt,
          haltMass lft rgt n root dflt J β₁ p.1 * (haltVolume lft rgt n root dflt p.1 : ℝ) := by
  let _ := Fintype.ofFinite V
  have hβ₂ : 0 < β₂ := lt_of_lt_of_le hβ₁ hβ
  have hA0 : 0 ≤ A := (weightAt_nonneg (fun e => (hJ e).le) root).trans (hA root)
  have hbudget := klHalt_le_budget_le (lft := lft) (rgt := rgt) (n := n) (root := root)
    (dflt := dflt) (J := J) (β₁ := β₁) (β₂ := β₂) (A := A) hJ hβ₁ hβ hA hn
  rw [← klHalt_eq_haltMass (lft := lft) (rgt := rgt) (n := n) (root := root)
    (dflt := dflt) (J := J) (β₁ := β₁) (β₂ := β₂)] at hbudget
  have hsum : (∑ j ∈ Finset.Icc 1 n,
      evProb J β₁ {ω : E → Bool | j ≤ (clusterF lft rgt ω root).card}) =
      ∑ j ∈ Finset.Icc 1 n,
        ∑ p : HaltPath lft rgt n root dflt with j ≤ haltVolume lft rgt n root dflt p.1,
          haltMass lft rgt n root dflt J β₁ p.1 := by
    apply Finset.sum_congr rfl
    intro k hk
    simpa only [Finset.sum_filter] using
      (evProb_eq_sum_halted_tail (lft := lft) (rgt := rgt) (N := n) (k := k) (root := root)
        (dflt := dflt) hn (Finset.mem_Icc.mp hk).2 J β₁).symm
  rw [hsum] at hbudget
  exact twoIntensity_tail_le_susceptibility_source
    (f₁ := fun p : HaltPath lft rgt n root dflt => haltMass lft rgt n root dflt J β₁ p.1)
    (f₂ := fun p : HaltPath lft rgt n root dflt => haltMass lft rgt n root dflt J β₂ p.1)
    (vol := fun p : HaltPath lft rgt n root dflt => haltVolume lft rgt n root dflt p.1)
    (fun p => (haltMass_pos hJ hβ₁ p).le) (fun p => haltMass_pos hJ hβ₂ p)
    (sum_haltMass_one lft rgt n root dflt J β₁) (sum_haltMass_one lft rgt n root dflt J β₂)
    hβ₁ hβ hA0 hn hbudget

variable [Finite V] in
open Classical in
/-- The `_sharp` form of `twoIntensity_tail_le_susceptibility_halted_le`: the source's
`4A/β₁` becomes `A/β₁`. -/
theorem twoIntensity_tail_le_susceptibility_halted_le_sharp (lft rgt : E → V) (n : ℕ)
    (root : V) (dflt : E) {J : E → ℝ} {A β₁ β₂ : ℝ}
    (hJ : ∀ e : E, 0 < J e) (hβ₁ : 0 < β₁) (hβ : β₁ ≤ β₂)
    (hA : ∀ v : V, weightAt lft rgt J v ≤ A) (hn : 1 ≤ n) :
    (∑ p ∈ (Finset.univ : Finset (HaltPath lft rgt n root dflt)).filter
      (fun p => n ≤ haltVolume lft rgt n root dflt p.1), haltMass lft rgt n root dflt J β₂ p.1)
      ≤ (2 / (n : ℝ) + A / β₁ * (β₂ - β₁) ^ 2) *
        ∑ p : HaltPath lft rgt n root dflt,
          haltMass lft rgt n root dflt J β₁ p.1 * (haltVolume lft rgt n root dflt p.1 : ℝ) := by
  let _ := Fintype.ofFinite V
  have hβ₂ : 0 < β₂ := lt_of_lt_of_le hβ₁ hβ
  have hA0 : 0 ≤ A := (weightAt_nonneg (fun e => (hJ e).le) root).trans (hA root)
  have hbudget := klHalt_le_budget_le (lft := lft) (rgt := rgt) (n := n) (root := root)
    (dflt := dflt) (J := J) (β₁ := β₁) (β₂ := β₂) (A := A) hJ hβ₁ hβ hA hn
  rw [← klHalt_eq_haltMass (lft := lft) (rgt := rgt) (n := n) (root := root)
    (dflt := dflt) (J := J) (β₁ := β₁) (β₂ := β₂)] at hbudget
  have hsum : (∑ j ∈ Finset.Icc 1 n,
      evProb J β₁ {ω : E → Bool | j ≤ (clusterF lft rgt ω root).card}) =
      ∑ j ∈ Finset.Icc 1 n,
        ∑ p : HaltPath lft rgt n root dflt with j ≤ haltVolume lft rgt n root dflt p.1,
          haltMass lft rgt n root dflt J β₁ p.1 := by
    apply Finset.sum_congr rfl
    intro k hk
    simpa only [Finset.sum_filter] using
      (evProb_eq_sum_halted_tail (lft := lft) (rgt := rgt) (N := n) (k := k) (root := root)
        (dflt := dflt) hn (Finset.mem_Icc.mp hk).2 J β₁).symm
  rw [hsum] at hbudget
  exact twoIntensity_tail_le_susceptibility_source_sharp
    (f₁ := fun p : HaltPath lft rgt n root dflt => haltMass lft rgt n root dflt J β₁ p.1)
    (f₂ := fun p : HaltPath lft rgt n root dflt => haltMass lft rgt n root dflt J β₂ p.1)
    (vol := fun p : HaltPath lft rgt n root dflt => haltVolume lft rgt n root dflt p.1)
    (fun p => (haltMass_pos hJ hβ₁ p).le) (fun p => haltMass_pos hJ hβ₂ p)
    (sum_haltMass_one lft rgt n root dflt J β₁) (sum_haltMass_one lft rgt n root dflt J β₂)
    hβ₁ hβ hA0 hn hbudget

end HaltedLaw

section HaltedBox

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {lft rgt : E → V} {n : ℕ} {root : V} {dflt : E}

open Classical in
/-- **The finite-box two-intensity comparison under the monotone bound, with no residual inputs.**
This is `LRP.Reveal.finiteBox_comparison_halted` with `weightAt = A` weakened to `weightAt ≤ A`,
the `0 ≤ A` side condition derived, and the source's constant `4A/β₁` kept. -/
theorem finiteBox_comparison_halted_le (lft rgt : E → V) {n : ℕ} (hn : 1 ≤ n) {root : V}
    (dflt : E) {J : E → ℝ} {A β₁ β₂ : ℝ}
    (hJ : ∀ e : E, 0 < J e) (hβ₁ : 0 < β₁) (hβ : β₁ ≤ β₂)
    (hA : ∀ v : V, weightAt lft rgt J v ≤ A) :
    evProb J β₂ {ω : E → Bool | n ≤ (clusterF lft rgt ω root).card}
      ≤ (2 / (n : ℝ) + 4 * A / β₁ * (β₂ - β₁) ^ 2) *
        ∑ ω : E → Bool, confWeight J β₁ ω * ((clusterF lft rgt ω root).card : ℝ) := by
  have hA0 : 0 ≤ A := (weightAt_nonneg (fun e => (hJ e).le) root).trans (hA root)
  have hmain := twoIntensity_tail_le_susceptibility_halted_le lft rgt n root dflt
    (J := J) (A := A) (β₁ := β₁) (β₂ := β₂) hJ hβ₁ hβ hA hn
  simp only [Finset.sum_filter] at hmain
  rw [evProb_eq_sum_halted_tail (lft := lft) (rgt := rgt) (N := n) (k := n)
    hn le_rfl J β₂] at hmain
  rw [expect_haltVolume (lft := lft) (rgt := rgt) hn] at hmain
  refine le_trans hmain (mul_le_mul_of_nonneg_left ?_ (by positivity))
  apply Finset.sum_le_sum
  intro ω _
  have hm : min (clusterF lft rgt ω root).card n ≤ (clusterF lft rgt ω root).card :=
    min_le_left _ _
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hm) (confWeight_pos hJ hβ₁ ω).le

open Classical in
/-- The `_sharp` form: coefficient `A/β₁` in place of `4A/β₁`, same (empty) residual set. -/
theorem finiteBox_comparison_halted_le_sharp (lft rgt : E → V) {n : ℕ} (hn : 1 ≤ n) {root : V}
    (dflt : E) {J : E → ℝ} {A β₁ β₂ : ℝ}
    (hJ : ∀ e : E, 0 < J e) (hβ₁ : 0 < β₁) (hβ : β₁ ≤ β₂)
    (hA : ∀ v : V, weightAt lft rgt J v ≤ A) :
    evProb J β₂ {ω : E → Bool | n ≤ (clusterF lft rgt ω root).card}
      ≤ (2 / (n : ℝ) + A / β₁ * (β₂ - β₁) ^ 2) *
        ∑ ω : E → Bool, confWeight J β₁ ω * ((clusterF lft rgt ω root).card : ℝ) := by
  have hA0 : 0 ≤ A := (weightAt_nonneg (fun e => (hJ e).le) root).trans (hA root)
  have hmain := twoIntensity_tail_le_susceptibility_halted_le_sharp lft rgt n root dflt
    (J := J) (A := A) (β₁ := β₁) (β₂ := β₂) hJ hβ₁ hβ hA hn
  simp only [Finset.sum_filter] at hmain
  rw [evProb_eq_sum_halted_tail (lft := lft) (rgt := rgt) (N := n) (k := n)
    hn le_rfl J β₂] at hmain
  rw [expect_haltVolume (lft := lft) (rgt := rgt) hn] at hmain
  refine le_trans hmain (mul_le_mul_of_nonneg_left ?_ (by positivity))
  apply Finset.sum_le_sum
  intro ω _
  have hm : min (clusterF lft rgt ω root).card n ≤ (clusterF lft rgt ω root).card :=
    min_le_left _ _
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hm) (confWeight_pos hJ hβ₁ ω).le

end HaltedBox

end Reveal
end LRP

/-! ## A non-vacuity witness for the monotone relaxation

Three vertices `0, 1, 2`, one edge from `0` to `1` of weight `1`, root `0`, so vertex `2` is
isolated.  Then `weightAt 0 = 1`, `weightAt 1 = 1`, `weightAt 2 = 0`: the incident weight is **not
constant**, so there is no `A` at all with `∀ v, weightAt v = A`, and every box comparison in
production (`finiteBox_comparison`, `finiteBox_comparison_halted`, `finiteBox_comparison_sharp`)
is inapplicable to this box.  The monotone bound `∀ v, weightAt v ≤ 1` does hold, so
`finiteBox_comparison_halted_le` applies and yields the two-intensity comparison *unconditionally*
— there is no transcript, entropy, halting or event hypothesis left to discharge.

The cluster of the root is `{0}` or `{0,1}` according to the single edge, so the event
`{|K| ≥ 2}` is exactly "the edge is open" and is a genuinely non-trivial event.
-/

namespace LRP
namespace Reveal

/-- The left endpoint of the single edge of the three-vertex witness. -/
def isoLft : Unit → Fin 3 := fun _ => 0

/-- The right endpoint of the single edge of the three-vertex witness. -/
def isoRgt : Unit → Fin 3 := fun _ => 1

/-- The weight of the single edge of the three-vertex witness. -/
def isoJ : Unit → ℝ := fun _ => 1

/-- The isolated vertex has incident weight `0`. -/
theorem iso_weightAt_two : weightAt isoLft isoRgt isoJ 2 = 0 := by
  simp [weightAt, incFinset, isoLft, isoRgt, isoJ]

/-- The left endpoint has incident weight `1`. -/
theorem iso_weightAt_zero : weightAt isoLft isoRgt isoJ 0 = 1 := by
  simp [weightAt, incFinset, isoLft, isoRgt, isoJ]

/-- The right endpoint has incident weight `1`. -/
theorem iso_weightAt_one : weightAt isoLft isoRgt isoJ 1 = 1 := by
  simp [weightAt, incFinset, isoLft, isoRgt, isoJ]

/-- **The monotone incident-weight bound holds with `A = 1`.** -/
theorem iso_weightAt_le (v : Fin 3) : weightAt isoLft isoRgt isoJ v ≤ 1 := by
  have hv : v = 0 ∨ v = 1 ∨ v = 2 := by
    fin_cases v <;> decide
  rcases hv with rfl | rfl | rfl
  · rw [iso_weightAt_zero]
  · rw [iso_weightAt_one]
  · rw [iso_weightAt_two]
    norm_num

/-- **The homogeneity hypothesis `∀ v, weightAt v = A` is unsatisfiable on this box.**  Hence
`LRP.Reveal.finiteBox_comparison_halted` and the other production box comparisons, which require
it, say nothing about the box; the monotone version applies. -/
theorem iso_no_homogeneous :
    ¬ ∃ A : ℝ, ∀ v : Fin 3, weightAt isoLft isoRgt isoJ v = A := by
  rintro ⟨A, hA⟩
  have h0 : weightAt isoLft isoRgt isoJ 0 = A := hA 0
  have h2 : weightAt isoLft isoRgt isoJ 2 = A := hA 2
  rw [iso_weightAt_zero] at h0
  rw [iso_weightAt_two] at h2
  linarith

theorem adj_iso_closed (ω : Unit → Bool) (h : ω () = false) {x y : Fin 3} :
    ¬ Adj isoLft isoRgt ω x y := by
  rintro ⟨e, hop, -⟩
  have he : e = () := Subsingleton.elim e ()
  subst he
  rw [h] at hop
  exact Bool.false_ne_true hop

theorem reach_iso_closed (ω : Unit → Bool) (h : ω () = false) {v : Fin 3} :
    Reach isoLft isoRgt ω 0 v → v = 0 := by
  intro hv
  induction hv with
  | refl => rfl
  | tail _ hadj _ => exact absurd hadj (adj_iso_closed ω h)

/-- With the single edge open, the only reachable vertices are its two endpoints. -/
theorem adj_iso_cases (ω : Unit → Bool) {x y : Fin 3} (h : Adj isoLft isoRgt ω x y) :
    (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) := by
  obtain ⟨e, -, hxy⟩ := h
  have he : e = () := Subsingleton.elim e ()
  subst he
  rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1.symm, h2.symm⟩
  · exact Or.inr ⟨h2.symm, h1.symm⟩

theorem reach_iso_open (ω : Unit → Bool) (h : ω () = true) {v : Fin 3} :
    Reach isoLft isoRgt ω 0 v ↔ (v = 0 ∨ v = 1) := by
  constructor
  · intro hv
    induction hv with
    | refl => exact Or.inl rfl
    | tail _ hadj _ =>
      rcases adj_iso_cases ω hadj with ⟨-, hy⟩ | ⟨-, hy⟩
      · exact Or.inr hy
      · exact Or.inl hy
  · rintro (rfl | rfl)
    · exact reach_refl isoLft isoRgt ω 0
    · exact reach_of_adj ⟨(), h, Or.inl ⟨rfl, rfl⟩⟩

/-- The root cluster of the three-vertex witness: `{0}`, or `{0,1}` when the edge is open. -/
theorem iso_clusterF (ω : Unit → Bool) :
    clusterF isoLft isoRgt ω 0
      = if ω () = true then ({0, 1} : Finset (Fin 3)) else {0} := by
  classical
  ext v
  rw [mem_clusterF]
  by_cases h : ω () = true
  · rw [ite_eq_left h, reach_iso_open ω h]
    simp
  · have hf : ω () = false := by
      cases hv : ω () <;> simp_all
    rw [ite_eq_right h]
    simp only [Finset.mem_singleton]
    constructor
    · intro hr
      exact reach_iso_closed ω hf hr
    · intro hv
      exact hv ▸ reach_refl isoLft isoRgt ω 0

/-- The root cluster of the three-vertex witness has `2` vertices exactly when the edge is open;
the isolated vertex is never in it. -/
theorem iso_clusterF_card (ω : Unit → Bool) :
    (clusterF isoLft isoRgt ω 0).card = if ω () = true then 2 else 1 := by
  rw [iso_clusterF]
  by_cases h : ω () = true <;> simp [h]

/-- **The event `{|K_0| ≥ 2}` is exactly "the single edge is open"** — a non-trivial event. -/
theorem iso_evProb_two (β : ℝ) :
    evProb isoJ β {ω : Unit → Bool | 2 ≤ (clusterF isoLft isoRgt ω 0).card}
      = openProb isoJ β () := by
  have hset : {ω : Unit → Bool | 2 ≤ (clusterF isoLft isoRgt ω 0).card}
      = {ω : Unit → Bool | ω () = true} := by
    ext ω
    simp only [Set.mem_ofPred_eq, iso_clusterF_card]
    by_cases h : ω () = true <;> simp [h]
  rw [hset]
  have hcyl : {ω : Unit → Bool | ω () = true}
      = {ω : Unit → Bool | ∀ e ∈ (Finset.univ : Finset Unit), ω e = true} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Finset.mem_univ]
    constructor
    · intro h e
      simpa using h
    · intro h
      simpa using h ()
  rw [hcyl, evProb_cylinder]
  simp [bem]

/-- **The two-intensity comparison on the three-vertex witness, unconditionally.**  The event
`{|K_0| ≥ n}` is bounded by the box expectation with the source's constant `4A/β₁` at `A = 1`,
from `finiteBox_comparison_halted_le` alone: no transcript, entropy, halting, event-identification
or transitivity hypothesis is used. -/
theorem iso_comparison_unconditional {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ : β₁ ≤ β₂) {n : ℕ}
    (hn : 1 ≤ n) :
    evProb isoJ β₂ {ω : Unit → Bool | n ≤ (clusterF isoLft isoRgt ω 0).card}
      ≤ (2 / (n : ℝ) + 4 * 1 / β₁ * (β₂ - β₁) ^ 2) *
        ∑ ω : Unit → Bool, confWeight isoJ β₁ ω * ((clusterF isoLft isoRgt ω 0).card : ℝ) :=
  finiteBox_comparison_halted_le isoLft isoRgt hn (root := 0) ()
    (J := isoJ) (A := 1) (β₁ := β₁) (β₂ := β₂) (fun _ => one_pos) hβ₁ hβ iso_weightAt_le

/-- **The same comparison in event form at `n = 2`**, with the event mass computed: the box bound
reads `P_{β₂}(edge open) ≤ (1 + 4(β₂-β₁)²/β₁) E_{β₁}|K_0|`.  This is a statement about the actual
percolation box, not a hypothesis. -/
theorem iso_comparison_two_unconditional {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ : β₁ ≤ β₂) :
    openProb isoJ β₂ ()
      ≤ (2 / (2 : ℝ) + 4 * 1 / β₁ * (β₂ - β₁) ^ 2) *
        ∑ ω : Unit → Bool, confWeight isoJ β₁ ω * ((clusterF isoLft isoRgt ω 0).card : ℝ) := by
  have h := iso_comparison_unconditional (n := 2) hβ₁ hβ (by norm_num)
  rw [iso_evProb_two] at h
  exact h

end Reveal
end LRP

namespace LRP.Reveal

set_option linter.hashCommand false in
#print axioms charge_le

set_option linter.hashCommand false in
#print axioms quer_sum_le_min_le

set_option linter.hashCommand false in
#print axioms revealment_budget_le

set_option linter.hashCommand false in
#print axioms revealment_budget_stopped_le

set_option linter.hashCommand false in
#print axioms finiteBox_comparison_of_sourceKL_le

set_option linter.hashCommand false in
#print axioms finiteBox_comparison_greedy_le

set_option linter.hashCommand false in
#print axioms finiteBox_comparison_of_sourceKL_le_sharp

set_option linter.hashCommand false in
#print axioms finiteBox_comparison_greedy_le_sharp

end LRP.Reveal

namespace LRP.Reveal

set_option linter.hashCommand false in
#print axioms sum_rev_halted_le_le

set_option linter.hashCommand false in
#print axioms klHalt_le_budget_le

set_option linter.hashCommand false in
#print axioms twoIntensity_tail_le_susceptibility_halted_le

set_option linter.hashCommand false in
#print axioms twoIntensity_tail_le_susceptibility_halted_le_sharp

set_option linter.hashCommand false in
#print axioms finiteBox_comparison_halted_le

set_option linter.hashCommand false in
#print axioms finiteBox_comparison_halted_le_sharp

end LRP.Reveal

/-! ## The canonical assembly with named residuals

`TwoIntensityWindow.finiteBox_comparison` and the accepted `SourcePinsker`/`CanonicalSource`
route to `M.TwoIntensityTailComparisonFinite A` through hypotheses (`hwin`, or `hEv`/`hKL`/`hRev`)
that mix the finite box with the canonical model.  Here the box comparison
`finiteBox_comparison_halted_le` has *no* residual probabilistic input, so the whole residual
content of the canonical comparison is isolated in exactly two named hypotheses:

* `hHom` — the **homogeneity residual**, in the monotone form `∀ v, weightAt v ≤ A` that actually
  holds for the induced graph on a vertex window (see the header of this module);
* `hEv`, `hChi` — the **projective/marginal residual**: the canonical window event mass is the
  box event mass, and the canonical window susceptibility is the box expectation.  This is the
  content of the vertex-window ↔ finite-edge-box identification.  It is *not* proved here, and in
  the actual long-range model it must additionally account for paths that leave the window,
  because `clusterVolIn ω 0 ↑F` counts connections through edges with an endpoint outside `F`.

Nothing about the conclusion is assumed: `hEv` and `hChi` carry the window mass and the window
integral, never `χ`, and there is no transcript, entropy or halting hypothesis left. -/

namespace PercLib.CriticalLRP
namespace Orchestration
namespace SourceModelData

open MeasureTheory Set
open scoped ENNReal NNReal Topology

variable (M : SourceModelData)

/-- From the monotone incident-weight bound at a nonempty box, `0 ≤ A`. -/
theorem nonneg_of_weightAt_le {bV bE : Type*} [Fintype bE] [DecidableEq bV]
    {bL bR : bE → bV} {bJ : bE → ℝ} {bRoot : bV} {A : ℝ} (hJ : ∀ e, 0 < bJ e)
    (hA : ∀ v, LRP.Reveal.weightAt bL bR bJ v ≤ A) : 0 ≤ A :=
  (LRP.Reveal.weightAt_nonneg (fun e => (hJ e).le) bRoot).trans (hA bRoot)

/-- **One window of the canonical comparison.**  The box comparison in `ℝ` at the finite box
`(bV, bE, bL, bR, bJ)`, transported to the canonical window `F` by the two projective/marginal
identifications `hEv₂` (the `β₂`-event mass) and `hChi₁` (the `β₁`-window susceptibility).  The
coefficient is the source's `4A/β₁`. -/
theorem window_le_of_box {bV bE : Type*} [Fintype bV] [Fintype bE] [DecidableEq bV]
    [DecidableEq bE] (bL bR : bE → bV) (bJ : bE → ℝ) (bRoot : bV) (bD : bE) (F : Finset M.V)
    {A : ℝ} {β₁ β₂ : ℝ≥0} {k : ℕ} (hJ : ∀ e, 0 < bJ e)
    (hHom : ∀ v, LRP.Reveal.weightAt bL bR bJ v ≤ A) (hβ₁ : 0 < β₁) (hβ : β₁ ≤ β₂)
    (hk : 1 ≤ k)
    (hEv₂ : (M.law β₂) {ω : Config M.V | (k : ℝ≥0∞) ≤
        clusterVolIn ω (0 : M.V) ((F : Finset M.V) : Set M.V)}
      = ENNReal.ofReal (LRP.evProb bJ (β₂ : ℝ)
          {ω : bE → Bool | k ≤ (LRP.Reveal.clusterF bL bR ω bRoot).card}))
    (hChi₁ : ∫⁻ ω, clusterVolIn ω (0 : M.V) ((F : Finset M.V) : Set M.V) ∂(M.law β₁)
      = ENNReal.ofReal (∑ ω : bE → Bool, LRP.confWeight bJ (β₁ : ℝ) ω
          * ((LRP.Reveal.clusterF bL bR ω bRoot).card : ℝ))) :
    (M.law β₂) {ω : Config M.V | (k : ℝ≥0∞) ≤
        clusterVolIn ω (0 : M.V) ((F : Finset M.V) : Set M.V)}
      ≤ ENNReal.ofReal (2 / (k : ℝ) + 4 * A / (β₁ : ℝ) * ((β₂ : ℝ) - (β₁ : ℝ)) ^ 2)
        * ∫⁻ ω, clusterVolIn ω (0 : M.V) ((F : Finset M.V) : Set M.V) ∂(M.law β₁) := by
  have hβ₁R : (0 : ℝ) < (β₁ : ℝ) := by exact_mod_cast hβ₁
  have hβR : (β₁ : ℝ) ≤ (β₂ : ℝ) := by exact_mod_cast hβ
  have hbox := LRP.Reveal.finiteBox_comparison_halted_le bL bR hk (root := bRoot) bD
    (J := bJ) (A := A) (β₁ := (β₁ : ℝ)) (β₂ := (β₂ : ℝ)) hJ hβ₁R hβR hHom
  have hc0 : (0 : ℝ) ≤ 2 / (k : ℝ) + 4 * A / (β₁ : ℝ) * ((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 := by
    have hA0 := nonneg_of_weightAt_le (bRoot := bRoot) hJ hHom
    have h1 : (0 : ℝ) ≤ 4 * A / (β₁ : ℝ) := by positivity
    have h2 : (0 : ℝ) ≤ ((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 := sq_nonneg _
    have h3 : (0 : ℝ) ≤ 2 / (k : ℝ) := by positivity
    nlinarith [mul_nonneg h1 h2]
  rw [hEv₂, hChi₁, ← ENNReal.ofReal_mul hc0]
  exact ENNReal.ofReal_le_ofReal hbox

/-- The `_sharp` form of `window_le_of_box`: source coefficient `A/β₁` in place of `4A/β₁`. -/
theorem window_le_of_box_sharp {bV bE : Type*} [Fintype bV] [Fintype bE] [DecidableEq bV]
    [DecidableEq bE] (bL bR : bE → bV) (bJ : bE → ℝ) (bRoot : bV) (bD : bE) (F : Finset M.V)
    {A : ℝ} {β₁ β₂ : ℝ≥0} {k : ℕ} (hJ : ∀ e, 0 < bJ e)
    (hHom : ∀ v, LRP.Reveal.weightAt bL bR bJ v ≤ A) (hβ₁ : 0 < β₁) (hβ : β₁ ≤ β₂)
    (hk : 1 ≤ k)
    (hEv₂ : (M.law β₂) {ω : Config M.V | (k : ℝ≥0∞) ≤
        clusterVolIn ω (0 : M.V) ((F : Finset M.V) : Set M.V)}
      = ENNReal.ofReal (LRP.evProb bJ (β₂ : ℝ)
          {ω : bE → Bool | k ≤ (LRP.Reveal.clusterF bL bR ω bRoot).card}))
    (hChi₁ : ∫⁻ ω, clusterVolIn ω (0 : M.V) ((F : Finset M.V) : Set M.V) ∂(M.law β₁)
      = ENNReal.ofReal (∑ ω : bE → Bool, LRP.confWeight bJ (β₁ : ℝ) ω
          * ((LRP.Reveal.clusterF bL bR ω bRoot).card : ℝ))) :
    (M.law β₂) {ω : Config M.V | (k : ℝ≥0∞) ≤
        clusterVolIn ω (0 : M.V) ((F : Finset M.V) : Set M.V)}
      ≤ ENNReal.ofReal (2 / (k : ℝ) + A / (β₁ : ℝ) * ((β₂ : ℝ) - (β₁ : ℝ)) ^ 2)
        * ∫⁻ ω, clusterVolIn ω (0 : M.V) ((F : Finset M.V) : Set M.V) ∂(M.law β₁) := by
  have hβ₁R : (0 : ℝ) < (β₁ : ℝ) := by exact_mod_cast hβ₁
  have hβR : (β₁ : ℝ) ≤ (β₂ : ℝ) := by exact_mod_cast hβ
  have hbox := LRP.Reveal.finiteBox_comparison_halted_le_sharp bL bR hk (root := bRoot) bD
    (J := bJ) (A := A) (β₁ := (β₁ : ℝ)) (β₂ := (β₂ : ℝ)) hJ hβ₁R hβR hHom
  have hc0 : (0 : ℝ) ≤ 2 / (k : ℝ) + A / (β₁ : ℝ) * ((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 := by
    have hA0 := nonneg_of_weightAt_le (bRoot := bRoot) hJ hHom
    have h1 : (0 : ℝ) ≤ A / (β₁ : ℝ) := div_nonneg hA0 hβ₁R.le
    have h2 : (0 : ℝ) ≤ ((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 := sq_nonneg _
    have h3 : (0 : ℝ) ≤ 2 / (k : ℝ) := by positivity
    nlinarith [mul_nonneg h1 h2]
  rw [hEv₂, hChi₁, ← ENNReal.ofReal_mul hc0]
  exact ENNReal.ofReal_le_ofReal hbox

/-- **The canonical real two-intensity comparison from window box data.**  If every window `F m`
of a monotone exhaustion carries a finite box `(bV m, bE m, bL m, bR m, bJ m)` with root
`bRoot m` such that

* the incident weights of the box are bounded by `A` (`hHom`),
* the canonical window tail mass equals the box tail mass at every intensity and every `k`
  (`hEv`), and
* the canonical window susceptibility equals the box expectation at every intensity (`hChi`),

then `TwoIntensityTailComparisonFinite A` holds with the source's constant `4A/β₁`.  Feeding it
to `TwoIntensityTailComparison.exists_criticalVolumeTail_of_twoIntensityComparison` gives the
`n^{-1/2}` volume tail of Proposition I.4.15 Case 3. -/
theorem twoIntensityTailComparisonFinite_of_windowBox {A : ℝ}
    (bV bE : ℕ → Type) (instV : ∀ m, Fintype (bV m)) (instE : ∀ m, Fintype (bE m))
    (decV : ∀ m, DecidableEq (bV m)) (decE : ∀ m, DecidableEq (bE m))
    (bL bR : ∀ m, bE m → bV m) (bJ : ∀ m, bE m → ℝ) (bRoot : ∀ m, bV m)
    (bD : ∀ m, bE m) (F : ℕ → Finset M.V) (hmono : Monotone F)
    (hF : ∀ s : Finset M.V, ∃ m, s ⊆ F m)
    (hJ : ∀ (m : ℕ) (e : bE m), 0 < bJ m e)
    (hHom : ∀ (m : ℕ) (v : bV m), LRP.Reveal.weightAt (bL m) (bR m) (bJ m) v ≤ A)
    (hEv : ∀ (m : ℕ) (β : ℝ≥0), 0 < β → ∀ k : ℕ,
      (M.law β) {ω : Config M.V | (k : ℝ≥0∞) ≤
          clusterVolIn ω (0 : M.V) ((F m : Finset M.V) : Set M.V)}
        = ENNReal.ofReal (LRP.evProb (bJ m) (β : ℝ)
            {ω : bE m → Bool | k ≤ (LRP.Reveal.clusterF (bL m) (bR m) ω (bRoot m)).card}))
    (hChi : ∀ (m : ℕ) (β : ℝ≥0), 0 < β →
      ∫⁻ ω, clusterVolIn ω (0 : M.V) ((F m : Finset M.V) : Set M.V) ∂(M.law β)
        = ENNReal.ofReal (∑ ω : bE m → Bool, LRP.confWeight (bJ m) (β : ℝ) ω
            * ((LRP.Reveal.clusterF (bL m) (bR m) ω (bRoot m)).card : ℝ))) :
    M.TwoIntensityTailComparisonFinite A := by
  have hA0 : 0 ≤ A :=
    @nonneg_of_weightAt_le (bV 0) (bE 0) (instE 0) (decV 0) (bL 0) (bR 0) (bJ 0) (bRoot 0) A
      (fun e => hJ 0 e) (hHom 0)
  refine M.twoIntensityTailComparisonFinite_of_window hA0 F hmono hF ?_
  intro β₁ β₂ m k hβ₁ hβ hk
  have hβ₂ : 0 < β₂ := lt_of_lt_of_le hβ₁ hβ
  exact @window_le_of_box M (bV m) (bE m) (instV m) (instE m) (decV m) (decE m)
    (bL m) (bR m) (bJ m) (bRoot m) (bD m) (F m) A β₁ β₂ k
    (fun e => hJ m e) (hHom m) hβ₁ hβ hk (hEv m β₂ hβ₂ k) (hChi m β₁ hβ₁)

/-- **The sharpened canonical comparison from window box data.**  Identical hypotheses; the
conclusion is `TwoIntensityTailComparisonFinite (A / 4)`, i.e. the source's coefficient
`4A/β₁` replaced by `A/β₁`, exactly as in `RelativeEntropy/SharpFiniteBox`.  No `0 ≤ A` side
condition is needed: it is derived from `hHom`. -/
theorem twoIntensityTailComparisonFinite_of_windowBox_sharp {A : ℝ}
    (bV bE : ℕ → Type) (instV : ∀ m, Fintype (bV m)) (instE : ∀ m, Fintype (bE m))
    (decV : ∀ m, DecidableEq (bV m)) (decE : ∀ m, DecidableEq (bE m))
    (bL bR : ∀ m, bE m → bV m) (bJ : ∀ m, bE m → ℝ) (bRoot : ∀ m, bV m)
    (bD : ∀ m, bE m) (F : ℕ → Finset M.V) (hmono : Monotone F)
    (hF : ∀ s : Finset M.V, ∃ m, s ⊆ F m)
    (hJ : ∀ (m : ℕ) (e : bE m), 0 < bJ m e)
    (hHom : ∀ (m : ℕ) (v : bV m), LRP.Reveal.weightAt (bL m) (bR m) (bJ m) v ≤ A)
    (hEv : ∀ (m : ℕ) (β : ℝ≥0), 0 < β → ∀ k : ℕ,
      (M.law β) {ω : Config M.V | (k : ℝ≥0∞) ≤
          clusterVolIn ω (0 : M.V) ((F m : Finset M.V) : Set M.V)}
        = ENNReal.ofReal (LRP.evProb (bJ m) (β : ℝ)
            {ω : bE m → Bool | k ≤ (LRP.Reveal.clusterF (bL m) (bR m) ω (bRoot m)).card}))
    (hChi : ∀ (m : ℕ) (β : ℝ≥0), 0 < β →
      ∫⁻ ω, clusterVolIn ω (0 : M.V) ((F m : Finset M.V) : Set M.V) ∂(M.law β)
        = ENNReal.ofReal (∑ ω : bE m → Bool, LRP.confWeight (bJ m) (β : ℝ) ω
            * ((LRP.Reveal.clusterF (bL m) (bR m) ω (bRoot m)).card : ℝ))) :
    M.TwoIntensityTailComparisonFinite (A / 4) := by
  have hA0 : 0 ≤ A :=
    @nonneg_of_weightAt_le (bV 0) (bE 0) (instE 0) (decV 0) (bL 0) (bR 0) (bJ 0) (bRoot 0) A
      (fun e => hJ 0 e) (hHom 0)
  refine M.twoIntensityTailComparisonFinite_of_window_sharp hA0 F hmono hF ?_
  intro β₁ β₂ m k hβ₁ hβ hk
  have hβ₂ : 0 < β₂ := lt_of_lt_of_le hβ₁ hβ
  exact @window_le_of_box_sharp M (bV m) (bE m) (instV m) (instE m) (decV m) (decE m)
    (bL m) (bR m) (bJ m) (bRoot m) (bD m) (F m) A β₁ β₂ k
    (fun e => hJ m e) (hHom m) hβ₁ hβ hk (hEv m β₂ hβ₂ k) (hChi m β₁ hβ₁)

/-- **The canonical `ℝ≥0∞` comparison from window box data.**  Same hypotheses as
`twoIntensityTailComparisonFinite_of_windowBox` and the same source constant `4A/β₁`, but the
conclusion is the `ℝ≥0∞` form, which stays true at infinite susceptibility: no condition on `χ` is
needed anywhere.  This is the form in which the two-intensity comparison can be stated without a
finiteness side condition; the real form follows at finite `χ` by
`twoIntensityTailComparisonFinite_of_ENN`. -/
theorem twoIntensityTailComparisonENN_of_windowBox {A : ℝ}
    (bV bE : ℕ → Type) (instV : ∀ m, Fintype (bV m)) (instE : ∀ m, Fintype (bE m))
    (decV : ∀ m, DecidableEq (bV m)) (decE : ∀ m, DecidableEq (bE m))
    (bL bR : ∀ m, bE m → bV m) (bJ : ∀ m, bE m → ℝ) (bRoot : ∀ m, bV m)
    (bD : ∀ m, bE m) (F : ℕ → Finset M.V) (hmono : Monotone F)
    (hF : ∀ s : Finset M.V, ∃ m, s ⊆ F m)
    (hJ : ∀ (m : ℕ) (e : bE m), 0 < bJ m e)
    (hHom : ∀ (m : ℕ) (v : bV m), LRP.Reveal.weightAt (bL m) (bR m) (bJ m) v ≤ A)
    (hEv : ∀ (m : ℕ) (β : ℝ≥0), 0 < β → ∀ k : ℕ,
      (M.law β) {ω : Config M.V | (k : ℝ≥0∞) ≤
          clusterVolIn ω (0 : M.V) ((F m : Finset M.V) : Set M.V)}
        = ENNReal.ofReal (LRP.evProb (bJ m) (β : ℝ)
            {ω : bE m → Bool | k ≤ (LRP.Reveal.clusterF (bL m) (bR m) ω (bRoot m)).card}))
    (hChi : ∀ (m : ℕ) (β : ℝ≥0), 0 < β →
      ∫⁻ ω, clusterVolIn ω (0 : M.V) ((F m : Finset M.V) : Set M.V) ∂(M.law β)
        = ENNReal.ofReal (∑ ω : bE m → Bool, LRP.confWeight (bJ m) (β : ℝ) ω
            * ((LRP.Reveal.clusterF (bL m) (bR m) ω (bRoot m)).card : ℝ))) :
    M.TwoIntensityTailComparisonENN A := by
  have hA0 : 0 ≤ A :=
    @nonneg_of_weightAt_le (bV 0) (bE 0) (instE 0) (decV 0) (bL 0) (bR 0) (bJ 0) (bRoot 0) A
      (fun e => hJ 0 e) (hHom 0)
  refine M.twoIntensityTailComparisonENN_of_window hA0 F hmono hF ?_
  intro β₁ β₂ m k hβ₁ hβ hk
  have hβ₂ : 0 < β₂ := lt_of_lt_of_le hβ₁ hβ
  exact @window_le_of_box M (bV m) (bE m) (instV m) (instE m) (decV m) (decE m)
    (bL m) (bR m) (bJ m) (bRoot m) (bD m) (F m) A β₁ β₂ k
    (fun e => hJ m e) (hHom m) hβ₁ hβ hk (hEv m β₂ hβ₂ k) (hChi m β₁ hβ₁)

/-- **The sharpened canonical `ℝ≥0∞` comparison from window box data**: coefficient `A/β₁` in
place of `4A/β₁`, and no condition on `χ`. -/
theorem twoIntensityTailComparisonENN_of_windowBox_sharp {A : ℝ}
    (bV bE : ℕ → Type) (instV : ∀ m, Fintype (bV m)) (instE : ∀ m, Fintype (bE m))
    (decV : ∀ m, DecidableEq (bV m)) (decE : ∀ m, DecidableEq (bE m))
    (bL bR : ∀ m, bE m → bV m) (bJ : ∀ m, bE m → ℝ) (bRoot : ∀ m, bV m)
    (bD : ∀ m, bE m) (F : ℕ → Finset M.V) (hmono : Monotone F)
    (hF : ∀ s : Finset M.V, ∃ m, s ⊆ F m)
    (hJ : ∀ (m : ℕ) (e : bE m), 0 < bJ m e)
    (hHom : ∀ (m : ℕ) (v : bV m), LRP.Reveal.weightAt (bL m) (bR m) (bJ m) v ≤ A)
    (hEv : ∀ (m : ℕ) (β : ℝ≥0), 0 < β → ∀ k : ℕ,
      (M.law β) {ω : Config M.V | (k : ℝ≥0∞) ≤
          clusterVolIn ω (0 : M.V) ((F m : Finset M.V) : Set M.V)}
        = ENNReal.ofReal (LRP.evProb (bJ m) (β : ℝ)
            {ω : bE m → Bool | k ≤ (LRP.Reveal.clusterF (bL m) (bR m) ω (bRoot m)).card}))
    (hChi : ∀ (m : ℕ) (β : ℝ≥0), 0 < β →
      ∫⁻ ω, clusterVolIn ω (0 : M.V) ((F m : Finset M.V) : Set M.V) ∂(M.law β)
        = ENNReal.ofReal (∑ ω : bE m → Bool, LRP.confWeight (bJ m) (β : ℝ) ω
            * ((LRP.Reveal.clusterF (bL m) (bR m) ω (bRoot m)).card : ℝ))) :
    M.TwoIntensityTailComparisonENN (A / 4) := by
  have hA0 : 0 ≤ A :=
    @nonneg_of_weightAt_le (bV 0) (bE 0) (instE 0) (decV 0) (bL 0) (bR 0) (bJ 0) (bRoot 0) A
      (fun e => hJ 0 e) (hHom 0)
  refine M.twoIntensityTailComparisonENN_of_window_sharp hA0 F hmono hF ?_
  intro β₁ β₂ m k hβ₁ hβ hk
  have hβ₂ : 0 < β₂ := lt_of_lt_of_le hβ₁ hβ
  exact @window_le_of_box_sharp M (bV m) (bE m) (instV m) (instE m) (decV m) (decE m)
    (bL m) (bR m) (bJ m) (bRoot m) (bD m) (F m) A β₁ β₂ k
    (fun e => hJ m e) (hHom m) hβ₁ hβ hk (hEv m β₂ hβ₂ k) (hChi m β₁ hβ₁)

/-! ### ENN-real separation

The source's statement is a real inequality with the real susceptibility `χ_{β₁}`; the
`ℝ≥0∞` form is the version that stays true when `χ_{β₁} = ∞`.  The two are equivalent at finite
`χ_{β₁}`; without that proviso the real form fails, see `LRP.Sharp.ht_uncut_real_form_false`
in `RelativeEntropy/UncutRefutation.lean`. -/

/-- The `ℝ≥0∞` comparison implies the real one at finite susceptibility. -/
theorem twoIntensityTailComparisonFinite_of_ENN {A : ℝ} (hA : 0 ≤ A)
    (h : M.TwoIntensityTailComparisonENN A) : M.TwoIntensityTailComparisonFinite A := by
  intro β₁ β₂ n hβ₁ hβ hk hχ
  have hβ₁R : (0 : ℝ) < (β₁ : ℝ) := by exact_mod_cast hβ₁
  have hENN := h β₁ β₂ n hβ₁ hβ hk
  have hc0 : (0 : ℝ) ≤ 2 / (n : ℝ) + 4 * A / (β₁ : ℝ) * ((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 := by
    have h1 : (0 : ℝ) ≤ 4 * A / (β₁ : ℝ) := by positivity
    have h2 : (0 : ℝ) ≤ ((β₂ : ℝ) - (β₁ : ℝ)) ^ 2 := sq_nonneg _
    have h3 : (0 : ℝ) ≤ 2 / (n : ℝ) := by positivity
    nlinarith [mul_nonneg h1 h2]
  have hfin : ENNReal.ofReal (2 / (n : ℝ) + 4 * A / (β₁ : ℝ) * ((β₂ : ℝ) - (β₁ : ℝ)) ^ 2)
      * M.lawSusceptibility β₁ ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hχ
  have h2 := ENNReal.toReal_mono hfin hENN
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc0] at h2
  exact h2

/-- The real comparison plus finiteness of `χ` is production's real comparison.  This is the
exact separation between production's `TwoIntensityTailComparison` (no finiteness proviso, hence
false in general) and the source's real statement. -/
theorem twoIntensityTailComparison_of_finite {A : ℝ}
    (h : M.TwoIntensityTailComparisonFinite A)
    (hfin : ∀ β : ℝ≥0, 0 < β → M.lawSusceptibility β ≠ ⊤) :
    M.TwoIntensityTailComparison A := by
  intro β₁ β₂ n hβ₁ hβ hk
  exact h β₁ β₂ n hβ₁ hβ hk (hfin β₁ hβ₁)

end SourceModelData
end Orchestration
end PercLib.CriticalLRP

namespace PercLib.CriticalLRP.Orchestration.SourceModelData

set_option linter.hashCommand false in
#print axioms nonneg_of_weightAt_le

set_option linter.hashCommand false in
#print axioms window_le_of_box

set_option linter.hashCommand false in
#print axioms window_le_of_box_sharp

set_option linter.hashCommand false in
#print axioms twoIntensityTailComparisonFinite_of_windowBox

set_option linter.hashCommand false in
#print axioms twoIntensityTailComparisonFinite_of_windowBox_sharp

set_option linter.hashCommand false in
#print axioms twoIntensityTailComparisonFinite_of_ENN

set_option linter.hashCommand false in
#print axioms twoIntensityTailComparison_of_finite

set_option linter.hashCommand false in
#print axioms twoIntensityTailComparisonENN_of_windowBox

set_option linter.hashCommand false in
#print axioms twoIntensityTailComparisonENN_of_windowBox_sharp

end PercLib.CriticalLRP.Orchestration.SourceModelData

/-! ## The projective residual is not the naive induced-graph identification

`clusterVolIn ω v W` is `|cluster ω v ∩ W|`: the volume counts the *ambient* cluster and then
intersects it with the window.  Connections through edges with an endpoint outside `W` are
therefore included.  The three-vertex example below makes the difference exact: the window
`{0,1}` carries no induced edge at all (both edges have right endpoint `2`), so the induced
finite box on `{0,1}` is the edgeless box with root cluster `{0}` of size `1`, while in the
ambient graph the root cluster is `{0,2,1}` and its intersection with the window has size `2`.

Consequently the projective/marginal residual `hEv` of
`twoIntensityTailComparisonFinite_of_windowBox` must be an identity for the *ambient* window mass
(or must carry the exterior-edge accounting);
it cannot be replaced by a computation in the induced finite box. -/

namespace LRP
namespace Reveal

/-- The left endpoint of the two-edge example: edge `false` leaves `0`, edge `true` leaves `1`. -/
def extLft : Bool → Fin 3 := fun b => if b then 1 else 0

/-- Both edges of the two-edge example end at the exterior vertex `2`. -/
def extRgt : Bool → Fin 3 := fun _ => 2

/-- The window `{0,1}` carries no induced edge: every edge has an endpoint outside it. -/
theorem ext_induced_empty (e : Bool) :
    ¬ (extLft e ∈ ({0, 1} : Finset (Fin 3)) ∧ extRgt e ∈ ({0, 1} : Finset (Fin 3))) := by
  intro h
  have h2 : (2 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) := h.2
  simp at h2

/-- **The ambient root cluster leaves the window.**  With both edges open, the vertex `1` of the
window is reached from `0` only through the exterior vertex `2`, so the root cluster is
`{0,2,1}` and is not contained in `{0,1}`. -/
theorem ext_cluster_leaves_window :
    ∃ ω : Bool → Bool, ¬ clusterF extLft extRgt ω 0 ⊆ ({0, 1} : Finset (Fin 3)) := by
  refine ⟨fun _ => true, fun hsub => ?_⟩
  have hmem : (2 : Fin 3) ∈ clusterF extLft extRgt (fun _ => true) 0 := by
    rw [mem_clusterF]
    exact reach_of_adj ⟨false, rfl, Or.inl ⟨rfl, rfl⟩⟩
  have h2 := hsub hmem
  simp at h2

end Reveal
end LRP

namespace LRP.Reveal

set_option linter.hashCommand false in
#print axioms iso_weightAt_le

set_option linter.hashCommand false in
#print axioms iso_no_homogeneous

set_option linter.hashCommand false in
#print axioms iso_clusterF

set_option linter.hashCommand false in
#print axioms iso_evProb_two

set_option linter.hashCommand false in
#print axioms iso_comparison_unconditional

set_option linter.hashCommand false in
#print axioms iso_comparison_two_unconditional

end LRP.Reveal

namespace LRP.Reveal

set_option linter.hashCommand false in
#print axioms ext_induced_empty

set_option linter.hashCommand false in
#print axioms ext_cluster_leaves_window

end LRP.Reveal
