/-
Copyright (c) 2026 PercLib contributors. Released under Apache 2.0.

Integrated from the accepted Ultramath candidate `smx0lefju/m4`, direction A.

# The halted transcript: conditional chain rule and the padding-free estimate

Source: T. Hutchcroft, *Critical long-range percolation I*, arXiv:2508.18807v1, and
T. Hutchcroft, *On the derivation of mean-field percolation critical exponents from the
triangle condition*, arXiv:2106.06400, Section 3.

The proof of Theorem 3.1 of arXiv:2106.06400 compares the law of the observed transcript
under two intensities.  The transcript is `{0,1,∅}`-valued: after the decision tree halts the
observation is `∅`, and the conditional relative entropy of `∅` given a halted prefix is `0`.
For a finite edge set a decision tree cannot stand still, so `LRP.Reveal.greedyPlan` pads with
unqueried edges after the exploration has stopped; that padding contributes the extra term of
`LRP.Reveal.klPath_le_rev_add_padding`.  This file removes it by working with the halted
transcript itself.

The instrument is `LRP.Reveal.klHalt`, the relative entropy of the halting atom of each
configuration (the atom is the fibre of the stopping answer path; `evProb_fibre_tau` shows its
mass is the path weight `prefMass` at the halting time `tau`).  The main results are

* `klHalt_eq_chain`: the conditional chain rule of the halted transcript,
  `klHalt = ∑_{j<#E} ∑_{y} [y active at j] prefMass₁(j,y) · bkl(bem₁,bem₂)(σ_j(y))`:
  only the *active* prefixes contribute, the halted ones cost nothing;
* `klHalt_le_rev`: consequently `klHalt ≤ c · ∑_e J_e Rev_{β₁}(#E,e)` with
  `c = (β₂-β₁)²/(2β₁)`, the source's estimate *without* a padding term;
* `klHalt_le_budget`: the same with the revealment budget `A · ∑_{k≤n} P(|K| ≥ k)`;
* `klPath_eq_klHalt_add_padding`: `klPath = klHalt + (nonnegative padding part)`, which
  identifies the padding term of `klPath_le_rev_add_padding` exactly.

Everything is a finite computation over the model's own product measure `LRP.confWeight`;
nothing is asserted about infinite volume.

## Build

`Bridge` is the accepted finite bridge `.ultramath/smx01s0xw/m3/Bridge.lean`, built here as a
module on `LEAN_PATH`; see `README.md` for the two commands.
-/
module

public import PercLib.CriticalLRP.Analysis.SecondMomentCase3.CriticalVolumeTail.Entropy.Halted

/-!
# The halted transcript: conditional chain rule and the padding-free estimate
-/

set_option autoImplicit false
set_option linter.hashCommand false

@[expose] public section

open Finset

namespace LRP
namespace Reveal

section NoInst

variable {E : Type*}

/-! ## The per-step weight and log-ratio along a run

The weight `bemAt J β j ω` is the Bernoulli weight of the bit revealed at step `j` of the run
on `ω`; the product of these weights over `j < n` is the weight of the answer path of `ω` at
depth `n` (`prefMass_ans`).  This is the factorisation that makes the log-ratio of two path
weights telescope over the steps (`log_atom_ratio`). -/

/-- The Bernoulli weight of the bit revealed at step `j` of the run of `σ` on `ω`. -/
noncomputable def bemAt (J : E → ℝ) (β : ℝ) (σ : QueryPlan E) (j : ℕ)
    (ω : E → Bool) : ℝ :=
  bem J β (σ j (ans σ ω j)) (ω (σ j (ans σ ω j)))

/-- The one-step log-likelihood ratio at step `j` of the run of `σ` on `ω`. -/
noncomputable def lrAt (J : E → ℝ) (β₁ β₂ : ℝ) (σ : QueryPlan E) (j : ℕ)
    (ω : E → Bool) : ℝ :=
  Real.log (bemAt J β₁ σ j ω / bemAt J β₂ σ j ω)

/-- The weight of the revealed bit is positive. -/
theorem bemAt_pos {J : E → ℝ} {β : ℝ} (hJ : ∀ e, 0 < J e) (hβ : 0 < β)
    (σ : QueryPlan E) (j : ℕ) (ω : E → Bool) : 0 < bemAt J β σ j ω :=
  bem_pos hJ hβ _ _

theorem bemAt_ne_zero {J : E → ℝ} {β : ℝ} (hJ : ∀ e, 0 < J e) (hβ : 0 < β)
    (σ : QueryPlan E) (j : ℕ) (ω : E → Bool) : bemAt J β σ j ω ≠ 0 :=
  (bemAt_pos hJ hβ σ j ω).ne'

/-- The bit recorded at step `j` of the answer path of `ω` is the revealed bit at step `j`. -/
theorem ans_val (σ : QueryPlan E) (ω : E → Bool) {m : ℕ} (j : Fin m) :
    ans σ ω m j = ω (σ j.val (ans σ ω j.val)) := by
  have h := (ans_iff σ (ans σ ω m) ω).mp rfl j
  rw [qe_ans] at h
  exact h.symm

/-- **The weight of the answer path is the product of the revealed bits' weights.** -/
theorem prefMass_ans (J : E → ℝ) (β : ℝ) (σ : QueryPlan E) (ω : E → Bool) (m : ℕ) :
    prefMass J β σ m (ans σ ω m) = ∏ j : Fin m, bemAt J β σ j.val ω := by
  rw [prefMass]
  exact Finset.prod_congr rfl fun j _ => by simp only [bemAt, qe_ans, ans_val]

/-- **The log-ratio of the two path weights telescopes over the steps.** -/
theorem log_atom_ratio {J : E → ℝ} {β₁ β₂ : ℝ} (hJ : ∀ e, 0 < J e)
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (σ : QueryPlan E) (ω : E → Bool) (m : ℕ) :
    Real.log (prefMass J β₁ σ m (ans σ ω m) / prefMass J β₂ σ m (ans σ ω m))
      = ∑ j : Fin m, lrAt J β₁ β₂ σ j.val ω := by
  have h1 : prefMass J β₁ σ m (ans σ ω m) / prefMass J β₂ σ m (ans σ ω m)
      = ∏ j : Fin m, (bemAt J β₁ σ j.val ω / bemAt J β₂ σ j.val ω) := by
    rw [prefMass_ans, prefMass_ans, ← Finset.prod_div_distrib]
  rw [h1, Real.log_prod (fun j _ =>
    div_ne_zero (bemAt_ne_zero hJ hβ₁ σ j.val ω) (bemAt_ne_zero hJ hβ₂ σ j.val ω))]
  simp only [lrAt]

end NoInst

variable {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]

/-! ## Halting: activity is exactly `j < tau`

The exploration is active at step `j` along the run on `ω` exactly when the halting time
`LRP.Reveal.tau` has not been reached.  The forward implication is
`LRP.Reveal.active_of_lt_tau`; the converse is the freezing of a stopped state. -/

/-- After the halting time the exploration is no longer active. -/
theorem not_active_of_tau_le (lft rgt : E → V) (n : ℕ) (root : V) (dflt : E) {ω : E → Bool}
    {j : ℕ} (hj : tau lft rgt n root dflt ω ≤ j) :
    ¬ Active lft rgt n
      (gAux lft rgt n root dflt j (ans (greedyPlan lft rgt n root dflt) ω j)).1 := by
  have hs : Stalled lft rgt n ω root (tau lft rgt n root dflt ω) := by
    rw [stalled_iff_not_active_ans]
    exact tau_not_active lft rgt n root dflt ω
  rw [← stalled_iff_not_active_ans]
  exact stalled_mono hj hs

/-- **Activity is `j < tau`**: along the run on `ω` the exploration is active at step `j`
exactly when the halting time has not been reached. -/
theorem active_iff_lt_tau (lft rgt : E → V) (n : ℕ) (root : V) (dflt : E) (ω : E → Bool)
    (j : ℕ) :
    Active lft rgt n
        (gAux lft rgt n root dflt j (ans (greedyPlan lft rgt n root dflt) ω j)).1
      ↔ j < tau lft rgt n root dflt ω := by
  constructor
  · intro hA
    by_contra h
    exact not_active_of_tau_le lft rgt n root dflt (le_of_not_gt h) hA
  · intro hj
    exact active_of_lt_tau lft rgt n root dflt hj

/-! ## The halted transcript: the truncated path representation

The halted transcript of `ω` is the pair `(tau ω, ans ω (tau ω))`: the halting time together
with the answers up to it.  Its divergence is `klHalt`.  The two lemmas below rewrite the
divergence as a sum over the truncation depth `Fin #E` (`klHalt_eq_sum_fin`) and then, using
that the padding beyond `tau` is inactive, as the chain rule over the active prefixes
(`klHalt_eq_chain`). -/

section Halt

variable {lft rgt : E → V} {n : ℕ} {root : V} {dflt : E}

omit [Fintype E] [DecidableEq E] in
/-- The open probability of a single edge of the model lies below one. -/
theorem bem_true_lt_one (J : E → ℝ) (β : ℝ) (e : E) : bem J β e true < 1 := by
  have := Real.exp_pos (-(β * J e))
  simp only [bem, ite_true, openProb]
  linarith

omit [Fintype E] [DecidableEq E] in
/-- The open probability of a single edge of the model is nonnegative. -/
theorem bem_true_nonneg {J : E → ℝ} {β : ℝ} (hJ : ∀ e, 0 < J e) (hβ : 0 < β) (e : E) :
    0 ≤ bem J β e true := by
  have h : -(β * J e) ≤ 0 := by nlinarith [hJ e, hβ]
  have h2 : Real.exp (-(β * J e)) ≤ 1 := Real.exp_le_one_iff.mpr h
  simp only [bem, ite_true, openProb]
  linarith

/-- The weight of the halting atom of `ω` under intensity `β`. -/
noncomputable def atomMass (lft rgt : E → V) (n : ℕ) (root : V) (dflt : E) (J : E → ℝ)
    (β : ℝ) (ω : E → Bool) : ℝ :=
  prefMass J β (gp lft rgt n root dflt) (tau lft rgt n root dflt ω)
    (ans (gp lft rgt n root dflt) ω (tau lft rgt n root dflt ω))

/-- **The halting atom is a cylinder of the model, with mass the path weight.**  The
configurations whose halted transcript agrees with that of `ω` are exactly the fibre of the
answer path of `ω` at depth `tau ω`; its `confWeight`-mass is `atomMass`. -/
theorem evProb_fibre_tau {J : E → ℝ} {β : ℝ} (ω : E → Bool) :
    evProb J β {ω' : E → Bool |
        ans (gp lft rgt n root dflt) ω' (tau lft rgt n root dflt ω)
          = ans (gp lft rgt n root dflt) ω (tau lft rgt n root dflt ω)}
      = atomMass lft rgt n root dflt J β ω :=
  fibre_mass (σ := gp lft rgt n root dflt) (n := tau lft rgt n root dflt ω)
    (x := ans (gp lft rgt n root dflt) ω (tau lft rgt n root dflt ω))
    ((fresh_greedyPlan lft rgt n root dflt).mono (tau_le lft rgt n root dflt ω)) J β

/-- **Decomposition of the halted divergence over the truncation depth.** -/
theorem klHalt_eq_sum_fin {J : E → ℝ} {β₁ β₂ : ℝ} (hJ : ∀ e, 0 < J e)
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) :
    klHalt lft rgt n root dflt J β₁ β₂
      = ∑ j : Fin (Fintype.card E), ∑ ω : E → Bool,
          (if j.val < tau lft rgt n root dflt ω then
            confWeight J β₁ ω * lrAt J β₁ β₂ (gp lft rgt n root dflt) j.val ω
          else 0) := by
  classical
  rw [klHalt]
  have hstep : ∀ ω : E → Bool,
      confWeight J β₁ ω *
        Real.log (prefMass J β₁ (gp lft rgt n root dflt) (tau lft rgt n root dflt ω)
            (ans (gp lft rgt n root dflt) ω (tau lft rgt n root dflt ω)) /
          prefMass J β₂ (gp lft rgt n root dflt) (tau lft rgt n root dflt ω)
            (ans (gp lft rgt n root dflt) ω (tau lft rgt n root dflt ω)))
      = ∑ j : Fin (Fintype.card E),
          (if j.val < tau lft rgt n root dflt ω then
            confWeight J β₁ ω * lrAt J β₁ β₂ (gp lft rgt n root dflt) j.val ω
          else 0) := by
    intro ω
    rw [log_atom_ratio hJ hβ₁ hβ₂, Finset.mul_sum]
    rw [sum_fin_indicator (b := fun k => confWeight J β₁ ω *
      lrAt J β₁ β₂ (gp lft rgt n root dflt) k ω) (m := tau lft rgt n root dflt ω)
      (K := Fintype.card E) (tau_le lft rgt n root dflt ω)]
  exact (Finset.sum_congr rfl fun ω _ => hstep ω).trans Finset.sum_comm

/-- The step-`j` summand of the chain rule, as a function of the answer path of length
`j + 1`: the exploration is active at the prefix exactly when the step is a real query. -/
noncomputable def stepFun (lft rgt : E → V) (n : ℕ) (root : V) (dflt : E) (J : E → ℝ)
    (β₁ β₂ : ℝ) (j : ℕ) (w : Fin (j + 1) → Bool) : ℝ :=
  if Active lft rgt n (gAux lft rgt n root dflt j (Fin.init w)).1 then
    Real.log (bem J β₁ (gp lft rgt n root dflt j (Fin.init w)) (w (Fin.last j)) /
      bem J β₂ (gp lft rgt n root dflt j (Fin.init w)) (w (Fin.last j)))
  else 0

theorem stepFun_ans {J : E → ℝ} {β₁ β₂ : ℝ} (ω : E → Bool) (j : ℕ) :
    stepFun lft rgt n root dflt J β₁ β₂ j (ans (gp lft rgt n root dflt) ω (j + 1))
      = if Active lft rgt n
            (gAux lft rgt n root dflt j (ans (gp lft rgt n root dflt) ω j)).1
        then lrAt J β₁ β₂ (gp lft rgt n root dflt) j ω else 0 := by
  simp only [stepFun, init_ans_succ, last_ans_succ, lrAt, bemAt]

theorem stepFun_snoc {J : E → ℝ} {β₁ β₂ : ℝ} {j : ℕ} (y : Fin j → Bool) (v : Bool) :
    stepFun lft rgt n root dflt J β₁ β₂ j (Fin.snoc y v)
      = if Active lft rgt n (gAux lft rgt n root dflt j y).1
        then Real.log (bem J β₁ (gp lft rgt n root dflt j y) v /
          bem J β₂ (gp lft rgt n root dflt j y) v) else 0 := by
  simp only [stepFun, Fin.init_snoc, Fin.snoc_last]

/-- **The per-step fibre identity.**  For a step depth `j < #E`, the expected one-step
log-likelihood ratio over the configurations that are still active at depth `j` is the
`β₁`-mass of the active `j`-paths times the binary divergence of the two intensities at the
edge queried there.  Halted prefixes contribute nothing. -/
theorem active_step_eq {J : E → ℝ} {β₁ β₂ : ℝ} (j : ℕ) (hj : j < Fintype.card E) :
    ∑ ω : E → Bool,
        (if Active lft rgt n
            (gAux lft rgt n root dflt j (ans (gp lft rgt n root dflt) ω j)).1
          then confWeight J β₁ ω * lrAt J β₁ β₂ (gp lft rgt n root dflt) j ω else 0)
      = ∑ y : Fin j → Bool,
          (if Active lft rgt n (gAux lft rgt n root dflt j y).1
            then prefMass J β₁ (gp lft rgt n root dflt) j y *
              bkl (bem J β₁ (gp lft rgt n root dflt j y) true)
                (bem J β₂ (gp lft rgt n root dflt j y) true) else 0) := by
  classical
  have h1 : ∀ ω : E → Bool,
      (if Active lft rgt n
          (gAux lft rgt n root dflt j (ans (gp lft rgt n root dflt) ω j)).1
        then confWeight J β₁ ω * lrAt J β₁ β₂ (gp lft rgt n root dflt) j ω else 0)
      = stepFun lft rgt n root dflt J β₁ β₂ j (ans (gp lft rgt n root dflt) ω (j + 1)) *
          confWeight J β₁ ω := by
    intro ω
    rw [stepFun_ans]
    by_cases hA : Active lft rgt n
        (gAux lft rgt n root dflt j (ans (gp lft rgt n root dflt) ω j)).1
    · rw [ite_eq_left hA, ite_eq_left hA, mul_comm]
    · rw [ite_eq_right hA, ite_eq_right hA, zero_mul]
  rw [Finset.sum_congr rfl fun ω _ => h1 ω]
  rw [sum_fibre_grouping (lft := lft) (rgt := rgt) (n := n) (root := root) (dflt := dflt)
    (J := J) (β := β₁) (m := j + 1) (by omega) (stepFun lft rgt n root dflt J β₁ β₂ j)]
  rw [sum_snoc (n := j) (f := fun w => stepFun lft rgt n root dflt J β₁ β₂ j w *
    prefMass J β₁ (gp lft rgt n root dflt) (j + 1) w)]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hA : Active lft rgt n (gAux lft rgt n root dflt j y).1
  · have hpt : ∀ v : Bool,
        stepFun lft rgt n root dflt J β₁ β₂ j (Fin.snoc y v) *
            prefMass J β₁ (gp lft rgt n root dflt) (j + 1) (Fin.snoc y v)
          = prefMass J β₁ (gp lft rgt n root dflt) j y *
              (bem J β₁ (gp lft rgt n root dflt j y) v *
                Real.log (bem J β₁ (gp lft rgt n root dflt j y) v /
                  bem J β₂ (gp lft rgt n root dflt j y) v)) := by
      intro v
      rw [stepFun_snoc, ite_eq_left hA, prefMass_snoc]
      ring
    rw [Finset.sum_congr rfl fun v _ => hpt v, ← Finset.mul_sum, sum_bem_bkl, ite_eq_left hA]
  · have hzero : ∀ v : Bool,
        stepFun lft rgt n root dflt J β₁ β₂ j (Fin.snoc y v) *
            prefMass J β₁ (gp lft rgt n root dflt) (j + 1) (Fin.snoc y v) = 0 := by
      intro v
      rw [stepFun_snoc, ite_eq_right hA, zero_mul]
    rw [Finset.sum_congr rfl fun v _ => hzero v, Finset.sum_const_zero, ite_eq_right hA]

/-- **The chain rule of the halted transcript.**  The relative entropy of the `∅`-padded
transcript is the sum of the expected binary divergences at the *active* steps only; the
steps after halting cost nothing. -/
theorem klHalt_eq_chain {J : E → ℝ} {β₁ β₂ : ℝ} (hJ : ∀ e, 0 < J e)
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) :
    klHalt lft rgt n root dflt J β₁ β₂
      = ∑ j ∈ Finset.range (Fintype.card E), ∑ y : Fin j → Bool,
          (if Active lft rgt n (gAux lft rgt n root dflt j y).1
            then prefMass J β₁ (gp lft rgt n root dflt) j y *
              bkl (bem J β₁ (gp lft rgt n root dflt j y) true)
                (bem J β₂ (gp lft rgt n root dflt j y) true) else 0) := by
  rw [klHalt_eq_sum_fin hJ hβ₁ hβ₂]
  rw [Fin.sum_univ_eq_sum_range (fun j => ∑ ω : E → Bool,
    (if j < tau lft rgt n root dflt ω then
      confWeight J β₁ ω * lrAt J β₁ β₂ (gp lft rgt n root dflt) j ω else 0))]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjK : j < Fintype.card E := Finset.mem_range.mp hj
  refine (Finset.sum_congr rfl fun ω _ => ?_).trans
    (active_step_eq (lft := lft) (rgt := rgt) (n := n) (root := root) (dflt := dflt)
      (J := J) j hjK)
  by_cases h : j < tau lft rgt n root dflt ω
  · rw [ite_eq_left h, ite_eq_left ((active_iff_lt_tau lft rgt n root dflt ω j).mpr h)]
  · rw [ite_eq_right h, ite_eq_right
      (fun hA => h ((active_iff_lt_tau lft rgt n root dflt ω j).mp hA))]

/-- **The halted divergence is nonnegative**: it is a relative entropy, and the chain-rule
form exhibits it as a sum of nonnegative terms. -/
theorem klHalt_nonneg {J : E → ℝ} {β₁ β₂ : ℝ} (hJ : ∀ e, 0 < J e) (hβ₁ : 0 < β₁)
    (hβ₂ : 0 < β₂) : 0 ≤ klHalt lft rgt n root dflt J β₁ β₂ := by
  rw [klHalt_eq_chain hJ hβ₁ hβ₂]
  refine Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun y _ => ?_
  by_cases hA : Active lft rgt n (gAux lft rgt n root dflt j y).1
  · rw [ite_eq_left hA]
    exact mul_nonneg (prefMass_pos hJ hβ₁ j y).le
      (bkl_nonneg (bem_true_nonneg hJ hβ₁ _) (bem_true_lt_one J β₁ _).le
        (bem_pos hJ hβ₂ _ _) (bem_true_lt_one J β₂ _))
  · rw [ite_eq_right hA]

/-- **The padding-free estimate** (source: the entropy step of the proof of Theorem 3.1 of
arXiv:2106.06400, with the halted `{0,1,∅}`-transcript).  The relative entropy of the halted
transcript at `β₂` from `β₁` is at most the source's constant times the exploration's own
`J`-weighted revealment sum, with **no** padding term: the steps after halting have been
absorbed into the halted transcript at zero cost. -/
theorem klHalt_le_rev {J : E → ℝ} {β₁ β₂ : ℝ} (hJ : ∀ e, 0 < J e) (hβ₁ : 0 < β₁)
    (hβ : β₁ ≤ β₂) :
    klHalt lft rgt n root dflt J β₁ β₂
      ≤ ((β₂ - β₁) ^ 2 / (2 * β₁)) *
          ∑ e : E, J e * Rev lft rgt J β₁ n root (Fintype.card E) e := by
  have hβ₂ : 0 < β₂ := lt_of_lt_of_le hβ₁ hβ
  have hEdge : ∀ e : E, bkl (bem J β₁ e true) (bem J β₂ e true)
      ≤ ((β₂ - β₁) ^ 2 / (2 * β₁)) * J e := by
    intro e
    simpa only [bem, ite_true] using
      hEdge_of_lemma33 (fun a b ha hb => bkl_one_sub_exp_le ha hb) hJ hβ₁ hβ e
  rw [klHalt_eq_chain hJ hβ₁ hβ₂]
  have hfacj : ∀ j : ℕ,
      ∑ y : Fin j → Bool,
          (if Active lft rgt n (gAux lft rgt n root dflt j y).1
            then prefMass J β₁ (gp lft rgt n root dflt) j y *
              (((β₂ - β₁) ^ 2 / (2 * β₁)) * J (gp lft rgt n root dflt j y)) else 0)
        = ((β₂ - β₁) ^ 2 / (2 * β₁)) * ∑ y : Fin j → Bool,
          (if Active lft rgt n (gAux lft rgt n root dflt j y).1
            then prefMass J β₁ (gp lft rgt n root dflt) j y *
              J (gp lft rgt n root dflt j y) else 0) := by
    intro j
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hA : Active lft rgt n (gAux lft rgt n root dflt j y).1
    · rw [ite_eq_left hA, ite_eq_left hA]
      ring
    · rw [ite_eq_right hA, ite_eq_right hA, mul_zero]
  have hstep : ∑ j ∈ Finset.range (Fintype.card E), ∑ y : Fin j → Bool,
        (if Active lft rgt n (gAux lft rgt n root dflt j y).1
          then prefMass J β₁ (gp lft rgt n root dflt) j y *
            bkl (bem J β₁ (gp lft rgt n root dflt j y) true)
              (bem J β₂ (gp lft rgt n root dflt j y) true) else 0)
      ≤ ∑ j ∈ Finset.range (Fintype.card E), ∑ y : Fin j → Bool,
        (if Active lft rgt n (gAux lft rgt n root dflt j y).1
          then prefMass J β₁ (gp lft rgt n root dflt) j y *
            (((β₂ - β₁) ^ 2 / (2 * β₁)) * J (gp lft rgt n root dflt j y)) else 0) := by
    refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun y _ => ?_
    by_cases hA : Active lft rgt n (gAux lft rgt n root dflt j y).1
    · rw [ite_eq_left hA, ite_eq_left hA]
      exact mul_le_mul_of_nonneg_left (hEdge _) (prefMass_pos hJ hβ₁ j y).le
    · rw [ite_eq_right hA, ite_eq_right hA]
  have hfac : (∑ j ∈ Finset.range (Fintype.card E), ∑ y : Fin j → Bool,
        (if Active lft rgt n (gAux lft rgt n root dflt j y).1
          then prefMass J β₁ (gp lft rgt n root dflt) j y *
            (((β₂ - β₁) ^ 2 / (2 * β₁)) * J (gp lft rgt n root dflt j y)) else 0))
      = ((β₂ - β₁) ^ 2 / (2 * β₁)) *
          ∑ e : E, J e * Rev lft rgt J β₁ n root (Fintype.card E) e := by
    rw [Finset.sum_congr rfl fun j _ => hfacj j, ← Finset.mul_sum,
      ← sum_rev_halted (lft := lft) (rgt := rgt) (n := n) (root := root) (dflt := dflt)
        (J := J) (β := β₁) (Fintype.card E) le_rfl]
  exact le_trans hstep hfac.le

/-- **The padding term of `klPath_le_rev_add_padding` is exactly the halted part.**  The
transcript divergence of the padded plan is the halted divergence plus the contributions of
the steps at which the exploration had already stopped. -/
theorem klPath_eq_klHalt_add_padding {J : E → ℝ} {β₁ β₂ : ℝ} (hJ : ∀ e, 0 < J e)
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) :
    klPath J β₁ β₂ (gp lft rgt n root dflt) (Fintype.card E)
      = klHalt lft rgt n root dflt J β₁ β₂
        + ∑ j ∈ Finset.range (Fintype.card E), ∑ y : Fin j → Bool,
            (if Active lft rgt n (gAux lft rgt n root dflt j y).1 then 0
              else prefMass J β₁ (gp lft rgt n root dflt) j y *
                bkl (bem J β₁ (gp lft rgt n root dflt j y) true)
                  (bem J β₂ (gp lft rgt n root dflt j y) true)) := by
  rw [klPath_eq_sum hJ hβ₁ hβ₂, klHalt_eq_chain hJ hβ₁ hβ₂, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hA : Active lft rgt n (gAux lft rgt n root dflt j y).1
  · rw [ite_eq_left hA, ite_eq_left hA, add_zero]
  · rw [ite_eq_right hA, ite_eq_right hA, zero_add]

/-- **The halted divergence is at most the padded transcript divergence**, since the padding
contributes nonnegative relative entropy. -/
theorem klHalt_le_klPath {J : E → ℝ} {β₁ β₂ : ℝ} (hJ : ∀ e, 0 < J e)
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) :
    klHalt lft rgt n root dflt J β₁ β₂
      ≤ klPath J β₁ β₂ (gp lft rgt n root dflt) (Fintype.card E) := by
  rw [klPath_eq_klHalt_add_padding hJ hβ₁ hβ₂]
  refine le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun y _ => ?_)
  by_cases hA : Active lft rgt n (gAux lft rgt n root dflt j y).1
  · rw [ite_eq_left hA]
  · rw [ite_eq_right hA]
    exact mul_nonneg (prefMass_pos hJ hβ₁ j y).le
      (bkl_nonneg (bem_true_nonneg hJ hβ₁ _) (bem_true_lt_one J β₁ _).le
        (bem_pos hJ hβ₂ _ _) (bem_true_lt_one J β₂ _))

/-! ## The source's per-edge estimate as the one-edge instance

The two-vertex graph of `LRP.Reveal.exLft`/`exRgt` (one edge of weight `1`, `n = 2`) has
`#E = 1`; the exploration is active at depth `0` and stopped at depth `1`, so the halting time
is `1` for every configuration.  There the halted chain rule and the padding-free estimate
specialise to the per-edge divergence and the source's Lemma 3.3, both sides computed. -/

section Example

/-- In the one-edge graph the exploration is active at depth zero. -/
theorem ex_active_zero (y : Fin 0 → Bool) :
    Active exLft exRgt 2 (gAux exLft exRgt 2 false () 0 y).1 := by
  rw [fst_gAux_zero]
  exact ⟨by simp, ⟨(), by rw [mem_cand]; simp [exLft, exRgt]⟩⟩

/-- In the one-edge graph the exploration has stopped at depth `#E = 1`. -/
theorem ex_not_active_one (ω : Unit → Bool) :
    ¬ Active exLft exRgt 2
      (gAux exLft exRgt 2 false () 1
        (ans (greedyPlan exLft exRgt 2 false ()) ω 1)).1 :=
  not_active_ans (lft := exLft) (rgt := exRgt) (n := 2) (root := false) (dflt := ()) (by simp)

/-- In the one-edge graph the halting time is `1` for every configuration. -/
theorem ex_tau_one (ω : Unit → Bool) : tau exLft exRgt 2 false () ω = 1 := by
  have h1 : tau exLft exRgt 2 false () ω ≤ 1 := tau_le exLft exRgt 2 false () ω
  rcases Nat.eq_zero_or_pos (tau exLft exRgt 2 false () ω) with h | h
  · exfalso
    have hlt := (active_iff_lt_tau exLft exRgt 2 false () ω 0).mp
      (ex_active_zero (fun i => i.elim0))
    rw [h] at hlt
    exact lt_irrefl 0 hlt
  · omega

/-- The weight of a configuration in the one-edge graph is the weight of its single bit. -/
theorem ex_confWeight (β : ℝ) (ω : Unit → Bool) :
    confWeight exJ β ω = bem exJ β () (ω ()) := by
  simp [confWeight]

/-- The weight of the depth-`1` answer path in the one-edge graph is the weight of its bit. -/
theorem ex_prefMass_one (β : ℝ) (ω : Unit → Bool) :
    prefMass exJ β (greedyPlan exLft exRgt 2 false ()) 1
        (ans (greedyPlan exLft exRgt 2 false ()) ω 1)
      = bem exJ β () (ω ()) := by
  rw [prefMass_ans, Fin.prod_univ_one]
  simp only [bemAt]

/-- **The halted chain rule and the estimate, computed on the one-edge graph.**  The halted
divergence is the binary divergence of the two intensities at the single edge. -/
theorem example_klHalt (β₁ β₂ : ℝ) :
    klHalt exLft exRgt 2 false () exJ β₁ β₂
      = bkl (bem exJ β₁ () true) (bem exJ β₂ () true) := by
  rw [klHalt]
  have hpt : ∀ ω : Unit → Bool,
      confWeight exJ β₁ ω *
          Real.log (prefMass exJ β₁ (greedyPlan exLft exRgt 2 false ())
              (tau exLft exRgt 2 false () ω)
              (ans (greedyPlan exLft exRgt 2 false ()) ω (tau exLft exRgt 2 false () ω)) /
            prefMass exJ β₂ (greedyPlan exLft exRgt 2 false ())
              (tau exLft exRgt 2 false () ω)
              (ans (greedyPlan exLft exRgt 2 false ()) ω (tau exLft exRgt 2 false () ω)))
        = bem exJ β₁ () (ω ()) *
            Real.log (bem exJ β₁ () (ω ()) / bem exJ β₂ () (ω ())) := by
    intro ω
    rw [ex_tau_one ω, ex_confWeight, ex_prefMass_one, ex_prefMass_one]
  rw [Finset.sum_congr rfl fun ω _ => hpt ω]
  rw [Fintype.sum_equiv (Equiv.funUnique Unit Bool)
    (fun ω : Unit → Bool => bem exJ β₁ () (ω ()) *
      Real.log (bem exJ β₁ () (ω ()) / bem exJ β₂ () (ω ())))
    (fun b : Bool => bem exJ β₁ () b * Real.log (bem exJ β₁ () b / bem exJ β₂ () b))
    (fun ω => rfl)]
  rw [sum_bem_bkl]

/-- **The estimate is non-vacuous**: for `β₁ < β₂` the halted divergence of the one-edge
graph is strictly positive, so `klHalt_le_rev` bounds a genuinely positive quantity. -/
theorem example_klHalt_pos {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ : β₁ < β₂) :
    0 < klHalt exLft exRgt 2 false () exJ β₁ β₂ := by
  have hβ₂ : 0 < β₂ := lt_trans hβ₁ hβ
  rw [example_klHalt]
  refine bkl_pos (bem_pos (J := exJ) (fun _ => one_pos) hβ₁ () true)
    (bem_true_lt_one exJ β₁ ()) (bem_pos (J := exJ) (fun _ => one_pos) hβ₂ () true)
    (bem_true_lt_one exJ β₂ ()) ?_
  intro hpq
  have h1 : Real.exp (-β₁) = Real.exp (-β₂) := by
    simpa [bem, openProb, exJ] using hpq
  have h2 : -β₁ = -β₂ := Real.exp_injective h1
  linarith

/-- **The source's per-edge estimate is the one-edge instance of `klHalt_le_rev`.** -/
theorem example_le {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ : β₁ ≤ β₂) :
    bkl (bem exJ β₁ () true) (bem exJ β₂ () true)
      ≤ (β₂ - β₁) ^ 2 / (2 * β₁) * exJ () := by
  have hβ₂ : 0 < β₂ := lt_of_lt_of_le hβ₁ hβ
  have h := klHalt_le_rev (lft := exLft) (rgt := exRgt) (n := 2) (root := false) (dflt := ())
    (J := exJ) (β₁ := β₁) (β₂ := β₂) (fun _ => one_pos) hβ₁ hβ
  rw [example_klHalt] at h
  simp only [Fintype.card_unit] at h
  have hsum : (∑ e : Unit, exJ e * Rev exLft exRgt exJ β₁ 2 false 1 e) = 1 := by
    rw [Fintype.sum_subsingleton (fun e : Unit => exJ e * Rev exLft exRgt exJ β₁ 2 false 1 e) ()]
    rw [ex_rev_one]
    simp [exJ]
  rw [hsum] at h
  simpa [exJ] using h

end Example

/-! ## The source's estimate with the revealment budget -/

/-- **The source's estimate with the revealment budget.**  With homogeneous incident weight `A`
and vertex budget `n ≥ 1`, the halted divergence is at most
`((β₂-β₁)²/(2β₁)) · A · ∑_{k=1}^{n} P_{β₁}(|K| ≥ k)`: the display at the end of the
proof of Theorem 1.3 of arXiv:2106.06400, with the `∅`-padding of the transcript and hence
without a padding term. -/
theorem klHalt_le_budget [Fintype V] {J : E → ℝ} {β₁ β₂ A : ℝ} (hJ : ∀ e, 0 < J e)
    (hβ₁ : 0 < β₁) (hβ : β₁ ≤ β₂) (hA : ∀ v : V, weightAt lft rgt J v = A)
    (hn : 1 ≤ n) :
    klHalt lft rgt n root dflt J β₁ β₂
      ≤ ((β₂ - β₁) ^ 2 / (2 * β₁)) * (A * ∑ j ∈ Finset.Icc 1 n,
          evProb J β₁ {ω : E → Bool | j ≤ (clusterF lft rgt ω root).card}) := by
  have hc : 0 ≤ (β₂ - β₁) ^ 2 / (2 * β₁) := by
    have h2 : (0 : ℝ) < 2 * β₁ := by linarith
    exact div_nonneg (sq_nonneg _) h2.le
  refine le_trans (klHalt_le_rev hJ hβ₁ hβ) (mul_le_mul_of_nonneg_left ?_ hc)
  rw [sum_rev_halted (lft := lft) (rgt := rgt) (n := n) (root := root) (dflt := dflt)
    (J := J) (β := β₁) (Fintype.card E) le_rfl]
  exact sum_rev_halted_le (lft := lft) (rgt := rgt) (n := n) (root := root) (dflt := dflt)
    (J := J) (A := A) (β := β₁) hJ hβ₁ hA hn

end Halt

/-! ## The halted law is a probability law

The halting atoms — the fibres of the stopping answer path — partition the configuration space.
`isHalt_ans_iff` identifies the index of the halting atom of `ω` with the halting time, and
`sum_haltMass` shows that the atom masses `atomMass` sum to one: the `∅`-padded transcript has
a genuine normalised law, not merely a formally weighted one. -/

section Normalise

variable {lft rgt : E → V} {n : ℕ} {root : V} {dflt : E}

/-- **A halting path is the answer path of a configuration with that halting time.** -/
theorem isHalt_ans_iff (ω : E → Bool) {i : ℕ} (hi : i ≤ Fintype.card E) :
    IsHalt lft rgt n root dflt ⟨i, Nat.lt_succ_of_le hi⟩
        (ans (gp lft rgt n root dflt) ω i) ↔ tau lft rgt n root dflt ω = i := by
  constructor
  · intro h
    obtain ⟨hact, hstop⟩ := h
    have h1 : i ≤ tau lft rgt n root dflt ω := by
      by_contra hcon
      have hlt : tau lft rgt n root dflt ω < i := not_le.mp hcon
      have hj := hact ⟨tau lft rgt n root dflt ω, hlt⟩
      rw [pre_ans] at hj
      exact tau_not_active lft rgt n root dflt ω hj
    have h2 : tau lft rgt n root dflt ω ≤ i := by
      rcases lt_or_eq_of_le hi with hlt | heq
      · by_contra hcon
        exact hstop hlt ((active_iff_lt_tau lft rgt n root dflt ω i).mpr (not_le.mp hcon))
      · rw [heq]
        exact tau_le lft rgt n root dflt ω
    omega
  · intro h
    subst h
    exact isHalt_ans_tau (lft := lft) (rgt := rgt) (n := n) (root := root) (dflt := dflt) ω

open Classical in
/-- **Change of variables to the halted transcript.**  Summing a functional `L` of the halting
path over the configuration space is the same as summing `L` times the mass of the halting atom
over the halting paths: the halting atoms of the runs partition the configuration space. -/
theorem sum_halt_eq_sum_atoms (J : E → ℝ) (β : ℝ)
    (L : (i : Fin (Fintype.card E + 1)) → (Fin i.val → Bool) → ℝ) :
    (∑ i : Fin (Fintype.card E + 1), ∑ y : Fin i.val → Bool,
        (if IsHalt lft rgt n root dflt i y
          then prefMass J β (gp lft rgt n root dflt) i.val y * L i y else 0))
      = ∑ ω : E → Bool, ∑ i : Fin (Fintype.card E + 1),
          (if tau lft rgt n root dflt ω = i.val then
            confWeight J β ω * L i (ans (gp lft rgt n root dflt) ω i.val) else 0) := by
  classical
  have hfiber : ∀ i : Fin (Fintype.card E + 1),
      (∑ y : Fin i.val → Bool,
          (if IsHalt lft rgt n root dflt i y
            then prefMass J β (gp lft rgt n root dflt) i.val y * L i y else 0))
        = ∑ ω : E → Bool,
            (if IsHalt lft rgt n root dflt i
                (ans (gp lft rgt n root dflt) ω i.val)
              then confWeight J β ω * L i (ans (gp lft rgt n root dflt) ω i.val) else 0) := by
    intro i
    have hgroup := sum_fibre_grouping (lft := lft) (rgt := rgt) (n := n) (root := root)
      (dflt := dflt) (J := J) (β := β) (m := i.val) (Nat.le_of_lt_succ i.isLt)
      (fun y => if IsHalt lft rgt n root dflt i y then L i y else 0)
    have hconv : (∑ y : Fin i.val → Bool,
        (if IsHalt lft rgt n root dflt i y
          then prefMass J β (gp lft rgt n root dflt) i.val y * L i y else 0))
        = ∑ y : Fin i.val → Bool,
            (if IsHalt lft rgt n root dflt i y then L i y else 0) *
              prefMass J β (gp lft rgt n root dflt) i.val y := by
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases h : IsHalt lft rgt n root dflt i y
      · rw [ite_eq_left h, ite_eq_left h]
        ring
      · rw [ite_eq_right h, ite_eq_right h]
        ring
    rw [hconv, ← hgroup]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases h : IsHalt lft rgt n root dflt i (ans (gp lft rgt n root dflt) ω i.val)
    · rw [ite_eq_left h, ite_eq_left h]
      ring
    · rw [ite_eq_right h, ite_eq_right h]
      ring
  calc (∑ i : Fin (Fintype.card E + 1), ∑ y : Fin i.val → Bool,
        (if IsHalt lft rgt n root dflt i y
          then prefMass J β (gp lft rgt n root dflt) i.val y * L i y else 0))
      = ∑ i : Fin (Fintype.card E + 1), ∑ ω : E → Bool,
          (if IsHalt lft rgt n root dflt i
              (ans (gp lft rgt n root dflt) ω i.val)
            then confWeight J β ω * L i (ans (gp lft rgt n root dflt) ω i.val) else 0) :=
        Finset.sum_congr rfl fun i _ => hfiber i
    _ = ∑ i : Fin (Fintype.card E + 1), ∑ ω : E → Bool,
          (if tau lft rgt n root dflt ω = i.val then
            confWeight J β ω * L i (ans (gp lft rgt n root dflt) ω i.val) else 0) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun ω _ => ?_
        by_cases h : tau lft rgt n root dflt ω = i.val
        · rw [ite_eq_left ((isHalt_ans_iff ω (Nat.le_of_lt_succ i.isLt)).mpr h), ite_eq_left h]
        · rw [ite_eq_right
            (fun hh => h ((isHalt_ans_iff ω (Nat.le_of_lt_succ i.isLt)).mp hh)), ite_eq_right h]
    _ = ∑ ω : E → Bool, ∑ i : Fin (Fintype.card E + 1),
          (if tau lft rgt n root dflt ω = i.val then
            confWeight J β ω * L i (ans (gp lft rgt n root dflt) ω i.val) else 0) :=
        Finset.sum_comm

open Classical in
/-- **The masses of the halting atoms sum to one.**  The halted (`∅`-padded) transcript is a
probability law: the path weights of the halting paths, summed over all depths, give one. -/
theorem sum_haltMass (J : E → ℝ) (β : ℝ) :
    ∑ i : Fin (Fintype.card E + 1), ∑ y : Fin i.val → Bool,
        (if IsHalt lft rgt n root dflt i y
          then prefMass J β (gp lft rgt n root dflt) i.val y else 0) = 1 := by
  classical
  have h := sum_halt_eq_sum_atoms (lft := lft) (rgt := rgt) (n := n) (root := root)
    (dflt := dflt) J β (fun _ _ => (1 : ℝ))
  simp only [mul_one] at h
  rw [h, ← sum_confWeight (J := J) (β := β)]
  refine Finset.sum_congr rfl fun ω _ => ?_
  have hsingle := Finset.sum_eq_single (s := Finset.univ)
    (f := fun i : Fin (Fintype.card E + 1) =>
      if tau lft rgt n root dflt ω = i.val then confWeight J β ω else 0)
    (⟨tau lft rgt n root dflt ω, tau_lt_succ lft rgt n root dflt ω⟩ :
      Fin (Fintype.card E + 1))
    (fun b _ hb => by
      by_cases h : tau lft rgt n root dflt ω = b.val
      · exact absurd (Fin.ext h.symm) hb
      · rw [ite_eq_right h])
    (fun hcon => absurd (Finset.mem_univ _) hcon)
  rw [hsingle]
  simp

open Classical in
/-- **The halted divergence is the relative entropy of the halted law**, written as a sum over
the halting atoms rather than over configurations: by `evProb_fibre_tau` the mass of the atom of
`ω` is `atomMass` and by `sum_haltMass` these masses are normalised. -/
theorem klHalt_eq_sum_atoms {J : E → ℝ} {β₁ β₂ : ℝ} :
    klHalt lft rgt n root dflt J β₁ β₂
      = ∑ i : Fin (Fintype.card E + 1), ∑ y : Fin i.val → Bool,
          (if IsHalt lft rgt n root dflt i y
            then prefMass J β₁ (gp lft rgt n root dflt) i.val y *
              Real.log (prefMass J β₁ (gp lft rgt n root dflt) i.val y /
                prefMass J β₂ (gp lft rgt n root dflt) i.val y) else 0) := by
  classical
  rw [klHalt, sum_halt_eq_sum_atoms (lft := lft) (rgt := rgt) (n := n) (root := root)
    (dflt := dflt) J β₁ (fun i y => Real.log (prefMass J β₁ (gp lft rgt n root dflt) i.val y /
      prefMass J β₂ (gp lft rgt n root dflt) i.val y))]
  refine Finset.sum_congr rfl fun ω _ => ?_
  have hsingle := Finset.sum_eq_single (s := Finset.univ)
    (f := fun i : Fin (Fintype.card E + 1) =>
      if tau lft rgt n root dflt ω = i.val then
        confWeight J β₁ ω *
          Real.log (prefMass J β₁ (gp lft rgt n root dflt) i.val
              (ans (gp lft rgt n root dflt) ω i.val) /
            prefMass J β₂ (gp lft rgt n root dflt) i.val
              (ans (gp lft rgt n root dflt) ω i.val)) else 0)
    (⟨tau lft rgt n root dflt ω, tau_lt_succ lft rgt n root dflt ω⟩ :
      Fin (Fintype.card E + 1))
    (fun b _ hb => by
      by_cases h : tau lft rgt n root dflt ω = b.val
      · exact absurd (Fin.ext h.symm) hb
      · rw [ite_eq_right h])
    (fun hcon => absurd (Finset.mem_univ _) hcon)
  rw [hsingle]
  simp

end Normalise

/-! ## Axiom audit -/

set_option linter.hashCommand false in
#print axioms LRP.Reveal.prefMass_ans

set_option linter.hashCommand false in
#print axioms LRP.Reveal.log_atom_ratio

set_option linter.hashCommand false in
#print axioms LRP.Reveal.active_iff_lt_tau

set_option linter.hashCommand false in
#print axioms LRP.Reveal.not_active_of_tau_le

set_option linter.hashCommand false in
#print axioms LRP.Reveal.evProb_fibre_tau

set_option linter.hashCommand false in
#print axioms LRP.Reveal.klHalt_eq_sum_fin

set_option linter.hashCommand false in
#print axioms LRP.Reveal.active_step_eq

set_option linter.hashCommand false in
#print axioms LRP.Reveal.klHalt_eq_chain

set_option linter.hashCommand false in
#print axioms LRP.Reveal.klHalt_nonneg

set_option linter.hashCommand false in
#print axioms LRP.Reveal.klHalt_le_rev

set_option linter.hashCommand false in
#print axioms LRP.Reveal.klPath_eq_klHalt_add_padding

set_option linter.hashCommand false in
#print axioms LRP.Reveal.klHalt_le_klPath

set_option linter.hashCommand false in
#print axioms LRP.Reveal.klHalt_le_budget

set_option linter.hashCommand false in
#print axioms LRP.Reveal.example_klHalt

set_option linter.hashCommand false in
#print axioms LRP.Reveal.example_klHalt_pos

set_option linter.hashCommand false in
#print axioms LRP.Reveal.example_le

set_option linter.hashCommand false in
#print axioms LRP.Reveal.isHalt_ans_iff

set_option linter.hashCommand false in
#print axioms LRP.Reveal.sum_halt_eq_sum_atoms

set_option linter.hashCommand false in
#print axioms LRP.Reveal.sum_haltMass

set_option linter.hashCommand false in
#print axioms LRP.Reveal.klHalt_eq_sum_atoms

end Reveal
end LRP
