/-
Copyright (c) 2026 PercLib contributors. Released under Apache 2.0.

# Halting times and the halted-transcript encoding

This is the halted-transcript prelude extracted from the independently rebuilt Ultramath bridge
`smx01s0xw/m3`.  It defines the halting time and halted path encoding, path weights, per-step log
ratios, and finite fibre-grouping lemmas.  `HaltChain` supplies the chain rule and entropy bound;
this module does not claim those results itself.
-/
module

public import PercLib.CriticalLRP.Analysis.SecondMomentCase3.CriticalVolumeTail.Entropy.GreedyPlan

/-!
# The halted (`∅`-padded) transcript
-/

set_option autoImplicit false

@[expose] public section

open Finset

namespace LRP
namespace Reveal

/-! ## The halting time and the halted (`∅`-padded) transcript


The source's Theorem 3.1 takes the transcript to be `{0,1,∅}`-valued, with `∅` in every
position after the decision tree has halted; the conditional relative entropy at a halted
prefix is then `0`, so halted steps cost nothing.  This section formalises that object for the
cluster exploration and prepares the halted object used by its companion chain-rule proof. -/

section Halted

variable {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]
  {lft rgt : E → V} {n : ℕ} {root : V} {dflt : E}

/-- The answer path of the exploration, as a query plan. -/
noncomputable abbrev gp (lft rgt : E → V) (n : ℕ) (root : V) (dflt : E) : QueryPlan E :=
  greedyPlan lft rgt n root dflt

/-- A path of length `i` is a halting path if the exploration is active at every earlier step
and, unless `i` is already the ambient depth `#E`, has stopped at `i`. -/
def IsHalt (lft rgt : E → V) (n : ℕ) (root : V) (dflt : E)
    (i : Fin (Fintype.card E + 1)) (y : Fin i.val → Bool) : Prop :=
  (∀ j : Fin i.val,
      Active lft rgt n (gAux lft rgt n root dflt j.val (pre y j)).1) ∧
    (i.val < Fintype.card E →
      ¬ Active lft rgt n (gAux lft rgt n root dflt i.val y).1)

theorem exists_stop (lft rgt : E → V) (n : ℕ) (root : V) (dflt : E) (ω : E → Bool) :
    ∃ j, j ≤ Fintype.card E ∧
      ¬ Active lft rgt n (gAux lft rgt n root dflt j (ans (gp lft rgt n root dflt) ω j)).1 :=
  ⟨Fintype.card E, le_rfl,
    (stalled_iff_not_active_ans (Fintype.card E) ω).mp (stalled_at_card lft rgt n ω root)⟩

/-- **The halting time** of the exploration: the first step at which it has stopped. -/
noncomputable def tau (lft rgt : E → V) (n : ℕ) (root : V) (dflt : E) (ω : E → Bool) : ℕ := by
  classical
  exact Nat.find (exists_stop lft rgt n root dflt ω)

theorem tau_def_eq (lft rgt : E → V) (n : ℕ) (root : V) (dflt : E) (ω : E → Bool) :
    tau lft rgt n root dflt ω = Nat.find (exists_stop lft rgt n root dflt ω) := rfl

theorem tau_lt_succ (lft rgt : E → V) (n : ℕ) (root : V) (dflt : E) (ω : E → Bool) :
    tau lft rgt n root dflt ω < Fintype.card E + 1 := by
  rw [tau_def_eq]
  exact Nat.lt_succ_of_le (Nat.find_spec (exists_stop lft rgt n root dflt ω)).1

/-- The halting time as an element of `Fin (#E+1)`. -/
noncomputable abbrev tauFin (lft rgt : E → V) (n : ℕ) (root : V) (dflt : E) (ω : E → Bool) :
    Fin (Fintype.card E + 1) :=
  ⟨tau lft rgt n root dflt ω, tau_lt_succ lft rgt n root dflt ω⟩

theorem tau_le (lft rgt : E → V) (n : ℕ) (root : V) (dflt : E) (ω : E → Bool) :
    tau lft rgt n root dflt ω ≤ Fintype.card E := by
  rw [tau_def_eq]
  exact (Nat.find_spec (exists_stop lft rgt n root dflt ω)).1

theorem tau_not_active (lft rgt : E → V) (n : ℕ) (root : V) (dflt : E) (ω : E → Bool) :
    ¬ Active lft rgt n (gAux lft rgt n root dflt (tau lft rgt n root dflt ω)
      (ans (gp lft rgt n root dflt) ω (tau lft rgt n root dflt ω))).1 := by
  rw [tau_def_eq]
  exact (Nat.find_spec (exists_stop lft rgt n root dflt ω)).2

theorem active_of_lt_tau (lft rgt : E → V) (n : ℕ) (root : V) (dflt : E) {ω : E → Bool}
    {j : ℕ} (hj : j < tau lft rgt n root dflt ω) :
    Active lft rgt n (gAux lft rgt n root dflt j (ans (gp lft rgt n root dflt) ω j)).1 := by
  classical
  rw [tau_def_eq] at hj
  have hmin := Nat.find_min (exists_stop lft rgt n root dflt ω) hj
  by_contra h
  exact hmin ⟨Nat.le_trans (Nat.le_of_lt hj) (tau_le lft rgt n root dflt ω), h⟩

/-- After `#E` steps the exploration has stopped, along the answer path of any
configuration. -/
theorem not_active_ans {ω : E → Bool} {k : ℕ} (hk : Fintype.card E ≤ k) :
    ¬ Active lft rgt n (gAux lft rgt n root dflt k (ans (gp lft rgt n root dflt) ω k)).1 := by
  have hst : (gAux lft rgt n root dflt k (ans (gp lft rgt n root dflt) ω k)).1
      = state lft rgt n ω root k := fst_gAux_ans k ω
  rw [hst]
  exact fun hA => (active_iff_not_stalled (k := k) (ω := ω)).mp hA
    (stalled_mono hk (stalled_at_card lft rgt n ω root))

/-- A prefix of the answer path of a configuration is the answer path of the shorter run. -/
theorem pre_ans_of (lft rgt : E → V) (n : ℕ) (root : V) (dflt : E) {ω : E → Bool} {i : ℕ}
    (j : Fin i) : pre (ans (gp lft rgt n root dflt) ω i) j
      = ans (gp lft rgt n root dflt) ω j.val :=
  pre_ans (greedyPlan lft rgt n root dflt) ω j

/-- A prefix of the halting answer path. -/
theorem pre_ans_tau (lft rgt : E → V) (n : ℕ) (root : V) (dflt : E) (ω : E → Bool)
    (j : Fin (tau lft rgt n root dflt ω)) :
    pre (ans (gp lft rgt n root dflt) ω (tau lft rgt n root dflt ω)) j
      = ans (gp lft rgt n root dflt) ω j.val :=
  pre_ans (greedyPlan lft rgt n root dflt) ω j

/-- The halting time is a halting path. -/
theorem isHalt_ans_tau (lft rgt : E → V) (n : ℕ) (root : V) (dflt : E) (ω : E → Bool) :
    IsHalt lft rgt n root dflt (tauFin lft rgt n root dflt ω)
      (ans (gp lft rgt n root dflt) ω (tau lft rgt n root dflt ω)) := by
  constructor
  · intro j
    rw [pre_ans_tau lft rgt n root dflt ω j]
    exact active_of_lt_tau lft rgt n root dflt j.isLt
  · intro _
    exact tau_not_active lft rgt n root dflt ω

/-- **The relative entropy of the halted transcript** at intensity `β₂` from `β₁`, written on
configurations: each configuration contributes the mass of its connection times the log-ratio
of the weights of its halting atom.  By `evProb_atomSet` this is the relative entropy of the
law of `(tau, answers up to tau)`, i.e. of the `∅`-padded transcript. -/
noncomputable def klHalt (lft rgt : E → V) (n : ℕ) (root : V) (dflt : E)
    (J : E → ℝ) (β₁ β₂ : ℝ) : ℝ :=
  ∑ ω : E → Bool, confWeight J β₁ ω *
    Real.log (prefMass J β₁ (gp lft rgt n root dflt) (tau lft rgt n root dflt ω)
        (ans (gp lft rgt n root dflt) ω (tau lft rgt n root dflt ω)) /
      prefMass J β₂ (gp lft rgt n root dflt) (tau lft rgt n root dflt ω)
        (ans (gp lft rgt n root dflt) ω (tau lft rgt n root dflt ω)))

/-- The per-step log-ratio at the edge queried at step `j`, in path form. -/
noncomputable def lrPath (lft rgt : E → V) (n : ℕ) (root : V) (dflt : E)
    (J : E → ℝ) (β₁ β₂ : ℝ) {m : ℕ} (y : Fin m → Bool) (j : Fin m) : ℝ :=
  Real.log (bem J β₁ (qe (gp lft rgt n root dflt) y j) (y j) /
    bem J β₂ (qe (gp lft rgt n root dflt) y j) (y j))

/-- The per-step log-ratio at step `j`, in configuration form. -/
noncomputable def lrStep (lft rgt : E → V) (n : ℕ) (root : V) (dflt : E)
    (J : E → ℝ) (β₁ β₂ : ℝ) (j : ℕ) (ω : E → Bool) : ℝ :=
  Real.log (bem J β₁ (greedyPlan lft rgt n root dflt j (ans (gp lft rgt n root dflt) ω j))
      (ω (greedyPlan lft rgt n root dflt j (ans (gp lft rgt n root dflt) ω j))) /
    bem J β₂ (greedyPlan lft rgt n root dflt j (ans (gp lft rgt n root dflt) ω j))
      (ω (greedyPlan lft rgt n root dflt j (ans (gp lft rgt n root dflt) ω j))))

/-- The bit recorded at step `j` of the answer path of `ω`. -/
theorem ans_bit (lft rgt : E → V) (n : ℕ) (root : V) (dflt : E) (ω : E → Bool) {m : ℕ}
    (j : Fin m) : ans (gp lft rgt n root dflt) ω m j
      = ω (greedyPlan lft rgt n root dflt j.val (ans (gp lft rgt n root dflt) ω j.val)) := by
  have h := (ans_iff (greedyPlan lft rgt n root dflt) (ans (gp lft rgt n root dflt) ω m)
    ω).mp rfl j
  rw [qe_ans] at h
  exact h.symm

theorem lrPath_eq_lrStep (lft rgt : E → V) (n : ℕ) (root : V) (dflt : E) (J : E → ℝ)
    (β₁ β₂ : ℝ) (ω : E → Bool) {m : ℕ} (j : Fin m) :
    lrPath lft rgt n root dflt J β₁ β₂ (ans (gp lft rgt n root dflt) ω m) j
      = lrStep lft rgt n root dflt J β₁ β₂ j.val ω := by
  unfold lrPath lrStep
  rw [qe_ans, ans_bit lft rgt n root dflt ω j]

/-- Shifting a sum over `Fin m` to a sum over `Fin K` with an indicator. -/
theorem sum_fin_indicator {M : Type*} [AddCommMonoid M] {m : ℕ} (b : ℕ → M) :
    ∀ {K : ℕ}, m ≤ K → ∑ j : Fin m, b j.val = ∑ j : Fin K, if j.val < m then b j.val else 0 := by
  intro K hK
  induction K with
  | zero =>
    have hm : m = 0 := Nat.le_zero.mp hK
    subst hm
    simp
  | succ K ih =>
    rcases Nat.lt_or_ge m (K + 1) with hlt | hge
    · have hmK : m ≤ K := Nat.lt_succ_iff.mp hlt
      conv_rhs => rw [Fin.sum_univ_castSucc]
      have hlast : ¬ ((Fin.last K).val < m) := by rw [Fin.val_last]; omega
      rw [ite_eq_right hlast, add_zero]
      have hcast : (∑ j : Fin K,
            (if (Fin.castSucc j).val < m then b (Fin.castSucc j).val else 0))
          = ∑ j : Fin K, if j.val < m then b j.val else 0 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Fin.val_castSucc]
      rw [hcast, ih hmK]
    · have hm : m = K + 1 := by omega
      subst hm
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ite_eq_left j.isLt]

/-- Regrouping a sum over configurations by the answer path of a given depth. -/
theorem sum_fibre_grouping {J : E → ℝ} {β : ℝ} {m : ℕ} (hm : m ≤ Fintype.card E)
    (f : (Fin m → Bool) → ℝ) :
    ∑ ω : E → Bool, f (ans (gp lft rgt n root dflt) ω m) * confWeight J β ω
      = ∑ w : Fin m → Bool, f w * prefMass J β (gp lft rgt n root dflt) m w := by
  rw [sum_fibre_eq (σ := gp lft rgt n root dflt) f (confWeight J β)]
  exact Finset.sum_congr rfl fun w _ =>
    congrArg (fun t => f w * t)
      (sum_ite_confWeight ((fresh_greedyPlan lft rgt n root dflt).mono hm) w)

end Halted

set_option linter.hashCommand false in
#print axioms exists_stop

set_option linter.hashCommand false in
#print axioms tau_le

set_option linter.hashCommand false in
#print axioms tau_not_active

set_option linter.hashCommand false in
#print axioms active_of_lt_tau

set_option linter.hashCommand false in
#print axioms not_active_ans

set_option linter.hashCommand false in
#print axioms isHalt_ans_tau

set_option linter.hashCommand false in
#print axioms ans_bit

set_option linter.hashCommand false in
#print axioms lrPath_eq_lrStep

set_option linter.hashCommand false in
#print axioms sum_fin_indicator

set_option linter.hashCommand false in
#print axioms sum_fibre_grouping

end Reveal
end LRP
