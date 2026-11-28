/-
Copyright (c) 2026 PercLib contributors. Released under Apache 2.0.

Integrated from the accepted Ultramath candidate `smx0lefju/m1`, direction D.

# The finite-box comparison at the greedy exploration, with the event identification discharged

`FiniteBoxSource.lean` proves `LRP.Reveal.finiteBox_comparison_of_sourceKL`, the accepted
finite-box comparison with its event-level generalised Pinsker input derived from the transcript
divergence in the source's orientation.  The only remaining non-derived inputs there are the two
event-mass identifications `hEv₁`, `hEv₂` (the event `{|K_root| ≥ n}` is computed by the plan) and
the transcript relative entropy budget `hKL`.

This file discharges `hEv₁` and `hEv₂` for the concrete greedy exploration plan, using the
accepted finite bridge `.ultramath/smx01s0xw/m3/Bridge.lean` (copied verbatim into this directory
as `Bridge.lean`):

* `LRP.Reveal.event_iff_gAux_disc`: the event is decided by the plan's bookkeeping at depth `#E`;
* `LRP.Reveal.evProb_event_eq_sum`: consequently its product-law mass is the transcript mass of
  the stopping answer paths whose discovered set has at least `n` vertices.

The conclusion is the finite-box comparison
`P_{β₂}(|K_root| ≥ n) ≤ (2/n + (4A/β₁)(β₂-β₁)²) E_{β₁}|K_root|`
at the greedy plan, with the revealment budget supplied by production's
`revealment_budget_stopped`.  The unique remaining input is the source's (3.7) at the source
orientation, `hKL`: the finite stopped-transcript chain rule with the padding removed, which is
not proved here.
-/
module

public import PercLib.CriticalLRP.Analysis.SecondMomentCase3.CriticalVolumeTail.FiniteBoxSource
public import PercLib.CriticalLRP.Analysis.SecondMomentCase3.CriticalVolumeTail.Entropy.Halted

/-!
# Discharging the event identification at the greedy exploration
-/

set_option autoImplicit false

@[expose] public section

open Finset

namespace LRP
namespace Reveal

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {lft rgt : E → V} {n : ℕ} {root : V} {dflt : E}

/-- The set of stopping answer paths on which the plan's bookkeeping has discovered at least `n`
vertices. -/
noncomputable def eventPaths (lft rgt : E → V) (n : ℕ) (root : V) (dflt : E) :
    Finset (Fin (Fintype.card E) → Bool) :=
  Finset.univ.filter (fun y => n ≤ (gAux lft rgt n root dflt (Fintype.card E) y).1.disc.card)

/-- **The event-mass identification at the greedy plan.**  The product-law mass of
`{|K_root| ≥ n}` is the transcript mass of `eventPaths`. -/
theorem evProb_event_eq_sum_eventPaths (hn : 1 ≤ n) {J : E → ℝ} {β : ℝ} :
    evProb J β {ω : E → Bool | n ≤ (clusterF lft rgt ω root).card}
      = ∑ x ∈ eventPaths lft rgt n root dflt,
          prefMass J β (greedyPlan lft rgt n root dflt) (Fintype.card E) x := by
  rw [eventPaths, Finset.sum_filter]
  exact evProb_event_eq_sum (lft := lft) (rgt := rgt) (root := root) (dflt := dflt) hn

/-- **The finite-box two-intensity comparison at the greedy exploration**, with the event
identification discharged.  The hypotheses are `0 < β₁ ≤ β₂`, homogeneous weights
`weightAt = A`, `n ≥ 1`, and the transcript relative entropy budget (3.7) in the source
orientation.  The revealment estimate is production's `revealment_budget_stopped`. -/
theorem finiteBox_comparison_greedy {J : E → ℝ} {A β₁ β₂ : ℝ}
    (hJ : ∀ e : E, 0 < J e) (hβ₁ : 0 < β₁) (hβ : β₁ ≤ β₂)
    (hA : ∀ v : V, weightAt lft rgt J v = A) (hA0 : 0 ≤ A) (hn : 1 ≤ n)
    (hKL : (∑ x : Fin (Fintype.card E) → Bool,
        prefMass J β₁ (greedyPlan lft rgt n root dflt) (Fintype.card E) x
          * Real.log (prefMass J β₁ (greedyPlan lft rgt n root dflt) (Fintype.card E) x
              / prefMass J β₂ (greedyPlan lft rgt n root dflt) (Fintype.card E) x))
      ≤ (β₂ - β₁) ^ 2 / (2 * β₁)
        * ∑ e : E, J e * Rev lft rgt J β₁ n root (Fintype.card E) e) :
    evProb J β₂ {ω : E → Bool | n ≤ (clusterF lft rgt ω root).card}
      ≤ (2 / (n : ℝ) + 4 * A / β₁ * (β₂ - β₁) ^ 2)
        * ∑ ω : E → Bool, confWeight J β₁ ω * ((clusterF lft rgt ω root).card : ℝ) :=
  finiteBox_comparison_of_sourceKL (lft := lft) (rgt := rgt) (root := root) (n := n)
    (greedyPlan lft rgt n root dflt) hJ hβ₁ hβ hA hA0 hn
    (eventPaths lft rgt n root dflt)
    (evProb_event_eq_sum_eventPaths (lft := lft) (rgt := rgt) (root := root)
      (dflt := dflt) hn)
    (evProb_event_eq_sum_eventPaths (lft := lft) (rgt := rgt) (root := root)
      (dflt := dflt) hn)
    hKL

end Reveal
end LRP

namespace LRP
namespace Reveal

set_option linter.hashCommand false in
#print axioms evProb_event_eq_sum_eventPaths

set_option linter.hashCommand false in
#print axioms finiteBox_comparison_greedy

end Reveal
end LRP
