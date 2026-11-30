/-
Copyright (c) 2026 PercLib contributors. Released under Apache 2.0.
-/
module

public import Mathlib
public import PercLib.CriticalLRP.Analysis.SecondMomentCase3.CriticalVolumeTail.ClusterDecides.RevealmentBound
public import PercLib.CriticalLRP.Analysis.SecondMomentCase3.CriticalVolumeTail.CanonicalTail
public import PercLib.CriticalLRP.Analysis.DecisionTree.AdaptivePlan.StreamKLLimit
public import PercLib.CriticalLRP.Analysis.DecisionTree.Revealment.Charge
public import PercLib.CriticalLRP.Analysis.DecisionTree.AdaptivePlan.AllTimeRevealment.Defs
public import PercLib.CriticalLRP.Orchestration.SourceModelRowSum
public import PercLib.CriticalLRP.Orchestration.Defs

/-!
Direction (C) of swarm `smx3cyraz`, member `m2`.

# Definitions for the normalized cluster-tail application of the two-intensity comparison

Per the run's constraint every `def` of this direction lives in this file:

* `LRP.ClusterTailNorm.RevealedWeight` — the source's revealed weight
  `∑_e J_e · Rev_{β}(T, e)` of arXiv:2106.06400v3 p. 16, at the honest infinite horizon
  `Rev_β(T,e) = μ{ω : ∃ k, T has queried e by time k}`,
  i.e. `μ(⋃ k, RevSet T k e)`, together with the finite real coefficient
  `clusterTailSum` receiving it at the canonical cap-`n` exploration.
-/

set_option autoImplicit false

@[expose] public section

namespace LRP
namespace ClusterTailNorm

open MeasureTheory
open scoped ENNReal NNReal

variable {V : Type*} [Countable V]

/-- **The source's revealed weight** `∑_e J_e · Rev_μ(T, e)`.

`Rev_μ(T,e) = μ{ω : ∃ k, e is queried by time k} = μ(⋃ k, RevSet T k e)` is the *infinite*
horizon revealment probability of arXiv:2106.06400v3 p. 16 — not a depth-`k` truncation.  The
series is an `ℝ≥0∞` sum, so it may be `⊤`; the finiteness statements live with the cap-`n`
exploration. -/
noncomputable def RevealedWeight (μ : Measure (PercLib.CriticalLRP.Config V))
    (T : LRP.Tree.DecisionTree (Sym2 V)) (J : Sym2 V → ℝ) : ℝ≥0∞ :=
  ∑' e : Sym2 V, ENNReal.ofReal (J e) * μ (⋃ k : ℕ, LRP.Window.RevSet T k e)

/-! ## Halting responses within an infinite ternary answer stream -/

/-- Configurations on which halting has occurred by some answer step. -/
def haltingAnswers : Set (ℕ → Option Bool) := {f | ∃ k, f k = none}

end ClusterTailNorm
end LRP

namespace PercLib.CriticalLRP.Orchestration

open MeasureTheory
open scoped ENNReal NNReal

/-- The finite real coefficient of the source's Theorem 1.3 display (1.10)/(3.8) in its
*unnormalised* form: `∑_{k=1}^n P_β(|K_0| ≥ k)`, the layer-cake partial sum of the cluster tail at
intensity `β`, at the actual model's `ℝ≥0∞` tail `M.lawTailAt`. -/
noncomputable def clusterTailSum (M : PercLib.CriticalLRP.Orchestration.SourceModelData)
    (β : ℝ≥0) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, (M.lawTailAt β k).toReal

end PercLib.CriticalLRP.Orchestration
