module

public import PercLib.CriticalLRP.Analysis.DecisionTree.AdaptivePlan.StreamKLLimit
public import PercLib.CriticalLRP.Analysis.DecisionTree.Revealment.Charge

/-!
swarm `smx3cyraz`, member `m1`, direction (B).

# Definitions: the all-time revealed weight of a decision tree

Per the run's constraint, every new `def` of this direction lives in this file; the theorems
are in `AllTimeRevealment.lean`.

The source (arXiv:2106.06400v3, pp16-19) writes its comparison (3.1) with the revealed weight

  `∑_e J_e · Rev_β(T,e)`,   `Rev_β(T,e) = P_β{T queries e at some time}`.

Production has the finite-horizon object `LRP.Window.RevSet T k e` (`T` has queried `e` by time
`k`) and the per-depth identity
`LRP.ClusterReplay.AdaptiveSequence.StreamKL.ofReal_budget_eq_tsum_revSet`.  The source's
`Rev_β(T,e)` is the *all-time* set below; `revealedWeight` is its `J`-weighted `ℝ≥0∞`-sum for the
long-range law, kept in `ℝ≥0∞` on purpose so that no finiteness of the tail is assumed.
-/

set_option autoImplicit false
set_option linter.hashCommand false

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace LRP
namespace ClusterReplay
namespace AdaptiveSequence
namespace StreamKL

open LRP.Tree LRP.Window

variable {V : Type*}

/-- The configurations on which the decision tree `T` has queried the edge `e` at *some* time:
the set inside the source's revealment probability `Rev_β(T,e)`. -/
def allTimeRevSet (T : DecisionTree (Sym2 V)) (e : Sym2 V) : Set (PercLib.CriticalLRP.Config V) :=
  ⋃ k : ℕ, RevSet T k e

/-- The source's revealed weight `∑_e J_e · Rev_β(T,e)` for the long-range law
`P_β = longRangeMeasure J hJ β`, in extended form.

Because `P_β` is a probability law and `J e` is a real, every summand is finite
(`AllTimeRevealment.revTerm_ne_top`), so this `tsum` is `⊤` only as a genuinely infinite-edge
phenomenon; a finite total `∑_e J_e` bounds it for every tree
(`AllTimeRevealment.revealedWeight_ne_top_of_tsum_J_ne_top`).  `AllTimeRevealment.lean` proves
that it is the supremum over horizons of the finite-horizon Revealed Weight, so the finite
quantity is *not* silently truncated. -/
noncomputable def revealedWeight (T : DecisionTree (Sym2 V)) (J : Sym2 V → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (β : ℝ≥0) : ℝ≥0∞ :=
  ∑' e : Sym2 V, ENNReal.ofReal (J e) *
    PercLib.CriticalLRP.longRangeMeasure J hJ β (allTimeRevSet T e)

end StreamKL
end AdaptiveSequence
end ClusterReplay
end LRP
