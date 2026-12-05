module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I58RadiusInputs.Basic
public import PercLib.CriticalLRP.Analysis.GyrationMoments.Defs

/-!
# Definitions for the untruncated spatial-moment handoff

The full observation remains production's exact `spatialMomentENN`.  The two new objects are
its complementary vertex tail and the monotone limit of its nonnegatively weighted truncated
fluxes.  No finite-window model is substituted for the infinite cutoff law.
-/

set_option autoImplicit false
set_option linter.style.longLine false

open MeasureTheory Measure Filter Finset
open scoped ENNReal NNReal Topology

@[expose] public section

namespace PercLib.CriticalLRP

attribute [local instance] Classical.propDecidable

variable {V : Type*} [Countable V]

/-- The part of the exact extended-nonnegative spatial moment carried by vertices outside `A`.
The sum is over the complement subtype, so `ENNReal.sum_add_tsum_compl` gives an exact split. -/
noncomputable def spatialMomentOutsideENN (q : V → ℝ) (o : V) (A : Finset V)
    (ω : Config V) : ℝ≥0∞ :=
  ∑' x : ↥(A : Set V)ᶜ, (cluster ω o).indicator (fun x => ENNReal.ofReal (q x)) x

/-- The canonical nonnegative flux obtained by enlarging the vertex truncation.  This is an
extended-nonnegative supremum, not a real number obtained by applying `toReal` to `⊤`. -/
noncomputable def spatialFluxLimitENN (A : ℕ → Finset V) (q : V → ℝ) (o : V)
    (π : ℝ → Sym2 V → unitInterval) (c : ℝ → Sym2 V → ℝ) (r : ℝ) : ℝ≥0∞ :=
  ⨆ n, ENNReal.ofReal (infFluxOf (sMomentTrunc q o (A n)) π c r)

end PercLib.CriticalLRP

end
