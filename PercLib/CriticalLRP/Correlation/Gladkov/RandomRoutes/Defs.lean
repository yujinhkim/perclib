/-
Accepted and independently rebuilt from Ultramath `smx44ymlk`, member `m4`.
Production review base `3f3e874e3472916176a5c529be720444139090b5`;
reviewed scratch source `.ultramath/smx44ymlk/m4/Defs.lean`.

Copyright (c) 2026 PercLib contributors. Released under Apache 2.0.

Finite seed averages of native first-target route events, for Gladkov,
arXiv:2408.08457v2, Remark 6.4.  The probabilistic theorems are in `Main.lean`.
-/
module

public import PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS.Main
public import Mathlib.Logic.Equiv.Bool

/-!
# Finite averages of first-target routes

A route process assigns a first target (or no target) to every seed and native bond
configuration.  No independence or uniformity is built into the process itself.  The
average below uses the uniform finite seed law, written as a finite sum so that no
infinite-measure or conditional-probability interface is needed.
-/

set_option autoImplicit false

@[expose] public section

namespace PercLib.CriticalLRP.Correlation.Gladkov.RandomRoutes

open MeasureTheory PercLib.Percolation.Bond
open scoped ENNReal BigOperators

/-- The native event that a seeded route process stops at `t`. -/
def routeEvent {V Seed : Type*} (R : Seed → Config V → Option V)
    (s : Seed) (t : V) : Set (Config V) :=
  {ω | R s ω = some t}

/-- Uniform finite-seed average of the native mass of a route intersected with `A`.
The outer inverse is exactly the normalizing constant of the uniform law on a nonempty
finite seed type. -/
noncomputable def averagedRouteMass {V Seed : Type*} [Fintype Seed]
    (μ : Measure (Config V)) (R : Seed → Config V → Option V)
    (A : Set (Config V)) (t : V) : ℝ≥0∞ :=
  (Fintype.card Seed : ℝ≥0∞)⁻¹ * ∑ s, μ (routeEvent R s t ∩ A)

/-- The two-seed selector used only as a non-vacuity witness.  On `A`, the two
coins select different targets; off `A`, neither route is returned. -/
noncomputable def twoCoinRoute {V : Type*} (A : Set (Config V)) (b c : V) :
    Bool → Config V → Option V := by
  classical
  exact fun s ω => if ω ∈ A then some (if s then c else b) else none

/-- A family of executions of the concrete general finite DFS, one for each seed.
At this interface the seed may select a host; an ordered-PDFS implementation on one fixed
host and a proof of its pivot-flip hypothesis are separate remaining obligations. -/
noncomputable def dfsRoute {V Seed : Type*} [Fintype V] [DecidableEq V]
    (G : Seed → SimpleGraph V) (root : V) (targets : Finset V) :
    Seed → Config V → Option V :=
  fun s ω => FiniteDFS.firstTarget (G s) root targets ω

end PercLib.CriticalLRP.Correlation.Gladkov.RandomRoutes
