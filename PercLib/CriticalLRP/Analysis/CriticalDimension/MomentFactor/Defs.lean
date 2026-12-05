/-
Integrated from `.ultramath/smx9el7t1/m7/CriticalDimensionMomentFactor/Defs.lean` after
independent strict coordinator compilation at base
02feb43807cc159ad3ae2fb37bae8b8dfab7a480; these are reviewed I.1.15 components.
-/
/-
The actual normalized size-biased cutoff scale for Theorem I.1.15, and its
constant early-radius glue. Nothing in this file assumes boundedness,
regular variation, an inverse, or either target asymptotic.
-/
module

public import PercLib.CriticalLRP.Analysis.ClusterVolumeTail.I16Assembly.Final.Main

/-!
Definitions of the actual critical-dimension moment factor and early glue.
-/

@[expose] public section

noncomputable section

namespace PercLib.CriticalLRP.TheoremI115

open PercLib.CriticalLRP Orchestration

/-- The slowly varying candidate supplied by the actual first two cutoff
moments: `(E|K|²/E|K|) / r^(2α)`. -/
def rawFactor (M : SourceModelData) (r : ℝ) : ℝ :=
  SmxM7.meanRatio M r / r ^ (2 * M.α)

/-- Constant glue before `R`, leaving the function unchanged on `[R,∞)`. -/
def glueBefore (R : ℝ) (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  if R ≤ r then f r else f R

/-- The global positive bounded factor used below. Its only change to the
actual moment ratio is on the bounded interval before the regularization
radius `R`. -/
def factor (M : SourceModelData) (R : ℝ) : ℝ → ℝ :=
  glueBefore R (rawFactor M)

end PercLib.CriticalLRP.TheoremI115
