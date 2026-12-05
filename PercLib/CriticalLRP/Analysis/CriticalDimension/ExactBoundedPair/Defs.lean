/-
Integrated from `.ultramath/smx9fpg1a/m2/ExactBoundedPair/Defs.lean` after
independent strict coordinator compilation of the full dependency chain at
base 02feb43807cc159ad3ae2fb37bae8b8dfab7a480.
-/
/-
Exact scale factors for the bounded-pair clause of Theorem I.1.15 of
T. Hutchcroft, *Critical long-range percolation I: High effective dimension*,
arXiv:2508.18807v1.

Given an order isomorphism `G` of the real line, the forward factor normalizes
`G r` by `r ^ (2α)` on positive radii. The inverse factor normalizes the level
`n` by `(G⁻¹ n) ^ (2α)` on positive levels. Both are set to one on the
nonpositive axis, where the source theorem's scale identities are not imposed.
No asymptotic or boundedness assertion is made in this definition file.
-/
module

public import PercLib.CriticalLRP.Orchestration.Defs

/-! Definitions of the two normalizations used by the exact bounded pair. -/

@[expose] public section

noncomputable section

namespace PercLib.CriticalLRP.CriticalDimension

open PercLib.CriticalLRP Orchestration

/-- The forward slowly varying factor associated to an exact scale `G`. -/
noncomputable def exactForwardFactor (G : ℝ ≃o ℝ) (α r : ℝ) : ℝ :=
  if 0 < r then G r / r ^ (2 * α) else 1

/-- The inverse slowly varying factor associated to an exact scale `G`. -/
noncomputable def exactInverseFactor (G : ℝ ≃o ℝ) (α n : ℝ) : ℝ :=
  if 0 < n then n / (G.symm n) ^ (2 * α) else 1

end PercLib.CriticalLRP.CriticalDimension
