module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I518.CaseOneError

/-!
# Source components for the conditional assembly of Lemma I.5.18

The finite terms below are the nonnegative components of the exact right-hand
side of Lemma I.5.18. Splitting the `2α/r` term from the trinomial terms keeps
the two coefficient-normalization steps separate; no asymptotic or percolation
identity is asserted by these definitions.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.style.longLine false

open MeasureTheory Filter Finset
open scoped ENNReal NNReal BigOperators Topology

namespace PercLib.CriticalLRP.I518.ConditionalAssembly

open PercLib.CriticalLRP Orchestration I518.SourceModelData

/-- The `2α/r` component of the source right-hand side. -/
noncomputable def mainTerm (M : SourceModelData) (p : ℕ) (r : ℝ)
    (u : Fin M.d → ℝ) : ℝ :=
  (2 * M.α / r) * higherMoment M p r u

/-- One summand of `βc r^(-α-1)` times the source trinomial sum. The two
excluded indices are exactly `(p,0,0)` and `(0,p,0)`. -/
noncomputable def trinomialTerm (M : SourceModelData) (p a b : ℕ) (r : ℝ)
    (u : Fin M.d → ℝ) : ℝ :=
  if a = p ∨ b = p then 0 else
    (M.betaCrit : ℝ) * r ^ (-M.α - 1) *
      (triCoeff p a b (p - a - b) * higherMoment M a r u * higherMoment M b r u *
        r ^ (2 * (p - a - b)) * sourceBallPow M u (p - a - b))

/-- The common denominator of the two mixed-window errors in the proof of
Lemma I.5.18. -/
noncomputable def windowDenominator (M : SourceModelData) (p : ℕ) (r : ℝ)
    (u : Fin M.d → ℝ) : ℝ :=
  r ^ M.d * (M.cutMoment 1 r).toReal *
    max (M2.displacementMoment M p r u).toReal
      (r ^ (2 * p) * (M.cutMoment 1 r).toReal)

/-- The normalized spatial mixed-window numerator, with the actual infinite
cluster and cutoff law. -/
noncomputable def mixedWindowRatio (M : SourceModelData) (p : ℕ) (r : ℝ)
    (u : Fin M.d → ℝ) : ℝ :=
  (∫⁻ ω, clusterVol ω (0 : M.V) * clusterVolIn ω (0 : M.V) (M.ball r) *
      spatialMomentENN (fun x => M2.dot (toVec x) u ^ (2 * p)) (0 : M.V) ω
    ∂(M.cutLaw r)).toReal / windowDenominator M p r u

/-- The normalized volume mixed-window numerator at the same order. -/
noncomputable def volumeWindowRatio (M : SourceModelData) (p : ℕ) (r : ℝ)
    (u : Fin M.d → ℝ) : ℝ :=
  r ^ (2 * p) * (E1Sign.connMass M r).toReal / windowDenominator M p r u

/-- The finite family of all mixed-window ratios needed through order `p`.
This is a profile, not an assertion that the restoration residual has already
been bounded by it. -/
noncomputable def windowProfile (M : SourceModelData) (p : ℕ) (r : ℝ)
    (u : Fin M.d → ℝ) : ℝ :=
  ∑ q ∈ Finset.range (p + 1),
    (mixedWindowRatio M q r u + volumeWindowRatio M q r u)

end PercLib.CriticalLRP.I518.ConditionalAssembly
