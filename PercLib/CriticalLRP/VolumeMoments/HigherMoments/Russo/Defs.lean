/-
Higher ordinary cutoff moments: definitions for the integrated Russo proof.
-/
module

public import PercLib.CriticalLRP.Analysis.Cutoff.SecondMoment.FluxConv.Insertion
public import PercLib.CriticalLRP.Analysis.Cutoff.Fibre.Reindex
public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I420Case1.Defs
public import PercLib.CriticalLRP.Analysis.Cutoff.FiniteRusso.Binomial

/-!
# Higher-moment integrated Russo analysis: Defs.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Topology BigOperators

namespace PercLib.CriticalLRP.HigherMomentRusso

open Orchestration

variable (M : SourceModelData)

/-- The real-valued `p`-power of the root cluster volume. -/
noncomputable def volPow (p : ℕ) : Config M.V → ℝ :=
  fun ω => (clusterVol ω (0 : M.V)).toReal ^ p

/-- The finite-edge-window approximation to the ordinary `p`-th cutoff moment. -/
noncomputable def windowMoment (p : ℕ) (S : Finset (Sym2 M.V)) (r : ℝ) : ℝ :=
  ∫ ω, cutFun S (volPow M p) ω ∂(M.cutLaw r)

/-- Its finite-edge Russo flux. -/
noncomputable def windowFlux (p : ℕ) (S : Finset (Sym2 M.V)) (r : ℝ) : ℝ :=
  ∑ e ∈ S, M.cutEdgeDeriv r e * pivotalFlux (M.cutLaw r) (cutFun S (volPow M p)) e

/-- The finite-edge sum with the untruncated `p`-power in each edge flux. -/
noncomputable def partialLimitFlux (p : ℕ) (S : Finset (Sym2 M.V)) (r : ℝ) : ℝ :=
  ∑ e ∈ S, M.cutEdgeDeriv r e * pivotalFlux (M.cutLaw r) (volPow M p) e

/-- The difference between untruncated and windowed finite-edge fluxes. -/
noncomputable def insertionError (p : ℕ) (S : Finset (Sym2 M.V)) (r : ℝ) : ℝ :=
  partialLimitFlux M p S r - windowFlux M p S r

/-- The `ℝ≥0∞` paper double sum at order `p`, converted only after proving it finite. -/
noncomputable def rhsMass (p : ℕ) (r : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, PivotFlux.paperSumP M p r ω ∂(M.cutLaw r)

/-- The real derivative coefficient times the finite paper mass. -/
noncomputable def rhsScalar (p : ℕ) (r : ℝ) : ℝ :=
  M.coeffRHS r * (rhsMass M p r).toReal

/-- The ordered-pair increment without the exclusion indicator. -/
noncomputable def unexclPairWeight (p : ℕ) (r : ℝ) (ω : Config M.V) (b c : M.V) : ℝ≥0∞ :=
  (if b = c then 0 else 1) *
    configIndicator {ω' : Config M.V | Connects ω' (0 : M.V) b} ω *
    (if M.S.dist c b ≤ r then 1 else 0) *
    ENNReal.ofReal ((clusterVolR ω b + clusterVolR ω c) ^ p - clusterVolR ω b ^ p)

/-- The excluded binomial weight symmetrized over an unordered edge.  The generic
fibre reindexing theorem identifies its total with `paperSumP`. -/
noncomputable def paperEdgeWeight (p : ℕ) (r : ℝ) (ω : Config M.V) (e : Sym2 M.V) : ℝ≥0∞ :=
  Sym2.lift ⟨fun x y => PivotFlux.binomWeight M p r ω (0 : M.V) x y +
    PivotFlux.binomWeight M p r ω (0 : M.V) y x,
    fun _ _ => add_comm _ _⟩ e

/-- The unexcluded oriented-pair weight symmetrized over unordered edges. -/
noncomputable def unexclEdgeWeight (p : ℕ) (r : ℝ) (ω : Config M.V) (e : Sym2 M.V) : ℝ≥0∞ :=
  Sym2.lift ⟨fun x y => unexclPairWeight M p r ω x y + unexclPairWeight M p r ω y x,
    fun _ _ => add_comm _ _⟩ e

/-- An elementary increment constant: `(a+b+c)^p` is at most this constant
times `a^p+b^p+c^p` for nonnegative `a,b,c`. -/
noncomputable def mergeConst (p : ℕ) : ℝ≥0∞ :=
  (2 : ℝ≥0∞) ^ (p - 1) * ((2 : ℝ≥0∞) ^ (p - 1) + 1)

/-- The off-support merge majorant at an oriented pair. -/
noncomputable def bigPair (p : ℕ) (ω : Config M.V) (x y : M.V) : ℝ≥0∞ :=
  mergeConst p * (clusterVol ω (0 : M.V) ^ p + clusterVol ω x ^ p + clusterVol ω y ^ p)

/-- The off-support merge majorant at an unordered edge. -/
noncomputable def bigEdge (p : ℕ) (ω : Config M.V) (e : Sym2 M.V) : ℝ≥0∞ :=
  Sym2.lift ⟨fun x y => bigPair M p ω x y,
    fun _ _ => by simp only [bigPair]; ring⟩ e

/-- The full extended-real envelope.  Off the derivative support it carries the
merge majorant, whose weighted coefficient vanishes. -/
noncomputable def envelopeE (p : ℕ) (r : ℝ) (e : Sym2 M.V) (ω : Config M.V) : ℝ≥0∞ :=
  unexclEdgeWeight M p r (ω \ {e}) e +
    (if M.cutEdgeDeriv r e = 0 then bigEdge M p (ω \ {e}) e else 0)

/-- The real ghost envelope at the configuration with the flipped edge closed. -/
noncomputable def envelope (p : ℕ) (r : ℝ) (e : Sym2 M.V) (ω : Config M.V) : ℝ :=
  (envelopeE M p r e ω).toReal

/-- The `ℓ`-th excluded mixed moment, before taking its real shadow. -/
noncomputable def excludedMoment (p : ℕ) (r : ℝ) (ℓ : ℕ) : ℝ≥0∞ :=
  I420Case1.mixedExcl (M.cutProb r) (0 : M.V) (ℓ + 1) (p - ℓ) (E1Sign.ballF M r)

/-- The `ℝ≥0∞` binomial sum of excluded mixed moments. -/
noncomputable def excludedSum (p : ℕ) (r : ℝ) : ℝ≥0∞ :=
  ∑ ℓ ∈ Finset.range p, (p.choose ℓ : ℝ≥0∞) * excludedMoment M p r ℓ

/-- The exact excluded mixed moment sum in the consumer's `I420Case1` spelling. -/
noncomputable def excludedSumReal (p : ℕ) (r : ℝ) : ℝ :=
  ∑ ℓ ∈ Finset.range p, ((p.choose ℓ : ℕ) : ℝ) *
    I420Case1.mixedExclR (M.cutProb r) (0 : M.V) (ℓ + 1) (p - ℓ)
      (E1Sign.ballF M r)

/-- The derivative in the exact `momOf`/`I420Case1` consumer spelling. -/
noncomputable def markedDeriv (p : ℕ) (r : ℝ) : ℝ :=
  ((M.betaCrit : ℝ) * |deriv M.K r|) * excludedSumReal M p r

end PercLib.CriticalLRP.HigherMomentRusso
