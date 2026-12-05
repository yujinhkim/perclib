module

public import PercLib.CriticalLRP.VolumeMoments.HigherMoments.I527.SourceMono.Main
public import PercLib.CriticalLRP.LevyAnalysis.LevyTransition.SourceNorm.Displacement.Basic

/-! # Source-normalized objects for the conditional Lemma I.5.27 assembly -/

set_option autoImplicit false
set_option linter.hashCommand false

@[expose] public section

open scoped ENNReal NNReal BigOperators Topology
open MeasureTheory Filter

namespace PercLib.CriticalLRP.I527

open PercLib.CriticalLRP
open PercLib.CriticalLRP.Orchestration
open PercLib.CriticalLRP.I59
open PercLib.CriticalLRP.LevyAnalysis

noncomputable section

/-- The source's unit-direction convention for an ordered monomial.  The
production representation deliberately permits arbitrary directions, so this
must be retained explicitly whenever a constant independent of the monomial is
claimed. -/
def UnitSourceMonomial (M : SourceModelData) {n : ℕ}
    (P : Fin n → SourceMonomial M.d) : Prop :=
  ∀ i j, M2.dot ((P i).direction j) ((P i).direction j) = 1

/-- Definition I.5.16's spatial scale, converted to a real only after its
extended-nonnegative definition: `r` for `α < 2`, and `√ξ₂²` otherwise. -/
noncomputable def i527Scale (M : SourceModelData) (r : ℝ) : ℝ :=
  (sourceScaleE M r).toReal

/-- The actual cutoff first cluster-volume moment. -/
noncomputable def i527FirstMoment (M : SourceModelData) (r : ℝ) : ℝ :=
  (M.cutMoment 1 r).toReal

/-- `Ê_{β_c,r}|K| = E|K|² / E|K|` at the actual cutoff law. -/
noncomputable def i527SizeBiasedMean (M : SourceModelData) (r : ℝ) : ℝ :=
  (M.cutMoment 2 r).toReal / (M.cutMoment 1 r).toReal

/-- The ordered, absolute-valued source monomial sum at the actual cutoff law. -/
noncomputable def i527MonomialMass (M : SourceModelData) {n : ℕ}
    (r : ℝ) (P : Fin n → SourceMonomial M.d) : ℝ :=
  (∫⁻ ω, clusterWeightedSum 0
    (fun x => ∏ i, ENNReal.ofReal |(P i).eval (x i)|) ω ∂(M.cutLaw r)).toReal

/-- The exact displayed I.5.27 normalization, including the factorial and
exponential prefactor. -/
noncomputable def i527NormalizedBound (M : SourceModelData) (C : ℝ)
    (n p : ℕ) (r : ℝ) : ℝ :=
  C ^ (n + p) * (n.factorial : ℝ) * (p.factorial : ℝ) *
    (i527Scale M r ^ p * i527SizeBiasedMean M r ^ (n - 1) *
      i527FirstMoment M r)

theorem i527Scale_nonneg (M : SourceModelData) (r : ℝ) : 0 ≤ i527Scale M r :=
  ENNReal.toReal_nonneg

theorem i527FirstMoment_nonneg (M : SourceModelData) (r : ℝ) :
    0 ≤ i527FirstMoment M r := ENNReal.toReal_nonneg

theorem i527SizeBiasedMean_nonneg (M : SourceModelData) (r : ℝ) :
    0 ≤ i527SizeBiasedMean M r := div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

theorem i527MonomialMass_nonneg (M : SourceModelData) {n : ℕ}
    (r : ℝ) (P : Fin n → SourceMonomial M.d) : 0 ≤ i527MonomialMass M r P :=
  ENNReal.toReal_nonneg

theorem i527NormalizedBound_nonneg (M : SourceModelData) {C : ℝ} (hC : 0 ≤ C)
    (n p : ℕ) (r : ℝ) : 0 ≤ i527NormalizedBound M C n p r := by
  unfold i527NormalizedBound i527Scale i527SizeBiasedMean i527FirstMoment
  positivity

end

end PercLib.CriticalLRP.I527

#print axioms PercLib.CriticalLRP.I527.i527Scale_nonneg
#print axioms PercLib.CriticalLRP.I527.i527NormalizedBound_nonneg
