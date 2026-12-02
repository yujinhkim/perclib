/-
Scalar mass-bias normalization from `smx5l86pc`, member `m8`.

Only scalar mass and length laws are defined here.  No continuum random tree,
reduced-tree shape, edge subdivision, or distance array is constructed.
-/
module

public import PercLib.CriticalLRP.LevyAnalysis.CRTLength.Probability.Basic
public import PercLib.CriticalLRP.MomentProblem.ChiSquare

/-!
# Scalar mass-bias and conditional total-length measures

Only the mass and length densities appearing in the proof of I.5.24 are defined.
No continuum tree, reduced-tree shape, subdivision or distance array is constructed.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace PercLib.CriticalLRP.CRTLength

/-- The density of the total length of the unit-mass reduced tree with
`m = 2 * (k + 1) - 1` edges, after rescaling by mass `lam`.  This is the
source's chi density with `m + 1 = 2 * (k + 1)` degrees of freedom. -/
noncomputable def conditionalLengthDensity (k : ℕ) (lam x : ℝ) : ℝ :=
  if 0 < lam ∧ 0 ≤ x then
    2 / ((2 * lam) ^ (((k : ℝ) + 1)) * Real.Gamma ((k : ℝ) + 1)) *
      x ^ (2 * ((k : ℝ) + 1) - 1) * Real.exp (-x ^ 2 / (2 * lam))
  else 0

/-- The unnormalised joint density in the source's mass-bias calculation.
The factor `lam ^ k` biases the `χ²₁` mass law by its `k`-th power, and
`conditionalLengthDensity k` is the conditional scalar length density. -/
noncomputable def massBiasedJointDensity (k : ℕ) (lam x : ℝ) : ℝ :=
  gammaPDFReal (1 / 2) (1 / 2) lam * lam ^ k * conditionalLengthDensity k lam x

/-- The marginal density obtained by integrating the literal mass-biased
joint density over positive masses. -/
noncomputable def massBiasedLengthDensity (k : ℕ) (x : ℝ) : ℝ :=
  ∫ lam in Set.Ioi (0 : ℝ), massBiasedJointDensity k lam x

/-- The unnormalised scalar marginal measure of the mass-biased mixture. -/
noncomputable def unnormalizedMassBiasedLengthMeasure (k : ℕ) : Measure ℝ :=
  volume.withDensity fun x => ENNReal.ofReal (massBiasedLengthDensity k x)

/-- The inverse normalising mass, expressed as an extended nonnegative real. -/
noncomputable def massBiasInverseNormalizer (k : ℕ) : ℝ≥0∞ :=
  (ENNReal.ofReal (MomentProblem.oddFact k : ℝ))⁻¹

/-- The actual probability law obtained by normalising the mass-biased scalar
marginal.  Its identification with a Gamma law is proved in `Main.lean`. -/
noncomputable def massBiasedLengthMeasure (k : ℕ) : Measure ℝ :=
  massBiasInverseNormalizer k • unnormalizedMassBiasedLengthMeasure k

/-- The `χ²₁` law biased by its `k`-th power, before normalisation. -/
noncomputable def massBiasedChiSquareMeasure (k : ℕ) : Measure ℝ :=
  (gammaMeasure (1 / 2) (1 / 2)).withDensity fun lam => ENNReal.ofReal (lam ^ k)

end PercLib.CriticalLRP.CRTLength
