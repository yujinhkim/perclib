/-
Copyright (c) 2026 PercLib contributors. Released under Apache 2.0.

# High-temperature first moments at the actual source law

This is a bounded model-side input for the near-critical susceptibility comparison.  It uses
Hutchcroft's high-temperature estimate, not the triangle condition: if `A` is the common incident
kernel mass and `β * A < 1`, every natural cluster-volume moment is finite.  In particular the
`lawSusceptibility` occurring in `NearCriticalAdapters` is finite on a genuine positive-intensity
interval.  Nothing is asserted at or near `betaCrit`, and no triangle or differential-inequality
input is manufactured.
-/

module

public import PercLib.CriticalLRP.Analysis.Cutoff.RowMassSmall
public import PercLib.CriticalLRP.Orchestration.SourceModelRowSum
public import PercLib.CriticalLRP.Analysis.SecondMomentCase3.CriticalVolumeTail.NearCriticalAdapters
public import PercLib.CriticalLRP.PowerLawHighTemp.Moments

/-!
# High-temperature first moments at the actual source law

The explicit condition `β A < 1` implies finite cluster-volume moments for the actual uncut
source law, through a common incident-mass bound. It supplies an inhabited finite-moment interval
and monotonicity side conditions, not a near-critical susceptibility or triangle bound.
-/

set_option autoImplicit false
set_option linter.hashCommand false

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators
open PercLib.CriticalLRP
open PercLib.Probability
open PercLib.CriticalLRP.Exploration.BFS

namespace PercLib.CriticalLRP.Orchestration.SourceModelData

variable (M : SourceModelData)

/-- At intensity `β`, the expected-degree row bound is at most `β` times the source kernel's
common incident mass.  The sum on the right is finite by `kernel_row_summable`; the pointwise
comparison is exactly `1 - exp (-β J) ≤ β J`. -/
theorem uniformRowBound_law_of_rowMass (β : ℝ≥0) :
    UniformRowBound (bernoulliEdgeProb M.kernel M.kernel_nonneg β)
      ((β : ℝ) * ∑' x : M.V, M.kernel s(0, x)) := by
  intro v t _hv
  have hterm : ∀ x ∈ t,
      (bernoulliEdgeProb M.kernel M.kernel_nonneg β s(v, x) : ℝ) ≤
        (β : ℝ) * M.kernel s(v, x) := by
    intro x _hx
    rw [bernoulliEdgeProb_coe]
    have h := Real.one_sub_le_exp_neg ((β : ℝ) * M.kernel s(v, x))
    linarith
  calc
    ∑ x ∈ t, (bernoulliEdgeProb M.kernel M.kernel_nonneg β s(v, x) : ℝ)
        ≤ ∑ x ∈ t, (β : ℝ) * M.kernel s(v, x) := Finset.sum_le_sum hterm
    _ = (β : ℝ) * ∑ x ∈ t, M.kernel s(v, x) := by rw [Finset.mul_sum]
    _ ≤ (β : ℝ) * ∑' x : M.V, M.kernel s(v, x) := by
      apply mul_le_mul_of_nonneg_left _ β.coe_nonneg
      exact (M.kernel_row_summable v).sum_le_tsum t
        (fun x _hx => M.kernel_nonneg s(v, x))
    _ = (β : ℝ) * ∑' x : M.V, M.kernel s(0, x) := by
      rw [M.kernel_row_tsum_eq_profile v, M.kernel_row_tsum_eq_profile 0]

/-- Every natural cluster-volume moment is finite in the explicit high-temperature region
`β * ∑_x J(0,x) < 1`, at every root.  This is the actual uncut law `M.law β`, not a finite box. -/
theorem lintegral_clusterVol_pow_ne_top_of_mul_rowMass_lt_one
    {β : ℝ≥0} (hβ : (β : ℝ) * (∑' x : M.V, M.kernel s(0, x)) < 1)
    (o : M.V) (k : ℕ) :
    (∫⁻ ω, clusterVol ω o ^ k ∂(M.law β)) ≠ ⊤ := by
  have hm0 : 0 ≤ (β : ℝ) * ∑' x : M.V, M.kernel s(0, x) :=
    mul_nonneg β.coe_nonneg (tsum_nonneg fun x => M.kernel_nonneg s(0, x))
  have hp : M.law β = prodBernoulli (bernoulliEdgeProb M.kernel M.kernel_nonneg β) := rfl
  rw [hp]
  exact SmallCutoffRowMass.lintegral_clusterVol_pow_ne_top_of_rowBound _
    hm0 hβ (M.uniformRowBound_law_of_rowMass β) o k

/-- The exact susceptibility used by `NearCriticalAdapters` is finite in the same
high-temperature region.  No separate `hfin` or critical-moment premise is present. -/
theorem lawSusceptibility_ne_top_of_mul_rowMass_lt_one
    {β : ℝ≥0} (hβ : (β : ℝ) * (∑' x : M.V, M.kernel s(0, x)) < 1) :
    M.lawSusceptibility β ≠ ⊤ := by
  change (∫⁻ ω, clusterVol ω (0 : M.V) ∂(M.law β)) ≠ ⊤
  simpa using M.lintegral_clusterVol_pow_ne_top_of_mul_rowMass_lt_one hβ 0 1

/-- There is a genuine interval of positive intensities on which the actual source-model
susceptibility is finite.  The explicit endpoint is `(A + 1)⁻¹`, with `A` converted to `ℝ≥0`;
this theorem makes no claim about finiteness throughout `β < betaCrit`. -/
theorem exists_pos_interval_lawSusceptibility_ne_top :
    ∃ β₀ : ℝ≥0, 0 < β₀ ∧ ∀ β : ℝ≥0, β < β₀ → M.lawSusceptibility β ≠ ⊤ := by
  let A : ℝ := ∑' x : M.V, M.kernel s(0, x)
  have hA : 0 ≤ A := tsum_nonneg fun x => M.kernel_nonneg s(0, x)
  let N : ℝ≥0 := Real.toNNReal A
  refine ⟨(N + 1)⁻¹, inv_pos.mpr (by positivity), fun β hβ => ?_⟩
  apply M.lawSusceptibility_ne_top_of_mul_rowMass_lt_one
  change (β : ℝ) * A < 1
  have hsmall := PowerLawHighTemp.mul_lt_one_of_lt_inv_add_one (M := N) hβ
  change (β : ℝ) * (N : ℝ) < 1 at hsmall
  rwa [show (N : ℝ) = A from Real.coe_toNNReal A hA] at hsmall

/-- Extended-real susceptibility at the actual source law is nondecreasing in intensity,
including when either value is `⊤`. -/
theorem lawSusceptibility_mono {β γ : ℝ≥0} (hβγ : β ≤ γ) :
    M.lawSusceptibility β ≤ M.lawSusceptibility γ := by
  exact lintegral_clusterVol_mono
    (fun e => bernoulliEdgeProb_mono M.kernel M.kernel_nonneg hβγ e) 0

/-- Every source-model susceptibility is at least one, since the root belongs to its cluster. -/
theorem one_le_lawSusceptibility (β : ℝ≥0) : 1 ≤ M.lawSusceptibility β := by
  calc
    1 = M.lawSusceptibility 0 := M.lawSusceptibility_zero.symm
    _ ≤ M.lawSusceptibility β := M.lawSusceptibility_mono (by exact bot_le)

/-- On the proved high-temperature set, real susceptibility is monotone **without any separate
finite-moment hypothesis**: the finiteness needed at the right endpoint is the theorem above. -/
theorem monotoneOn_toReal_lawSusceptibility_highTemperature :
    MonotoneOn (fun β : ℝ≥0 => (M.lawSusceptibility β).toReal)
      {β : ℝ≥0 | (β : ℝ) * (∑' x : M.V, M.kernel s(0, x)) < 1} := by
  intro β _hβ γ hγ hβγ
  exact ENNReal.toReal_mono (M.lawSusceptibility_ne_top_of_mul_rowMass_lt_one hγ)
    (M.lawSusceptibility_mono hβγ)

/-- The high-temperature real susceptibility is at least one, with finiteness again derived from
`β * A < 1` rather than supplied as an additional hypothesis. -/
theorem one_le_toReal_lawSusceptibility_of_mul_rowMass_lt_one
    {β : ℝ≥0} (hβ : (β : ℝ) * (∑' x : M.V, M.kernel s(0, x)) < 1) :
    1 ≤ (M.lawSusceptibility β).toReal := by
  have h := ENNReal.toReal_mono (M.lawSusceptibility_ne_top_of_mul_rowMass_lt_one hβ)
    (M.one_le_lawSusceptibility β)
  simpa using h

/-- Pointwise form of monotonicity on the proved high-temperature region. -/
theorem toReal_lawSusceptibility_mono_of_mul_rowMass_lt_one {β γ : ℝ≥0}
    (hβγ : β ≤ γ) (hγ : (γ : ℝ) * (∑' x : M.V, M.kernel s(0, x)) < 1) :
    (M.lawSusceptibility β).toReal ≤ (M.lawSusceptibility γ).toReal :=
  ENNReal.toReal_mono (M.lawSusceptibility_ne_top_of_mul_rowMass_lt_one hγ)
    (M.lawSusceptibility_mono hβγ)

/-- Non-vacuity at the canonical positive-intensity source witness: a whole interval, not only
`β = 0`, has finite actual susceptibility. -/
example : ∃ β₀ : ℝ≥0, 0 < β₀ ∧ ∀ β : ℝ≥0, β < β₀ →
    (Witness.sourceModelWitness 1 le_rfl 1 zero_lt_one).lawSusceptibility β ≠ ⊤ :=
  (Witness.sourceModelWitness 1 le_rfl 1 zero_lt_one).exists_pos_interval_lawSusceptibility_ne_top

#print axioms uniformRowBound_law_of_rowMass
#print axioms lintegral_clusterVol_pow_ne_top_of_mul_rowMass_lt_one
#print axioms lawSusceptibility_ne_top_of_mul_rowMass_lt_one
#print axioms exists_pos_interval_lawSusceptibility_ne_top
#print axioms lawSusceptibility_mono
#print axioms one_le_lawSusceptibility
#print axioms monotoneOn_toReal_lawSusceptibility_highTemperature
#print axioms one_le_toReal_lawSusceptibility_of_mul_rowMass_lt_one
#print axioms toReal_lawSusceptibility_mono_of_mul_rowMass_lt_one

end PercLib.CriticalLRP.Orchestration.SourceModelData
