/-
Copyright (c) 2026 PercLib contributors. Released under Apache 2.0.

New work in Ultramath `smx58k2i8`, member `m6`, direction `d8`.
Read-only production base: commit `371f2ac671d4397ff3dc6f47be97d824a3a6fe57`.
Source: Hutchcroft, arXiv:2508.18807v1, proof of Lemma I.4.9.
-/
module

public import PercLib.CriticalLRP.Analysis.HighTemperature.Basic
public import PercLib.CriticalLRP.MomentMonotonicity.ReducedCoefficients.Main
public import PercLib.CriticalLRP.SharpnessInput

/-!
# Quantitative high-temperature cutoff bounds for the actual source model

The finite-partial-sum row bound for the source law is converted to the honest
extended-nonnegative-real row sum used by the path-counting susceptibility estimate.
Thus, at an intensity `β` with `β * ∑_x J(0,x) < 1`, the uncut susceptibility is at
most `(1 - ofReal (β * ∑_x J(0,x)))⁻¹`.  The same constant bounds the cutoff first
moment at every root and every real cutoff radius.

This is a high-temperature theorem on the infinite lattice.  It is not a proof of
`SubcriticalFiniteMean`: no assertion is made at other intensities below `betaCrit`,
and no finiteness is inferred from vanishing percolation probability.  The final
theorem packages the resulting explicit `r₀(β)` hypothesis shape of Lemma I.4.9.
-/

set_option autoImplicit false
set_option linter.hashCommand false
set_option linter.style.haveILetI false

@[expose] public section

noncomputable section

attribute [local instance] Classical.propDecidable

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators
open PercLib.CriticalLRP
open PercLib.Percolation.Bond
open PercLib.CriticalLRP.Exploration.BFS

namespace PercLib.CriticalLRP.Exploration.BFS

variable {V : Type*} [Countable V]

/-- A finite-partial real row bound gives the same bound for the honest `ℝ≥0∞`
off-diagonal row sum.  In particular, this does not use the junk value of a real
`tsum` for a non-summable family. -/
theorem tsum_offdiag_le_ofReal {p : Sym2 V → unitInterval} {m : ℝ}
    (hrow : UniformRowBound p m) (x : V) :
    (∑' w : V, if w = x then 0 else
      (unitInterval.toNNReal (p s(x, w)) : ℝ≥0∞)) ≤ ENNReal.ofReal m := by
  classical
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun t => ?_
  have hsum : ∑ w ∈ t, (if w = x then 0 else
      (unitInterval.toNNReal (p s(x, w)) : ℝ≥0∞)) =
      ∑ w ∈ t.erase x, (if w = x then 0 else
        (unitInterval.toNNReal (p s(x, w)) : ℝ≥0∞)) := by
    by_cases hx : x ∈ t
    · rw [← Finset.sum_erase_add t (fun w => if w = x then 0 else
        (unitInterval.toNNReal (p s(x, w)) : ℝ≥0∞)) hx]
      rw [ite_eq_left rfl, add_zero]
    · rw [Finset.erase_eq_of_notMem hx]
  rw [hsum]
  have hstep : ∑ w ∈ t.erase x, (if w = x then 0 else
      (unitInterval.toNNReal (p s(x, w)) : ℝ≥0∞)) =
      ∑ w ∈ t.erase x, (unitInterval.toNNReal (p s(x, w)) : ℝ≥0∞) := by
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [ite_eq_right]
    intro h
    exact Finset.notMem_erase x t (h ▸ hw)
  rw [hstep]
  have hcoe : ∀ w : V, (unitInterval.toNNReal (p s(x, w)) : ℝ≥0∞) =
      ENNReal.ofReal (p s(x, w) : ℝ) := fun w => unitInterval_toNNReal_coe p s(x, w)
  rw [Finset.sum_congr rfl (fun w _ => hcoe w),
    ← ENNReal.ofReal_sum_of_nonneg (fun w _ => (p s(x, w)).2.1)]
  exact ENNReal.ofReal_le_ofReal (hrow x _ (Finset.notMem_erase x t))

end PercLib.CriticalLRP.Exploration.BFS

namespace PercLib.CriticalLRP.Orchestration.SourceModelData

open PercLib.CriticalLRP.Orchestration

variable (M : SourceModelData)

/-- **Explicit high-temperature susceptibility bound at every root of the actual source
law.**  The row sum is the common, finite incident mass proved from the source-model
fields. -/
theorem lintegral_clusterVol_le_inv_one_sub_of_mul_rowMass_lt_one {β : ℝ≥0}
    (hβ : (β : ℝ) * (∑' x : M.V, M.kernel s(0, x)) < 1) (x : M.V) :
    (∫⁻ ω, clusterVol ω x ∂(M.law β)) ≤
      (1 - ENNReal.ofReal ((β : ℝ) * ∑' x : M.V, M.kernel s(0, x)))⁻¹ := by
  letI : DecidableEq M.V := Classical.decEq M.V
  let q := bernoulliEdgeProb M.kernel M.kernel_nonneg β
  let m := ENNReal.ofReal ((β : ℝ) * ∑' x : M.V, M.kernel s(0, x))
  have hrow : ∀ v : M.V, (∑' w : M.V, if w = v then 0 else
      (unitInterval.toNNReal (q s(v, w)) : ℝ≥0∞)) ≤ m := by
    intro v
    exact tsum_offdiag_le_ofReal (M.uniformRowBound_law_of_rowMass β) v
  have hm : m < 1 := ENNReal.ofReal_lt_one.mpr hβ
  have hchi := chi_le_inv_one_sub_of_rowSum q m hrow hm x
  simpa only [SourceModelData.law, longRangeMeasure, q, m,
    PercLib.Percolation.Bond.chi, clusterVol_eq_encard] using hchi

/-- The same explicit bound for the named uncut mean at the origin. -/
theorem uncutMean_le_inv_one_sub_of_mul_rowMass_lt_one {β : ℝ≥0}
    (hβ : (β : ℝ) * (∑' x : M.V, M.kernel s(0, x)) < 1) :
    M.uncutMean β ≤
      (1 - ENNReal.ofReal ((β : ℝ) * ∑' x : M.V, M.kernel s(0, x)))⁻¹ := by
  exact M.lintegral_clusterVol_le_inv_one_sub_of_mul_rowMass_lt_one hβ 0

/-- The explicit high-temperature bound is finite. -/
theorem inv_one_sub_ofReal_mul_rowMass_ne_top {β : ℝ≥0}
    (hβ : (β : ℝ) * (∑' x : M.V, M.kernel s(0, x)) < 1) :
    (1 - ENNReal.ofReal ((β : ℝ) * ∑' x : M.V, M.kernel s(0, x)))⁻¹ ≠ ⊤ := by
  apply ENNReal.inv_ne_top.mpr
  exact ne_of_gt (tsub_pos_of_lt (ENNReal.ofReal_lt_one.mpr hβ))

/-- Monotonicity in the cutoff radius at an arbitrary root. -/
theorem cutMassAtBeta_mono_radius_at (β : ℝ≥0) {r r' : ℝ} (h : r ≤ r') (x : M.V) :
    M.cutMassAtBeta β r x ≤ M.cutMassAtBeta β r' x := by
  simp only [SourceModelData.cutMassAtBeta, longRangeMeasure]
  refine lintegral_clusterVol_mono (fun e => ?_) x
  exact PercLib.CriticalLRP.bernoulliEdgeProb_mono_kernel (M.cutKernel_mono h)
    (M.cutKernel_nonneg r) (M.cutKernel_nonneg r') β e

/-- **The same explicit constant bounds every cutoff mean, at every root and radius.**
Negative radii are handled by monotonicity to radius zero, not by a finite-window model. -/
theorem cutMassAtBeta_le_inv_one_sub_of_mul_rowMass_lt_one {β : ℝ≥0}
    (hβ : (β : ℝ) * (∑' x : M.V, M.kernel s(0, x)) < 1)
    (r : ℝ) (x : M.V) :
    M.cutMassAtBeta β r x ≤
      (1 - ENNReal.ofReal ((β : ℝ) * ∑' x : M.V, M.kernel s(0, x)))⁻¹ := by
  have huncut := M.lintegral_clusterVol_le_inv_one_sub_of_mul_rowMass_lt_one hβ x
  rcases le_total 0 r with hr | hr
  · exact (M.cutMassAtBeta_le_law hr x).trans huncut
  · exact (M.cutMassAtBeta_mono_radius_at β hr x).trans
      ((M.cutMassAtBeta_le_law (r := 0) le_rfl x).trans huncut)

/-- Every cutoff first moment is finite in the proved high-temperature region. -/
theorem cutMassAtBeta_ne_top_of_mul_rowMass_lt_one {β : ℝ≥0}
    (hβ : (β : ℝ) * (∑' x : M.V, M.kernel s(0, x)) < 1)
    (r : ℝ) (x : M.V) : M.cutMassAtBeta β r x ≠ ⊤ := by
  exact ne_top_of_le_ne_top (M.inv_one_sub_ofReal_mul_rowMass_ne_top hβ)
    (M.cutMassAtBeta_le_inv_one_sub_of_mul_rowMass_lt_one hβ r x)

/-- The high-temperature estimate supplies the exact uniform-cutoff existential used by
`subcriticalFiniteMean_iff_forall_bdd_cutMassAtBeta`, but only at the assumed intensity. -/
theorem exists_uniform_cutoff_bound_of_mul_rowMass_lt_one {β : ℝ≥0}
    (hβ : (β : ℝ) * (∑' x : M.V, M.kernel s(0, x)) < 1) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ r : ℝ, M.cutMassAtBeta β r 0 ≤ C := by
  refine ⟨_, M.inv_one_sub_ofReal_mul_rowMass_ne_top hβ, fun r => ?_⟩
  exact M.cutMassAtBeta_le_inv_one_sub_of_mul_rowMass_lt_one hβ r 0

/-- **Concrete Lemma I.4.9 threshold in the proved high-temperature region.**
The same explicit high-temperature constant is used in the threshold and in the cutoff
bound. -/
theorem cutMassAtBeta_toReal_le_two_alpha_rpow_of_mul_rowMass_lt_one {β : ℝ≥0}
    (hβpos : 0 < (β : ℝ))
    (hβ : (β : ℝ) * (∑' x : M.V, M.kernel s(0, x)) < 1) (r : ℝ)
    (hr : max 1 ((((1 - ENNReal.ofReal
      ((β : ℝ) * ∑' x : M.V, M.kernel s(0, x)))⁻¹).toReal /
        (2 * M.α / (β : ℝ))) ^ (1 / M.α)) ≤ r) :
    (M.cutMassAtBeta β r 0).toReal ≤ (2 * M.α / (β : ℝ)) * r ^ M.α := by
  exact eventual_rpow_bound_of_le (F := fun r => M.cutMassAtBeta β r 0)
    (χ := (1 - ENNReal.ofReal ((β : ℝ) * ∑' x : M.V, M.kernel s(0, x)))⁻¹)
    M.hα hβpos (M.inv_one_sub_ofReal_mul_rowMass_ne_top hβ)
    (fun r' => M.cutMassAtBeta_le_inv_one_sub_of_mul_rowMass_lt_one hβ r' 0) r hr

/-- **The Lemma I.4.9 threshold exists explicitly in the proved high-temperature region.**
This theorem does not extend that region to every strictly subcritical intensity. -/
theorem exists_eventual_rpow_bound_of_mul_rowMass_lt_one {β : ℝ≥0}
    (hβpos : 0 < (β : ℝ))
    (hβ : (β : ℝ) * (∑' x : M.V, M.kernel s(0, x)) < 1) :
    ∃ r₀ : ℝ, 1 ≤ r₀ ∧ ∀ r : ℝ, r₀ ≤ r →
      (M.cutMassAtBeta β r 0).toReal ≤ (2 * M.α / (β : ℝ)) * r ^ M.α := by
  obtain ⟨C, hCtop, hC⟩ := M.exists_uniform_cutoff_bound_of_mul_rowMass_lt_one hβ
  exact exists_eventual_rpow_bound_of_le (F := fun r => M.cutMassAtBeta β r 0)
    M.hα hβpos hCtop hC

/-- The least admissible threshold, and hence the exact `(hbdd, hmin)` pair of the
first-moment bootstrap, in the proved high-temperature region. -/
theorem exists_minimal_eventual_rpow_bound_of_mul_rowMass_lt_one {β : ℝ≥0}
    (hβpos : 0 < (β : ℝ))
    (hβ : (β : ℝ) * (∑' x : M.V, M.kernel s(0, x)) < 1) :
    ∃ r₀ : ℝ, 1 ≤ r₀ ∧
      (∀ r : ℝ, r₀ ≤ r →
        (M.cutMassAtBeta β r 0).toReal ≤ (2 * M.α / (β : ℝ)) * r ^ M.α) ∧
      (∀ b : ℝ, 1 ≤ b → (∀ r : ℝ, b ≤ r →
        (M.cutMassAtBeta β r 0).toReal ≤ (2 * M.α / (β : ℝ)) * r ^ M.α) →
        r₀ ≤ b) := by
  exact exists_minimal_eventual_rpow_bound (F := fun r => M.cutMassAtBeta β r 0)
    (χ := (1 - ENNReal.ofReal ((β : ℝ) * ∑' x : M.V, M.kernel s(0, x)))⁻¹)
    M.hα hβpos (M.inv_one_sub_ofReal_mul_rowMass_ne_top hβ)
    (fun r => M.cutMassAtBeta_le_inv_one_sub_of_mul_rowMass_lt_one hβ r 0)
    (fun _ _ hrr' => M.cutMassAtBeta_mono_radius β hrr')

/-- A genuine positive-intensity interval with a finite constant uniform in cutoff radius,
at the actual positive canonical power-law witness. -/
example (d : ℕ) (hd : 1 ≤ d) (α : ℝ) (hα : 0 < α) :
    ∃ β₀ : ℝ≥0, 0 < β₀ ∧ ∀ β : ℝ≥0, β < β₀ →
      ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ r : ℝ,
        (Witness.sourceModelWitness d hd α hα).cutMassAtBeta β r 0 ≤ C := by
  let M := Witness.sourceModelWitness d hd α hα
  obtain ⟨β₀, hβ₀, hfinite⟩ := M.exists_pos_interval_lawSusceptibility_ne_top
  refine ⟨β₀, hβ₀, fun β hβ => ⟨M.uncutMean β, ?_, fun r => ?_⟩⟩
  · exact hfinite β hβ
  · change M.cutMassAtBeta β r 0 ≤ M.uncutMean β
    rw [← M.iSup_cutMassAtBeta_radius_eq β]
    exact le_iSup (fun r : ℝ => M.cutMassAtBeta β r 0) r

#print axioms tsum_offdiag_le_ofReal
#print axioms lintegral_clusterVol_le_inv_one_sub_of_mul_rowMass_lt_one
#print axioms uncutMean_le_inv_one_sub_of_mul_rowMass_lt_one
#print axioms inv_one_sub_ofReal_mul_rowMass_ne_top
#print axioms cutMassAtBeta_mono_radius_at
#print axioms cutMassAtBeta_le_inv_one_sub_of_mul_rowMass_lt_one
#print axioms cutMassAtBeta_ne_top_of_mul_rowMass_lt_one
#print axioms exists_uniform_cutoff_bound_of_mul_rowMass_lt_one
#print axioms cutMassAtBeta_toReal_le_two_alpha_rpow_of_mul_rowMass_lt_one
#print axioms exists_eventual_rpow_bound_of_mul_rowMass_lt_one
#print axioms exists_minimal_eventual_rpow_bound_of_mul_rowMass_lt_one

end PercLib.CriticalLRP.Orchestration.SourceModelData
