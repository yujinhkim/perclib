/-
Accepted and independently rebuilt from Ultramath `smx434dkv`, member `m7`.
Production review base `e6e1939aa3f80ee19b5a921ee9540a6982690476`;
reviewed scratch source `.ultramath/smx434dkv/m7/I511SmallRadius.lean`.

Copyright (c) 2026 PercLib contributors. Released under Apache 2.0.

Small-radius normalization obstruction in Hutchcroft Lemma I.5.11.
-/
module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.Radius
public import PercLib.CriticalLRP.Analysis.Cutoff.OffCorner.SourceWitnessSmallRadius
public import PercLib.CriticalLRP.Analysis.Cutoff.Kernel.StrictDecrease
public import PercLib.CriticalLRP.Analysis.Cutoff.OffCorner.PowerLawDeriv

/-!
# The printed all-`r ≥ 1` bound cannot be extended through a zero cutoff

Source: T. Hutchcroft, *Critical long-range percolation I: High effective
dimension*, arXiv:2508.18807v1, Lemma I.5.11 and its proof (PDF p. 64).

The eventual Case-2/Case-3 bounds in `GyrationMoments/Radius.lean` are not
affected.  This file proves the separate small-radius obstruction at the actual
source model carrier.  The source's nondegenerate exact power-law witness has
normalized norm `2‖·‖∞`; its subtractive cutoff kernel vanishes identically at
all `r ≤ 2`.  At `p ≥ 1`, the radial spatial moment then vanishes too.  Hence a
positive power-law lower bound cannot hold on the initial radius interval.
The HD two-point upper bounds concern the uncut law and do not alter this
cutoff computation. Neither satisfiability of all HD+ hypotheses on this
witness nor falsity of Hutchcroft's full lemma is asserted. The conclusion is
an exact small-radius obstruction for the displayed normalization, which any
global repair must address; the proved eventual bounds are retained.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.hashCommand false

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace PercLib.CriticalLRP.Orchestration.I511SmallRadius

open PercLib.CriticalLRP.Orchestration
open PercLib.CriticalLRP.Orchestration.M2
open PercLib.CriticalLRP.Orchestration.Witness

/-- The probability of one open edge is a lower bound for the cutoff
connection probability of its endpoints. -/
theorem ofReal_openProb_le_cutTwoPointE (M : SourceModelData) (r : ℝ)
    {x : M.V} (hx : x ≠ 0) :
    ENNReal.ofReal (M.openProb r s(0, x)) ≤ cutTwoPointE M r x := by
  have hsub : {ω : PercLib.CriticalLRP.Config M.V | s(0, x) ∈ ω} ⊆
      PercLib.Percolation.Bond.conn (0 : M.V) x := by
    intro ω hω
    exact PercLib.Percolation.Bond.mem_conn_of_mem (Ne.symm hx) hω
  rw [SourceModelData.openProb, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top (M.cutLaw r) _)]
  exact measure_mono hsub

/-- A single edge gives an explicit nonnegative summand in the actual radial
cluster expectation. -/
theorem ofReal_weight_mul_openProb_le_radial_moment_expectation
    (M : SourceModelData) (p : ℕ) (r : ℝ) {x : M.V} (hx : x ≠ 0) :
    ENNReal.ofReal ((dot (toVec x) (toVec x)) ^ p * M.openProb r s(0, x)) ≤
      ∫⁻ ω, ∑' y : M.V,
        (PercLib.Percolation.Bond.cluster ω (0 : M.V)).indicator
          (fun z => ENNReal.ofReal ((dot (toVec z) (toVec z)) ^ p)) y
        ∂(M.cutLaw r) := by
  have hid :
      (∫⁻ ω, ∑' y : M.V,
        (PercLib.Percolation.Bond.cluster ω (0 : M.V)).indicator
          (fun z => ENNReal.ofReal ((dot (toVec z) (toVec z)) ^ p)) y
        ∂(M.cutLaw r)) =
      ∑' y : M.V, ENNReal.ofReal ((dot (toVec y) (toVec y)) ^ p) *
        cutTwoPointE M r y := by
    rw [cutLaw_eq_edgeMeasure M r]
    exact lintegral_tsum_indicator_cluster
      (bernoulliEdgeProb (M.cutKernel r) (M.cutKernel_nonneg r) M.betaCrit)
      (0 : M.V) (fun z => ENNReal.ofReal ((dot (toVec z) (toVec z)) ^ p))
  rw [hid, ENNReal.ofReal_mul (pow_nonneg (dot_self_nonneg _) p)]
  exact (mul_le_mul_right (ofReal_openProb_le_cutTwoPointE M r hx) _).trans
    (ENNReal.le_tsum (f := fun y : M.V =>
      ENNReal.ofReal ((dot (toVec y) (toVec y)) ^ p) * cutTwoPointE M r y) x)

/-- If the radial weight at `x` is exactly one, the single summand is just the
open-edge probability. -/
theorem ofReal_openProb_le_radial_moment_expectation_of_dot_eq_one
    (M : SourceModelData) (p : ℕ) (r : ℝ) {x : M.V} (hx : x ≠ 0)
    (hdot : dot (toVec x) (toVec x) = 1) :
    ENNReal.ofReal (M.openProb r s(0, x)) ≤
      ∫⁻ ω, ∑' y : M.V,
        (PercLib.Percolation.Bond.cluster ω (0 : M.V)).indicator
          (fun z => ENNReal.ofReal ((dot (toVec z) (toVec z)) ^ p)) y
        ∂(M.cutLaw r) := by
  have h := ofReal_weight_mul_openProb_le_radial_moment_expectation M p r hx
  rwa [hdot, one_pow, one_mul] at h

/-- Consequently a positive radial weight and a positive open-edge probability
give a strictly positive radial spatial moment, with an explicit real lower
constant. -/
theorem radial_moment_expectation_pos_of_openProb_pos
    (M : SourceModelData) (p : ℕ) (r : ℝ) {x : M.V} (hx : x ≠ 0)
    (hw : 0 < (dot (toVec x) (toVec x)) ^ p) (he : 0 < M.openProb r s(0, x)) :
    0 < ENNReal.ofReal ((dot (toVec x) (toVec x)) ^ p * M.openProb r s(0, x)) ∧
      ENNReal.ofReal ((dot (toVec x) (toVec x)) ^ p * M.openProb r s(0, x)) ≤
        ∫⁻ ω, ∑' y : M.V,
          (PercLib.Percolation.Bond.cluster ω (0 : M.V)).indicator
            (fun z => ENNReal.ofReal ((dot (toVec z) (toVec z)) ^ p)) y
          ∂(M.cutLaw r) :=
  ⟨ENNReal.ofReal_pos.mpr (mul_pos hw he),
    ofReal_weight_mul_openProb_le_radial_moment_expectation M p r hx⟩

/-- A unit coordinate vector is nonzero in the source lattice. -/
theorem sourceModelWitness_single_ne_zero {d : ℕ} (i : Fin d) :
    (Pi.single i (1 : ℤ) : Fin d → ℤ) ≠ 0 := by
  classical
  intro h
  have hi := congrFun h i
  simp at hi

/-- The real vector associated to a unit integer coordinate vector is the
corresponding real unit vector. -/
theorem sourceModelWitness_toVec_single {d : ℕ} (i : Fin d) :
    toVec (Pi.single i (1 : ℤ)) = Pi.single i (1 : ℝ) := by
  classical
  funext j
  by_cases hj : j = i
  · subst hj; simp [toVec]
  · simp [toVec, Pi.single_eq_of_ne hj]

/-- The squared Euclidean weight of a unit coordinate vector is one. -/
theorem sourceModelWitness_dot_single {d : ℕ} (i : Fin d) :
    dot (toVec (Pi.single i (1 : ℤ))) (toVec (Pi.single i (1 : ℤ))) = 1 := by
  classical
  rw [sourceModelWitness_toVec_single]
  unfold dot
  refine (Finset.sum_eq_single i (fun j _ hji => ?_) (by simp)).trans ?_
  · simp [Pi.single_eq_of_ne hji]
  · simp

/-- The source norm of a unit coordinate vector is exactly `2`. -/
theorem sourceModelWitness_dist_single_zero (d : ℕ) (hd : 1 ≤ d)
    (α : ℝ) (hα : 0 < α) (i : Fin d) :
    (sourceModelWitness d hd α hα).S.dist (Pi.single i (1 : ℤ)) 0 = 2 := by
  classical
  rw [SourceNormData.dist_zero_right]
  change 2 * ‖toVec (Pi.single i (1 : ℤ))‖ = 2
  rw [sourceModelWitness_toVec_single, Pi.norm_single]
  norm_num

/-- Above radius `2`, a unit edge of the exact power-law witness has strictly
positive open probability whenever the critical intensity is positive.  The
proof uses the exact nonvanishing power-law density, not an assumed moment
positivity statement. -/
theorem sourceModelWitness_openProb_single_pos (d : ℕ) (hd : 1 ≤ d)
    (α : ℝ) (hα : 0 < α) {R : ℝ} (hR : 2 < R)
    (hβ : 0 < ((sourceModelWitness d hd α hα).betaCrit : ℝ)) (i : Fin d) :
    0 < (sourceModelWitness d hd α hα).openProb R
      s(0, Pi.single i (1 : ℤ)) := by
  classical
  let M := sourceModelWitness d hd α hα
  have hx : (Pi.single i (1 : ℤ) : M.V) ≠ 0 := sourceModelWitness_single_ne_zero i
  have hdist : M.S.dist (Pi.single i (1 : ℤ)) 0 = 2 :=
    sourceModelWitness_dist_single_zero d hd α hα i
  have hJ : 0 < M.cutKernel R s(Pi.single i (1 : ℤ), 0) := by
    apply M.cutKernel_pos_of_lt hx (by rw [hdist]; exact hR)
    intro t ht
    have ht₀ : 0 < t := by
      have hdpos : 0 < M.S.dist (Pi.single i (1 : ℤ)) 0 := M.S.dist_pos hx
      exact lt_trans hdpos ht.1
    rw [abs_deriv_sourceModelWitness_K d hd α hα ht₀]
    positivity
  rw [Sym2.eq_swap]
  exact M.openProb_pos_of_kernel_pos _ hβ hJ

/-- An explicit real, edge-derived lower summand for every radial spatial
moment of the exact witness above radius `2`. -/
theorem sourceModelWitness_radial_moment_expectation_pos_of_two_lt
    (d : ℕ) (hd : 1 ≤ d) (α : ℝ) (hα : 0 < α) {R : ℝ} (hR : 2 < R)
    (hβ : 0 < ((sourceModelWitness d hd α hα).betaCrit : ℝ)) (p : ℕ) (i : Fin d) :
    0 < ENNReal.ofReal ((sourceModelWitness d hd α hα).openProb R
        s(0, Pi.single i (1 : ℤ))) ∧
      ENNReal.ofReal ((sourceModelWitness d hd α hα).openProb R
        s(0, Pi.single i (1 : ℤ))) ≤
        ∫⁻ ω, ∑' y : Fin d → ℤ,
          (PercLib.Percolation.Bond.cluster ω 0).indicator
            (fun z => ENNReal.ofReal ((dot (toVec z) (toVec z)) ^ p)) y
          ∂((sourceModelWitness d hd α hα).cutLaw R) := by
  classical
  have hx : (Pi.single i (1 : ℤ) : Fin d → ℤ) ≠ 0 :=
    sourceModelWitness_single_ne_zero i
  have he : 0 < (sourceModelWitness d hd α hα).openProb R
      s(0, Pi.single i (1 : ℤ)) :=
    sourceModelWitness_openProb_single_pos d hd α hα hR hβ i
  exact ⟨ENNReal.ofReal_pos.mpr he,
    ofReal_openProb_le_radial_moment_expectation_of_dot_eq_one
      (sourceModelWitness d hd α hα) p R hx (sourceModelWitness_dot_single i)⟩

/-- A zero subtractive cutoff kernel makes every positive radial spatial
moment zero.  The singleton origin in the empty configuration contributes zero
because `p > 0`; this is not the `p = 0` first-moment computation. -/
theorem radial_moment_expectation_eq_zero_of_cutKernel_eq_zero
    (M : SourceModelData) {r : ℝ} (h : M.cutKernel r = 0) {p : ℕ} (hp : 0 < p) :
    (∫⁻ ω, ∑' y : M.V,
      (PercLib.Percolation.Bond.cluster ω (0 : M.V)).indicator
        (fun z => ENNReal.ofReal ((dot (toVec z) (toVec z)) ^ p)) y
      ∂(M.cutLaw r)) = 0 := by
  rw [M.cutLaw_eq_dirac_empty_of_cutKernel_eq_zero h, lintegral_dirac]
  simp [PercLib.Percolation.Bond.cluster_empty, dot, toVec, hp.ne']

/-- The exact power-law source witness has zero radial spatial moments at every
cutoff radius `r ≤ 2`, for every positive `p`. -/
theorem sourceModelWitness_radial_moment_expectation_eq_zero_of_le_two
    (d : ℕ) (hd : 1 ≤ d) (α : ℝ) (hα : 0 < α) {r : ℝ} (hr : r ≤ 2)
    {p : ℕ} (hp : 0 < p) :
    (∫⁻ ω, ∑' y : Fin d → ℤ,
      (PercLib.Percolation.Bond.cluster ω 0).indicator
        (fun z => ENNReal.ofReal ((dot (toVec z) (toVec z)) ^ p)) y
      ∂((sourceModelWitness d hd α hα).cutLaw r)) = 0 :=
  radial_moment_expectation_eq_zero_of_cutKernel_eq_zero
    (sourceModelWitness d hd α hα)
    (sourceModelWitness_cutKernel_eq_zero_of_le_two d hd α hα hr) hp

/-- No positive constant gives the Case-2 power-law lower bound at a small
positive radius of the exact source witness. -/
theorem sourceModelWitness_case2_pointwise_lower_bound_fails
    (d : ℕ) (hd : 1 ≤ d) (α : ℝ) (hα : 0 < α) {p : ℕ} (hp : 0 < p)
    {b r : ℝ} (hb : 0 < b) (hr₀ : 0 < r) (hr₂ : r ≤ 2) :
    ¬ ENNReal.ofReal (b * r ^ (((p : ℝ) + 1) * α)) ≤
      ∫⁻ ω, ∑' y : Fin d → ℤ,
        (PercLib.Percolation.Bond.cluster ω 0).indicator
          (fun z => ENNReal.ofReal ((dot (toVec z) (toVec z)) ^ p)) y
        ∂((sourceModelWitness d hd α hα).cutLaw r) := by
  rw [sourceModelWitness_radial_moment_expectation_eq_zero_of_le_two
    d hd α hα hr₂ hp]
  have hpow : 0 < r ^ (((p : ℝ) + 1) * α) := Real.rpow_pos_of_pos hr₀ _
  exact not_le_of_gt (ENNReal.ofReal_pos.mpr (mul_pos hb hpow))

/-- The literal Case-3 lower bound also fails at every small radius `1 < r ≤ 2`.
The radius `r = 1` is deliberately excluded: there the logarithmic factor is
zero and the printed lower bound is vacuous. -/
theorem sourceModelWitness_case3_pointwise_lower_bound_fails
    (d : ℕ) (hd : 1 ≤ d) (α : ℝ) (hα : 0 < α) {p : ℕ} (hp : 0 < p)
    {b r : ℝ} (hb : 0 < b) (hr₁ : 1 < r) (hr₂ : r ≤ 2) :
    ¬ ENNReal.ofReal (b * r ^ (((p : ℝ) + 1) * 2) * (Real.log r) ^ p) ≤
      ∫⁻ ω, ∑' y : Fin d → ℤ,
        (PercLib.Percolation.Bond.cluster ω 0).indicator
          (fun z => ENNReal.ofReal ((dot (toVec z) (toVec z)) ^ p)) y
        ∂((sourceModelWitness d hd α hα).cutLaw r) := by
  have hr₀ : 0 < r := zero_lt_one.trans hr₁
  rw [sourceModelWitness_radial_moment_expectation_eq_zero_of_le_two
    d hd α hα hr₂ hp]
  have hpow : 0 < r ^ (((p : ℝ) + 1) * 2) := Real.rpow_pos_of_pos hr₀ _
  have hlog : 0 < (Real.log r) ^ p := pow_pos (Real.log_pos hr₁) p
  exact not_le_of_gt (ENNReal.ofReal_pos.mpr (mul_pos (mul_pos hb hpow) hlog))

/-- In every dimension `d > 6`, the exact source witness has no positive
constant making the Case-2 radial lower bound true for every `r ≥ 1`.
Evaluate at `r = 1`, where the cutoff kernel is identically zero. -/
theorem sourceModelWitness_no_uniform_case2_radial_lower_bound
    (d : ℕ) (hd : 6 < d) (α : ℝ) (hα : 0 < α) {p : ℕ} (hp : 0 < p) :
    ¬ ∃ b : ℝ, 0 < b ∧ ∀ r : ℝ, 1 ≤ r →
      ENNReal.ofReal (b * r ^ (((p : ℝ) + 1) * α)) ≤
        ∫⁻ ω, ∑' y : Fin d → ℤ,
          (PercLib.Percolation.Bond.cluster ω 0).indicator
            (fun z => ENNReal.ofReal ((dot (toVec z) (toVec z)) ^ p)) y
          ∂((sourceModelWitness d (by omega : 1 ≤ d) α hα).cutLaw r) := by
  rintro ⟨b, hb, hbound⟩
  exact sourceModelWitness_case2_pointwise_lower_bound_fails
    d (by omega : 1 ≤ d) α hα hp hb zero_lt_one (by norm_num) (hbound 1 le_rfl)

/-- At the source's Case-3 parameters `d = 6`, `α = 2`, no positive constant
makes the printed radial lower bound true for every `r ≥ 1` on the exact source
witness.  Evaluate at `r = 3/2`: the cutoff is still zero, but the desired
power times `(log r)^p` is strictly positive. -/
theorem sourceModelWitness_no_uniform_case3_radial_lower_bound
    {p : ℕ} (hp : 0 < p) :
    ¬ ∃ b : ℝ, 0 < b ∧ ∀ r : ℝ, 1 ≤ r →
      ENNReal.ofReal (b * r ^ (((p : ℝ) + 1) * 2) * (Real.log r) ^ p) ≤
        ∫⁻ ω, ∑' y : Fin 6 → ℤ,
          (PercLib.Percolation.Bond.cluster ω 0).indicator
            (fun z => ENNReal.ofReal ((dot (toVec z) (toVec z)) ^ p)) y
          ∂((sourceModelWitness 6 (by norm_num) 2 (by norm_num)).cutLaw r) := by
  rintro ⟨b, hb, hbound⟩
  exact sourceModelWitness_case3_pointwise_lower_bound_fails
    6 (by norm_num) 2 (by norm_num) hp hb (by norm_num : (1 : ℝ) < 3 / 2)
      (by norm_num : (3 : ℝ) / 2 ≤ 2) (hbound (3 / 2) (by norm_num))

end PercLib.CriticalLRP.Orchestration.I511SmallRadius

#print axioms PercLib.CriticalLRP.Orchestration.I511SmallRadius.radial_moment_expectation_eq_zero_of_cutKernel_eq_zero
#print axioms PercLib.CriticalLRP.Orchestration.I511SmallRadius.sourceModelWitness_radial_moment_expectation_eq_zero_of_le_two
#print axioms PercLib.CriticalLRP.Orchestration.I511SmallRadius.sourceModelWitness_case2_pointwise_lower_bound_fails
#print axioms PercLib.CriticalLRP.Orchestration.I511SmallRadius.sourceModelWitness_case3_pointwise_lower_bound_fails
#print axioms PercLib.CriticalLRP.Orchestration.I511SmallRadius.sourceModelWitness_no_uniform_case2_radial_lower_bound
#print axioms PercLib.CriticalLRP.Orchestration.I511SmallRadius.sourceModelWitness_no_uniform_case3_radial_lower_bound
#print axioms PercLib.CriticalLRP.Orchestration.I511SmallRadius.ofReal_openProb_le_cutTwoPointE
#print axioms PercLib.CriticalLRP.Orchestration.I511SmallRadius.ofReal_weight_mul_openProb_le_radial_moment_expectation
#print axioms PercLib.CriticalLRP.Orchestration.I511SmallRadius.ofReal_openProb_le_radial_moment_expectation_of_dot_eq_one
#print axioms PercLib.CriticalLRP.Orchestration.I511SmallRadius.radial_moment_expectation_pos_of_openProb_pos
#print axioms PercLib.CriticalLRP.Orchestration.I511SmallRadius.sourceModelWitness_single_ne_zero
#print axioms PercLib.CriticalLRP.Orchestration.I511SmallRadius.sourceModelWitness_toVec_single
#print axioms PercLib.CriticalLRP.Orchestration.I511SmallRadius.sourceModelWitness_dot_single
#print axioms PercLib.CriticalLRP.Orchestration.I511SmallRadius.sourceModelWitness_dist_single_zero
#print axioms PercLib.CriticalLRP.Orchestration.I511SmallRadius.sourceModelWitness_openProb_single_pos
#print axioms PercLib.CriticalLRP.Orchestration.I511SmallRadius.sourceModelWitness_radial_moment_expectation_pos_of_two_lt
