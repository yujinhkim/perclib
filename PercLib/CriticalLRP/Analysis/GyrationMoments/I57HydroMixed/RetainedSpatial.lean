/-
Imported from `smx9k2mqq/m9` after coordinator source review, strict focused
elaboration, and standard foundational-dependency checks. These are partial
estimates only: `DistinctSecondWindowLimit` remains an open input.
-/
module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I57HydroMixed.FourPoint.Spatial
public import PercLib.CriticalLRP.Analysis.GyrationMoments.I57HydroMixed.RetainedReduction

/-! # Explicit estimates for the retained spatial four-point splits

The corrected higher Gladkov majorant has retained splits in which the global
spatial vertex belongs to both three-point factors.  This module expands both
factors and applies the proved weighted three-arm estimate.  The resulting
window diagrams are borderline at the source scale: no little-`o` conclusion is
asserted here.
-/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Topology BigOperators Asymptotics

namespace PercLib.CriticalLRP.I57CaseFour

open PercLib.CriticalLRP Orchestration
open MeasureTheory PercLib.Probability PercLib.Percolation.Bond
open PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS
open PercLib.CriticalLRP.Correlation.Gladkov

set_option maxHeartbeats 1000000 in
-- Commutative normalization of the three probability arms is expensive.
/-- Square root of native three-point Gladkov, with all three arms visible. -/
theorem law_jointConn_sqrt_le {V : Type*} [Countable V] (p : Sym2 V → unitInterval) (a b c : V) :
    law p (jointConn {a, b, c}) ^ (1 / 2 : ℝ) ≤
      (8 : ℝ≥0∞) ^ (1 / 4 : ℝ) *
        (law p (conn a b) ^ (1 / 4 : ℝ) *
          law p (conn b c) ^ (1 / 4 : ℝ) * law p (conn c a) ^ (1 / 4 : ℝ)) := by
  have h := sqrt_mul_mul_le_of_sq_le_eight_mul
    (T := (1 : ℝ≥0∞)) (P := (1 : ℝ≥0∞))
    (U := law p (jointConn {a, b, c}))
    (a := law p (conn a b)) (b := law p (conn b c))
    (c := law p (conn c a)) (jointConn_triple_sq_le_native p a b c)
  calc
    _ ≤ (8 : ℝ≥0∞) ^ (1 / 4 : ℝ) *
        (law p (conn c a) ^ (1 / 4 : ℝ) *
          (law p (conn a b) ^ (1 / 4 : ℝ) * law p (conn b c) ^ (1 / 4 : ℝ))) := by
      simpa only [one_mul, mul_one, ENNReal.one_rpow] using h
    _ = _ := by ring


set_option maxHeartbeats 1000000 in
-- The two nested Gladkov factorizations require commutative normalization.
/-- Both triples in the retained `i=0` split, expanded by three-point Gladkov.
The first pair of factors depends only on the two window vertices; the second
is a weighted three-arm diagram around the global spatial vertex. -/
theorem retainedZero_sqrt_le_doubleGladkov {V : Type*} [Countable V] [DecidableEq V]
    (p : Sym2 V → unitInterval) (o y z x : V) :
    (rootedFourPointSplit p o z x y 0) ^ (1 / 2 : ℝ) ≤
      (8 : ℝ≥0∞) ^ (1 / 2 : ℝ) *
        (law p (conn z y) ^ (1 / 2 : ℝ) *
          law p (conn o z) ^ (1 / 4 : ℝ) * law p (conn o y) ^ (1 / 4 : ℝ)) *
        (law p (conn o x) ^ (1 / 2 : ℝ) *
          law p (conn z x) ^ (1 / 4 : ℝ) * law p (conn x y) ^ (1 / 4 : ℝ)) := by
  have hmain := sqrt_mul_mul_le_of_sq_le_eight_mul
    (T := law p (jointConn {o, z, x})) (P := law p (conn z y))
    (U := law p (jointConn {o, x, y}))
    (a := law p (conn o x)) (b := law p (conn x y))
    (c := law p (conn y o)) (jointConn_triple_sq_le_native p o x y)
  have hfirst := law_jointConn_sqrt_le p o z x
  have hset₁ : ((↑({o, z, x} : Finset V) : Set V)) = {o, z, x} := by
    ext v
    simp
  have hset₂ : ((↑({o, x, y} : Finset V) : Set V)) = {o, x, y} := by
    ext v
    simp
  simp only [rootedFourPointSplit, hset₁, hset₂]
  rw [show (8 : ℝ≥0∞) ^ (1 / 2 : ℝ) =
    (8 : ℝ≥0∞) ^ (1 / 4 : ℝ) * (8 : ℝ≥0∞) ^ (1 / 4 : ℝ) by
      rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 4)
        (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      norm_num]
  have hTC :
      law p (jointConn {o, z, x}) ^ (1 / 2 : ℝ) * law p (conn y o) ^ (1 / 4 : ℝ) ≤
        ((8 : ℝ≥0∞) ^ (1 / 4 : ℝ) *
          (law p (conn o z) ^ (1 / 4 : ℝ) * law p (conn z x) ^ (1 / 4 : ℝ) *
            law p (conn x o) ^ (1 / 4 : ℝ))) * law p (conn y o) ^ (1 / 4 : ℝ) :=
    mul_le_mul_of_nonneg_right hfirst (by positivity)
  have hTCI :
      (law p (jointConn {o, z, x}) ^ (1 / 2 : ℝ) * law p (conn y o) ^ (1 / 4 : ℝ)) *
        (law p (conn z y) ^ (1 / 2 : ℝ) * law p (conn o x) ^ (1 / 4 : ℝ) *
          law p (conn x y) ^ (1 / 4 : ℝ)) ≤
      (((8 : ℝ≥0∞) ^ (1 / 4 : ℝ) *
          (law p (conn o z) ^ (1 / 4 : ℝ) * law p (conn z x) ^ (1 / 4 : ℝ) *
            law p (conn x o) ^ (1 / 4 : ℝ))) * law p (conn y o) ^ (1 / 4 : ℝ)) *
        (law p (conn z y) ^ (1 / 2 : ℝ) * law p (conn o x) ^ (1 / 4 : ℝ) *
          law p (conn x y) ^ (1 / 4 : ℝ)) :=
    mul_le_mul_of_nonneg_right hTC (by positivity)
  have hmul := mul_le_mul_of_nonneg_left hTCI
    (show (0 : ℝ≥0∞) ≤ (8 : ℝ≥0∞) ^ (1 / 4 : ℝ) by positivity)
  refine hmain.trans (hmul.trans_eq ?_)
  have hox : law p (conn o x) ^ (1 / 2 : ℝ) =
      law p (conn o x) ^ (1 / 4 : ℝ) * law p (conn o x) ^ (1 / 4 : ℝ) := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    norm_num
  rw [hox]
  simp only [conn_symm]
  ring


set_option maxHeartbeats 1000000 in
-- The two nested Gladkov factorizations require commutative normalization.
/-- Both triples in the retained `i=2` split, expanded by three-point Gladkov.
The external three-arm window factor is the borderline diagram in the source
proof gap; no vanishing claim is built into this estimate. -/
theorem retainedTwo_sqrt_le_doubleGladkov {V : Type*} [Countable V] [DecidableEq V]
    (p : Sym2 V → unitInterval) (o y z x : V) :
    (rootedFourPointSplit p o z x y 2) ^ (1 / 2 : ℝ) ≤
      (8 : ℝ≥0∞) ^ (1 / 2 : ℝ) *
        (law p (conn o y) ^ (1 / 2 : ℝ) *
          law p (conn o z) ^ (1 / 4 : ℝ) * law p (conn z y) ^ (1 / 4 : ℝ)) *
        (law p (conn z x) ^ (1 / 2 : ℝ) *
          law p (conn o x) ^ (1 / 4 : ℝ) * law p (conn x y) ^ (1 / 4 : ℝ)) := by
  have hmain := sqrt_mul_mul_le_of_sq_le_eight_mul
    (T := law p (jointConn {o, z, x})) (P := law p (conn o y))
    (U := law p (jointConn {z, x, y}))
    (a := law p (conn z x)) (b := law p (conn x y))
    (c := law p (conn y z)) (jointConn_triple_sq_le_native p z x y)
  have hfirst := law_jointConn_sqrt_le p o z x
  have hset₁ : ((↑({o, z, x} : Finset V) : Set V)) = {o, z, x} := by
    ext v
    simp
  have hset₂ : ((↑({z, x, y} : Finset V) : Set V)) = {z, x, y} := by
    ext v
    simp
  simp only [rootedFourPointSplit, hset₁, hset₂]
  rw [show law p (jointConn {o, z, x}) *
      (law p (jointConn {z, x, y}) * law p (conn o y)) =
    law p (jointConn {o, z, x}) *
      (law p (conn o y) * law p (jointConn {z, x, y})) by ring]
  rw [show (8 : ℝ≥0∞) ^ (1 / 2 : ℝ) =
    (8 : ℝ≥0∞) ^ (1 / 4 : ℝ) * (8 : ℝ≥0∞) ^ (1 / 4 : ℝ) by
      rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 4)
        (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      norm_num]
  have hTC :
      law p (jointConn {o, z, x}) ^ (1 / 2 : ℝ) * law p (conn y z) ^ (1 / 4 : ℝ) ≤
        ((8 : ℝ≥0∞) ^ (1 / 4 : ℝ) *
          (law p (conn o z) ^ (1 / 4 : ℝ) * law p (conn z x) ^ (1 / 4 : ℝ) *
            law p (conn x o) ^ (1 / 4 : ℝ))) * law p (conn y z) ^ (1 / 4 : ℝ) :=
    mul_le_mul_of_nonneg_right hfirst (by positivity)
  have hTCI :
      (law p (jointConn {o, z, x}) ^ (1 / 2 : ℝ) * law p (conn y z) ^ (1 / 4 : ℝ)) *
        (law p (conn o y) ^ (1 / 2 : ℝ) * law p (conn z x) ^ (1 / 4 : ℝ) *
          law p (conn x y) ^ (1 / 4 : ℝ)) ≤
      (((8 : ℝ≥0∞) ^ (1 / 4 : ℝ) *
          (law p (conn o z) ^ (1 / 4 : ℝ) * law p (conn z x) ^ (1 / 4 : ℝ) *
            law p (conn x o) ^ (1 / 4 : ℝ))) * law p (conn y z) ^ (1 / 4 : ℝ)) *
        (law p (conn o y) ^ (1 / 2 : ℝ) * law p (conn z x) ^ (1 / 4 : ℝ) *
          law p (conn x y) ^ (1 / 4 : ℝ)) :=
    mul_le_mul_of_nonneg_right hTC (by positivity)
  have hmul := mul_le_mul_of_nonneg_left hTCI
    (show (0 : ℝ≥0∞) ≤ (8 : ℝ≥0∞) ^ (1 / 4 : ℝ) by positivity)
  refine hmain.trans (hmul.trans_eq ?_)
  have hzx : law p (conn z x) ^ (1 / 2 : ℝ) =
      law p (conn z x) ^ (1 / 4 : ℝ) * law p (conn z x) ^ (1 / 4 : ℝ) := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    norm_num
  rw [hzx]
  simp only [conn_symm]
  ring


/-- Weighted global sum of the retained `i=0` split at the actual cutoff law.
This is an unconditional borderline estimate, not a little-`o` result. -/
theorem weighted_retainedZeroSplit_le (M : SourceModelData) (r : ℝ)
    (u : Fin M.d → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hCle : ∀ v : Fin M.d → ℝ, M2.dot v u ^ 2 ≤ C * M.S.ρ v ^ 2)
    (o y z : M.V) (ho : o ∈ M.ball r) (hy : y ∈ M.ball r) (hz : z ∈ M.ball r) :
    (∑' x : M.V, ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
      (rootedFourPointSplit (M.cutProb r) o z x y 0) ^ (1 / 2 : ℝ)) ≤
      ((8 : ℝ≥0∞) ^ (1 / 2 : ℝ) *
        (M.cutTwoPointE r z y ^ (1 / 2 : ℝ) *
          M.cutTwoPointE r o z ^ (1 / 4 : ℝ) * M.cutTwoPointE r o y ^ (1 / 4 : ℝ))) *
        (4 * max (M2.displacementMoment M 1 r u)
          (ENNReal.ofReal (C * r ^ 2) * M.cutMoment 1 r)) := by
  have hArm := spatialArm_le_four_mul_max M r u hC hCle ho hz hy
  have hArm' :
      (∑' x : M.V, ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
        (M.cutTwoPointE r o x ^ (1 / 2 : ℝ) *
        M.cutTwoPointE r z x ^ (1 / 4 : ℝ) * M.cutTwoPointE r x y ^ (1 / 4 : ℝ))) ≤
      4 * max (M2.displacementMoment M 1 r u)
        (ENNReal.ofReal (C * r ^ 2) * M.cutMoment 1 r) := by
    simpa only [M.cutTwoPointE_comm, mul_assoc] using hArm
  calc
    _ ≤ ∑' x : M.V, ((8 : ℝ≥0∞) ^ (1 / 2 : ℝ) *
        (M.cutTwoPointE r z y ^ (1 / 2 : ℝ) *
          M.cutTwoPointE r o z ^ (1 / 4 : ℝ) * M.cutTwoPointE r o y ^ (1 / 4 : ℝ))) *
        (ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
          (M.cutTwoPointE r o x ^ (1 / 2 : ℝ) *
            M.cutTwoPointE r z x ^ (1 / 4 : ℝ) * M.cutTwoPointE r x y ^ (1 / 4 : ℝ))) := by
      apply ENNReal.tsum_le_tsum
      intro x
      have h := retainedZero_sqrt_le_doubleGladkov (M.cutProb r) o y z x
      simp only [law_cutTwoPointE] at h
      calc
        _ ≤ ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
            ((8 : ℝ≥0∞) ^ (1 / 2 : ℝ) *
              (M.cutTwoPointE r z y ^ (1 / 2 : ℝ) *
                M.cutTwoPointE r o z ^ (1 / 4 : ℝ) * M.cutTwoPointE r o y ^ (1 / 4 : ℝ)) *
              (M.cutTwoPointE r o x ^ (1 / 2 : ℝ) *
                M.cutTwoPointE r z x ^ (1 / 4 : ℝ) * M.cutTwoPointE r x y ^ (1 / 4 : ℝ))) :=
          mul_le_mul_of_nonneg_left h bot_le
        _ = _ := by ring
    _ = ((8 : ℝ≥0∞) ^ (1 / 2 : ℝ) *
        (M.cutTwoPointE r z y ^ (1 / 2 : ℝ) *
          M.cutTwoPointE r o z ^ (1 / 4 : ℝ) * M.cutTwoPointE r o y ^ (1 / 4 : ℝ))) *
        (∑' x : M.V, ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
          (M.cutTwoPointE r o x ^ (1 / 2 : ℝ) *
            M.cutTwoPointE r z x ^ (1 / 4 : ℝ) * M.cutTwoPointE r x y ^ (1 / 4 : ℝ))) :=
      ENNReal.tsum_mul_left
    _ ≤ _ := mul_le_mul_of_nonneg_left hArm' bot_le


/-- Weighted global sum of the retained `i=2` split at the actual cutoff law.
The remaining factor is exactly the borderline external `E/F` window diagram. -/
theorem weighted_retainedTwoSplit_le (M : SourceModelData) (r : ℝ)
    (u : Fin M.d → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hCle : ∀ v : Fin M.d → ℝ, M2.dot v u ^ 2 ≤ C * M.S.ρ v ^ 2)
    (o y z : M.V) (ho : o ∈ M.ball r) (hy : y ∈ M.ball r) (hz : z ∈ M.ball r) :
    (∑' x : M.V, ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
      (rootedFourPointSplit (M.cutProb r) o z x y 2) ^ (1 / 2 : ℝ)) ≤
      ((8 : ℝ≥0∞) ^ (1 / 2 : ℝ) *
        (M.cutTwoPointE r o y ^ (1 / 2 : ℝ) *
          M.cutTwoPointE r o z ^ (1 / 4 : ℝ) * M.cutTwoPointE r z y ^ (1 / 4 : ℝ))) *
        (4 * max (M2.displacementMoment M 1 r u)
          (ENNReal.ofReal (C * r ^ 2) * M.cutMoment 1 r)) := by
  have hArm := spatialArm_le_four_mul_max M r u hC hCle hz ho hy
  have hArm' :
      (∑' x : M.V, ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
        (M.cutTwoPointE r z x ^ (1 / 2 : ℝ) *
        M.cutTwoPointE r o x ^ (1 / 4 : ℝ) * M.cutTwoPointE r x y ^ (1 / 4 : ℝ))) ≤
      4 * max (M2.displacementMoment M 1 r u)
        (ENNReal.ofReal (C * r ^ 2) * M.cutMoment 1 r) := by
    simpa only [M.cutTwoPointE_comm, mul_assoc] using hArm
  calc
    _ ≤ ∑' x : M.V, ((8 : ℝ≥0∞) ^ (1 / 2 : ℝ) *
        (M.cutTwoPointE r o y ^ (1 / 2 : ℝ) *
          M.cutTwoPointE r o z ^ (1 / 4 : ℝ) * M.cutTwoPointE r z y ^ (1 / 4 : ℝ))) *
        (ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
          (M.cutTwoPointE r z x ^ (1 / 2 : ℝ) *
            M.cutTwoPointE r o x ^ (1 / 4 : ℝ) * M.cutTwoPointE r x y ^ (1 / 4 : ℝ))) := by
      apply ENNReal.tsum_le_tsum
      intro x
      have h := retainedTwo_sqrt_le_doubleGladkov (M.cutProb r) o y z x
      simp only [law_cutTwoPointE] at h
      calc
        _ ≤ ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
            ((8 : ℝ≥0∞) ^ (1 / 2 : ℝ) *
              (M.cutTwoPointE r o y ^ (1 / 2 : ℝ) *
                M.cutTwoPointE r o z ^ (1 / 4 : ℝ) * M.cutTwoPointE r z y ^ (1 / 4 : ℝ)) *
              (M.cutTwoPointE r z x ^ (1 / 2 : ℝ) *
                M.cutTwoPointE r o x ^ (1 / 4 : ℝ) * M.cutTwoPointE r x y ^ (1 / 4 : ℝ))) :=
          mul_le_mul_of_nonneg_left h bot_le
        _ = _ := by ring
    _ = ((8 : ℝ≥0∞) ^ (1 / 2 : ℝ) *
        (M.cutTwoPointE r o y ^ (1 / 2 : ℝ) *
          M.cutTwoPointE r o z ^ (1 / 4 : ℝ) * M.cutTwoPointE r z y ^ (1 / 4 : ℝ))) *
        (∑' x : M.V, ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
          (M.cutTwoPointE r z x ^ (1 / 2 : ℝ) *
            M.cutTwoPointE r o x ^ (1 / 4 : ℝ) * M.cutTwoPointE r x y ^ (1 / 4 : ℝ))) :=
      ENNReal.tsum_mul_left
    _ ≤ _ := mul_le_mul_of_nonneg_left hArm' bot_le


/-- Finite triple Hölder with exponents `1/2,1/4,1/4` and no additional
cardinality factor. -/
theorem sum_rpow_half_quarter_quarter_le {ι : Type*} (s : Finset ι)
    (T A C : ι → ℝ≥0∞) :
    ∑ i ∈ s, T i ^ (1 / 2 : ℝ) * A i ^ (1 / 4 : ℝ) * C i ^ (1 / 4 : ℝ) ≤
      (∑ i ∈ s, T i) ^ (1 / 2 : ℝ) *
        ((∑ i ∈ s, A i) ^ (1 / 4 : ℝ) * (∑ i ∈ s, C i) ^ (1 / 4 : ℝ)) := by
  have hpoint (i : ι) :
      T i ^ (1 / 2 : ℝ) * A i ^ (1 / 4 : ℝ) * C i ^ (1 / 4 : ℝ) =
        (T i * (A i ^ (1 / 2 : ℝ) * C i ^ (1 / 2 : ℝ))) ^ (1 / 2 : ℝ) := by
    simp only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ← ENNReal.rpow_mul]
    norm_num
    ring
  calc
    _ = ∑ i ∈ s, (T i * (A i ^ (1 / 2 : ℝ) * C i ^ (1 / 2 : ℝ))) ^
        (1 / 2 : ℝ) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact hpoint i
    _ ≤ (∑ i ∈ s, T i) ^ (1 / 2 : ℝ) *
        (∑ i ∈ s, A i ^ (1 / 2 : ℝ) * C i ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) :=
      Analysis.sum_rpow_half_mul_le s T (fun i => A i ^ (1 / 2 : ℝ) * C i ^ (1 / 2 : ℝ))
    _ ≤ (∑ i ∈ s, T i) ^ (1 / 2 : ℝ) *
        (((∑ i ∈ s, A i) ^ (1 / 2 : ℝ) * (∑ i ∈ s, C i) ^ (1 / 2 : ℝ))) ^
          (1 / 2 : ℝ) := by
      gcongr
      simpa only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)] using
        Analysis.sum_rpow_half_mul_le s A C
    _ = _ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
        ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
      norm_num


/-- The external window factor of the retained `i=0` split is at most
`|B_r| χ_r`. -/
theorem retainedZero_external_le (M : SourceModelData) (r : ℝ) :
    (∑ y ∈ (M.finite_ball r).toFinset, ∑ z ∈ (M.finite_ball r).toFinset,
      M.cutTwoPointE r z y ^ (1 / 2 : ℝ) *
        M.cutTwoPointE r 0 z ^ (1 / 4 : ℝ) * M.cutTwoPointE r 0 y ^ (1 / 4 : ℝ)) ≤
      ((M.finite_ball r).toFinset.card : ℝ≥0∞) * M.cutMoment 1 r := by
  let B : Finset M.V := (M.finite_ball r).toFinset
  change (∑ y ∈ B, ∑ z ∈ B, M.cutTwoPointE r z y ^ (1 / 2 : ℝ) *
    M.cutTwoPointE r 0 z ^ (1 / 4 : ℝ) * M.cutTwoPointE r 0 y ^ (1 / 4 : ℝ)) ≤ _
  have h := sum_rpow_half_quarter_quarter_le (s := B ×ˢ B)
    (fun yz => M.cutTwoPointE r yz.2 yz.1)
    (fun yz => M.cutTwoPointE r 0 yz.2) (fun yz => M.cutTwoPointE r 0 yz.1)
  simp only [Finset.sum_product] at h
  calc
    _ ≤ (∑ y ∈ B, ∑ z ∈ B, M.cutTwoPointE r z y) ^ (1 / 2 : ℝ) *
        ((∑ y ∈ B, ∑ z ∈ B, M.cutTwoPointE r 0 z) ^ (1 / 4 : ℝ) *
          (∑ y ∈ B, ∑ z ∈ B, M.cutTwoPointE r 0 y) ^ (1 / 4 : ℝ)) := h
    _ ≤ (((B.card : ℝ≥0∞) * M.cutMoment 1 r) ^ (1 / 2 : ℝ) *
        (((B.card : ℝ≥0∞) * M.cutMoment 1 r) ^ (1 / 4 : ℝ) *
          ((B.card : ℝ≥0∞) * M.cutMoment 1 r) ^ (1 / 4 : ℝ))) := by
      gcongr
      · simpa only [M.cutTwoPointE_comm] using sum_twoPoint_window_le M r
      · exact sum_origin_right_window_le M r
      · exact sum_origin_left_window_le M r
    _ = (B.card : ℝ≥0∞) * M.cutMoment 1 r := by
      calc
        _ = ((B.card : ℝ≥0∞) * M.cutMoment 1 r) ^
            (1 / 2 + (1 / 4 + 1 / 4) : ℝ) := by
          rw [ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
            ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
        _ = _ := by norm_num


/-- The external window factor of the retained `i=2` split is at most
`|B_r| χ_r`.  This is the precise borderline bound that does not imply the
required normalized little-`o`. -/
theorem retainedTwo_external_le (M : SourceModelData) (r : ℝ) :
    (∑ y ∈ (M.finite_ball r).toFinset, ∑ z ∈ (M.finite_ball r).toFinset,
      M.cutTwoPointE r 0 y ^ (1 / 2 : ℝ) *
        M.cutTwoPointE r 0 z ^ (1 / 4 : ℝ) * M.cutTwoPointE r z y ^ (1 / 4 : ℝ)) ≤
      ((M.finite_ball r).toFinset.card : ℝ≥0∞) * M.cutMoment 1 r := by
  let B : Finset M.V := (M.finite_ball r).toFinset
  change (∑ y ∈ B, ∑ z ∈ B, M.cutTwoPointE r 0 y ^ (1 / 2 : ℝ) *
    M.cutTwoPointE r 0 z ^ (1 / 4 : ℝ) * M.cutTwoPointE r z y ^ (1 / 4 : ℝ)) ≤ _
  have h := sum_rpow_half_quarter_quarter_le (s := B ×ˢ B)
    (fun yz => M.cutTwoPointE r 0 yz.1)
    (fun yz => M.cutTwoPointE r 0 yz.2) (fun yz => M.cutTwoPointE r yz.2 yz.1)
  simp only [Finset.sum_product] at h
  calc
    _ ≤ (∑ y ∈ B, ∑ z ∈ B, M.cutTwoPointE r 0 y) ^ (1 / 2 : ℝ) *
        ((∑ y ∈ B, ∑ z ∈ B, M.cutTwoPointE r 0 z) ^ (1 / 4 : ℝ) *
          (∑ y ∈ B, ∑ z ∈ B, M.cutTwoPointE r z y) ^ (1 / 4 : ℝ)) := h
    _ ≤ (((B.card : ℝ≥0∞) * M.cutMoment 1 r) ^ (1 / 2 : ℝ) *
        (((B.card : ℝ≥0∞) * M.cutMoment 1 r) ^ (1 / 4 : ℝ) *
          ((B.card : ℝ≥0∞) * M.cutMoment 1 r) ^ (1 / 4 : ℝ))) := by
      gcongr
      · exact sum_origin_left_window_le M r
      · exact sum_origin_right_window_le M r
      · simpa only [M.cutTwoPointE_comm] using sum_twoPoint_window_le M r
    _ = (B.card : ℝ≥0∞) * M.cutMoment 1 r := by
      calc
        _ = ((B.card : ℝ≥0∞) * M.cutMoment 1 r) ^
            (1 / 2 + (1 / 4 + 1 / 4) : ℝ) := by
          rw [ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
            ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
        _ = _ := by norm_num


/-- Full two-window sum of the weighted retained `i=0` family, with its
explicit borderline majorant `8^(1/2) |B_r|χ_r (4 max(F,C r²χ))`. -/
theorem sum_weighted_retainedZeroSplit_le (M : SourceModelData) {r : ℝ} (hr : 0 ≤ r)
    (u : Fin M.d → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hCle : ∀ v : Fin M.d → ℝ, M2.dot v u ^ 2 ≤ C * M.S.ρ v ^ 2) :
    (∑ y ∈ (M.finite_ball r).toFinset, ∑ z ∈ (M.finite_ball r).toFinset,
      ∑' x : M.V, ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
        (rootedFourPointSplit (M.cutProb r) 0 z x y 0) ^ (1 / 2 : ℝ)) ≤
      (8 : ℝ≥0∞) ^ (1 / 2 : ℝ) *
        (((M.finite_ball r).toFinset.card : ℝ≥0∞) * M.cutMoment 1 r) *
        (4 * max (M2.displacementMoment M 1 r u)
          (ENNReal.ofReal (C * r ^ 2) * M.cutMoment 1 r)) := by
  let B : Finset M.V := (M.finite_ball r).toFinset
  change (∑ y ∈ B, ∑ z ∈ B, ∑' x : M.V, ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
    (rootedFourPointSplit (M.cutProb r) 0 z x y 0) ^ (1 / 2 : ℝ)) ≤ _
  have hB : (B : Set M.V) = M.ball r := (M.finite_ball r).coe_toFinset
  calc
    _ ≤ ∑ y ∈ B, ∑ z ∈ B, ((8 : ℝ≥0∞) ^ (1 / 2 : ℝ) *
        (M.cutTwoPointE r z y ^ (1 / 2 : ℝ) *
          M.cutTwoPointE r 0 z ^ (1 / 4 : ℝ) * M.cutTwoPointE r 0 y ^ (1 / 4 : ℝ))) *
        (4 * max (M2.displacementMoment M 1 r u)
          (ENNReal.ofReal (C * r ^ 2) * M.cutMoment 1 r)) := by
      apply Finset.sum_le_sum
      intro y hy
      apply Finset.sum_le_sum
      intro z hz
      exact weighted_retainedZeroSplit_le M r u hC hCle 0 y z
        (CaseTwo.zero_mem_ball M hr) (by rwa [← hB]) (by rwa [← hB])
    _ = (8 : ℝ≥0∞) ^ (1 / 2 : ℝ) *
        (∑ y ∈ B, ∑ z ∈ B, M.cutTwoPointE r z y ^ (1 / 2 : ℝ) *
          M.cutTwoPointE r 0 z ^ (1 / 4 : ℝ) * M.cutTwoPointE r 0 y ^ (1 / 4 : ℝ)) *
        (4 * max (M2.displacementMoment M 1 r u)
          (ENNReal.ofReal (C * r ^ 2) * M.cutMoment 1 r)) := by
      simp only [Finset.sum_mul, Finset.mul_sum]
    _ ≤ _ := by
      gcongr
      exact retainedZero_external_le M r


/-- Full two-window sum of the weighted retained `i=2` family.  Together with
`retainedTwo_external_le`, this identifies exactly its borderline normalization. -/
theorem sum_weighted_retainedTwoSplit_le (M : SourceModelData) {r : ℝ} (hr : 0 ≤ r)
    (u : Fin M.d → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hCle : ∀ v : Fin M.d → ℝ, M2.dot v u ^ 2 ≤ C * M.S.ρ v ^ 2) :
    (∑ y ∈ (M.finite_ball r).toFinset, ∑ z ∈ (M.finite_ball r).toFinset,
      ∑' x : M.V, ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
        (rootedFourPointSplit (M.cutProb r) 0 z x y 2) ^ (1 / 2 : ℝ)) ≤
      (8 : ℝ≥0∞) ^ (1 / 2 : ℝ) *
        (((M.finite_ball r).toFinset.card : ℝ≥0∞) * M.cutMoment 1 r) *
        (4 * max (M2.displacementMoment M 1 r u)
          (ENNReal.ofReal (C * r ^ 2) * M.cutMoment 1 r)) := by
  let B : Finset M.V := (M.finite_ball r).toFinset
  change (∑ y ∈ B, ∑ z ∈ B, ∑' x : M.V, ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
    (rootedFourPointSplit (M.cutProb r) 0 z x y 2) ^ (1 / 2 : ℝ)) ≤ _
  have hB : (B : Set M.V) = M.ball r := (M.finite_ball r).coe_toFinset
  calc
    _ ≤ ∑ y ∈ B, ∑ z ∈ B, ((8 : ℝ≥0∞) ^ (1 / 2 : ℝ) *
        (M.cutTwoPointE r 0 y ^ (1 / 2 : ℝ) *
          M.cutTwoPointE r 0 z ^ (1 / 4 : ℝ) * M.cutTwoPointE r z y ^ (1 / 4 : ℝ))) *
        (4 * max (M2.displacementMoment M 1 r u)
          (ENNReal.ofReal (C * r ^ 2) * M.cutMoment 1 r)) := by
      apply Finset.sum_le_sum
      intro y hy
      apply Finset.sum_le_sum
      intro z hz
      exact weighted_retainedTwoSplit_le M r u hC hCle 0 y z
        (CaseTwo.zero_mem_ball M hr) (by rwa [← hB]) (by rwa [← hB])
    _ = (8 : ℝ≥0∞) ^ (1 / 2 : ℝ) *
        (∑ y ∈ B, ∑ z ∈ B, M.cutTwoPointE r 0 y ^ (1 / 2 : ℝ) *
          M.cutTwoPointE r 0 z ^ (1 / 4 : ℝ) * M.cutTwoPointE r z y ^ (1 / 4 : ℝ)) *
        (4 * max (M2.displacementMoment M 1 r u)
          (ENNReal.ofReal (C * r ^ 2) * M.cutMoment 1 r)) := by
      simp only [Finset.sum_mul, Finset.mul_sum]
    _ ≤ _ := by
      gcongr
      exact retainedTwo_external_le M r

end PercLib.CriticalLRP.I57CaseFour

set_option linter.hashCommand false

#print axioms PercLib.CriticalLRP.I57CaseFour.law_jointConn_sqrt_le
#print axioms PercLib.CriticalLRP.I57CaseFour.retainedZero_sqrt_le_doubleGladkov
#print axioms PercLib.CriticalLRP.I57CaseFour.retainedTwo_sqrt_le_doubleGladkov
#print axioms PercLib.CriticalLRP.I57CaseFour.weighted_retainedZeroSplit_le
#print axioms PercLib.CriticalLRP.I57CaseFour.weighted_retainedTwoSplit_le
#print axioms PercLib.CriticalLRP.I57CaseFour.sum_rpow_half_quarter_quarter_le
#print axioms PercLib.CriticalLRP.I57CaseFour.retainedZero_external_le
#print axioms PercLib.CriticalLRP.I57CaseFour.retainedTwo_external_le
#print axioms PercLib.CriticalLRP.I57CaseFour.sum_weighted_retainedZeroSplit_le
#print axioms PercLib.CriticalLRP.I57CaseFour.sum_weighted_retainedTwoSplit_le
