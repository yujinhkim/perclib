module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.I57HydroMixed.FourPoint.Main
public import PercLib.CriticalLRP.Analysis.GyrationMoments.I57HydroMixed.Spatial

/-!
# Spatial assembly for the rooted four-point split family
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

open MeasureTheory PercLib.Probability PercLib.Percolation.Bond
open PercLib.CriticalLRP Orchestration
open PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS
open PercLib.CriticalLRP.Correlation.Gladkov

/-- Joint connection of `{a,b,c}` is the two-arm event at `a`. -/
theorem jointConn_triple_eq_conn_inter {V : Type*} [Countable V] (a b c : V) :
    (jointConn {a, b, c} : Set (Config V)) = conn a b ∩ conn a c := by
  ext ω
  constructor
  · intro h
    exact ⟨h a (by simp) b (by simp), h a (by simp) c (by simp)⟩
  · rintro ⟨hab, hac⟩ x hx y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    have hxx : x = a ∨ x = b ∨ x = c := by simpa using hx
    have hyy : y = a ∨ y = b ∨ y = c := by simpa using hy
    rcases hxx with hxa | hxb | hxc <;> rcases hyy with hya | hyb | hyc
    · rw [hxa, hya]
      exact connects_refl ω a
    · rw [hxa, hyb]
      exact hab
    · rw [hxa, hyc]
      exact hac
    · rw [hxb, hya]
      exact connects_symm hab
    · rw [hxb, hyb]
      exact connects_refl ω b
    · rw [hxb, hyc]
      exact connects_trans (connects_symm hab) hac
    · rw [hxc, hya]
      exact connects_symm hac
    · rw [hxc, hyb]
      exact connects_trans (connects_symm hac) hab
    · rw [hxc, hyc]
      exact connects_refl ω c

/-- Native three-point Gladkov in the `jointConn` normalization. -/
theorem jointConn_triple_sq_le_native {V : Type*} [Countable V]
    (p : Sym2 V → unitInterval) (a b c : V) :
    law p (jointConn {a, b, c}) ^ 2 ≤
      8 * law p (conn a b) * law p (conn b c) * law p (conn c a) := by
  rw [jointConn_triple_eq_conn_inter]
  exact three_point_sq_le_native p a b c

/-- The single real-power identity used by every rooted four-point split. -/
theorem sqrt_mul_mul_le_of_sq_le_eight_mul {T P U a b c : ℝ≥0∞}
    (hU : U ^ 2 ≤ 8 * a * b * c) :
    (T * (P * U)) ^ (1 / 2 : ℝ) ≤
      (8 : ℝ≥0∞) ^ (1 / 4 : ℝ) *
        ((T ^ (1 / 2 : ℝ) * c ^ (1 / 4 : ℝ)) *
          (P ^ (1 / 2 : ℝ) * a ^ (1 / 4 : ℝ) * b ^ (1 / 4 : ℝ))) := by
  have hroot : U ≤ (8 * a * b * c) ^ (1 / 2 : ℝ) := by
    calc
      U = (U ^ (2 : ℕ)) ^ (1 / 2 : ℝ) := by
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        norm_num
      _ ≤ _ := ENNReal.rpow_le_rpow hU (by norm_num)
  calc
    (T * (P * U)) ^ (1 / 2 : ℝ) =
        (T * P) ^ (1 / 2 : ℝ) * U ^ (1 / 2 : ℝ) := by
      simp only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      ring
    _ ≤ (T * P) ^ (1 / 2 : ℝ) * ((8 * a * b * c) ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) := by
      exact mul_le_mul_of_nonneg_left
        (ENNReal.rpow_le_rpow hroot (show (0 : ℝ) ≤ 1 / 2 by norm_num)) bot_le
    _ = (8 : ℝ≥0∞) ^ (1 / 4 : ℝ) *
        ((T ^ (1 / 2 : ℝ) * c ^ (1 / 4 : ℝ)) *
          (P ^ (1 / 2 : ℝ) * a ^ (1 / 4 : ℝ) * b ^ (1 / 4 : ℝ))) := by
      simp only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
        ← ENNReal.rpow_mul]
      norm_num
      ring

end PercLib.CriticalLRP.I57CaseFour

namespace PercLib.CriticalLRP.I57CaseFour

open MeasureTheory PercLib.Probability PercLib.Percolation.Bond
open PercLib.CriticalLRP Orchestration
open PercLib.CriticalLRP.Correlation.Gladkov.FiniteDFS
open PercLib.CriticalLRP.Correlation.Gladkov

/-- The cutoff two-point function in the native profile notation. -/
theorem law_cutTwoPointE (M : SourceModelData) (r : ℝ) (a b : M.V) :
    law (M.cutProb r) (conn a b) = M.cutTwoPointE r a b := rfl

set_option maxHeartbeats 1000000 in
-- Commutative normalization of all nine native probability products is expensive.
/-- The spatially weighted square root of each rooted split is bounded by the
window factor, an explicit universal constant, and the usual normalized
max-first-moment term. -/
theorem weighted_rootedSpatialSplit_le (M : SourceModelData) (r : ℝ)
    (u : Fin M.d → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hCle : ∀ v : Fin M.d → ℝ, M2.dot v u ^ 2 ≤ C * M.S.ρ v ^ 2)
    (o a b x : M.V) (ho : o ∈ M.ball r) (ha : a ∈ M.ball r) (hb : b ∈ M.ball r)
    (i : Fin 3) :
    (∑' x : M.V, ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
      (rootedFourPointSplit (M.cutProb r) o a b x i) ^ (1 / 2 : ℝ)) ≤
      (8 : ℝ≥0∞) ^ (1 / 4 : ℝ) * rootedSpatialExternal M r o a b x i *
        (4 * max (M2.displacementMoment M 1 r u)
          (ENNReal.ofReal (C * r ^ 2) * M.cutMoment 1 r)) := by
  have hsplit (v : M.V) : (rootedFourPointSplit (M.cutProb r) o a b v i) ^ (1 / 2 : ℝ) ≤
      (8 : ℝ≥0∞) ^ (1 / 4 : ℝ) * rootedSpatialExternal M r o a b x i *
        rootedSpatialInner M r o a b v i := by
    fin_cases i
    · simpa only [rootedFourPointSplit, rootedSpatialExternal, rootedSpatialInner,
        law_cutTwoPointE, mul_comm, mul_left_comm, mul_assoc,
        show ((↑({o, a, b} : Finset M.V) : Set M.V) = {o, a, b}) from by ext v; simp,
        law_cutTwoPointE, mul_comm, mul_left_comm, mul_assoc,
        show ((↑({o, b, v} : Finset M.V) : Set M.V) = {o, b, v}) from by ext v; simp] using
        (sqrt_mul_mul_le_of_sq_le_eight_mul
          (T := (law (M.cutProb r) (jointConn {o, a, b})))
          (P := (law (M.cutProb r) (conn a v)))
          (U := (law (M.cutProb r) (jointConn {o, b, v})))
          (a := (law (M.cutProb r) (conn b v)))
          (b := (law (M.cutProb r) (conn o v)))
          (c := (law (M.cutProb r) (conn o b)))
          (by simpa only [conn_symm, mul_comm, mul_left_comm, mul_assoc] using
            jointConn_triple_sq_le_native (M.cutProb r) o b v))
    · simpa only [rootedFourPointSplit, rootedSpatialExternal, rootedSpatialInner,
        law_cutTwoPointE, mul_comm, mul_left_comm, mul_assoc,
        show ((↑({o, a, b} : Finset M.V) : Set M.V) = {o, a, b}) from by ext v; simp,
        law_cutTwoPointE, mul_comm, mul_left_comm, mul_assoc,
        show ((↑({o, a, v} : Finset M.V) : Set M.V) = {o, a, v}) from by ext v; simp] using
        (sqrt_mul_mul_le_of_sq_le_eight_mul
          (T := (law (M.cutProb r) (jointConn {o, a, b})))
          (P := (law (M.cutProb r) (conn b v)))
          (U := (law (M.cutProb r) (jointConn {o, a, v})))
          (a := (law (M.cutProb r) (conn a v)))
          (b := (law (M.cutProb r) (conn o v)))
          (c := (law (M.cutProb r) (conn o a)))
          (by simpa only [conn_symm, mul_comm, mul_left_comm, mul_assoc] using
            jointConn_triple_sq_le_native (M.cutProb r) o a v))
    · simpa only [rootedFourPointSplit, rootedSpatialExternal, rootedSpatialInner,
        law_cutTwoPointE, mul_comm, mul_left_comm, mul_assoc,
        show ((↑({o, a, b} : Finset M.V) : Set M.V) = {o, a, b}) from by ext v; simp,
        law_cutTwoPointE, mul_comm, mul_left_comm, mul_assoc,
        show ((↑({a, b, v} : Finset M.V) : Set M.V) = {a, b, v}) from by ext v; simp] using
        (sqrt_mul_mul_le_of_sq_le_eight_mul
          (T := (law (M.cutProb r) (jointConn {o, a, b})))
          (P := (law (M.cutProb r) (conn o v)))
          (U := (law (M.cutProb r) (jointConn {a, b, v})))
          (a := (law (M.cutProb r) (conn a v)))
          (b := (law (M.cutProb r) (conn b v)))
          (c := (law (M.cutProb r) (conn a b)))
          (by simpa only [conn_symm, mul_comm, mul_left_comm, mul_assoc] using
            jointConn_triple_sq_le_native (M.cutProb r) a b v))
  calc
    (∑' x : M.V, ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
      (rootedFourPointSplit (M.cutProb r) o a b x i) ^ (1 / 2 : ℝ)) ≤
        ∑' x : M.V, ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
          ((8 : ℝ≥0∞) ^ (1 / 4 : ℝ) * rootedSpatialExternal M r o a b x i *
            rootedSpatialInner M r o a b x i) := by
      apply ENNReal.tsum_le_tsum
      intro x
      exact mul_le_mul_of_nonneg_left (hsplit x) bot_le
    _ = ∑' x : M.V, ((8 : ℝ≥0∞) ^ (1 / 4 : ℝ) * rootedSpatialExternal M r o a b x i) *
        (ENNReal.ofReal (M2.dot (toVec x) u ^ 2) * rootedSpatialInner M r o a b x i) := by
      apply tsum_congr
      intro x
      ring
    _ = (8 : ℝ≥0∞) ^ (1 / 4 : ℝ) * rootedSpatialExternal M r o a b x i *
        (∑' x : M.V, ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
          rootedSpatialInner M r o a b x i) := by
      exact ENNReal.tsum_mul_left (a := (8 : ℝ≥0∞) ^ (1 / 4 : ℝ) *
        rootedSpatialExternal M r o a b x i)
        (f := fun x : M.V => ENNReal.ofReal (M2.dot (toVec x) u ^ 2) *
          rootedSpatialInner M r o a b x i)
    _ ≤ (8 : ℝ≥0∞) ^ (1 / 4 : ℝ) * rootedSpatialExternal M r o a b x i *
        (4 * max (M2.displacementMoment M 1 r u)
          (ENNReal.ofReal (C * r ^ 2) * M.cutMoment 1 r)) := by
      gcongr
      fin_cases i
      · simpa only [rootedSpatialInner, mul_assoc] using spatialArm_le_four_mul_max M r u hC hCle ha hb ho
      · simpa only [rootedSpatialInner, mul_assoc] using spatialArm_le_four_mul_max M r u hC hCle hb ha ho
      · simpa only [rootedSpatialInner, mul_assoc] using spatialArm_le_four_mul_max M r u hC hCle ho ha hb

end PercLib.CriticalLRP.I57CaseFour
