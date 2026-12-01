/-
Accepted and independently rebuilt from Ultramath `smx46t47y`, member `m7`.
Production review base `c2b6ac70c214802dd60e7643171ba58fe4eca510`;
reviewed scratch source `.ultramath/smx46t47y/m7/Basic.lean`.

The second spatially weighted triangle of Lemma I.5.12, proved equal to the
first by affine reindexing on the actual range-truncated law.
-/
module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.WeightedTriangle.Basic
public import PercLib.CriticalLRP.Analysis.Cutoff.Translation

/-!
# Shifted weighted spatial triangle

The affine pair equivalence identifies `sqEuclid (y-x)` with the original
Euclidean summand at `y-x`, while translating all three two-point factors.
No finite-moment or summability premise is needed. The transferred Case-2
bounds retain the same dimension-regime and model-input obligations.
-/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.hashCommand false

@[expose] public section

open scoped ENNReal BigOperators

namespace PercLib.CriticalLRP.Orchestration.I512

open PercLib.CriticalLRP Orchestration CriticalLRPConv

/-- The second literal squared-Euclidean weighted cutoff triangle in Lemma I.5.12.
Only the weight differs from `weightedTriangleX`: it is `‖y-x‖₂²`, not `‖x‖₂²`. -/
noncomputable def shiftedWeightedTriangleX (M : SourceModelData) (r : ℝ) (z : M.V) : ℝ≥0∞ :=
  ∑' x, ∑' y, ENNReal.ofReal (sqEuclid (y - x)) * M.cutTwoPointE r 0 x *
    M.cutTwoPointE r x y * M.cutTwoPointE r y z

/-- Translation invariance of the actual cutoff two-point function, in its `ℝ≥0∞` form. -/
theorem cutoffTwoPointE_eq_sub (M : SourceModelData) (r : ℝ) (x y : M.V) :
    M.cutTwoPointE r x y = M.cutTwoPointE r 0 (y - x) := by
  rw [M.cutTwoPointE_eq_ofReal, M.cutTwoPointE_eq_ofReal, M.cutTwoPoint_eq_sub]

/-- **The second weighted triangle is exactly the first.**  The change of variables is
`X = y-x`, `Y = z-x`, with inverse `x = z-Y`, `y = X+z-Y`.  Thus no summability,
finiteness, two-point estimate, or comparison constant is needed for this reduction. -/
theorem shiftedWeightedTriangleX_eq_weightedTriangleX (M : SourceModelData) (r : ℝ) (z : M.V) :
    shiftedWeightedTriangleX M r z = weightedTriangleX M r z := by
  let e : M.V × M.V ≃ M.V × M.V :=
    { toFun := fun p => (p.2 - p.1, z - p.1)
      invFun := fun p => (z - p.2, p.1 + z - p.2)
      left_inv := by
        rintro ⟨x, y⟩
        apply Prod.ext <;> dsimp <;> abel
      right_inv := by
        rintro ⟨X, Y⟩
        apply Prod.ext <;> dsimp <;> abel }
  let f : M.V × M.V → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (sqEuclid p.1) * M.cutTwoPointE r 0 p.1 *
      M.cutTwoPointE r p.1 p.2 * M.cutTwoPointE r p.2 z
  let g : M.V × M.V → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (sqEuclid (p.2 - p.1)) * M.cutTwoPointE r 0 p.1 *
      M.cutTwoPointE r p.1 p.2 * M.cutTwoPointE r p.2 z
  change (∑' x, ∑' y, g (x, y)) = ∑' X, ∑' Y, f (X, Y)
  calc
    (∑' x, ∑' y, g (x, y)) = ∑' p : M.V × M.V, g p := ENNReal.tsum_prod'.symm
    _ = ∑' p : M.V × M.V, f (e p) := by
      apply tsum_congr
      rintro ⟨x, y⟩
      have h₁ : M.cutTwoPointE r 0 (y - x) = M.cutTwoPointE r x y :=
        (cutoffTwoPointE_eq_sub M r x y).symm
      have h₂ : M.cutTwoPointE r (y - x) (z - x) = M.cutTwoPointE r y z := by
        calc
          M.cutTwoPointE r (y - x) (z - x) =
              M.cutTwoPointE r 0 ((z - x) - (y - x)) :=
            cutoffTwoPointE_eq_sub M r (y - x) (z - x)
          _ = M.cutTwoPointE r 0 (z - y) := by
            have harg : (z - x) - (y - x) = z - y := by abel
            rw [harg]
          _ = M.cutTwoPointE r y z := (cutoffTwoPointE_eq_sub M r y z).symm
      have h₃ : M.cutTwoPointE r (z - x) z = M.cutTwoPointE r 0 x := by
        calc
          M.cutTwoPointE r (z - x) z = M.cutTwoPointE r 0 (z - (z - x)) :=
            cutoffTwoPointE_eq_sub M r (z - x) z
          _ = M.cutTwoPointE r 0 x := by
            have harg : z - (z - x) = x := by abel
            rw [harg]
      change g (x, y) = f (y - x, z - x)
      dsimp only [f, g]
      rw [h₁, h₂, h₃]
      ring
    _ = ∑' p : M.V × M.V, f p := Equiv.tsum_eq e f
    _ = ∑' X, ∑' Y, f (X, Y) := ENNReal.tsum_prod'

/-- The second source sum inherits the identical general Case-2 near/far estimate.
The constants, near cutoff, and exact cutoff first moment are unchanged. -/
theorem shiftedWeightedTriangleX_le_case2Near_add_far (M : SourceModelData)
    (hd : 6 < M.d) {C : ℝ} (hC : 1 ≤ C)
    (hHD : ∀ x y : M.V, x ≠ y →
      M.twoPoint M.betaCrit x y ≤ C * (M.S.ρ (toVec (x - y))) ^ (-(M.d : ℝ) + 2))
    (r q R : ℝ) (z : M.V) (hq : 0 ≤ q) (hR : 0 < R) (hz : ‖z‖ ≤ q * R) :
    shiftedWeightedTriangleX M r z ≤
      ENNReal.ofReal (case2NearConst M C) * case2Near M z R +
        ENNReal.ofReal (case2FarConst M C q R) * M.cutMoment 1 r := by
  rw [shiftedWeightedTriangleX_eq_weightedTriangleX]
  exact weightedTriangleX_le_case2Near_add_far M hd hC hHD r q R z hq hR hz

/-- Source-radius form for the second sum, with the literal side conditions `r ≥ 2`,
`z ∈ B_r`, and `R ≥ 2r` from the proof of Lemma I.5.12. -/
theorem shiftedWeightedTriangleX_le_case2Near_add_far_sourceBall (M : SourceModelData)
    (hd : 6 < M.d) {C : ℝ} (hC : 1 ≤ C)
    (hHD : ∀ x y : M.V, x ≠ y →
      M.twoPoint M.betaCrit x y ≤ C * (M.S.ρ (toVec (x - y))) ^ (-(M.d : ℝ) + 2))
    (r R : ℝ) (z : M.V) (hr : 2 ≤ r) (hR : 2 * r ≤ R) (hz : z ∈ M.ball r) :
    shiftedWeightedTriangleX M r z ≤
      ENNReal.ofReal (case2NearConst M C) * case2Near M z R +
        ENNReal.ofReal (case2FarConst M C (1 / (2 * srcLowerUnit M.S)) R) *
          M.cutMoment 1 r := by
  rw [shiftedWeightedTriangleX_eq_weightedTriangleX]
  exact weightedTriangleX_le_case2Near_add_far_sourceBall M hd hC hHD r R z hr hR hz

/-- A non-vacuity check for the literal shifted Euclidean weight: the displayed unit edge
in one dimension has weight one after the difference is taken. -/
example : sqEuclid ((fun _ : Fin 1 => (1 : ℤ)) - (fun _ : Fin 1 => (0 : ℤ))) = 1 := by
  norm_num [sqEuclid]

end PercLib.CriticalLRP.Orchestration.I512

#print axioms PercLib.CriticalLRP.Orchestration.I512.cutoffTwoPointE_eq_sub
#print axioms PercLib.CriticalLRP.Orchestration.I512.shiftedWeightedTriangleX_eq_weightedTriangleX
#print axioms PercLib.CriticalLRP.Orchestration.I512.shiftedWeightedTriangleX_le_case2Near_add_far
#print axioms PercLib.CriticalLRP.Orchestration.I512.shiftedWeightedTriangleX_le_case2Near_add_far_sourceBall
