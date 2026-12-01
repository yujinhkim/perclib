/-
Accepted and independently rebuilt from Ultramath `smx51hdph`, member `m8`.
Production review base `c788b269d1dc386fc0bca10f28d00862e1c8bce5`;
reviewed scratch source `.ultramath/smx51hdph/m8/AdapterSeven.lean`.

General `SourceModelData` adapter for the literal dimension-seven near kernel
in Lemma I.5.12. Source: arXiv:2508.18807v1, p. 65.
-/
module

public import PercLib.CriticalLRP.Analysis.GyrationMoments.WeightedTriangle.NearSeven

/-!
# General-model dimension-seven adapter

The lattice estimate is transferred through the definitional vertex type
`M.V = Fin M.d → ℤ`; no analytic input is added.
-/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false
set_option linter.hashCommand false

@[expose] public section

open scoped ENNReal BigOperators

namespace PercLib.CriticalLRP.Orchestration.I512

open PercLib.CriticalLRP Orchestration CriticalLRPConv

/-- The exact finite-radius indicator estimate for a general source model in
literal dimension seven. -/
theorem case2Near_le_ofReal_seven (M : SourceModelData) (hd : M.d = 7)
    (z : M.V) {R : ℝ} (hR : 0 ≤ R) :
    case2Near M z R ≤ ENNReal.ofReal
      (CriticalLRPConv.ballShellConst 7 1 0 * (1 + ‖z‖ + R)) := by
  rcases M with ⟨d, hd1, α, hα, S, K, hK, hKa, hKd, hKi, he⟩
  dsimp only at hd z ⊢
  subst d
  rw [case2Near]
  norm_num only [Nat.cast_ofNat, show (7 : ℝ) - 4 = 3 by norm_num]
  exact case2NearProduct_indicator_le_seven z hR

/-- At the lattice source scale, the general dimension-seven near sum has
exactly the same explicit linear bound as its `Fin 7 → ℤ` specialization. -/
theorem case2Near_le_ofReal_seven_sourceScale (M : SourceModelData) (hd : M.d = 7)
    (z : M.V) {R : ℝ} (hR : 1 ≤ R) (hz : ‖z‖ ≤ R / 2) :
    case2Near M z R ≤ ENNReal.ofReal
      ((5 / 2 : ℝ) * CriticalLRPConv.ballShellConst 7 1 0 * R) := by
  refine (case2Near_le_ofReal_seven M hd z (by linarith)).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have hK : 0 ≤ CriticalLRPConv.ballShellConst 7 1 0 :=
    CriticalLRPConv.ballShellConst_nonneg (by norm_num) (by norm_num) (by norm_num)
  calc
    CriticalLRPConv.ballShellConst 7 1 0 * (1 + ‖z‖ + R) ≤
        CriticalLRPConv.ballShellConst 7 1 0 * ((5 / 2 : ℝ) * R) := by
      apply mul_le_mul_of_nonneg_left _ hK
      linarith
    _ = (5 / 2 : ℝ) * CriticalLRPConv.ballShellConst 7 1 0 * R := by ring

/-- At the source's actual side conditions `r ≥ 2`, `z ∈ B_r` and
`R ≥ 2r`, the general dimension-seven near sum is bounded by an explicit
constant times `R`.  The source-to-supremum norm comparison contributes the
`srcLowerUnit` denominator; it is not identified with one. -/
theorem case2Near_le_ofReal_seven_sourceBall (M : SourceModelData) (hd : M.d = 7)
    {r R : ℝ} (hr : 2 ≤ r) (hR : 2 * r ≤ R) (z : M.V) (hz : z ∈ M.ball r) :
    case2Near M z R ≤ ENNReal.ofReal
      (CriticalLRPConv.ballShellConst 7 1 0 *
        (5 / 4 + 1 / (2 * srcLowerUnit M.S)) * R) := by
  have hc : 0 < srcLowerUnit M.S := srcLowerUnit_pos M.S M.hd
  have hR0 : 0 ≤ R := by linarith
  have hR4 : 4 ≤ R := by linarith
  have hzS : M.S.ρ (toVec z) ≤ r := hz
  have hlow := srcLowerUnit_mul_linfNorm_le M.S M.hd z
  rw [← coe_norm_eq_linfNorm] at hlow
  have hn : srcLowerUnit M.S * ‖z‖ ≤ r := hlow.trans hzS
  have hznorm : ‖z‖ ≤ R / (2 * srcLowerUnit M.S) := by
    apply (le_div_iff₀ (show 0 < 2 * srcLowerUnit M.S by positivity)).2
    nlinarith
  refine (case2Near_le_ofReal_seven M hd z hR0).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have hK : 0 ≤ CriticalLRPConv.ballShellConst 7 1 0 :=
    CriticalLRPConv.ballShellConst_nonneg (by norm_num) (by norm_num) (by norm_num)
  calc
    CriticalLRPConv.ballShellConst 7 1 0 * (1 + ‖z‖ + R) ≤
        CriticalLRPConv.ballShellConst 7 1 0 *
          ((5 / 4 + 1 / (2 * srcLowerUnit M.S)) * R) := by
      apply mul_le_mul_of_nonneg_left _ hK
      calc
        1 + ‖z‖ + R ≤ R / 4 + R / (2 * srcLowerUnit M.S) + R := by
          have h1 : (1 : ℝ) ≤ R / 4 := by linarith
          linarith
        _ = (5 / 4 + 1 / (2 * srcLowerUnit M.S)) * R := by ring
    _ = CriticalLRPConv.ballShellConst 7 1 0 *
        (5 / 4 + 1 / (2 * srcLowerUnit M.S)) * R := by ring

/-- Source-radius near/far estimate in dimension seven with the near kernel
evaluated by the literal lattice estimate.  The exact finite-`R` far coefficient
and cutoff first moment are retained without any finiteness assumption. -/
theorem weightedTriangleX_le_seven_near_eval_add_far_sourceBall
    (M : SourceModelData) (hd : M.d = 7) {C : ℝ} (hC : 1 ≤ C)
    (hHD : ∀ x y : M.V, x ≠ y →
      M.twoPoint M.betaCrit x y ≤ C * (M.S.ρ (toVec (x - y))) ^ (-(M.d : ℝ) + 2))
    (r R : ℝ) (z : M.V) (hr : 2 ≤ r) (hR : 2 * r ≤ R) (hz : z ∈ M.ball r) :
    weightedTriangleX M r z ≤
      ENNReal.ofReal (case2NearConst M C) * ENNReal.ofReal
          (CriticalLRPConv.ballShellConst 7 1 0 *
            (5 / 4 + 1 / (2 * srcLowerUnit M.S)) * R) +
        ENNReal.ofReal (case2FarConst M C (1 / (2 * srcLowerUnit M.S)) R) *
          M.cutMoment 1 r := by
  refine (weightedTriangleX_le_case2Near_add_far_sourceBall M (by omega) hC hHD
    r R z hr hR hz).trans ?_
  exact add_le_add
    (mul_le_mul le_rfl (case2Near_le_ofReal_seven_sourceBall M hd hr hR z hz)
      bot_le bot_le) le_rfl

end PercLib.CriticalLRP.Orchestration.I512

#print axioms PercLib.CriticalLRP.Orchestration.I512.case2Near_le_ofReal_seven
#print axioms PercLib.CriticalLRP.Orchestration.I512.case2Near_le_ofReal_seven_sourceScale
#print axioms PercLib.CriticalLRP.Orchestration.I512.case2Near_le_ofReal_seven_sourceBall
#print axioms PercLib.CriticalLRP.Orchestration.I512.weightedTriangleX_le_seven_near_eval_add_far_sourceBall
